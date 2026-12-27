import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s41525 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391845) (lf 8191264172823892541452) (lf 90117)) (node (lf 10773096719422698307588) (lf 737338) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490512069) (lf 8412670155297269645356) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 138001058430984) (lf 1892455) (lf 1892455))) (node (node (lf 9740205138888510980100) (lf 13422911560) (lf 828755800259641370) (lf 9740205138888510980100)) (node (lf 11611177100) (lf 109961632350248) (lf 11611177100) (lf 11611177100)) (node (lf 1843407) (lf 1008906378532306998) (lf 1843407) (lf 1843407)) (node (lf 2023635) (lf 1130511269347491872) (lf 2023635) (lf 2023635))) (node (node (lf 1187981) (lf 100059450884107) (lf 972878685991010346) (lf 1187981)) (node (lf 9076653869361651925142) (lf 1026937273742819412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 918839883140268096) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3449251) (lf 138001997742150) (lf 3449251) (lf 3449251))) (node (node (lf 990879889489084564) (lf 1026943867054456843) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235342531) (lf 1026932871938015272) (lf 15235342531) (lf 15235342531)) (node (lf 53332690034767) (lf 8634085144969901506636) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309873) (lf 7231979435594699227144) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335429) (lf 3342703) (lf 882786895388868628) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 112163608428616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270217) (lf 9150611975841031946284) (lf 14564270217) (lf 14564270217)) (node (lf 1892581) (lf 138001058463756) (lf 1892581) (lf 1892581))) (node (node (lf 1663115) (lf 15704342539) (lf 8191210140623480274976) (lf 1663115)) (node (lf 35737416622121) (lf 94568469708844) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916739) (lf 1035933474257109050) (lf 14295916739) (lf 14295916739)) (node (lf 974951) (lf 137999849750566) (lf 974951) (lf 974951))) (node (node (lf 12013756563) (lf 123151745236999) (lf 999903577189630000) (lf 12013756563)) (node (lf 11584834534455804051482) (lf 1053967667600113764) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12691792317210438565960) (lf 1026926274868363328) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3211535) (lf 6124985639985762959368) (lf 3211535) (lf 3211535))) (node (node (lf 10805829783) (lf 1278042) (lf 10805829783) (lf 10805829783)) (node (lf 117111478853827) (lf 1026943867054456872) (lf 117111478853827) (lf 117111478853827)) (node (lf 1008928926440472734) (lf 8634085149367948017748) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440961) (lf 828744804203675660) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 8191327227616722354196) (lf 2483101701)) (node (lf 1400875) (lf 117661971955796) (lf 1400875) (lf 1400875)) (node (lf 1053955576127045770) (lf 7822284278442500816950) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 58830516477995) (lf 137998642298900) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 385041) (lf 10470121562) (lf 855785095276511268) (lf 385041)) (node (lf 1466515) (lf 109961632350266) (lf 1466515) (lf 1466515)) (node (lf 121510330785941) (lf 1026932871938015290) (lf 121510330785941) (lf 121510330785941)) (node (lf 206716307144792) (lf 1130522265135022122) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1237015) (lf 109960223211592) (lf 909835988728627270) (lf 1237015)) (node (lf 864796144030826654) (lf 918834384642424872) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1117012018962530504) (lf 8486457146985404858440) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3195163) (lf 7969669054559328321544) (lf 3195163) (lf 3195163))) (node (node (lf 10625756967207516225552) (lf 15301640232) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412634141899923931268) (lf 918828887084318764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101305049) (lf 1026943867054456922) (lf 15101305049) (lf 15101305049)) (node (lf 3162443) (lf 693631315811188748) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221666949) (lf 1278087) (lf 999881586956959766) (lf 13221666949)) (node (lf 1053937981793255562) (lf 15704342618) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695823) (lf 7896125297933001785398) (lf 1695823) (lf 1695823)) (node (lf 61030076833871) (lf 1130494776270176282) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302663) (lf 126450682626059) (lf 909828290939273254) (lf 1302663)) (node (lf 11437512784544503578662) (lf 1053947876390813760) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641372183) (lf 128649974726714) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640652382) (lf 16845832302) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10404369013426501148682) (lf 116557561413716) (lf 7969903275824812474438) (lf 10404369013426501148682)) (node (lf 12953567416) (lf 918839882200645672) (lf 12953567416) (lf 12953567416)) (node (lf 1810525) (lf 8412670172889455689804) (lf 1810525) (lf 1810525)) (node (lf 3326247) (lf 7305658325498614562824) (lf 3326247) (lf 3326247))) (node (node (lf 6644097059) (lf 136350985551916) (lf 6644097059) (lf 6644097059)) (node (lf 127008023060679) (lf 8633941012189639344172) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772442819) (lf 137999045009434) (lf 15772442819) (lf 15772442819)) (node (lf 3178841) (lf 891789696731316236) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 155655) (lf 3539301) (lf 7231799298206673846292) (lf 155655)) (node (lf 11611185285) (lf 15704342586) (lf 11611185285) (lf 11611185285)) (node (lf 1646791) (lf 963864884297777196) (lf 1646791) (lf 1646791)) (node (lf 13208400242012121219142) (lf 1130514566271811592) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 900799099506311300) (lf 14228217940) (lf 7305793443383040573466) (lf 900799099506311300)) (node (lf 4228259887) (lf 123155772080168) (lf 4228259887) (lf 4228259887)) (node (lf 15101173905) (lf 8486511180285328752694) (lf 15101173905) (lf 15101173905)) (node (lf 2056371) (lf 137999447605280) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 963870384875814966) (lf 8191210146121038413866) (lf 1204243)) (node (lf 12953526455) (lf 1008923974744932438) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 7896161332227578953792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 138003205701720) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 1117018061242564708) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 963886874261880872) (lf 1613893) (lf 1613893)) (node (lf 6510338079) (lf 9150611993433217990732) (lf 6510338079) (lf 6510338079)) (node (lf 3473719) (lf 7305793433487435923464) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335431) (lf 3424627) (lf 891813891221798932) (lf 1335431)) (node (lf 819750800901554310) (lf 123158724870216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979639883) (lf 900819985864540214) (lf 58829979639883) (lf 58829979639883)) (node (lf 1892553) (lf 1130514566540247052) (lf 1892553) (lf 1892553))) (node (node (lf 81000834017446539126980612) (lf 16644137080) (lf 972865487824945184) (lf 81000834017446539126980612)) (node (lf 91880723694654925561987088) (lf 1053936881274535980) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 963886882651390098) (lf 954873077803057210) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7986667575) (lf 1130512369261789222) (lf 7986667575) (lf 7986667575))) (node (node (lf 151734014066692) (lf 126453166161978) (lf 972886377069330480) (lf 151734014066692)) (node (lf 4094124077) (lf 900814488306286632) (lf 4094124077) (lf 4094124077)) (node (lf 119311441764553) (lf 8486511185782886891584) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326223) (lf 7305577260705321746440) (lf 3326223) (lf 3326223))) (node (node (lf 12819095707) (lf 15704752234) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 1117021358502264872) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690051105) (lf 9150611997831264501844) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195205) (lf 675616917301673996) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 7231844335302459260950) (lf 4630618117)) (node (lf 58827831861283) (lf 126458065109076) (lf 58827831861283) (lf 58827831861283)) (node (lf 51132458639373) (lf 8412580088802280210486) (lf 51132458639373) (lf 51132458639373)) (node (lf 129207851638955) (lf 1130494776001740822) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385055) (lf 128653330300935) (lf 7969876235535350530084) (lf 385055)) (node (lf 12416606357) (lf 123155772080186) (lf 12416606357) (lf 12416606357)) (node (lf 119311307415701) (lf 963886874261880890) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905708208312) (lf 138001460478000) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10256777044239291965446) (lf 1117002668079775816) (lf 972888582535184458) (lf 10256777044239291965446)) (node (lf 864796144030826654) (lf 1053942375476805672) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 52233044189211) (lf 8265105225299742343240) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326235) (lf 828750301493461000) (lf 3326235) (lf 3326235))) (node (node (lf 123708011454621) (lf 100067101294636) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 1008900880973905964) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 1053967664244621402) (lf 1859683) (lf 1859683)) (node (lf 3293515) (lf 6272640659568023879692) (lf 3293515) (lf 3293515)))) (node (node (node (lf 73735) (lf 1138728) (lf 909828289865531414) (lf 73735)) (node (lf 24741897609229) (lf 128657893703776) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 8486421108292781178934) (lf 6375989319) (lf 6375989319)) (node (lf 7449927727) (lf 1130507970409906202) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695903) (lf 94561892663303) (lf 7231979452087373643814) (lf 1695903)) (node (lf 105015777091763) (lf 109961632497736) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610110881991) (lf 1053965465221333050) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162371) (lf 972881980969123902) (lf 3162371) (lf 3162371))) (node (node (lf 86871888846986) (lf 117656804606038) (lf 972888577569128522) (lf 86871888846986)) (node (lf 1597507) (lf 1008911876090232872) (lf 1597507) (lf 1597507)) (node (lf 6510321749) (lf 963882476483821644) (lf 6510321749) (lf 6510321749)) (node (lf 3195179) (lf 7231889363602151653384) (lf 3195179) (lf 3195179))) (node (node (lf 12013838499) (lf 112162400469046) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 8633977040986658373676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 59930162520133) (lf 138001460928574) (lf 59930162520133) (lf 59930162520133)) (node (lf 3490139) (lf 891813890684928012) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3539303) (lf 7305631310497920057364) (lf 548875)) (node (lf 1026915284114751620) (lf 116561118134336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 1035922479141044268) (lf 14564270277) (lf 14564270277)) (node (lf 15504007367) (lf 1130485979237498892) (lf 15504007367) (lf 15504007367))) (node (node (lf 1138699) (lf 1138778) (lf 7305658338692754096160) (lf 1138699)) (node (lf 7449468971) (lf 136349911810088) (lf 7449468971) (lf 7449468971)) (node (lf 1843345) (lf 8634103147273783115830) (lf 1843345) (lf 1843345)) (node (lf 1126035161941164210) (lf 137999715532836) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5570256915) (lf 1026920777309929483) (lf 107764488110128) (lf 5570256915)) (node (lf 136352328261814) (lf 125354795368538) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882133) (lf 8486457142587358347328) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293449) (lf 5903588682303826657288) (lf 3293449) (lf 3293449))) (node (node (lf 6375612447) (lf 11544002604) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 1117009263874179112) (lf 55530505183301) (lf 55530505183301)) (node (lf 6376054815) (lf 9150548947436481200212) (lf 6376054815) (lf 6376054815)) (node (lf 3440955) (lf 7969885227341442498568) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597579) (lf 3424633) (lf 7969876226739257507860) (lf 1597579)) (node (lf 8486322024707295297670) (lf 136352864600136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 100061598400566) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2040009) (lf 1130488178797658132) (lf 2040009) (lf 2040009))) (node (node (lf 112710479093893) (lf 105563585773575) (lf 7969741127546529169444) (lf 112710479093893)) (node (lf 1466419) (lf 918834390011314230) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1026930672914726970) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 137999850258470) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312403) (lf 918839886428602432) (lf 882809992917844030) (lf 10537312403)) (node (lf 35738356244527) (lf 94564040146984) (lf 35738356244527) (lf 35738356244527)) (node (lf 136903762043081) (lf 7822338331533634011208) (lf 136903762043081) (lf 136903762043081)) (node (lf 3277077) (lf 666607519023661064) (lf 3277077) (lf 3277077))) (node (node (lf 14966841503) (lf 475176) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 7527091331768779194412) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517664) (lf 1035945568885227606) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211591) (lf 6272586616372495335436) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 7231871356900223533078) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 123159664394326) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832738507) (lf 7527172402059630149686) (lf 14832738507) (lf 14832738507)) (node (lf 1126029114627145898) (lf 1130507970141470742) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 1187979) (lf 94567060045864) (lf 828755801064947750) (lf 1187979)) (node (lf 12349489300) (lf 136349911810106) (lf 12349489300) (lf 12349489300)) (node (lf 972894631594852500) (lf 1035944469373550650) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 892989) (lf 138003205521456) (lf 892989) (lf 892989))) (node (node (lf 819742003734659206) (lf 112159514902604) (lf 7305793463174249873470) (lf 819742003734659206)) (node (lf 35738356260897) (lf 112155286781992) (lf 35738356260897) (lf 35738356260897)) (node (lf 52232909905947) (lf 1053952271081750600) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277089) (lf 6125057697579801018376) (lf 3277089) (lf 3277089))) (node (node (lf 1008911880453079196) (lf 112161729380396) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 56630151028807) (lf 7379562415175108132908) (lf 56630151028807) (lf 56630151028807)) (node (lf 7181492323) (lf 8634103170363527299168) (lf 7181492323) (lf 7181492323)) (node (lf 3490125) (lf 8191102043237306908684) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122439) (lf 1105978) (lf 7969849206241004863510) (lf 1122439)) (node (lf 59926672416781) (lf 136354743648356) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695943) (lf 8412670160794827784246) (lf 1695943) (lf 1695943)) (node (lf 974931) (lf 1130525562596212762) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 918828891312324652) (lf 8191237165519779430438) (lf 1140957193)) (node (lf 135802505339063) (lf 963882480913006668) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415255) (lf 7527172407557188288576) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227907) (lf 138001460871230) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 1035945568885194763) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 918844280247222312) (lf 5033746499) (lf 5033746499)) (node (lf 15101305037) (lf 9150548943038434689100) (lf 15101305037) (lf 15101305037)) (node (lf 3326251) (lf 972852292208689160) (lf 3326251) (lf 3326251))) (node (node (lf 15235080355) (lf 126456051843126) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 918828888023990316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13134604253569890156580) (lf 1130484879457419272) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3318163) (lf 7453340366678639755276) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 7231871355800711905300) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 125357211287616) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502109321) (lf 8634085127377715462188) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 1130494775330652172) (lf 15503777959) (lf 15503777959))) (node (node (lf 614411) (lf 15435874311) (lf 999887084515098656) (lf 614411)) (node (lf 11745452199) (lf 900814493943660588) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 963875879145439290) (lf 6107603027) (lf 6107603027)) (node (lf 991351) (lf 1130514568150859812) (lf 991351) (lf 991351))) (node (node (lf 14161191059) (lf 117653516009483) (lf 122058139484208) (lf 14161191059)) (node (lf 34638576115755) (lf 1026943870812586080) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332287332425) (lf 8265105220901695832128) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 5534689829625983565832) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 13423050824) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 125351037190184) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123160269340878) (lf 1053958868151517268) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277119) (lf 972852293685411848) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7969885233938512265236) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 125358016593996) (lf 26940786647049) (lf 26940786647049)) (node (lf 927853687049044106) (lf 1053942375476838454) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030211084331) (lf 1130496974890811412) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 7527046280383705464964) (lf 116558702215179) (lf 101166076002340) (lf 7527046280383705464964)) (node (lf 3959840803) (lf 1026920781068402742) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726248130400632852) (lf 954875276826345530) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 1130511270018580522) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 1008911876090232843) (lf 999903583229689918) (lf 117108525670533)) (node (lf 4228341815) (lf 1053936877918584872) (lf 4228341815) (lf 4228341815)) (node (lf 136904298930377) (lf 9150503904843137646664) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277079) (lf 828744803935240200) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293649) (lf 14227767336) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907840311429) (lf 8633895976193365557292) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025212065) (lf 8486511197877514797142) (lf 123710025212065) (lf 123710025212065)) (node (lf 3342663) (lf 7305604284502109274124) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 7453250300183650320406) (lf 10000375941)) (node (lf 783720904639398026) (lf 136353804124246) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13758931085) (lf 8265042165009354391606) (lf 13758931085) (lf 13758931085)) (node (lf 7315693645) (lf 1130525562327777302) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695889) (lf 9328607272) (lf 972868784883105830) (lf 1695889)) (node (lf 1499191) (lf 105563585986624) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 1026938369496236090) (lf 52232775721031) (lf 52232775721031)) (node (lf 2048220) (lf 138001998348358) (lf 2048220) (lf 2048220))) (node (node (lf 1269787) (lf 1026932874555457612) (lf 7969885260326791331908) (lf 1269787)) (node (lf 1441187619047604256) (lf 125351036928040) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12765570287955625000986) (lf 9150611991234194735176) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211559) (lf 7305649318299359805448) (lf 3211559) (lf 3211559))) (node (node (lf 2617548835) (lf 123156845821996) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 864785692495446060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369789603) (lf 9150621013826612281444) (lf 15369789603) (lf 15369789603)) (node (lf 3424597) (lf 7453250294686092181516) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 12885426187) (lf 8191246163922941165590) (lf 1122313)) (node (lf 95119165653132) (lf 94568469332008) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966972615) (lf 8265105215404137693238) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 1130496975696117792) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 1008900880973791243) (lf 101166478655530) (lf 3288473609)) (node (lf 105015642742935) (lf 1053954473460580428) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 8265042170506912530496) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293443) (lf 138001863524420) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682645) (lf 123154631229530) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161584323) (lf 954875276826345512) (lf 14161584323) (lf 14161584323)) (node (lf 14832738461) (lf 1053954470105006156) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 909828288926007304) (lf 3178801) (lf 3178801))) (node (node (lf 1351717) (lf 13422362682) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 8633995055385167888428) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369789605) (lf 1130493675550572552) (lf 15369789605) (lf 15369789605)) (node (lf 3440993) (lf 7453376395475658784780) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 909804097925365772) (lf 155653)) (node (lf 11611185315) (lf 15033172026) (lf 11611185315) (lf 11611185315)) (node (lf 119310502125765) (lf 8486457131592242069548) (lf 119310502125765) (lf 119310502125765)) (node (lf 61029808365607) (lf 1130507969201946632) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 79791760605864921497911300) (lf 13691314252) (lf 909828290133966874) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 112160655638568) (lf 1433647) (lf 1433647)) (node (lf 15101173961) (lf 1026920777310224438) (lf 15101173961) (lf 15101173961)) (node (lf 2023603) (lf 1130512368859136032) (lf 2023603) (lf 2023603))) (node (node (lf 10805715081) (lf 100064886734902) (lf 999900283755282474) (lf 10805715081)) (node (lf 9076626847213796245654) (lf 1035944472997576788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 8265060184905422045248) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 1130522267282505802) (lf 3514795) (lf 3514795))) (node (node (lf 990879889489084556) (lf 1026943869671735392) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161633475) (lf 1035940071326973992) (lf 14161633475) (lf 14161633475)) (node (lf 6510338139) (lf 9150593979034708475980) (lf 6510338139) (lf 6510338139)) (node (lf 3359031) (lf 7305766411889671651336) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597573) (lf 3482023) (lf 891794094777827348) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 116561655005256) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 9150620983040286703660) (lf 1663051) (lf 1663051)) (node (lf 16711999717) (lf 1130507969470382092) (lf 16711999717) (lf 16711999717))) (node (node (lf 1155085) (lf 15704612970) (lf 7969876233336327274528) (lf 1155085)) (node (lf 35737416605737) (lf 1008900885000749100) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 1053947873035026490) (lf 14295916691) (lf 14295916691)) (node (lf 974935) (lf 138001058676774) (lf 974935) (lf 974935))) (node (node (lf 14161240211) (lf 123151745237003) (lf 891820483057057840) (lf 14161240211)) (node (lf 11584834534455803985946) (lf 1117018062383415396) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12691900403601495457864) (lf 1035933474257322048) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3244303) (lf 666607514862911496) (lf 3244303) (lf 3244303))) (node (node (lf 12819112095) (lf 15033663584) (lf 12819112095) (lf 12819112095)) (node (lf 125907571876035) (lf 1117015860944044072) (lf 125907571876035) (lf 125907571876035)) (node (lf 122609909481630) (lf 9150593983432754987092) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522881) (lf 7010438364923710062604) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 7231817313704694988822) (lf 4630585349)) (node (lf 32438747504683) (lf 14227816532) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 7896071254737473241142) (lf 1679437) (lf 1679437)) (node (lf 13355938164705535475786) (lf 1130488178931875862) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 647185) (lf 123155772080139) (lf 882806693040783396) (lf 647185)) (node (lf 12282388643) (lf 112160655638586) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 1035940071326974010) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130777) (lf 1130525563669954602) (lf 16712130777) (lf 16712130777))) (node (node (lf 10256632915856606773254) (lf 1008916276754251848) (lf 972886383511928902) (lf 10256632915856606773254)) (node (lf 105565935550638) (lf 954863182198259752) (lf 105565935550638) (lf 105565935550638)) (node (lf 1117015867454570696) (lf 8634031099575349706824) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3244315) (lf 8191029983444245594120) (lf 3244315) (lf 3244315))) (node (node (lf 106113677910173) (lf 15435874344) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670170696942895236) (lf 954857684640153644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101304993) (lf 1035951066443415642) (lf 15101304993) (lf 15101304993)) (node (lf 3195211) (lf 8191075021639542636556) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 1278091) (lf 855785094336987158) (lf 13221798021)) (node (lf 1417261) (lf 16643981402) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 918834385582129206) (lf 5302214727) (lf 5302214727)) (node (lf 61030076833839) (lf 1130496975293464602) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433735) (lf 136348502523944) (lf 972878685722574886) (lf 1433735)) (node (lf 11437512784544503578646) (lf 1116998271174115392) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151174) (lf 136347495645242) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640652350) (lf 1130511271360757822) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 85232590957989897410068490) (lf 1008922874092453972) (lf 8191327255104513048646) (lf 85232590957989897410068490)) (node (lf 106115624272032) (lf 954868679756480552) (lf 106115624272032) (lf 106115624272032)) (node (lf 6510321755) (lf 8486457149184428113996) (lf 6510321755) (lf 6510321755)) (node (lf 3424553) (lf 7969741112153366380552) (lf 3424553) (lf 3424553))) (node (node (lf 3422904355) (lf 12214288438) (lf 3422904355) (lf 3422904355)) (node (lf 127007486173379) (lf 7527172396562072010796) (lf 127007486173379) (lf 127007486173379)) (node (lf 15772442787) (lf 137999447662624) (lf 15772442787) (lf 15772442787)) (node (lf 3277145) (lf 972854491231944716) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548871) (lf 3359079) (lf 8191029990041315360788) (lf 548871)) (node (lf 15369347237) (lf 16643981370) (lf 15369347237) (lf 15369347237)) (node (lf 13490512009) (lf 8412679162496524402732) (lf 13490512009) (lf 13490512009)) (node (lf 13208400242012121219110) (lf 1130522262853320712) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 900799099506311300) (lf 14362402902) (lf 7969876230037792391194) (lf 900799099506311300)) (node (lf 7449485359) (lf 125354795368488) (lf 7449485359) (lf 7449485359)) (node (lf 1679505) (lf 8634085132875273601078) (lf 1679505) (lf 1679505)) (node (lf 1859795) (lf 1130494776941264932) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 100061598367755) (lf 7969876238833885413418) (lf 1543675923)) (node (lf 16711622839) (lf 1035945572509204566) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 954868680159297600) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 138003608354910) (lf 3211529) (lf 3211529))) (node (node (lf 2214846491) (lf 1117019160754192486) (lf 2214846491) (lf 2214846491)) (node (lf 46734143692867) (lf 116554273030184) (lf 46734143692867) (lf 46734143692867)) (node (lf 6376087639) (lf 9150639015030982262860) (lf 6376087639) (lf 6376087639)) (node (lf 3522871) (lf 7969876220142187741192) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597575) (lf 3252619) (lf 8191210134026410508308) (lf 1597575)) (node (lf 1035923583015338118) (lf 125357748158536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979607107) (lf 918834384642457654) (lf 58829979607107) (lf 58829979607107)) (node (lf 16711999689) (lf 1130525561656688652) (lf 16711999689) (lf 16711999689))) (node (node (lf 95118293082253) (lf 10470088744) (lf 6272640672762163413028) (lf 95118293082253)) (node (lf 11215841098488869093392) (lf 1116987276057837612) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1744981) (lf 963880277192015930) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 1130514568285077542) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243039678052057092) (lf 128649974464519) (lf 999907975236206640) (lf 1243039678052057092)) (node (lf 4362575917) (lf 918828887084204072) (lf 4362575917) (lf 4362575917)) (node (lf 136903762043093) (lf 8634085138372831739968) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178773) (lf 7453151213295266594824) (lf 3178773) (lf 3178773))) (node (node (lf 14966579355) (lf 16644276344) (lf 14966579355) (lf 14966579355)) (node (lf 117111747322053) (lf 819749694074175532) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332690018337) (lf 9150639019429028773972) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260741) (lf 5903651734897633214476) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483200005) (lf 3539325) (lf 8191075027137100775446) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 128657088397396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124504285601153092) (lf 8486367065097252634678) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 137454725906634) (lf 1130496975025029142) (lf 137454725906634) (lf 137454725906634))) (node (node (lf 647199) (lf 128653330571370) (lf 7969903257133114802212) (lf 647199)) (node (lf 12013838485) (lf 125354795368506) (lf 12013838485) (lf 12013838485)) (node (lf 121510330671253) (lf 116554273030202) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056427) (lf 138001863180336) (lf 2056427) (lf 2056427))) (node (node (lf 84023517546408279781031942) (lf 954875280517398604) (lf 999917876880851032) (lf 84023517546408279781031942)) (node (lf 105015575691422) (lf 1116992771199516712) (lf 105015575691422) (lf 105015575691422)) (node (lf 51133398278171) (lf 9150548940839411433544) (lf 51133398278171) (lf 51133398278171)) (node (lf 3178785) (lf 7231844327605877866504) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454609) (lf 11543199788) (lf 123708011454609) (lf 123708011454609)) (node (lf 47833655337027) (lf 1026915279751823404) (lf 47833655337027) (lf 47833655337027)) (node (lf 6913040483) (lf 1053968763756265562) (lf 6913040483) (lf 6913040483)) (node (lf 3342667) (lf 828753600296828940) (lf 3342667) (lf 3342667)))) (node (node (node (lf 188423) (lf 11543863340) (lf 972878684648833046) (lf 188423)) (node (lf 26941055082509) (lf 136354475212896) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 9150503894947532996662) (lf 7449731143) (lf 7449731143)) (node (lf 13503516619794991923246) (lf 1130511268944838682) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695919) (lf 94561892663307) (lf 8191210143922015158310) (lf 1695919)) (node (lf 101717107957927) (lf 1035937875927810120) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 1117015860944044090) (lf 122610110881943) (lf 122610110881943)) (node (lf 3187075) (lf 1130522266477199422) (lf 3187075) (lf 3187075))) (node (node (lf 85772310036618) (lf 117653784674315) (lf 999917871914795096) (lf 85772310036618)) (node (lf 4765294659) (lf 1026926274868150312) (lf 4765294659) (lf 4765294659)) (node (lf 6510321741) (lf 8265105227498765598796) (lf 6510321741) (lf 6510321741)) (node (lf 3244331) (lf 7969759126551875895304) (lf 3244331) (lf 3244331))) (node (node (lf 15235063971) (lf 116560447045686) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 9150485875051465343020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930162274341) (lf 138003608412254) (lf 59930162274341) (lf 59930162274341)) (node (lf 3539291) (lf 909828289194442764) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286739) (lf 3359083) (lf 8191075026037589147668) (lf 286739)) (node (lf 1368103) (lf 117660629778496) (lf 1368103) (lf 1368103)) (node (lf 1646789) (lf 1053936877918961708) (lf 1646789) (lf 1646789)) (node (lf 15504007335) (lf 693631316280950796) (lf 15504007335) (lf 15504007335))) (node (node (lf 106507) (lf 15033491552) (lf 8191102054232423186464) (lf 106507)) (node (lf 4228243495) (lf 819749700650844204) (lf 4228243495) (lf 4228243495)) (node (lf 1008919579920498832) (lf 900825483422728250) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 991349) (lf 138001058660388) (lf 991349) (lf 991349))) (node (node (lf 10134659219) (lf 1026920779927552054) (lf 108863999754288) (lf 10134659219)) (node (lf 34638710399019) (lf 126454307012698) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332287348809) (lf 8634031095177303195712) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 828739306377019400) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 12215091254) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 1026938369496236072) (lf 55531042054213) (lf 55531042054213)) (node (lf 105784551419033653416149022) (lf 1008922871206723668) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506491) (lf 8191246156226359771144) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3449251) (lf 8191237155624174780436) (lf 1335443)) (node (lf 26940786663461) (lf 116561923440716) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 1008906378532044854) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136354878750920) (lf 1130491477332590612) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 112711552966797) (lf 105563585773579) (lf 7453250307880231714852) (lf 112711552966797)) (node (lf 3959873587) (lf 954863187030343734) (lf 3959873587) (lf 3959873587)) (node (lf 51133264076869) (lf 1035937872303685690) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577781943) (lf 138000118186026) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670547) (lf 954868679756480523) (lf 891817192172601406) (lf 117108525670547)) (node (lf 4362592315) (lf 1008900880973791272) (lf 4362592315) (lf 4362592315)) (node (lf 123709622493385) (lf 8265060189303468556360) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162391) (lf 5682272789415183171592) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140627843104918) (lf 12885426216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907571875973) (lf 7822239236948668891180) (lf 125907571875973) (lf 125907571875973)) (node (lf 1585320401457315872) (lf 1053959967663145046) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227975) (lf 693631311650439180) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 7305658333195195957270) (lf 10000343173)) (node (lf 96218878664867) (lf 125358687682646) (lf 96218878664867) (lf 96218878664867)) (node (lf 13758980237) (lf 7822320307239519846454) (lf 13758980237) (lf 13758980237)) (node (lf 7315742821) (lf 1130511268676403222) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187975) (lf 94560953106443) (lf 7453250308979743342630) (lf 1187975)) (node (lf 101167016476820) (lf 900825489059938368) (lf 101167016476820) (lf 101167016476820)) (node (lf 990909030104334484) (lf 1117009263874179130) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 761917) (lf 138003608223792) (lf 761917) (lf 761917))) (node (node (lf 963857191810515078) (lf 1008918473160097799) (lf 7969876249829001691198) (lf 963857191810515078)) (node (lf 35738356162593) (lf 116553870164008) (lf 35738356162593) (lf 35738356162593)) (node (lf 52232909840411) (lf 8412724213885960978504) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178789) (lf 6272631650169745866760) (lf 3178789) (lf 3178789))) (node (node (lf 1008911880453079184) (lf 116559775957036) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630687899719) (lf 7527136367765052981292) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504023779) (lf 8634112177562782056544) (lf 15504023779) (lf 15504023779)) (node (lf 3342675) (lf 828755799320117260) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1237127) (lf 475147) (lf 7305793441184017317910) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 128658296356966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1827023) (lf 8486457137089800208438) (lf 1827023) (lf 1827023)) (node (lf 974899) (lf 137999044952090) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 963864887586111532) (lf 7969885243834116915238) (lf 2214731789)) (node (lf 101717107859607) (lf 112160655753292) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631495) (lf 7822320312737077985344) (lf 122609976631495) (lf 122609976631495)) (node (lf 3252619) (lf 1130512371275055172) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 1117010364392734806) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570617411) (lf 954873077803057192) (lf 5570617411) (lf 5570617411)) (node (lf 15101304989) (lf 1008918473160212556) (lf 15101304989) (lf 15101304989)) (node (lf 3375405) (lf 855785093397463048) (lf 3375405) (lf 3375405))) (node (node (lf 12013887651) (lf 128655075131446) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 8265060173910305767468) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 1130485978969063432) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342687) (lf 8191210129628363997196) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 7305658332095684329492) (lf 1106053)) (node (lf 30239724199971) (lf 126456722931776) (lf 30239724199971) (lf 30239724199971)) (node (lf 1777865) (lf 9150593961442522431532) (lf 1777865) (lf 1777865)) (node (lf 127008828350631) (lf 1130496974353940492) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155211) (lf 15436144742) (lf 891813892027105312) (lf 1155211)) (node (lf 12819226795) (lf 918828892453175340) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 105559156588602) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 1130525563267301412) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 9060433978) (lf 12348932144) (lf 10403111059)) (node (lf 34638576115739) (lf 1035951070067343456) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769429) (lf 8412679173491640680512) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260685) (lf 5682263782215928414216) (lf 3260685) (lf 3260685))) (node (node (lf 6375596055) (lf 13691486284) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 126450683035688) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1008928926440472734) (lf 1117009263874228308) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3350935) (lf 7305577262904345001996) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3187075) (lf 8191246162823429537812) (lf 1089541)) (node (lf 1333091880732508196) (lf 126457528238156) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8634004080183119200394) (lf 1116992771199549494) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 59930564976683) (lf 137998641790996) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 7527046286980976582794) (lf 116558702665812) (lf 855774093315014692) (lf 7527046286980976582794)) (node (lf 3959840787) (lf 1035927980323160118) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726246480931749908) (lf 963882476215304250) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988264583256) (lf 1130512369530224682) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295474325) (lf 1116998270033264704) (lf 891820490707484740) (lf 14295474325)) (node (lf 96111964126363120197550110) (lf 1116987273641295912) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9150593986187843240136) (lf 7896161336625625464904) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3293463) (lf 7231799291609604079624) (lf 3293463) (lf 3293463))) (node (node (lf 1297071879269629968) (lf 14362001448) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 125908377182341) (lf 9150404810258172526636) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101321433) (lf 9150593984532266614870) (lf 15101321433) (lf 15101321433)) (node (lf 3408201) (lf 7453178237092054122508) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074117765) (lf 1105931) (lf 101165136478230) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 15033172058) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832738445) (lf 8412616117599299239990) (lf 14832738445) (lf 14832738445)) (node (lf 7315693613) (lf 137998776516630) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302667) (lf 109960223064104) (lf 855785095410728998) (lf 1302667)) (node (lf 34638307680295) (lf 1008911880117026880) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775720983) (lf 123151745499194) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986864191) (lf 138002266783818) (lf 7986864191) (lf 7986864191))) (node (node (lf 50031738740763) (lf 1053954472319729740) (lf 8191246189211708604484) (lf 50031738740763)) (node (lf 1441187618913386528) (lf 126450682773544) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12765570287955624935450) (lf 7896161338824648720460) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227943) (lf 7969732104954111623176) (lf 3227943) (lf 3227943))) (node (node (lf 2885984291) (lf 125355869110316) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 8265006130714777223212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772475619) (lf 9150639028225121796196) (lf 15772475619) (lf 15772475619)) (node (lf 3473749) (lf 7969759128750899150860) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40134925950981) (lf 13422362631) (lf 6272631660065350516762) (lf 40134925950981)) (node (lf 11611226276) (lf 100066027552808) (lf 11611226276) (lf 11611226276)) (node (lf 15101190349) (lf 8412679167994082541622) (lf 15101190349) (lf 15101190349)) (node (lf 13651122103079349665842) (lf 137999447097376) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3288604689) (lf 1026915282369413164) (lf 855777391849898026) (lf 3288604689)) (node (lf 135802505322647) (lf 1117004868243882060) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976533143) (lf 9150485886046581620800) (lf 122609976533143) (lf 122609976533143)) (node (lf 3318163) (lf 1130514570432561222) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682637) (lf 125351037190155) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235326147) (lf 963882476215304232) (lf 15235326147) (lf 15235326147)) (node (lf 1008927826794610844) (lf 1117004865827717196) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3211569) (lf 972878683709308936) (lf 3211569) (lf 3211569))) (node (node (lf 24741763391493) (lf 13690830906) (lf 24741763391493) (lf 24741763391493)) (node (lf 48933166948361) (lf 9150503889449974857772) (lf 48933166948361) (lf 48933166948361)) (node (lf 125909316706469) (lf 1130494775062216712) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490145) (lf 7969885229540465754124) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 8191327223218675843084) (lf 286725)) (node (lf 125905692565667) (lf 15301640250) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 8634031084182186917932) (lf 13490512069) (lf 13490512069)) (node (lf 65428391780391) (lf 1130511267736879112) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 9740205152083120300038) (lf 13691347020) (lf 7453340374375221149722) (lf 9740205152083120300038)) (node (lf 3288719403) (lf 116558702215208) (lf 3288719403) (lf 3288719403)) (node (lf 1679561) (lf 1116992771199811638) (lf 1679561) (lf 1679561)) (node (lf 2056419) (lf 1130514567882424352) (lf 2056419) (lf 2056419))) (node (node (lf 1187977) (lf 864791188308672523) (lf 7453340383171314171946) (lf 1187977)) (node (lf 9076653869361651826838) (lf 1053958871507091540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 8486421113790339317824) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 1130525565817438282) (lf 3547567) (lf 3547567))) (node (node (lf 990878240020267148) (lf 1053965467436007520) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235375299) (lf 1053954470104891432) (lf 15235375299) (lf 15235375299)) (node (lf 6510338135) (lf 8486529206778466173004) (lf 6510338135) (lf 6510338135)) (node (lf 3408183) (lf 7969849198544423469064) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1138823) (lf 3359091) (lf 855785094202769428) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 117661166649416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50033081294923) (lf 9150638997438796218412) (lf 50033081294923) (lf 50033081294923)) (node (lf 15504023753) (lf 1130511268005314572) (lf 15504023753) (lf 15504023753))) (node (node (lf 9887652990688889487364) (lf 16644104312) (lf 8191237162221244547104) (lf 9887652990688889487364)) (node (lf 26941055115281) (lf 1026915283510263852) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134467) (lf 1116998268757737530) (lf 14430134467) (lf 14430134467)) (node (lf 974903) (lf 1130507971215212582) (lf 974903) (lf 974903))) (node (node (lf 7748434236364146507923) (lf 125351036928011) (lf 972885277557686320) (lf 7748434236364146507923)) (node (lf 11584834533905444192282) (lf 1117021360918298730) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12691900407449987498056) (lf 1053947873035239488) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260687) (lf 828743704423596040) (lf 3260687) (lf 3260687))) (node (node (lf 14966595743) (lf 15302099044) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289283) (lf 1053968763756265512) (lf 117111747289283) (lf 117111747289283)) (node (lf 1843297) (lf 8486529211176512684116) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 7231799293808627335180) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3441021) (lf 7305604289999667413014) (lf 1409392645)) (node (lf 58827831877675) (lf 123159530176596) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132458688581) (lf 864791190053584950) (lf 51132458688581) (lf 51132458688581)) (node (lf 13355938164705535475754) (lf 1130491477466808342) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 253963) (lf 123155772432480) (lf 7969849213937586257956) (lf 253963)) (node (lf 12282388627) (lf 116558702215226) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 1053954470104891450) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130745) (lf 138000118693930) (lf 16712130745) (lf 16712130745))) (node (node (lf 10256777031044682629126) (lf 1035937874518523976) (lf 999907981276201030) (lf 10256777031044682629126)) (node (lf 105565935550622) (lf 1008906378532012072) (lf 105565935550622) (lf 105565935550622)) (node (lf 1117015867454554312) (lf 9150539933640156676168) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277083) (lf 828747002958528520) (lf 3277083) (lf 3277083))) (node (node (lf 123708011454623) (lf 15704342568) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172895966150788) (lf 963864884029112364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101272225) (lf 1053965465221333082) (lf 15101272225) (lf 15101272225)) (node (lf 3244363) (lf 7010501415318493364236) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7231862348606289805445) (lf 1105960) (lf 882806692101259286) (lf 7231862348606289805445)) (node (lf 26941055131685) (lf 125359358771296) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 8265060179407863906358) (lf 6375989323) (lf 6375989323)) (node (lf 7449960527) (lf 137999044444186) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695879) (lf 136348770959400) (lf 999900283486847014) (lf 1695879)) (node (lf 11437512780695877238806) (lf 918844285615964232) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441748167) (lf 1026943867054456890) (lf 119311441748167) (lf 119311441748167)) (node (lf 210014640521278) (lf 1130512370872401982) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 711654513434574986) (lf 1117009264881107028) (lf 972886378545872966) (lf 711654513434574986)) (node (lf 12953567392) (lf 963875879145439272) (lf 12953567392) (lf 12953567392)) (node (lf 6241869909) (lf 8634031101774372962380) (lf 6241869909) (lf 6241869909)) (node (lf 3457321) (lf 765686706665242632) (lf 3457321) (lf 3457321))) (node (node (lf 11208532131) (lf 105565330604086) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 900814489514475564) (lf 127008023044291) (lf 127008023044291)) (node (lf 8634112179769926238370) (lf 138000118751274) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359067) (lf 855785093665898508) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155659) (lf 3424615) (lf 7231817312605183361044) (lf 155659)) (node (lf 125905692565637) (lf 109964048269376) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270279) (lf 1008900880974168108) (lf 14564270279) (lf 14564270279)) (node (lf 13208400238163494748198) (lf 1130525561388253192) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 109960357789828) (lf 14362435670) (lf 828753601639006240) (lf 109960357789828)) (node (lf 3154468903) (lf 126454307012648) (lf 3154468903) (lf 3154468903)) (node (lf 1843401) (lf 9150593966940080570422) (lf 1843401) (lf 1843401)) (node (lf 1859763) (lf 1130496975964553252) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 100064886997046) (lf 8191327239711350259754) (lf 1812111379)) (node (lf 136902151184567) (lf 1117010365802020950) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287348821) (lf 8265096213702441074752) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 5460866824533992112136) (lf 3227913) (lf 3227913))) (node (node (lf 2214846487) (lf 1117021359777448042) (lf 2214846487) (lf 2214846487)) (node (lf 55530236715075) (lf 1008922871206674472) (lf 55530236715075) (lf 55530236715075)) (node (lf 6376087583) (lf 963886874530332756) (lf 6376087583) (lf 6376087583)) (node (lf 3359035) (lf 8191237149027105013768) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3375481) (lf 7305793440084505690132) (lf 1204363)) (node (lf 1035927981061849222) (lf 126457259802696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 954863182198292534) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040037) (lf 137998105427980) (lf 2040037) (lf 2040037))) (node (node (lf 112710479126669) (lf 100066028249142) (lf 828753601907441700) (lf 112710479126669)) (node (lf 11215908654132681342992) (lf 100066027585590) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972369477) (lf 109957203165242) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130775) (lf 1130522264866586662) (lf 16712130775) (lf 16712130775))) (node (node (lf 1243039678052057092) (lf 136348770959418) (lf 999917870841004080) (lf 1243039678052057092)) (node (lf 1564735) (lf 954857684640038952) (lf 1564735) (lf 1564735)) (node (lf 123709622509769) (lf 9150593972437638709312) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195157) (lf 7969660047360073564168) (lf 3195157) (lf 3195157))) (node (node (lf 12819095703) (lf 11543085096) (lf 12819095703) (lf 12819095703)) (node (lf 125907840344261) (lf 7084369473998944649260) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332555800609) (lf 1008923970718351446) (lf 53332555800609) (lf 53332555800609)) (node (lf 3342661) (lf 6051225687487578062860) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 828752501456273430) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 136353669906516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285601103884) (lf 8633941017687197483062) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 137454725906602) (lf 137998776008726) (lf 137454725906602) (lf 137454725906602))) (node (node (lf 647215) (lf 136349911965816) (lf 8191327236412815376420) (lf 647215)) (node (lf 12416491669) (lf 126454307012666) (lf 12416491669) (lf 12416491669)) (node (lf 990910679573217476) (lf 1008922871206674490) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958573) (lf 138001997414448) (lf 958573) (lf 958573))) (node (node (lf 118209782145171) (lf 112156226453511) (lf 118759604731992) (lf 118209782145171)) (node (lf 1581121) (lf 105557411708968) (lf 1581121) (lf 1581121)) (node (lf 51133398212635) (lf 1008916274136957000) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211553) (lf 7305631303900850290696) (lf 3211553) (lf 3211553))) (node (node (lf 864779649745649808) (lf 105564659515436) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56629748359235) (lf 1035922479140782124) (lf 56629748359235) (lf 56629748359235)) (node (lf 7181475939) (lf 1117021358502264922) (lf 7181475939) (lf 7181475939)) (node (lf 3391821) (lf 7305658327697637818380) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 12214919222) (lf 101165136986134) (lf 319495)) (node (lf 59926672416805) (lf 126459138850916) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449862223) (lf 954863182601158710) (lf 7449862223) (lf 7449862223)) (node (lf 958515) (lf 1130512368456482842) (lf 958515) (lf 958515))) (node (node (lf 7600842271574581133446) (lf 94567328596012) (lf 7305793449980110340134) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 1117002669220626504) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 1035953265466703930) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 999903578733396030) (lf 3195139) (lf 3195139))) (node (node (lf 86871821664394) (lf 1008923970718318603) (lf 86871821664394) (lf 86871821664394)) (node (lf 5033730115) (lf 1035933474257109032) (lf 5033730115) (lf 5033730115)) (node (lf 6241820749) (lf 8412679180088710447180) (lf 6241820749) (lf 6241820749)) (node (lf 3260715) (lf 101164196954120) (lf 3260715) (lf 3260715))) (node (node (lf 11476983971) (lf 12214550582) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 7822338316140471222316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13134604257418382426180) (lf 16845283438) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277151) (lf 999900281742016524) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3391851) (lf 8191093040436098662420) (lf 548883)) (node (lf 30239321546787) (lf 12885639232) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490495625) (lf 1116987273641672748) (lf 13490495625) (lf 13490495625)) (node (lf 16577781959) (lf 1130491476795719692) (lf 16577781959) (lf 16577781959))) (node (node (lf 221195) (lf 15033524320) (lf 882793492458635296) (lf 221195)) (node (lf 7449468967) (lf 94568469446700) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 918839882200645690) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 1130507971080994852) (lf 958565) (lf 958565))) (node (node (lf 10403094675) (lf 1053942377691824182) (lf 111063023042608) (lf 10403094675)) (node (lf 34638710399003) (lf 128653330301018) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769431) (lf 9150539929242110165056) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 7305541231908302716936) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 1278010) (lf 4228112411) (lf 4228112411)) (node (lf 55530236715013) (lf 1035945568885194792) (lf 55530236715013) (lf 55530236715013)) (node (lf 123710025162959) (lf 1026937269984641108) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522875) (lf 7969903241739952013320) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3473785) (lf 882786898207604756) (lf 1597587)) (node (lf 22542605918217) (lf 13690945612) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509478091) (lf 1026920777309962294) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 1130493676355878932) (lf 1925227) (lf 1925227))) (node (node (lf 6346382602072256233604) (lf 112160656154700) (lf 7969759141945038684196) (lf 6346382602072256233604)) (node (lf 3691405347) (lf 100066027847734) (lf 3691405347) (lf 3691405347)) (node (lf 48933972254741) (lf 1053952271081603130) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 138001058709546) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295408787) (lf 963875879145439243) (lf 909831590682116158) (lf 14295408787)) (node (lf 4362592311) (lf 1026915279751708712) (lf 4362592311) (lf 4362592311)) (node (lf 136904298930389) (lf 8486421118188385828936) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211543) (lf 5903633718300100444168) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 13422362664) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 819749696221659180) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401323098144) (lf 1117010363385856086) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260743) (lf 828747003226963980) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 3473791) (lf 8191102048734865047574) (lf 11074084997)) (node (lf 129204361732267) (lf 126458199326806) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713566560397) (lf 7896107283534492270646) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742797) (lf 1130512368188047382) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302673) (lf 94567328481320) (lf 101166210220070) (lf 1302673)) (node (lf 11946721428) (lf 918839887569453120) (lf 11946721428) (lf 11946721428)) (node (lf 990910679573102740) (lf 117653784674362) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1711431637323710524) (lf 16845226032) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 963870385950048390) (lf 1008918473160097803) (lf 7969885257028256448574) (lf 963870385950048390)) (node (lf 1441187619047702576) (lf 6040272936) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 50033349713947) (lf 8634085142770878251080) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195173) (lf 828752500516749320) (lf 3195173) (lf 3195173))) (node (node (lf 1008911880453062800) (lf 117659287601196) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 98530627489893313900199942) (lf 7822284272944942678060) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772459235) (lf 9150621011627589025888) (lf 15772459235) (lf 15772459235)) (node (lf 3375445) (lf 7010528436916257636364) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 1138746) (lf 7453367393773962166294) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 136354877866086) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198023) (lf 8634031089679745056822) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 1130493677161185312) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 94564040146951) (lf 8191246172719034187814) (lf 3288473613)) (node (lf 105015642841255) (lf 1026932875696308300) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631447) (lf 7896107289032050409536) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260675) (lf 1130522266879852612) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 1117010364661170262) (lf 121506572230797) (lf 121506572230797)) (node (lf 13356277955) (lf 1026930672914726952) (lf 13356277955) (lf 13356277955)) (node (lf 14832804045) (lf 1026932871938129996) (lf 14832804045) (lf 14832804045)) (node (lf 3391789) (lf 882806691161735176) (lf 3391789) (lf 3391789))) (node (node (lf 15235113123) (lf 136351656640566) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 8412634126500250615852) (lf 48933166964805) (lf 48933166964805)) (node (lf 13134604257418382180388) (lf 1130488177992351752) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3375457) (lf 7305793435686459179020) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 8191102047635353419796) (lf 1138821)) (node (lf 56628540137507) (lf 128655746220096) (lf 56628540137507) (lf 56628540137507)) (node (lf 14564270217) (lf 8486529189186280128556) (lf 14564270217) (lf 14564270217)) (node (lf 135805189808295) (lf 76973666074636) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1269899) (lf 15435874315) (lf 972878685319921696) (lf 1269899)) (node (lf 12819226791) (lf 954857689472204844) (lf 12819226791) (lf 12819226791)) (node (lf 102157552558725185994768402) (lf 1008911876090232890) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 137999716040740) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 6040272907) (lf 882809985133166640) (lf 12013723795)) (node (lf 34638576050203) (lf 1117015863360159840) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 9150548936441364922432) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 5903624711100845686792) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 14228357204) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115941660810297348) (lf 128649974726696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123160269340830) (lf 8412724220483030745172) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375425) (lf 8191020978444014092300) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3219847) (lf 891794097462362132) (lf 872488965)) (node (lf 1333091880732508168) (lf 128656551526476) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1053955576194228362) (lf 7379562420672666271798) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 61030076801099) (lf 1130507970007253012) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7527046286980775231620) (lf 10470088794) (lf 891802890870849572) (lf 7527046286980775231620)) (node (lf 1499315) (lf 1116992773615976502) (lf 1499315) (lf 1499315)) (node (lf 102762974726248130400518164) (lf 112156226453562) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 206716307161204) (lf 1130514568553513002) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14295408773) (lf 954873077803057159) (lf 972885284000301124) (lf 14295408773)) (node (lf 106115691372719) (lf 100059450884136) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008925627905638600) (lf 8265096218100487585864) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3326231) (lf 7305586267904576503816) (lf 3326231) (lf 3326231))) (node (node (lf 1297089471455674384) (lf 737320) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 8412670172896167502018) (lf 864785690750566444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025179297) (lf 8486529212276024311894) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457353) (lf 7969687071156861091852) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221601413) (lf 10470088715) (lf 882787994900496406) (lf 13221601413)) (node (lf 1053937981860438154) (lf 15301640282) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 121509793800333) (lf 9150485880549023481910) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 1130491477735243802) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433739) (lf 117656804573224) (lf 882806693175001126) (lf 1433739)) (node (lf 34638307581975) (lf 1026926278626541632) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 125351037190202) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986733119) (lf 138003206307928) (lf 7986733119) (lf 7986733119))) (node (node (lf 10404224882845061103626) (lf 1117004867103031372) (lf 8191327254005001420868) (lf 10404224882845061103626)) (node (lf 106115691389089) (lf 128649974464552) (lf 106115691389089) (lf 106115691389089)) (node (lf 12765561280206010400794) (lf 954875277229064268) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260711) (lf 828753600028393480) (lf 3260711) (lf 3260711))) (node (node (lf 2886000675) (lf 126455380754476) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 8412580083304722071596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007363) (lf 9150639029324633423974) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 8191120057635816423436) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40134926016521) (lf 13422878792) (lf 738675004505620506) (lf 40134926016521)) (node (lf 11611226252) (lf 10469457960) (lf 11611226252) (lf 11611226252)) (node (lf 1695949) (lf 8486466144289054965814) (lf 1695949) (lf 1695949)) (node (lf 2056439) (lf 138001058627616) (lf 2056439) (lf 2056439))) (node (node (lf 9731940489) (lf 1053936880133685292) (lf 972870983906361386) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 116558702264404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068439) (lf 7822338327135587500096) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326211) (lf 1130522267014070342) (lf 3326211) (lf 3326211))) (node (node (lf 121506572181645) (lf 126453166162010) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624729795) (lf 112156226453544) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 8412724216084984234060) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 999900281473581064) (lf 3244337) (lf 3244337))) (node (node (lf 55528357437477) (lf 14227767354) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477229061188665412) (lf 954857685043019820) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 15369543845) (lf 1130496974085505032) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 8191246158425383026700) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3506533) (lf 999876090472939532) (lf 548869)) (node (lf 15369281699) (lf 15435874362) (lf 15369281699) (lf 15369281699)) (node (lf 14564270279) (lf 9150539918246993887276) (lf 14564270279) (lf 14564270279)) (node (lf 61029808136231) (lf 1130512367248523272) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 79174032212100) (lf 14228185172) (lf 8191210137324945391642) (lf 79174032212100)) (node (lf 3288719399) (lf 10469720104) (lf 3288719399) (lf 3288719399)) (node (lf 1843405) (lf 8412724203990356328502) (lf 1843405) (lf 1843405)) (node (lf 2056403) (lf 1130525562998865952) (lf 2056403) (lf 2056403))) (node (node (lf 1319057) (lf 900819990092513334) (lf 7969849217236121141290) (lf 1319057)) (node (lf 9076653868811560468630) (lf 1117009266290393172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 8633995066380284166208) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3383707) (lf 138002266177610) (lf 3383707) (lf 3383707))) (node (node (lf 990879889489035404) (lf 1117015862219309152) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8338874188302428700867) (lf 1117004865827602472) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338127) (lf 8634103159368411021388) (lf 6510338127) (lf 6510338127)) (node (lf 3424567) (lf 8191210127429340741640) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204359) (lf 3391859) (lf 882806691967041556) (lf 1204359)) (node (lf 127005875298467) (lf 13422510152) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 864791188308705334) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040039) (lf 1130512367516958732) (lf 2040039) (lf 2040039))) (node (node (lf 9887797105876965343236) (lf 16643981323) (lf 7969885240535582031904) (lf 9887797105876965343236)) (node (lf 35737416572945) (lf 1035922482765021228) (lf 35737416572945) (lf 35737416572945)) (node (lf 14430134419) (lf 918844280247222330) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 1130511269750145062) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 125353654517818) (lf 999906875724562480) (lf 1220629)) (node (lf 4362575931) (lf 94561892663336) (lf 4362575931) (lf 4362575931)) (node (lf 123709622509781) (lf 8412724209487914467392) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293455) (lf 7231790284410349322248) (lf 3293455) (lf 3293455))) (node (node (lf 10671579287) (lf 15436316774) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 1117019159478976552) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690051161) (lf 8634103163766457532500) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178821) (lf 8191029985643268849676) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 3473789) (lf 828750302432985110) (lf 2483134469)) (node (lf 58827831894059) (lf 125358553464916) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 8265006136212335362102) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355929156955920744490) (lf 1130493676490096662) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 647179) (lf 125354795688036) (lf 8191210142822503530532) (lf 647179)) (node (lf 12416606373) (lf 10469720122) (lf 12416606373) (lf 12416606373)) (node (lf 121510599237781) (lf 1117004865827602490) (lf 121510599237781) (lf 121510599237781)) (node (lf 16711884985) (lf 16845832240) (lf 16711884985) (lf 16711884985))) (node (node (lf 10256777044238822162438) (lf 1117002667811340360) (lf 108864000081990) (lf 10256777044238822162438)) (node (lf 105565935485086) (lf 1026920777309929512) (lf 105565935485086) (lf 105565935485086)) (node (lf 52233044189259) (lf 963880277460566088) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293467) (lf 7305604282303086018568) (lf 3293467) (lf 3293467))) (node (node (lf 106113677893777) (lf 16643981352) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670172896167501956) (lf 94564040261676) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1013431976714764448) (lf 1117015860944044122) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260747) (lf 7969732107153134878732) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1105927) (lf 327691) (lf 891813891356016662) (lf 1105927)) (node (lf 26941055131661) (lf 126458870415456) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 8412634131997808754742) (lf 7449731147) (lf 7449731147)) (node (lf 7449927759) (lf 138001058578458) (lf 7449927759) (lf 7449927759))) (node (node (lf 1433759) (lf 819749693805658123) (lf 101166210727974) (lf 1433759)) (node (lf 11437512784544503480342) (lf 954873082634993736) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311441748119) (lf 1035951066443415610) (lf 119311441748119) (lf 119311441748119)) (node (lf 210014103650366) (lf 1130514569895690302) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 711654513434574986) (lf 1117009265149542484) (lf 8191327257303536304202) (lf 711654513434574986)) (node (lf 12953518240) (lf 105559156588584) (lf 12953518240) (lf 12953518240)) (node (lf 6241869901) (lf 9150539935839179931724) (lf 6241869901) (lf 6241869901)) (node (lf 3162411) (lf 828755799051681800) (lf 3162411) (lf 3162411))) (node (node (lf 11476967587) (lf 109963377180726) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 8265042159511796252716) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 16845283376) (lf 1876069) (lf 1876069)) (node (lf 3391835) (lf 882806691430170636) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286731) (lf 3457383) (lf 8191048004439824875540) (lf 286731)) (node (lf 15369281669) (lf 112163071557696) (lf 15369281669) (lf 15369281669)) (node (lf 119310502125705) (lf 1026915279752085548) (lf 119310502125705) (lf 119310502125705)) (node (lf 13208400242012120989734) (lf 137997836992520) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 109960827576454) (lf 1106010) (lf 7231871362397781671968) (lf 109960827576454)) (node (lf 4228243499) (lf 128653330300968) (lf 4228243499) (lf 4228243499)) (node (lf 1646737) (lf 8486529194683838267446) (lf 1646737) (lf 1646737)) (node (lf 1728691) (lf 90167805607972) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 1008906381418037302) (lf 104465953177648) (lf 1812127763)) (node (lf 16711688377) (lf 123155772080218) (lf 16711688377) (lf 16711688377)) (node (lf 48934106603593) (lf 8412670166292385923136) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260681) (lf 5534653800828964536328) (lf 3260681) (lf 3260681))) (node (node (lf 4228128799) (lf 1277992) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 1026937269984591912) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 8265105231896812109908) (lf 6376054863) (lf 6376054863)) (node (lf 3391803) (lf 882780301137838088) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3408249) (lf 7453367392674450538516) (lf 1335435)) (node (lf 1035927981531652230) (lf 128656283091016) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 963870381587251254) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1876169) (lf 1130485979774369812) (lf 1876169) (lf 1876169))) (node (node (lf 95118293049477) (lf 10469457931) (lf 7305658340891777351716) (lf 95118293049477)) (node (lf 11215908654132681310224) (lf 864791194482769974) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132995625029) (lf 1008916274136809530) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 1130525563401519142) (lf 16712130743) (lf 16712130743))) (node (node (lf 151738241949700) (lf 900825487650652224) (lf 118754638495792) (lf 151738241949700)) (node (lf 35738356244535) (lf 963864884028997672) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904298930391) (lf 8486529200181396406336) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227925) (lf 8191020976244990836744) (lf 3227925) (lf 3227925))) (node (node (lf 14966579351) (lf 12214255656) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 7379517379178834346028) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348696) (lf 1026938369496268886) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162439) (lf 6125012663782550487052) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 828753600967917590) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 14362034262) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13758980293) (lf 9150449851752004452406) (lf 13758980293) (lf 13758980293)) (node (lf 137454725709994) (lf 138001058545686) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 81605370723245044590002182) (lf 94560953106439) (lf 972867686848200740) (lf 81605370723245044590002182)) (node (lf 12349489316) (lf 128653330300986) (lf 12349489316) (lf 12349489316)) (node (lf 990910679573217428) (lf 1026937269984591930) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 893021) (lf 138002265882672) (lf 893021) (lf 893021))) (node (node (lf 118209782210711) (lf 112156226453515) (lf 122058139615326) (lf 118209782210711)) (node (lf 35738356260913) (lf 109955995090984) (lf 35738356260913) (lf 35738356260913)) (node (lf 52232909905995) (lf 1026930672914874440) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244321) (lf 7969714090555602108424) (lf 3244321) (lf 3244321))) (node (node (lf 1008894837821505680) (lf 109962706092076) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 47834058006599) (lf 1053936877918699564) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778806339) (lf 8486529217773582450784) (lf 6778806339) (lf 6778806339)) (node (lf 3457357) (lf 7453232280287582666764) (lf 3457357) (lf 3457357)))) (node (node (node (lf 581639) (lf 12214951990) (lf 7305766419586253045782) (lf 581639)) (node (lf 33538393350157) (lf 128658162139236) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695947) (lf 8265096208204882935862) (lf 1695947) (lf 1695947)) (node (lf 974947) (lf 1130514567479771162) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 864785690750451723) (lf 7969876236634862157862) (lf 1187857)) (node (lf 105015777091735) (lf 954875281658249292) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 1053967664244621370) (lf 119311441649815) (lf 119311441649815)) (node (lf 3219847) (lf 1130525565012131902) (lf 3219847) (lf 3219847))) (node (node (lf 88521223397525) (lf 1035945571099918422) (lf 88521223397525) (lf 88521223397525)) (node (lf 5570601027) (lf 1116998268757737512) (lf 5570601027) (lf 5570601027)) (node (lf 15101305045) (lf 8634040108973627719756) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 891787497708060680) (lf 3309867) (lf 3309867))) (node (node (lf 12013854883) (lf 125356540198966) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489772093574) (lf 7896125292435443646508) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13134604257418382426148) (lf 1130480481410842632) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3293535) (lf 7305766414088694906892) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 548899) (lf 3441003) (lf 828753600833699860) (lf 548899)) (node (lf 30239724216359) (lf 123158187999296) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270277) (lf 8486511174787770613804) (lf 14564270277) (lf 14564270277)) (node (lf 16577781927) (lf 1130493675819008012) (lf 16577781927) (lf 16577781927))) (node (node (lf 352267) (lf 15301927012) (lf 891800691847594016) (lf 352267)) (node (lf 7449600047) (lf 864785696924631084) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 954868679756480570) (lf 5839167571) (lf 5839167571)) (node (lf 958549) (lf 1130512369127571492) (lf 958549) (lf 958549))) (node (node (lf 12013707411) (lf 105557411708939) (lf 118759604551728) (lf 12013707411)) (node (lf 33539064422427) (lf 136349911810138) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426882121) (lf 963875879414054976) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 7969624018563054534664) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 12886179904) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 123151745499176) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025162911) (lf 1035944469373599828) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244351) (lf 8191327221019652587528) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597603) (lf 3506553) (lf 7453376399873705295892) (lf 1597603)) (node (lf 26940786663433) (lf 123158993305676) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206375243971) (lf 1035927976698921014) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030211084363) (lf 1130494775867523092) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 7526974222789667537028) (lf 116558702633044) (lf 765702103988781092) (lf 7526974222789667537028)) (node (lf 3691405331) (lf 1008906382558887990) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400632900) (lf 1117002666804314170) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1117028512710705334) (lf 1130507971483648042) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10537312389) (lf 105559156588555) (lf 972881985465417790) (lf 10537312389)) (node (lf 34638576148527) (lf 1035922479140667432) (lf 34638576148527) (lf 34638576148527)) (node (lf 136903762026697) (lf 8633995070778330677320) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227927) (lf 6124994647185017716744) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293663) (lf 13690830888) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111747289221) (lf 8412535047308448284716) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321437) (lf 8412724221582542372950) (lf 15101321437) (lf 15101321437)) (node (lf 3293511) (lf 7010456379322219577356) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 828755799991205910) (lf 13221568645)) (node (lf 129204227498147) (lf 128657222615126) (lf 129204227498147) (lf 129204227498147)) (node (lf 14832738501) (lf 900819987072614454) (lf 14832738501) (lf 14832738501)) (node (lf 7315742765) (lf 1130514567211335702) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433745) (lf 3892641803) (lf 891803990382477350) (lf 1433745)) (node (lf 12349374612) (lf 954868684588482624) (lf 12349374612) (lf 12349374612)) (node (lf 1761367) (lf 1008923970718318650) (lf 1761367) (lf 1761367)) (node (lf 2056413) (lf 138001461477438) (lf 2056413) (lf 2056413))) (node (node (lf 963870386419851398) (lf 1008918476045942860) (lf 8191327250706466537534) (lf 963870386419851398)) (node (lf 1441187619047702560) (lf 123151745237032) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 12765570287955625001034) (lf 9150593976835685220424) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3162407) (lf 7231862342004387381256) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 11543461932) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 7896071249239915102252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789635) (lf 9150639026026098540640) (lf 15369789635) (lf 15369789635)) (node (lf 3391829) (lf 7305676342096147333132) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 12886007872) (lf 7969876227838769135638) (lf 1630343)) (node (lf 95119232770189) (lf 136355146301546) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 9150539923744552026166) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 1130494776672829472) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 94567328858156) (lf 8191327237512327004198) (lf 2214731785)) (node (lf 105015642841239) (lf 1035940074951065676) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211661586583) (lf 900825484630753344) (lf 118211661586583) (lf 118211661586583)) (node (lf 3285391) (lf 1130525565414785092) (lf 3285391) (lf 3285391))) (node (node (lf 88521223348365) (lf 123151745499147) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 1117002666804314152) (lf 13624713411) (lf 13624713411)) (node (lf 14832803997) (lf 1035940071327088716) (lf 14832803997) (lf 14832803997)) (node (lf 3522861) (lf 891813890416492552) (lf 3522861) (lf 3522861))) (node (node (lf 8338730055520019054755) (lf 12885426234) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 8486421102795223040044) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369789637) (lf 1130491476527284232) (lf 15369789637) (lf 15369789637)) (node (lf 3408225) (lf 7969876222341210996748) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 7231889370199221420052) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 136352327729216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646729) (lf 8634103141776224976940) (lf 1646729) (lf 1646729)) (node (lf 1108012517094375590) (lf 137998104920076) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1400971) (lf 15704342535) (lf 999900283084193824) (lf 1400971)) (node (lf 104465350082726) (lf 963864888726962220) (lf 104465350082726) (lf 104465350082726)) (node (lf 14430150867) (lf 1026926274868150330) (lf 14430150867) (lf 14430150867)) (node (lf 8121147447) (lf 1130496976098770982) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 9328869434) (lf 972881979022753840) (lf 14161207443)) (node (lf 11584834534455804051498) (lf 1035953269090599012) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526963769417) (lf 1008911876090445888) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 6051198663690790535176) (lf 3162383) (lf 3162383))) (node (node (lf 10805829787) (lf 14362574934) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342723) (lf 136347495645224) (lf 112713432342723) (lf 112713432342723)) (node (lf 123160269275294) (lf 8486511196778003169364) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408193) (lf 6272568601973985820684) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 8191264177221939052564) (lf 1409359877)) (node (lf 1333091880732491784) (lf 136353133035596) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1053954476615417994) (lf 7527136373262611120182) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 61030076604459) (lf 1130514567077117972) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253969) (lf 10469720075) (lf 972867685371478052) (lf 253969)) (node (lf 1466531) (lf 105563585773626) (lf 1466531) (lf 1466531)) (node (lf 119311307530437) (lf 1008918473160097850) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988264583256) (lf 972870985852846122) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 954848892909928580) (lf 963880280480464968) (lf 107764488454212) (lf 954848892909928580)) (node (lf 106115691372703) (lf 864791188308672552) (lf 106115691372703) (lf 106115691372703)) (node (lf 1117015867454570708) (lf 8412670170690432434248) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162395) (lf 7453160220494521352200) (lf 3162395) (lf 3162395))) (node (node (lf 10625756967207516225552) (lf 15033172008) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7822338331541218279556) (lf 900814488306401324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321377) (lf 9150639020528540401750) (lf 15101321377) (lf 15101321377)) (node (lf 3490121) (lf 8191048000041778364428) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074183301) (lf 1277959) (lf 891795194289455126) (lf 11074183301)) (node (lf 1053936882281627786) (lf 15435874394) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 990904631520952460) (lf 7822338321638029361206) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449960551) (lf 1130493676758532122) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695883) (lf 123154362794024) (lf 891813892429758502) (lf 1695883)) (node (lf 11437260579116744491030) (lf 1035933477881299008) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232641470535) (lf 126450683035706) (lf 52232641470535) (lf 52232641470535)) (node (lf 7449862207) (lf 138003608961118) (lf 7449862207) (lf 7449862207))) (node (node (lf 10404368998033136959498) (lf 116554273030155) (lf 972885279034245188) (lf 10404368998033136959498)) (node (lf 106115624272032) (lf 136347495383080) (lf 106115624272032) (lf 106115624272032)) (node (lf 12765570287405265141786) (lf 8265096220299510841420) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309863) (lf 7231871349203642138632) (lf 3309863) (lf 3309863))) (node (node (lf 3422871587) (lf 128654404042796) (lf 3422871587) (lf 3422871587)) (node (lf 118210990497987) (lf 8486367059599694495788) (lf 118210990497987) (lf 118210990497987)) (node (lf 15504007331) (lf 137997837049864) (lf 15504007331) (lf 15504007331)) (node (lf 3490135) (lf 855760899175481356) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740061023700435124228) (lf 13422362635) (lf 828753601236353050) (lf 9740061023700435124228)) (node (lf 95119165653132) (lf 105563585773608) (lf 95119165653132) (lf 95119165653132)) (node (lf 1695945) (lf 8634040096878999814198) (lf 1695945) (lf 1695945)) (node (lf 2023651) (lf 1130507970812559392) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 1116987274916986924) (lf 882806693443436586) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 1008922875233304660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 7896125303430559924288) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3416479) (lf 1130525565549002822) (lf 3416479) (lf 3416479))) (node (node (lf 720662262378037388) (lf 128652189450330) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161600707) (lf 1008918473160097832) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034775) (lf 8486511192379956658252) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260721) (lf 101164197462024) (lf 3260721) (lf 3260721))) (node (node (lf 55528088969221) (lf 14362001466) (lf 55528088969221) (lf 55528088969221)) (node (lf 1477229061188648968) (lf 8265096202707324796972) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 125909249589412) (lf 137997836484616) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375461) (lf 891789699415851020) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p41525 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50c03f873310761c22123c24701c649fa123d26b0612091c9398ec50dae0d1c06a80db0352068c76a826504ce3a7471682cd00b6060405a527fa4d60bb4758824724e63b1436580d71daa09941338e9d1c5a016c0438e0f046e26c412289c4a4d7091c9398ec50dae0d0c9268ded069a0d747448ed524d203ec13282671d3a38b4166809b00b602d472080870302383c0d4923b007e042492ac1bb025230263a68345907a1cb2123c34518123b841848ded0696091c06b925498130d149358346868b0d14604526b848e035c0719255853a3ac476a82370466383c74e8055010d302647b926b0d961a1c33e80d5036206b40d481a31e16396c739810f24aa3c1c8f28f010a121384604527b9d1249d61ae8ee0a4e71b2c92dc09f24e54716229843c953f02848e248d18df61d7a1a2c6d70d961a1c33e80db01d206c40d681a903463c2c739858b0aa63c1c8f2843d0a122a7c2298182848f1b2c343867d16620d1412381b103523c2c739858b0aa62cbc7838609a3ca1422123c6cb16722c9c46a92751d8a091c124860913b6194c2e688cf11a2234c598926b065a496c1a1834705b2035c14e8eb11daa087c3ad86f30e4649ec06780f501f238b4707927d80a2021a93dd25108521b9c321926f90a220564218814a4b73b841a686cb16722c9c46a92751d8a091c46788d324d60d747448ed501f64984230925a868b235446886d7035a498c9378a790302044c1a2836724f30bbc0a852778ebe033c37d8726868b0d141a152758d9649ce14d825ca4e3468c785526ba4d23a249358e730326396c937cee124db0bbc1ae8342a4d749a47448189018a02fc04e816902da05bc0b881091c8238b402280a50e321bcc39781288833106404652698312062c0c68e731cb6499e04e9262a4cb077410f4707868a396a304c6091bda1c1a931c11b02d94986154925f819e1de492ec83b0e3d496e07d82a90ef21dfc37586f70e3e1d4406792511e1649662cf92578b4a06fa92ace7324a2025436b85531542057c0c181810e8a016405c86f708861f1c216836d08b23be2929c05901694946365846908ca491678091e51e0d37b607080e306951c1e9228609249a37b41969251053a3ac476a870722fe2cea383c2370e0e383a928c609249a1c1c70789ad1daa08dc11c8eb1249f492474e47078e0e021a926c0d501ae0d2a925c075053a49260f28228a48b18241a1830f1dc10236038808c8c13491430486c71dc1491e03a829d03ca08aa922c9e10c12142c1968700a483035c90ec367068d1c1e342805500ae17fa380c6990dc645f435d46098e0e1b2c380860918491c0633e921c8c131c1c3178f0917d6188461186a10ba249044298701101a18241fc83f51c1e3be4921c0572339490619686e2a47f03f4045523d8206021a91dc09d02d91c1e1968706a2ff1a648bf5239a2fa1af291bc6870cfa0fac1f684790a051c1e34c8706a46b0bb4770434585de3b821a1c34501ce0d0a383c6e3109a1c1c4168ded0d7948ce0748346a4630eac3c5c57509991c16382878aa45f14ac364522d83de07c434840ad8af202b2381c703106d48ae34d86baa45320b4913c707109a489634c86e4a3ff47fc3c6522390621c043d08354a4430af4168521f8d5e487618586c8861b1abc18686c8a43707a401c479d8f3a4866383884d2425485e0f3805b0421485624f852b241d484e35286e4a423127c2bb920f8276133a906c35705c6482e3ce8783909e1e0a904c5af0fae210c3fb520787ca0e1a414c8290cf51f6641987d8a40b0b4402f8210a4071fa43fe87928fcb213c3f252018fca47fe427882ca3fb00cc01a85e4815b071c0568182a3f70a6c12c51f98d7647de2d791f5906220cc3fc51f38d4a0cd417051f18d2e143c24b84b6a3df007c01a83bea3db3fdc1359124a3d7027c0f3829b04b5479e2b791e6884301c4210808ca3d315c48f3c1d1039e068c1b0450786fa141a8f2c0a108ea0df422051e3855647863ab883b0ef1477e06a80d90b3d477623c81af09f6166a8edc0d901d2073a8ecc07707d61ac41f451d78f6a475640e8738a3a70fac8e8c6110c2a1a428e7c0df01ca00e28e6c6950bea472e36a8803106621120f4c1e903d61a428e4c07708ea0fa28e3c0a10d9638348e2c4770881470e3568598a3831b1c2a251bf80e2041c8dec41d011146ee08c84a8a37319fc3458502a36f11cc8dac1a50b3546ce08191aea363468c8d441d5822604fa0e8c1d501aa07428d7c071083e022a283c0a108ea10e2280c5070d0214028d6c5c30db146ae2db86d8a35338242a98e0c8b7306940e785b90db1469e28185010d6246928cdc0a106ee466a8d2c4710b3b01dc200837507d516662ce80e90b31468e0d285bf234311cc2cf519f80e211c420583eaa33b01c408284150111466e227846f08714666238840b07d1465e36a83551082210c3cf5195841e081c01c51938d0e46462bc86d8a31f159c21386550aae1b543f2918d909e20fa8c5c1ed04b1462634986bd0bde461e4178801908620028c2c687230715c436c51818d1e04dc168517f8d7a1b8c8bec82d22f7213c42641678246059a8bcc6930d3e1afa8bbc4a1094600e28bac2b3065e45ce193831ea2e307b414c8230a2df158c2bf849b0aad45b6289916c8477086411d46bb8d261aea8b6c3d307f9) (q (ReplayFast.packedGroup 6 0x49fc73d52638316063473292631c994b3627d85a2a56b1b2c233846b1c433b3c8f28ecc8dff479477f400b80164a7493982470dfe388475a4ec788da468c7614e7d8212043c9428e629c43091c00586ff053a025c7638e2106ce0d0c1a382d905f206240d881a91cf93886763824700161bfc94e829d03460d1c1a582f9256a3882965c07f0006050a95cc055235d4ad67278075256a064c95c4e35810e014c02a8e34a57301ac07a8267069a0a4404b92b9020e03b423082aca5731b2c05088fd0c7e3b6a95ac6891cce4a2c0b782d0a5671c5c956c83d0ef53b1e123800b0dfe3b1a953c053010d4876050870788de03b237fd29d24e60a7403a86d70d960bb49438343249a0d2c114834d01b603a40c481b10352008401b81d703ca060c22086ff0e0e399470f8e911d663b4c767855304d22a82383c06b0e0e4874959826504ce385a90ec06b1d324ad495347078dae060c70d8e8d1cc63af4761826b0aa62a8237fc1ad01b649cc9568e4a80170a7403a800b03ca1bfc005829d048e487495c8189036206b40d481a306ce0d0c16c8706a58b4b2406752c3a586033a950c82b0e6d1c1e04d87071d8e4b1402d8075010d39f61458e4f1cfa399c035810f01f6050c95092c98e6e4b1e4158722a58b4aec7278e0100d60a2c07c8e672542043c961c72523aa050a95cc29d243a002c0f2805b01361c1c03a8247068e0d2c076834d06ce0be493f92b904c64aec11592c31cce3b1c145846100ea18640438e4f00d64b1407c82aca58b1b2c343867d1c0e37f42378473236238242848e0d0c7e13846d942ad819e1c9c15687818df61e02961ce4f0326399a960d2bf1ce2066c72152bf8326065c72c52bd800e0f5a95dc095012e398a95cc68924a60b4295bce630326392a929c09b02ee494a955c83b0e65002e005829d00ea1a249558228a51301ac94452b180fe4976067925d0e114abe270814aa543393c76f806b08da033a949c29d00ea1bfe176822880170a7404d870704f6091c3658021006600dc94286ff2562035407481890362068c05c84410886002c0d692a0801700cc94281d700420a74383827b00ea025c14892af00d6002c95a8e651da63b3c087846d0aa618fc218929302bd1d1640e8744a56b08e413292b3010e3822959c291012e1b2c233863f182609343b486ef0e42033c07d8e5d0aa63a1a005ce911cbe39d474d8e99021e03ec00552b1853a01d41a582ed243a021c7498ec704723802957c29d0e0e09ec956834b05da0be472752ad80664a1401b86cb01d206c40d684411c9a391c7218e571cb2099431f855318254a869508e4a8dff091c34486ff25570bb4167521d81aa03fc90e52a9848a197c5ad4b498d962ce432f8b368dff00cc942803700420a7404d870704f6084c365832d068649341a5834d017203a40c481b1035a068c22184410dfe39347258e451cb2391c7218e570516025c07d846d0aa6099447a92608dff09ec365806b25424a9c31f86ff16914a9e14880971d9e3a647428f0504ca03ec23692608dff1b2c31f8b3916ba2e7419482b30d4a0b843c286ff0f1e0c842a98e9b04ca3b4a950ce791d66398c7618ebd01f60a2c04a810f001711b42a9800a8e0f1b2c95342478d96091c950809b0e0e49d414e827b254f07b413052a588020f0294cc60107b949ee1768342a4eb1c1c74e92a125323ac493a823524f549d63838e9d1d620764036824704c649d405f80c903123b5413d829b06960d1c940c2d9069a478293ad2751da949ee7078051235d49d63838e9d1d620764950809b048e098c365827b0536098401992851ce6025493a923501f63a249438ee0a4eb0a6c36592a101360984014929908c2494407681b11e1548d6143806d019e4984391834d0de60d0c3ad82d9043d1c1e9509299048e098c13b805b1d8a3b5404b82850e0e03840c481b1035a068c7858e5b1d12494403580fb019e1c8c379875b246a3ac493a926124ca0d3416c8342a4eb08dc0438e0ea4e349849289270a46b01d414e81e5246a08a2934c29d06051c1e93a82d92542091c76a92691c1e03e403487071d1209dc7628285253249ec1a381cd053a05dc7588e41046e499401f87570dd61c2403f527b8e0e49ea93fc171251549d63838e8924ea0d0a934d2a100b601c49524707a4d2038c38392a71c1d1c1e950824704ee3b14934829d1d623b54142870706860d349404707a542091c76a823704ee3b140ee828505b249fc38352a7a542016c952d299010d478615491e1043d4a8e41d8756a4d306d495082471daa09dc762805b25320d1c1b39269235e383a950d29d048d4a7e41e8740a53b1b2c94dc27d0502027c14d9294a533091c36580d101ae040413e929785024a560f382608f8f20ec3d746f7907a1c82005c15f0e821d1437786f70e421f1c067800b0859091e1238ee0a5271d1440e87c6a5231d2c0de528f83764a36067925d0e954a2e04e8168a50f068c1ae8346a4d301a407d9269050a025c94381b1035a06a47858e5b1ce64944944c10f019e1c7c39087230dd61bbc379874b0e821cdc0de815f0afe0512943c28506960d1c176834d25023ac2942c1a924754a0e0898150a50308dc07d926903761d4437b877f055d49fe036821f0eae1bac38480f924d249fc001807ea4ff01b411b8143043e1ce440e875ca4d7) (ReplayFast.packedGroup 6 0x1c498e92f11c52102c028923e818f031c12388c90dd61bbc233846b26211bbe12388c9018e1bac07d806d0516219c6fe8097019e2e9439087270dde1bec3b487c3103e48d437982671bde026c98b46f380da091c1458097019e1c8c379875b0e421bbc3b481dd049a18fc9888607044a0b64156834d06854c5e99d80970516016c8e28e090c7e19ac30086071c0e01dc0808471081202e41f5844306d210ba91ac1dd012e0a2c131929d049a18fc8e28e0890cf1b2c04f829b04ba0984131929d04ee00cc0eb933b250a48d404a8df48dd708dc36588670dd619944e24ec78d963af48f28eba8dd708dc07d806d05161b2c067871f0e461bac37987090eb601fc4e280050cbe08825d2c06d0516033c39186f30eb61c7c37587791d8d031e464806d048e0a2c00586cb0d0a19f499380c7263637dc11b93171d0a479430f8e8308d6181c4708ba5263239e4954925ea62f01b4145809908ce033c38f87230dd61bcc3bc875b262e39e498cc09f05361b2c12e826104c6075c91a531780da0a2c763d33124c9031e993927d05161b2c0d1928706ba035c06e80eb05360d0c0e682d9018e4c5c94e80b324fe10f4763931901f237f46fa91b10c7e34941538b9ca6334aec99e4ec7a57639bc72b8e09021e03e498c40c78186031c233846d08d63b1c98893210dd61c549a591a31e094d2e365843d263a110c9a4c03d014d4c5e1ae834305b24a1c14d80eb01ba01b414586cb262e108c8f28441264600d494292bb019e1c8c379875b268a08dc6fe9311268f07743038224a68b01b493282230c0e3aea98bc35d06860b64943829b00da0a2c98b8e091d7a03e411b8097019e4b1c932534390561d6a98bc35d06860b64943829b01d6068c93e806d051602649a1927f262e18fc9a2933da67a08dc6f98df5021e4c629a2c6cb01f237d48d88b9d054a304a98cc06d019e4cf49948721046e135c3778df50b461d048d4815ea62f392c73e931726314d0e04c806d05164cfc06787210e461bbc37987690e6e1d6c9a18e4b1cfa4d029a1c09900da0a2c0ee92650c7e08dc12682671bdd4d060a18e4aa67f03e407a8deea67b4aec03680cf0e461bcc3ad92651c9639f498c8ebca67708cc11b8df8a67309ac1338e8ca64f01c499381a306ba040c0e6808725e6007c91d532780e24c9c99bc105010d4c9e36b801f00a20154942929d1c2a060c73a826b046629e293ec073035a0bbc9368343249a0d2c1a680dd01d60a6c99380fb01ea4c6c93e8e14a64f499c95d80730dae4c9c0a8801f0226021c0c08dfd046e263a99ac74f265720ac3865327a4ce01cc36b86cb02a2007c01a8113010e11040c093210dd61c243a593271be238fc11b863f151d4c9e96a81bb1bed4c86036828b0e3e1d5c067846708d64c4411b866725c14c463658e0923ca381a96ac06d046e4c42464c2470516002c99392d5264201cc0d682ef24da0d0c1a5834d01ba03ac14d8e9f02a2499c7308e7703164cbc36b86cb006a044c22081811d5618fc4648b15019e154c38f8eaf0dd6167c3a59256a643002c96a93271c924c840c6819b265639da96ac6cb0122025404b8e611d3e06a496a532781de03e46fd8071264d4c860058e49264201ac123932f0516033c38f87230dd61bcc3a58737266a39dc0d1928706ba035c075834305b24ca426b85a303a63abc26d85c51d594cd6990806b0286051416c84d706860d340e085a50b321614757533381fa021a998c2d906860d34157532f8d96119c235932d9d564794754532ba3463aba994c06b019e4b240a5532781f203d46fd927d1c314c86084810f26414c9626b84e10b463aba3c6c84f0f194c8e07c80f5238a37ba990d2851cc14c7e074834aa63b1b2c05091e5087a114c713531b81f603e46fb531981324adc73180cf0e421c8c37786f30e821cdc0af814b0aa6135c2d18ec2a62f49cc07780fb01f203d473c8dfd1c36068c1ae807100a2022404d80b90906074a956d273035248ec08a8e39051649fc70d8045014a4ab438b5315831a064c72e53138ed24ab695682aa9c2f099470b5311807e01fa987c6890cfa068c943830306954c3675586071df54ace95980a8a61720f438b525fa4be0aaa984c6cb1cc239bc30391e51cd9463633d86d5231a2092983c6e5109b1b548c6884ca60745ec3ff51b1a36237da97bc05b01694bd604c92f700da06b49668ec3032e4bd406792610e460d3437983430eb60b6411152f780e603bc07c80f51bfa4c0c70d52f5835a4b347618553032e0264036926704c64c1406780ef01f203d46fe8e1b25ee102c97a5305813201b439087230dde1bcc3a0875b0442004c0af530380a2102c04452c7a58e1d6a980c1c906cd4bfe03692e0a59b11e496651e39d56382497080f923c54bf60c580cf014e4bee38f883b0e294be607a826b05554bde04d805101694bd6039808925e71b5c02880530309471623791c4a5e3119c2358efaa57b1d5c3af86eb0df61c243db92bca5df1bcc976c723019d4bae067871f0e461bac37987090f664af695e8082a5d320ac3d952e784ee0972972c06d00de3aa2971c1d704c13b7e743926d1dbd4b860ee8220a5bf3b3496ec60706e20f728e2c09b0d96471296dc17703994b66344867d06060d9c1a152d786e213841ee52d5a4760a6c969c03304c14b4614d8260a59f))) (q (ReplayFast.packedGroup 6 0x4c5e36b818726fe01a4040870910761ccc98b8e4b1c22394404b937b132a09149b85317a62e050c04e810902d54dfe0c4928b26714df6759831d1d914de604f8e30a6ef4cd40dd529383ca4a4a9b8c06901e20294040936fa6561c629b0c10f0285295e2b1849b0afe156235fc097049505a62c68de102d2295c35f5239a472033a52bce93013a1a2433e819f24fe4a741838e3104f920c63498a5682d3378404e858d0d121b2c41886bf033e05a40b782d1061629da1adc32b05460d6a418c6931bc202742c686cb0d7e06d40cf816902de4ddc52b883110661e849b08a0926f628741948356a6c31b2c5e7935f17c20c9c1ab5351864e0ccc1aa4e318d964de235fc58d0d7e0c24718526390a21e3e421878e9ccf01a407b818d0376050c950874e9c633784749858d0d1219f49a883008d7f3784749858d0d1219f435f8301060622860d4829d068d1afe2c682d926c21b2c9bd8a091142287419386bf06aa08dc1858a770d26295c41788c910864da43c7832106460ae415d936e8d7f1b2c5308a091bc23a4c36b879f0f421e8c42188330f4a1e3c4188859064219b433986e50afa4dc42c18a7714d21afc28585c69bc316349b08e6524c637846fa82371cce39841768e6906ca4dea6f0cde11c6201c40299336a4c7378471892631bea01c4029923ca4c739946f08e3126c208e4931537b8d964dfa38ec76f0fe21c72931d2631ccd378673393831cbe4dec09386cb1bc237d4038937d00aa021c06b80d515c22b3c1a383331cd137869bd8de10b1a4d84365830b1412287453b8333064e39a41768e61046e0d5452b9385a6da1e829c1c1270d124e060fc82d4a6ff28241998a1ca6fb01c436b818525e64cca9bdc12726ee16329bcc1ed053209829bbc68906120b4237cc7f10df14dce36f8e5aa6c71af498ac6d5105e210c420476590461d92947c01f00a2061c0b5528da51a06fa91cc81d0e4916366f492390b19498e1668e5ea4731b2c19c89f29bdb035407092a68e071c0c3ee4de98d9628222c6c6cb14121b2c2c689f294af1a6435e458da6e616343658a1c8b1b4d8c35286cb061e16346f48e69013a29dc5308365033e05a40e48a690b0648e4912458d861e295c35293730d960d749268ded262a02740d492850696007c53b889f1142298414180870d26091c2c68e7b24c637fc95a80f7251d4d964648ea0a62b0b3436b86cb030226a252bd3730d120b3c16a812726ee295c1ae92791bda4d9498a86f31cc9295e34482d526c219f4365868726d239a474a8141013a04540b5923b026e038407380d50356021c7778e0314c2162c11a8a571d4a142430c822ea6ef0c44365830f14394dd642887e790861f9a9b1c68926c63b5a9b9c32726e60acc19087950f4a21641a683431dae4da40a0831124264dc62be867d0d961a1c53085830b1629a49b88a56a6e71b2c4f953718a5e140a9b7c06b06aa0d5c15182a1031a09340a192a10ed54db64198830a6d71c9c06753699cd23a4c7285367824e0b429b2d365035a3a4c1778151022638c29b2ce4324f238ba3ebc8430fad4d8e16892791ccd4d8636589c4a6af098475b5355869a1b2c9ab9354a6bb1b2c9ae535f8d962f3c1998be0a6bb4d5c651535b9ce64d6636f8e70a6af0ce4365833318994d5619a8c38a6a71a8c2c286e4a69b3b9c2338ef0a4a702743659252a4cf06a41a5525384be097401980e72475489e0cf927ea363233c1b34e93834e499a593c09d164d2d2604e803d007e388c71e8b27822a05cc0b548d385660ce419048cf81fe494a2c6c32d0d7a1bcc416858d244d1cb6396883d0e15031693986890d0a19f436580c5048e002c1458e93164e2cc459c88d3119e2d24332861f23ca4d348d8934f26a349e416851b182b6497c07c80fb23614d3e731863f1cdd4d36344924125720b3a749c00b018a3a8c11982371d26380495c924181aa040c92051a9a35237d299ec15b0b1a39c2957c285050e3a7a73ec06b1d863aec73e819b255d031606288c8a65b11a4232932ca66306b4177834aa64f08e47455279822a4a12936c073035a49e237dc2cd1be103163798189018a01c437d923b003e48f437980c50df6062491d8115003e02740b480710dae4ccc0c351c79d0a063472b46fb80e2062437d801f25e6471c93c9338a38f0d7408181cc8df701c48d9933905de493404340c58de603140c4828700da49cc36586fb18262ce45e782372676056c2c68dfd1bea077491d824d0066007c01a8109022a1dac10891c71be220ac2fe8e090de238141b6804d00311bee3798189048e49cc93692ad26624ce404e932701d61bec1a55339a62a390c0c58e44a663091c93986f324da4ab431f818904261a1433e82ef24ce0d2c0759339032e062c7438df70b4613ec11b9330a673084c342867d0d9637d4737823723ca4cc630f8b48a55b062473c818b031a398c9338e4aa4db1bcc06280bf048e49cc936928701ba03ac99392b71bfa08dc9565327850e084c03686850cfa1b2c31f9327046e2d2430091e38c3e47948f1532783121b2c6f98e09032611046fa9321806a48ea98bc143021e042c718523f80da1c943ae80cf0cce089291ac24d1c2f033c37b87688ecf20ec3b34867a672385c70d46fb86120d1a379c6ef018d108602a84208ddf01c4082841f011d1bae235846708c2) (q (ReplayFast.packedGroup 6 0xb74734810f028206cc0c480e901aa01a42d2859909ae0514399883b0e124f0c1f993c91dd613a477283f727894f261f985a501d203541fd93c58926116477153c385b20d0c0a080f700d2021411b939aa73b1d0c3a0882b107a1cdc3a68145037a135c2d28598a6f70d3419882d906860cd4752433181ee2d240c4806906624dcc730809526c21ccc39c883b103a1c24392937b019e4e74745804100fe08e4750539d81ee035406d8069273a01fc01d803d1c3202d47508277255d4e761508ea0a6f74cb475781b126f63a929ccc0f7046e0a1c935537381ee06240349373012a4d843998739107620743848725273208dc11a818901ce4e4c14680cf1c6f4ad476a433186624dcc04a806903124dcc9b0873310761c249cc8235046e1cdc4158743021e039c71b815f02ba154c9c98ed3048206c49be539981ee0624073806924d601fc143828d00824e4a9b9c0f7169206249b9926b27070a1c7325373969208dc7324e378dae06d45a48183238a38dc94cc2371d9d38de07b818924d60a4c14a92751dcd0cc636b81b51692060c07b8141031201a47308095021e4d8439c8737103a20ac392874302ba057c19891c51d550cc604a81890d1219f42a98eaf03620c1c7529355066210a40674b49831203a407380db0d9606a40d5819f27324dcc94c8b491d4a3abc73b939d1d3e494c1308263006e110475580991c6e4dee1a98ea09c6f4e9c9c181bb1cce1d449bd881d1c6e1c6c59380a51c312d269bc93c327724ef45a453b9812e024c04c92c59c3638ce8e28ebc96934de40cf81a9031201a45a48eb71cf203dc9628e33019d4b169bc93be9c67067c9bc8e7901ee06a475b871f10761d2c9d583531d652d269dc929926e606a40c480691c66000c5a48143051e4b129dcc19f276701e49d94e33833e01e49d981a927764f0c94c9373033e062403480cf0e3e1c8c719883b10564f143a5873704ce05249dc8e7a9c674a649b9819f031201a438f8723107620ac3a587370286052408593b91c2a2c9c71953c7859a0d8a9e2c0f10352062403480a50e2e20f439080cf27770a3c9dd53c3a6f2067c0d581a9031201a47778e871d8603dc04b828f2786033c38f883b0e964eac1a98ed2a78706ac36593c31e0a479477f846b1e154f0e2338f0aa5334a640d582d927323abc9bc8ec302b205a407480e701c2036c3658229006e1104785863f1e094a669cc819f0352062407480e701b601a4365929927063a9473b932d273a3a7c929826104c600dc0f384411d163aac04c8ea106a60a2411c9260a73b4e6499681a91d4a4e0c0ac8169031201a404b828f019e1c8c41587b3273a4f06755863f1d614e9e01e803f1c322c9c71b539da7324cb49b980e901b601a436591e508823aa41b4837709c20f541fb8ea6a65b1b2c9965299a77a4de49b981a925321ebc3d987b5107620ac40e87150e461ce49d38eb7273a4eee1488ef0a74f4a643d9882b0e464de40cf818900d24eec73c80f7274e026406793bf852e3b129ddd2990f6620ac391819f031201a403c8097051e4ecc06752d786a60aba94cd2d7274d08c607480e701c2036c3658ee723ca1104772803706d2138494c8230a74f4de416c819f0352062407480e701c2036c03486cb045200dc2208e851dce3af407b8097051e033c38f883b0e960cd40dd52d7a6f20b649b9815902d2039c0708069274e18fc11786010c324b5c75d524981ce038492453a785b24e9c9b9524f85b2039c070924ea74f039c0708069045e180496b86191e014e861fb83d6a6e73a4c0d58e5903524dcc72852e381ce036c3659265043e4b8c72553999d2606a49cc8e510526067c72280f727421a2433e8213060e01a41b28e4d046e0d4c48293a6a733067c03c9399276703dc98d8e7aa7334e8474981a90d1219f4109830702b205a40cf81ab0312039c03493bb046e08d47648ed31cf64e4c9cc881d0ea24ecc9db93aaa7774e840c493bb052649aa965c0e701b61b2c932821f25c639e2935c06925961fc43af821f0026001493552cb80d21c4439d92caa77b11b492852c7a58e088a9ddd3a10352067c0d5818900d22d2473f8eef01ee01fc384870d107620ac399874f02924ee62c281bca76f0ccc61853b59d0a479474153b38ea21ce40c48069029215fc0de53b18dbe3a729d7c6df1d894eae0c481baa74306a49d582dd27424eb611b8ec8a757067c0d48e9300d2391472880f705260d949cd823706a64e9c9d4c339122d4e9e749819f1c8a06a47288353035639649d18189274b033c38f883b0ef20aba9d1c6cb08ca11a472b91e51ca94e860cf81a900d20b745a48e7f01ee01fc384870b107620f438f87330e2e4e749cfc2871d914e760d4819f1cfe03dc0d58eef031201a4365939d1c7a042c0a284e11dca4794773809908ca033a9cec1a9033e39fc07b81ab1dde062407480db00d22c9c7118093019e1194234934b1dcd4e6e76482dd1c994e6614681dd012e1c943ae80cf044a19849288f0aa72f4a843a15395a6aa328a37bc019019e1bdc376476f82260b42393c72704961fc43b753938d963a447599295813e4a529c8ce73063a3b129c7c4411d9d4e36089926c8f731e6c3dc52fba5f6033a9c5c721019d4e2601f806901ee02049c3c72d02514e0e07b80f11cee489c70c537b821a042c7308e931c91) (ReplayFast.packedGroup 6 0xf5c03d83f725fa3892729c0691cee3a0c7408e118c0e4e82640c09508da062436f8ee70aa61e5e31f87968e7718fc6704661810a06849d940858c1202145a4818901ce036c03486cb1c86392472c80950e764e8c3308e4b04c200dc0f38e47046a396c14a8c810f5e03e47264c8181d2038433e86870c02181c72a83f107d6103428147afa4ee0882330c0851cb60214724828d0c1239649d18b491c8602540c480e700d2198472b85530c7e1b7c728930f1c8a03dc0678721107a1d043e18797886600540af46618e762d247218095031203a406d80690d96479421e84411caa110c01a802306d20ddc3038e5300860fdc1eb87af0f621ecc41d883d10561e9c37687230732006406784ab021a03dc0788e2f1c8a38440bb813e8c1302140d78e490c1208dc7264609810a06bc0d88e51034a391430483531c99182604281af1c921cec0d88e5105260694344867d060e01a430482211c9a2d2472180951ca206241b2935d1cb619849d2473b81ce036c36581d703ba0984725460980d202140d781b11ca22d247218e49034a391407b860905261d5c41d8779055e4e6a304c2930312039c06d86cb25c61d5c3ad883b10561de43cb833b063a392c12e826305523932042c6890cfa0504042860926ae4dcc1968307273e4eac93893b7065a05045a481b31da6043c16e829301ce036c03486cb13c60c7439d821f03ae09849d7473b83121d7c3f8873b029616142c5877f038a3202965c6cb08ce11ac9da5271810a18249ab937305ba0504344867d065a0c1c9cf93ab00d203e493893b725963c2a9dbd3b727554b2e04a829325963b0c18e8b3ca597062407480e701b61b2c130825d006e098c220926108ce3c12938c06905260b749cf80f9275602545a4818901ce036c96589e30dbe1b2c9389391275b098c12e53ab96924dec36f8e72a73f2d2411b8e65046a08dc16e80e713c60c749c953738c124dcc9d68b4926e639a404286090282039c9eb93d326ae4e7c7788b491cd202540a0818908da4e6c9d2c29500d203e49d2537381ce050404293d727a6182498793ab1692397404a81891cf603e47448e7b08da4c645d28e78a6af02140a08b4901ce4dcc9eb93571cd24c3c72e53d7834a06c473f5357a6e61824042814101ce4d5c11b8ec9261e39ea9abc0e7028202149b993d3069a18249eb939f26ae0a1c9cd53d587d60fcc04153579cfe3b5c9ab810f069a050403493db04421d7c3f887b727ba3b9c2a993d4a7bb03a406d86cb23ca1104772836909c211a41ee53db81d2038436b867d0d0e180477886071dca10248d283ef0a0617140e891c127b304ec26953d5812a06243a3815e904f210c413867aa73f4d5c0c48069273e4f5410f53d78c1202140a080e7261e0d0c16c92cb050e39ea965c06903124b2c9eac75f0fe21cec9b053d39dde4c3c74353738c120504344867d065a0c1c9b953d186662cf29e7c2371da54ede16e8293031201a40d293610e7220743ae92cb275708dc73d538f8e6e4d829bdce71034a39729b9c2dd265b0ccc4f14609810a05045a480e901ce036c344867d0d961a1c7308e77261e06941838ea51d5e182446485531d5647942208ea90a1200dc27082611d3e0c7497bc335185d232619a93b68c13021473b81a51d5e4cb40738141261e3a945a48e61012a062406d80690d96182474f825d04c63a8407c828905591dfe6228339193518260428e77034a3abc0738141261e3a945a48e610cfa1b2c343831d0efe326c2a9858b1d56182464c477f81ce05040428e77261e3a9414781a51d5e4cb40e18ea11692398404a818901aa036c03480f9055a098c13382651c324bdc74543318dbe3a92042d37b066202140da81411d42232496c4085836203dc5a4818901d2036c03486cb26e64f3c9d5874f0ea220ac40e86f10e1a1cdc3ad87250efe021403f8237042e08547328ed3012a043c067801908ca0da49c7408581ee062407480690002000c01e8145010a08dc10b8ed3019e1384232931d1d9d021626b80f701d2039c0708069010a0fcc9e893931da60a3497084e10c020fbc76653d181ee4f429d5c0f727554f4614382aea79f03dc0c49377279b01a411a804100fd4dee9e6937b26e54f369bd8b49066239840878e66a7870c7419d537b836a05045a481b326f64f0c75253c9a6561df29e1cb491cc20cc407b818901ce036c03486cb03764e743a88337063a207474f877f04c209740f382631d423a2c11c82a8a73b043c04a939d02b94dee0da937b06ca4f0a9bdc2dd27910cc61a6833105b20d0c9bd82dd27864f269a48b491cd2043c0da8141036603dc0c4806927920204384883b0e66051426b85990b4a4f329e4c0d501b600ec01e80431c464f2477153cd81ee062403480810e1a20ac3a781bca6af039c06d86cb03ae07749ab5349836a05045a481b307e64d2477183f707f63b9477593cb89d24f162dd8598a6932d24734810f012a06d40a081b301ee062407480d500d24f140a2873310761c543a581bd0b4a124c22184592692388a9e4c459016d4f1607480e109ae16642dd8eeb09ba4f2477253c396920b641a182dd1cd2043c0da8141036603dc0c480e901c201a49e281bd0e9e20ac3868737278605141f984d70b3216ec77584dd07f63b9477193c986ea0fa29e2c6d7036a2d240c182d90686)))) (q (q (ReplayFast.packedGroup 6 0x3c407486cb273a068c0d293a3263a4e949d9807b1dde3c14785831d0e7501ee9d993a5007603c407493a3263a4e740d186cb276a338403d86df24a101ee9d293b5273a068472d807b19aa136c2c28f090b8a336a03dc189169201ec9bc92bb274a4e740d081a327664e443a1882b0e6e396c0878069276f135c0a253b5a73a068c03d803b01f24de49be53b380f64e740d281a326f24dea9d5c0f91da54e8e9ce81a50346068401d80f100f64de433e86cb0d0e0f2428493a526f64eac18e8ce119aa4ec431f93a3269d4ec678584e11cb54eae343867d079214243658eef1ca23bc471184e1238a49446d953a5a73a06940d1803b01e203e49b993a3269e154c76953a386621b7c9d0d1c51c554d3e9a78f06a6e73bbc711855326e538ce7618e1b0aa638ca9ced3b300754e4672d8ef1021e0c740b1538f8676389a9bdce251d6d1ca639480cea69f1b7c78253499cb2154c72b53179cb6119c72b52f19d8e119c76252458d964912975c6cb1dca3bbc8f285531dcd49de76385531d85494631f8ee69c4b3894762524f89921512902c44308793a3603481449d0305a4729d34f1ce5389e31f843288570c6c18a918c849f0a3c9df403b80f600ec127800b1d910cee147831d002a005c0b1842b04a1093e5a4803b1cca01ec9bc8eb3063a06240348ed5049e39ec36f8ed3035e4e74726424f834a06ce36f8ed2810b01a4975403b80762d2403d937925760624034800b269602140d9807b26f2002c9a5803b16924aec0c480690d963a0419d80cf049e1c8c72e8e7906ca20ac18e8ca30f6618fc729433b88ce389a127c1a5007601ec0059379269606cc7408b492576062403480cf0e3e1c9441d881d0ef21e6436f937b1d860c7419d82d92492093c74d4e81969201ec9bc92bb031201a47448ec5272206947859251019e1c7c392883b103a1de43cc833b249e093e11c8265055106ce03d937900164d2c01d8b492576062407480db00d21b2c0d9824f1ce63a249c881a1034a396c785810f24a2033c3908723107a20ac3a087b302c6154c78391e508823c041b4837709c20f541fb8ef8849f01a45a4807b0076002c9bc934b03664aec0c4824f1d1a18fc71380cf0e4620ac3d98e539c4e03a406d80690d961b7c32f8e53034a3a148f284411d060da41bb83d707ee3a02729c0e901b601a43658f0523ca110477f836906ee394a713c6cb259611b4713424fa57637841278e8d9cf20694712c6df1d85093e0c486cb063a1b7c712824f0ed220f439080cf2596389e23581a50dfd093e365824f05462d72712c467019e1c8441e87410ed208c6128801302b906ce9bc92bb031202169eb8e7f1cd23bbc0d080851ca2033c0878721107a1d040d9855302bd06ce0c48085019e1c8c41587b30d963b9c11891e505b23b942709328807706d45a4807b26f24aec0c480e701c201a493b800b06ca4d2c01d826304f609f40f291c5045608a430c82d90e1a033c156872306a620ac734938f03651c369788f0108c63c1a0d9ceef035e394201dc1b5169201ec9bc92bb031201a438681b3007606bc01e8e2504ce389c728934926e1389e1a9935726be0ab43328e729c4b2d240d7807b26f206240348e631d6e392c1a9810f273a0ce4733470d80d2010411c807f0e1a20ac3be82ab25ae099475b403b836a01ec9bc8b49031201a40d981af0076391c74a8e5f1d1a0c749ce403b80f64de407380e103ca08ac11486190c420b64108803b00be018c02d8e251c4e0fdc98b41b381ce03840d992051d354e7e38f80cea6e74714773535786a60c745de5277a77a15f40da8b4900f64de495d818901ce0384034800b03664d2c93b823926ae0d4c15682632762481634481e5045608a431082f324094d5e9ab8e94a4ef033c38f883b0ef24de493b92d703ca08a41798ed6a6af3b5c1799248a6974eec1448eb6a4ef033c92f871f10761de496b8eb704ca3a52330d2bb1cc607743d740858d9611942348ee723ca3b9203dc085035a01ec304c609052a0a5c75246099d620a4c778407b8cc202140d081ad0c122d240c480e701b601a4365807b1d6239cc7448ef11e16494404a80cf0e3e20ec3a992771d8a098412e81d703ce098c74e823525c701041005277969239cc04a818900d249440678721107a1d0407480db0d960c740ae81610006154c783843d08864bf4198d1c51c5901ee3308085035a18245a486cb00f63abc7778e7106623b0c18e927708ce11ac37fc6ff1e0949de1988ec303ba2d247388095031203a406d80690d96033c3908723107a20ac3b487b304a218fc78291e508823bfc1b483770c0e394e9d08ef686632d247388095031203a407380e101b601a43658261006e075c0f384411d363c1411a804108ce1ebc06786010c0e1c7c77f883b190101ee3308085035a01ec729833101ce49dc11b8235272549de236818900d20254067871f10761de40d686df01ce036c3658eb71d920974938c2630555394e04281ad16921b7c734407b810a06b40d0846d1692062404b807b1cc239a472e8e65046e0d4c9d24c818e124f5203dc46d0cc206240348095019e1c8c415875b0f661c8441e87c30e821c7c41d8715010a06840d680e901b61b2c64091e5087a1104221836906ee4714729927100f64d2a938c0951d4e386402180a680f70254034860725c2) (q (ReplayFast.packedGroup 6 0x3a5c11b92e28447027c14b8095032a01a4067872310561d6c3d9803b0d960f2476f8eab261a3b3c11b82210446075c00b82d905ba09841ee8e5701c64a6276fc09500d2033c391882b0f6600ec1b88ec11d423a2c07585a30b3e135c1ea83f91d5b16ec7564e8b813e1c7c41d87530d960974130826303ae079c745804104720802760c37100d2033c391882b0f6600ec7604e9b852e02540ca8069019e1c8c41587b300763af474f8edf1d764b3423c8e9b1c953b7e01d806906e23b0630383dd09ae11cc2d1460580f60cb401d86890cfa3b14783809f1c623ac4302870d08524b341838e5b23464d5408782dd1cce3a22302cec5013e38c4758832d0c12065404a803b00d2033c38f8723107620ac38487b31daa08dc3028f01259a11e472d8e9b8b46043c16e8b5d89ae4ca2302c03b06e218141fc8f090eaf11cc2dd859e8c0b027c01d80690d960f5404184d7007a01042d18e2d1d3a03ac9734603846e0e6e16e926a869f0a241498ea084a316ec7604085821e0b74994407b8d9601ec12891e51dfe02141cd82f91dde0d3c95f818b1dbd0d3e785834f052211ac04a806903ba181c9e787ae85f30e6c04a819505f10e6e07893a085f33c2c14886cb23ca3bfc23580a100d2033c38f883b0e2a3b4c8e2846f1c2238aa042c07b1e161b2c12891e51dfe11ac05080951d8638c475782950c0e0be41368eef032a021217cc07b275502160508e311d5e0be436591e51dfe4f3c04242f98d96479477f83f723363bda128c07b275601ec7858f0508ce0944777826d1d8618fc17c834f80163aba17cc07b1e1609b4761809502b21b2c7698237174a4cf45ae426d807601a4365809f1c620a6c9398eaf04c20d2c1a38263052a075c0f382d9069a3a6c11a821f0eae20ec3bc82a91da5094603d8f0b08ce02540348195052e033c390883d0e821da412893791d8618fc18e823084a301ec7858467012a06540348297019e1c8441e87691d5e09b4761863f063a0774128426d80f63abc7858467012a0654034854d0aaa3b4c11b826c85b718f48c6426d813e0a5c067872310561d6c38f883b0ef237ac36582af24be0d3c131825f03ae079c3d7821f1d36181430182db04da463203dc2f900f60e6c93b920501e2002c9b9520580f60be41cd92771c660a4405093bd032e025403486cb019e1c7c41d871500163b2490293729c23099c7085277832e025497786df277a0a3c03480cf0e3e20ec38a8ed501421b2c198920584ce11bc708d20526913356020808287370be49f082f900f60e6c93b8e3301421b2c075844106ee0da414191e5277a065c04a8069019e1c8c41587b31c2233549e986071d713846719806925d63a947088ee2a4ef028436580eb08820ddc1b4828323ca4ef40cb809500d249dc06792ef81e21b7c19852778dbe1c8c41587b3277a01a47808ef907ee162c1ea439b87360be275cd3651d450e6e01d839a99ab38cc7728ea927b63b321cdc46f19a901ee1cd807b26f2002c75b407b873638cc17c80a1277a065c04a86cb00f63ae40758283053611049758ea51d920ddc30380f9046e4efc7714eb980f63ae417c4ef185160a547504eb98d96028413080371cfb11bc2204e33848e3bc203dc39b0d960be48f293bd032e02540348ec51d3e3adc14a807b27ae4bbc640407b9d8a3a7c14a82f901421b2c075844106ee01ea640c73700760d2c16c8e7d1c964cc475a439b85f202849de8197012a01a43658c8101d60a0c21e8441088600dc011836906ee4f749bc92771d723acc02183f701f238cc06780a30e3e09f441d87150f4e02a41cd88670bce08429eec2f9190203ac14193dd27c347149ea53dd8d960be48f280a108820ddc9de8197012a01a4067871f10761c2436f93af80d23ac47808ed51df208dc02183f70105320617c93d719024de49d753d7814200ec36580ef01e238cc13080290e0d3206196860905f24ef40cb809500d2033c38f883b0e2a1b7c6405349807a02a2640c0a1012a1b2c762825d04c2098c01b81e7087e3a742218453008202a471642f98aa64ef40cb80951e0e0be46408ebd26923b9c14e93df27b94d262a99360a533135c0ab4c8185f2154c9eb42f98aa63c1c6408ebd05224ef40cb809500d20be49ef80ce85f3154c7838c811d7a0a440cb803b00d21c8c41587370eb64d84773834b05b24a6417c8eaa9903154c78393bd032e02549ef934919014f7e07c8ecea7bb3aac76793db846e2e929ebcf0705361b7c7734c8180d21b2c04f8e3104c23aac014803703ae079c14a8e99019e08d4020871f0f5e20ec3008c8126194a66034929924c94d8636f8f06a693039406f85531e0e4ef40cb8095007601a43658e3104c23aac01981d703ce0a5474c80cf046a1c8c415875b043e0b640a8834b26920b7477342f985f24d849a453d380d211a497793d2a7ab03e40788e1ea7a701a43d9875b07ae0fdc7538ecb03ba08dc110407b8aa6065c04a80691c663acc7638e9f1d7203c401e8469046e0fdc03d80cea77f0fdc04253b5846e1eba66ac6cb014211040158cd496931b2c04f826100522d229d9ce2904fa4e96133935699ab1b2c0508cd508792d26365809f04ba098407681e716914e8e1ea939d89ae054a928c2650189335624580ec96930404140407b8e464cac041403b969200ec07c8e650076) (ReplayFast.packedGroup 6 0x1d6c38f883b0ef20524365823724fa027c92f82af04c6232412f82d903ae087a93ec3c91d8a4d14303833919bd06ce13081b304b948160ca818b1d5a37a20d9c1d704c606ca0a4c07b00761b2c0a48ed50eae3b3471084711e063acc31f8a609e070a6c5a4475780163a8476a86850cfa1b2c1e486070c3e372c66f8b9b046a1d5c120863f048a3b3c60891c504f91d5e759829b2725052603d809500d23b240ca8ed5052e033c3908723107a20ac3a087690f861cdc3ab8ecd1c4205249bc938f1d6505262388ec91daa06540a48ea08eaf3b240ca809500d23b5414b80cf0e4620ac3d98721107a1f0c01d927d26f23acc9028f0307f20be43ab8ed0a4fb3b54935847307b538863658e209d7308dc75c527789ae13bc0428e5aa4eb025403480cf0e4220f43a0807b0006057a938c6df1d5d06ce04a8069019e1c8c415875b00f608dc930821f05b223220a4c1b30076168c27d84d7029149ae764923783663b52902c09500d24eec067872310561ecc390883d0e82090403d803b26fa246c0b18109002a043c1ea939d1c99478676984e11c993c0e76486df1da93bc63048ef124e93bfe07580df0d96098412e81d704c6478277ed2af051a3a82779c4731de63bdc39dc6df0e753bde2388ee49de711c47804e9789ae01a475d84fb1d2e392a39dc6cb1dfe3b0c78591e5063a1cec78242f980f602547858ec305f23c1476cc3711c4d394627081449bd306540cb8eee974b1a4c8bf426d84da3b0a241d2c7019d10f6230803b0b3e01ec0ac86d70d961c34050843d238a466c8d185bb0906060c7798efd07f62ba2198c7b1044720f43e1415b814210f2063c069019e1c7c41d8709010600143d7407b80f637a4063800b018e4de40ad82230d963b9476491e526964d3472840c782b601ec01d83310b3e16942d184d702b21b2c7818ef71de2468c2dd8ed923ca4b3499c92d926ca031c96592b5262e043c9cc8e8d05b21ccc1a1883b069a1d2c0e040c7812a01a4067871f0e4620ec41587090e961cdc063829b240a08dc5d2807f1c96000c0a252059c9a043c74640c7807601e41a3834d018e07041474ed98cfa1a1c7548e831d9a14140c5927d1db13bde0ad82230d963b9477b91e526993c0e1118e329def1824728c15b00f600ec19885a309ae088c04a80691dca4b34728810f03262d6e06792c90289056e03d803b0662168c26b859f04460254034815b1c66002c2358ec91dee3ab414583f90316001e067871f0e4620ec41587090f66020400383d482b70f24198822300f6025403486850cfa38cc30f846b07b63bc43d9882b0e46033c0c5815b051e468c73b8607046e2d6a77bc5bb1dd53ab68d18e7e87b711ac1e4803b0b46135c2cf80691d5a0da41b88ef5261a18141ed4ef58d963b7e05084409d5b11ac01d85a309ae167c03483d507ba0fe43038eac9d4f331432f8cc2844701ec1118de981ee03e41474cd58c7e30e2147d1a31cf508c63a087690461088e111807b08ee00ec2cf86cb014211dc243843c84a30fe41fb8ef48447065403d803b00d2094423085a30b3e135c2d2828f04463bec9668e57021e0514399883b0e96468c74281c106a63b3a111c22304a20c742148de886770d4c651428f87921c32128c223051e065403d8095007601a406787210e4620f441587410ed21cdc128833b04623bec966847919aa395a19dc25104460a3c04a819500d2033c391882b0e6e01ec01d833b0b46135c03487531d2f043c0a247539e024b3472d4085832a0254042433b88f23c02128c223051e02540ca8069019e1c8c41587b30e4220f43b48741063a01ec01d825104620cc42d1859f09ae181419d83d48c0b0fe42dd8f0286771d0404a801502b90cc6239807a84630c741478195012a18fc11842519e0e088c1478095032a01a4067872310561ecc390883d0ed21d0403d833b007601a423985a30b3e135c1ea83f90b763c22111c19500f602543658223084602848f28477087a1104221803706ee09443028e3104be098c19892451d523b34779823700864c749598e9686631b2c8f2846b1df20cc49d7804326de02a2302c4231d8e11ac7624251807611dc2d184d701421b2c220837706d200ac8f2832d00d209447188609019e1c7c391883b10561c243d993af0c0a3b7c754460580d20f541ee83f70c0e3a9a128c47701421b2c2208369084601a476382510f6620ac391824f019d088e0ca807b00761814111846b0e1a119c97892cd013e38c498b91a3265e0b7474293991d9d088e3028297032a01ec04a803b00d2033c391882b0f661cdc11193791d7a1d4c75d92cd08f233547254753a6f20dc42398251807601a42d1859f09ae0f541fc82508447181403d8e9b044601ec0ca8297012a01a4067872310561cdc3a98e47807601a475492cd08f2392466ac5a3021e4eda3a9c09f052e01a4067872310561cdc38f883b0ef20cb401d86cb0ea6038c07585a309ae3b7c96684e9029208dc66a927104bd3356391882b0eb61c7c41d870900d200dc0eb81e70442087c30082dd246e391c1f98cd4829301a49cd81491c993b7e04f872310561d6c38f883b0ef20a5c01d80690d963b3411b8e9704c6097c01981d7043e0b6416e81511ca93a5e14b82aa8ea7027c01d86cb04ba098413181d703ce1d4c23c8b488ea71c7c41d87531d9a))) (q (ReplayFast.packedGroup 6 0x246e7678eb30c7e3b52464c3c900f618247088e93119203342398b9a91931824708809d007605b408480330cfa3a4c5a483c90d0e052446485a30b3e16ec28248c98c12384404e8e93169200ec0b68033021205241e4870d00d225c4067872310561cdc48d86091c223a4c4b8809d007605b40848b4907921c344648e2524a6389e1318e2692e31a1c33e83c90a121a1430f80991e0e395c782930d09c225c2713c23700d2497a712cecf273639348f0809926512326708809d1d262d2401d816d006604240a483c90e1a01a44648e25087a3b3c04b81dd261a4ed20a4c6cb01d609840a44e1187921c3403d8e731cde3984708818f019a468c72e4e11813201ec73280f91d824d62301c2dd0295153e3018e548a8f153c2a3918c99033aac3018e56973701ec01d867d0d0e06640c780cd1c8a168c2cf8b5d8b7a14125a4c03b01ee03e496793d491930dc42318099069e027401d816d02123a4c03480cf0e3e1c84391883b107a20ac38486ed0e6e1d6c3bf88c91237392499281449193027401d816d022a0424749806903ba006401f8e3b1c5e08dc16e92648eff027401d816d022a3acc71c92d51d3d1d769dd934b1d651ce601d85a300d2396c7208ec51d623c040cc82dd007e0774274877f1e121ccc39c883b103a1cac3ae812b044a12d43008ef9080a0faa3f6c09d007605b40848e9300f605a4034809908ce18fc74f8e4b05ba050c39c881d0e4a033c07b80f11cf249fc70d443d80f6033404e803b02da042474980691d8a3c2c3bf8097277a1ce440e8725019e03dc078843c8f8701ec74047979c96399c73c41b38dbe06ca0a4c46100f605a40348149012e033c391882b0e6e1dfc31f8eab0e76395a3bfc0691cb61cec758414988c203ac06f806902923a7c725809905ba033c96493408eaf066472d8e570e8318fc725473b85ba050a21ece8924fe38b217cc07b26b50a3e1ea826d8f8e1c220a4c07b00761b2c7378ebd25a605b2066c199033a39647498e7080f700ec365807b019a03e40a493d5238a4f7c12387571d9a11c47818eb30c7e2e7403e84091aa1052606680f901ee0a3c93540cd80f600ec0a48461019a0be4123800b1c6e11ac9978f0325e208dc13642f9829201ec36582f9277a38dc21e831d19c2199478591a306ca3a2437fc353193510f60a493bd0d964d347198eef23ca11ac21e448384ce2f1a1edc8c90efd0be60a4807b00761a2433e86cb277a38dc0b0846b08ce4bc404f8e310366468c21e83652596479496683071dce0d4c3bf41b38d961bfa0b0ce331d8a3c2c04f8e3123463ac41b28e89046e0d4c5b3414980f605240b0824700163bc40d98eb904db01a403c86850cfa1b2c5aa8b9d0cbe091431f91e3173506ce0b0800b1de2091c0a4807b012a056401d80690d0a19f436581b31e063a7c11b8b9d0cbe2e6c30f83c91d8e4bd495b9305019d06ce0b0800b1de2091c04a806908e606cc067819704d906ce01d816101d60d2c16c8347069a0524238847300163bc4391882b19023a2c0b1c069046e3bfa0b0c14900f6025403486cb240a058c9bc934b019e1c8441e87410f8606cc17c81611c663b948f287971dcd0586902809502c10be60d99205012a01a40a4816326f24d2c0678721107a1f0c38f883b0e2a01ec36582f91c663b6477380a1238a11bc7088e2285f306cc902809500d205240b193792696033c390883d0e8201ec0b0c31d02c106ce902809500d205240b193792696033c391882b0e6e01ec01d8ec51d6e3ad40d98ef305f2168c39d42f99d8a01ec74b873a83670be40b193791d6e3b14902809500d205249a580cf0e4220f43e1807b00760f6c464877f06ca468c0d943dba6f2025416c82f326f6392c2d1810f16b90be60b193791d6e3b14902809500d205249a580cf0e4220f43e1847303671b7c17c4163a40a052403d809500d21b2c30480cf0e3e1c84391883b107a20ac3bc87410ed21f0c3ad83db0366058c7728ea51c66479411b8ee725c2389c300836d234a3b8a0b1c07b04823bcc3049205012a1b2c18e8ce102c6004c1258267263a4f04902809500f60c740b18109123600ec034823724ca4b8416c927702a24e420d9c3db240a02540348609019e1c9440e87ed0e4220f43e1871f10761c240a4807b00761b2c0d98ee51dee3a9475b807723ca2d2411b8ee701ae120c8d28ee300860db4041842d07e60fec22183ef1dd6124c26b84e90b4a164c7774483813e1b2c300929883670f6c902809500d21824067872310561cdc0d98eb11c8e49c20d9c3db240a02540348609019e1c7c41d8779029201ec11b8e9b0366120c07180eb0c0249d493bc6cb0cbe338419982aea4eb052411b809500d2033c38f883b0e123c0493a91a501063be41f983fb07de49dc7844e9b87b601ec7628ec708463a6c39d4483813e033c38f883b0ef21b2c24187af05b2075c464825f04c60aa20d9c09f02921b2c0d943dba40a02540348609019e1c8c415875b0e4220f43a0814907b64abc18e8ea51c6608dc30392e0a55f01ec04a816087b718249028149012a01a436583db1d4a3adc7198237013e181c94cc7af24fb075c12f826324bd0f6e902809500d21824067872310561ecc0a4927d1d623a7c74583db24e13a2e0758e8aa4fb01ec33e86850792187c902809500d2182406787231056) (q (ReplayFast.packedGroup 6 0x25400586cb1bfe39ec70f8071020a03cc54a8acf158e09a4213842925fa011471a470d832a02543658eb31c3639e407a8353037f06fc5708ad90ea210a491c46ff8e4a033a330c3650cc2153c36b827d03061bfc18e870d0e62154c74393a51c551cc664d8bc706a6099c70a470d9da6154c56346ff9d6639e476183530dbb154c56c4661801637f46ff8df723520c7437f460580a246ca2a7c05100e24cca2a3c27d1c3e38ac2a98bc710ce110602a91b2887b14b404443198d9630e4618842718550be618e8cd4851f0c6c18a86db2319093e23980ec848f002c70781b38dbe38320b4c021010d058e97d80a882c32ab419a8abe8293014404540c986360c542aa854d0db618f431b918c818f1b7418983190a8d01ee7298de080770144999400b8076002c063403b818e00ec3658161014201ec749816d006a11040758477068e0d2c987834d05b206ca03dc1610142052405f80c9018e01ec01d86cb1cc239940b48e6305360d1c1a58261069a0b6401b8163088105a603d8e651cc208dc365816123ca108c06381690d0a19f4123861f26124aa459b91c525390586063803b0d96058404e816d00664b440b0803b1d26031c03d8169048e246c127927f253a0314147863f04ce38a2147c09d007605b408480c724f2052405f8e390efe00fc9c34251903a1cc2127c14900f605a4956863f238d06ce04e803b02da042474981490366399c0cd8e86836739140c88e5882c3052405f80c9018e01ec01d80690d96398473282370f86027c939829b04c2098c1a3834b03ae4a020a4c0c70366002c0a480a100761b2c127816d006a110407584611de20582127c1490d964794063807b00d21a1433e8e611cda399411b8287048e187c23586070cc2238498c4149818e002c0a481b3969203e403d8e648293031c01d86cb02920a0c1a3834b069a0b640d9809d1d2605b498780330212098477e8796836701ec9c18e6082930524063807b02d2199412341498292031c0b0829b0366025c04c8ebc836701ec0b480c70292058414d891b048e01a4067871f10761c243bf863f27b63aaa0b0c09d007605b408480331d26031c03486cb068e0d2c9878261069a0b643cb8097019e1c7c391883b10561d2c39b81bb028639120a4c0c7065a01ec7328e6f1cc205242338e32829308dc03d8e6f0132031c98c87c2818f01ec01d86cb018e39a404e816d006a052473e8ee6829301ec063816902923a949bc8eb70c7e38ca0a4c07b018e4da40a4819b031a3ab47774149818e3b2403d93691cd2027401d816d022a38f45a492d50e1220ec399871f050e02640848069019e0514230846509ae168c77740c780f600ec365814923ca031c03a93790eba05840c780cd08ee167c5cd8e930b7e39720b0c6cb23ca0284211807b007605849228e6d02da00d422084770365058636580a100760944127807b007601a47328e43257639cc07c846b019e1c8c41587b302c23bd41b483771cd60fdc1ea84d709c2168c738425180f600ec0348e931cca4aec73980f908d6033c391882b0f66058477a803506d20ddc73583f72745031e365814923ca01ec01d8069018e02fc06580cd08ee168c77a8b9b09ae0da41bb8e9309d639ac7328e6d1cc209440218237051e020a063c34f0d9605248f2842300f6031c7108e6d1d5203e4749854e818f052436580a10076031c127c16d006a39f2063c34f084601ec0348e731cca3984984846b01f208dc0b08ef506ee39ac1fb80c7257a003c110416188ee0be20a4c07b02d205249bc87c31d261d5c0a493790f86027401d816d022a042401a803316923a4c03d8169049e18140348161248a3bec72b8e3f1d7a00fc04b843d0cca033a21ec07500d21c7c391883b10561c2439b8081028a050c1f984d705b210f20b0c14926f21f0c04e803b02da0454084803500662d24749807b02d2246c127860500d202640b080cf08ca119c2148f0b23460d9474483531429058603d816926f21d0403a80690e3e1c8c41d882b0e121cdc0b0863f1d7638e49a0803f05b202040a283f309ae10f611480eb07d10586391882b0e6e1c7c41d870900ea01a47208f01007e02040a283f309ae18641f641498c0a01ec304870d1d2605240cc818f019a468c72241498c0a18243868b491d2605246408e2082931824302870d013a3a4c5a4803b02da00cc084814900f605a421e82410e7238dc23284670852058239cd25304c6026404e803b02da04245a48e9300d2033c38f8723107620ac38a87090e6e1ce439d93a7014a386403f8277264d1cee04c8e268e7301a4726873b1d4110f604e803b02da04540848035004e3a4c3f6873908791c3603d803b1ce61f0c7328e6f1cda398404c84670e1a066406692cd1c851c3611b80f9013e01ec03486cb019e1c8c415875b0e1a390c16e927d043d1c3603d803b259a4d62302c07b02d223249bc87c31d262d243ab87c3013a00ec0b68115049e0f24386806912e2389475e8e3f012e00fc067871f10761c2404086052341389604e803b02da0424749824f00f605a403480990e82033c391882b0e6e11cc9db85a29c230d4c0dd49718f86027401d816d02123a4c1e4870d00f605a403489710132033c391882b0e6e1d04708863f27620512708c0691ca23b0a3a0c7411cb525c60348ebd1cae3c1404b84e116b5) (ReplayFast.packedGroup 6 0x383c8d181b2837f117c2238a9a819300ec9bc807500161b2c0648e031dce3b2475b8e330c7e04140df808b00aa0144979827b10ce2aa20dfc00b083e380a064c36500764de403a800b0d9603247048ecf1d0a3af42a38353063a014407e8ca31e0e197c3938ca0819300ec1b281bf01920c741188075266d05260f28210819304141b293790eba01d47598ec51cf20d4c123840b0292379436b86cb03060322123d3791d6639e41a986df1d8611cc07d8467020a065495d80750cfa1a1c75d806f019e1c7c41d874b048e014492b85990b3e06bc8de8504848f119c95d81951d6639e407d806f019e1c8c41587b306e20d4c36f8ec30dae1b2c0c1870d0b4a2b842cc865f09ae0f72118c6d70d960144979805708be2b1c5678427158506fe9bc800b067637fa0b4c3e10a0900ee01d816900f6002c0df8df482d300ec730806d1cde0264734834f1cca39740c780fb1ce6119c067871f10761de496b800b1bea041411992b91cbd00ee01d8ee702d2468c7528eef0aa63b240058e0308823a5411981bf1d923a5475b827b04ca2cc20b4c03b1dce025473f818b269a3b2473f80fb1d4a01b414380cf0e4220f43b48e330016380c0388105083e08c40458eb7003a05a2118c2870016380c03881dd0c7e093413282671d2a388c02a933282d3041403886cb083e4ae4123808a811301c402a808a810b0ccc18c403b810a468c9a7803b010a002c0b480890dbe38340dfc10300e2027c3658441048e021a0b4c34f032a025400586890cfa383c76a8eb11e1601c4081806d277a154c1ed844105b20c1c74e81a103b208cc0e9821f0b4a1d7c3f887470fde057c2c98109273900ee042834f032a0254005834d02d238247558ecf1e0a01c4220806d277a3a64119824f007638a20b4c085011208c40df809f0d96092c07180d703661104140816904bd093e13580f524c106ce00581b2846308c41a6834f032a02540058e0f1e1601c422093bd049e00ec716424f9d3a03d413582da8463027c00586cb1bfe040c2208231048f0084028828104bd08c600591af1bfd02260428089037f18141234089810a0224241937a811302247594085869e065404a86890cfa1b2c1b281bf01b6039c0428eab1d9e3c1c742806d06a603ec9b08f05035e0c1c72b935d05ba309c18e86651d7a4eb41564085837e035407380db06ca1a2433e86cb046215f40d78307010a0974130824b04ee0a3c73b8de31cf63a247228e7505ba08cc9e8824e851f098c344867d060e0f6c1a78195012a0a3c1a980fb26ba10a417c8e4900d60ab217cc06d05590b6e7588e9d00da08cc930428f8d1219f418383db0aaa3a846f38ed52736093c1a89355231e0ccc61580b30cbe1ce455d424f87b615342aa828f26b90216344867d060e0d941a786cb049e021473b8e791d12391416e82f8810b0f6c2a68555032a02541a980fb26ba10a43a0806b019e1c9440e879905b618fc31e86371bca3a7c16e8085184e1a8c21542db832a3ac476282dd2785093e365891b26fa4e52118c31b246d06fe1b2834f032a025400581bf1c123aac7678f071d0a01b41a980fb04624d84782824f014611cc2cf92570ea2207439286eb019d093e7678e8501f6025436b86cb0306092c0758ae10b3e19942d2928c84633b3c7428353001638240388365053e3af42a3831d0136014407e824f087906fe1b2823105b60c6c0df86030016153c6fb428f8c7a18dc1478c268c070d3c0ca809506a603ec3018eb1265e11cc2cf92570ea2207439280cf00d64b949668e488c0703ec1a98195012a01b43018467019e1c7c41d874b08e64962301c06d01f60d4c0ca809508e6167c2d184d724ae1d3c3a8882b103a1cdc39280cf08c61d4c0878602837f0d3c0ca80950dae060c12580eb0b3e168c2d284d7037e39dc74492cb1c2a01b407a80cf010a1c8c722882b259a1ecc96e8e82837f065404a835301f622c436581be86370c6c2a7824686370d9436b818306363a2436f8e8686371b2c1a9831b0dbe37ac064cad9157e0324570431b8dba3c2a16dc34f1d4239ec71b8ed50dbe3b4c398806d032a025470f80f3019e1c8c41587b3049603ac2d184d7010a393496692de8497027c365929704b908c61b2829f0462198419d80710496026c07e824e84970d9411886d704fa060c16d87330cc20d941a784730b3e169412542db84fa0d3c3658ec51bca3a7c73c806d06a61c3456c8a97157e2b842b185550cae0ca418d86db05b50cee00586cb1c1e37f46fb863f063a0cea118c34f0d1219f4365891b1d423acc9be8ed51256328c36f833504624d54769883d060e1d6496693471d991ce6014802100161c9c6ff47339cee4e9470c47278c52022a21ecc9b0016382403886d71e0a162c2c18c99193a10f42e345479d7a4ecc7674483863a0d3c0ca80950d9609f4241854704ce03d45e388e9179e154c2148eaf019e07743934483801646a42418dee81130c7408391a300161a1c6ff8ed300e2154c48f844104f63a445e382691c3e014405c88cf011246748df92311c763b2c76884b519951cc6005854f1bfd092e0368195012a1b5c365827d03061c3418e81dd0e661cc439c8e1504ce03d45e7824b0852385a39cc739063a1cc436b86cb06a64d5c6518867084e015464a919d08bd1ce60058df7274a37ba399c31d00da))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc9508805010125c601e807e901703ec022880a92570434094491f8aea133a405c2671015246e363831091c311c41f448cf828a475437a48c988e2124a458c0d701aa0d1a433c10102fa116c05b484f809a04a2425c037078121260f48210908f0514955872a908b1ea49484843896a04aa420c145272e057a41fc4d70b3520f616c93289077493405a483390420542415c1ad063120a602280a4904b0dd420283c290470a14989824c8be7472c2f94821823a0b4240fc5fd0785207608291ae9037043c0c587190e364a8439b814303760b64409c34d0681203e0808459017120361ba83c29017029438e824c900b04ac28781449007041c0e7437986f60de434847fd80a646ba3fdc7990b5d1fce08384928fe31fc40a942af80fe1c443c082ae8fe31ad417f42fd85fa1a0c18247ef832e4a220b1c09302c51ebe03687ae8fdb0a5491f47e981e64bf23f1c07723a51f7e03792bc8fbb04349c447d381264dc23e8c57923d11f3e2bb91e6849f063412747cd831a3a323e5c09326911f0e00591a8810701a4041407f80d201fa040c069010117c634a85f08be71a542f9415d812a057210fc06d043d02a604980a8849b025c126415f812a057a1ecc06f07b10f5e03783d6814b024c052442f813210ba1eac06f07a90f7603783dc844b01b4112422180da08820a5c06b029505160358144828f01ac0a3414380d6050a216c099085910c604c8430814f024c05344bd8d2e12f225dc697097512e634b84b88867026421946bd8d261af2360c6930d8112de34b84b68beb1a542fa45ed8d2a17b22f7c6950bdd1f0603992a68f7f20cc41447bd906620323c3c8330f0d1d8e41987628f6720cc401472590861c923d6c8430f991dd642187748de320ac378472f90561cba3d4c83b273d1ba641d86e88f4b20ec40d47a390761f023cdc7a50f451e563d287948eef1e943bb47998ffa1fea3cbc7fd0fd11dfe3fe87de8ef31ff43ee47698ffa1f423afc7fd0f7d1d76411880e8eb7208c3e7475990461ef23abc823100919ee427867a8eab213c4094753909e202a24ec79b09391d463cd88208e831e6c3f9473f8f361eb239dc7f1103d1ce640e87e28e6f20743a846ed907a1bb2399c83d0f511cc641e87548dab212c36a472790921b52392c8410da91c8e41f86d48e43211c36a46fd908a1b5233dc8250cf512763e9849c80331bf400c46f58dea0062378c6f100311bb637680188dd31ba400c433b80d2062c07c8237007e0cea16dc18b05b51c7e2bb92148e2f1ab4917470d813e47ea37dc077233110e60508438817b026c05e40b9813602e2114c075045110ee050843a887f028421f464d8d961932116c075045908ae03a822a845f01d41174261813e098212cc09f04b1096e04f825a84bb027c12e46f9813e462a12fc09f04bd0fae03b83ea82a301cc0a8415780e6055a047c071011d02de04d80b6816b026c05a40bb813602ea0aac07302a9054e03981528c9f1b2c32746518d961942325c6cb0c95022e038808a82cf02740b34165813a05920b5c09d02d50fb603b83ec87df01dc1f743e980ee0fa2066c19501991bae00593108dbb0df48e446db820a4ae2330c07522e119060058e0e8c77002c70646378016382a302c00b1c11180e0058e068b1b002c7024581801637fa2aac00b1bf915360058dfa8a8f002c6fc4483801637da21ec00b1be510ae0058df08853002c6f743f1801637d21edc00b1c050cee9bb807e8637068418cc07325050be62c081bc85b70254086815c851f178401c424781f24b52118c17b0db106fe03981a102a103262df91b6818f01dc1f84087a1c20b7483440858f361f2a03dc83b0e7d00ee03d8edb007601ec76b403b80763a4c03d81590d1219f4180858d010a4de4123408580760564344867d1d2601ec180858d06c2021c063819f24fe1b5c06480852486117a043c03b00f6021c125416d812603d413580470149033e00c86f90ebd01ee01d809d001601ec0cf816d004e007c91e8e091c06031e04c819f251605bc93f8e93001637fc6f9933f1bde37c4144806b0332011406380a50e2e20f439080cf08ca468c70640c78016098c13392531bf901ee01d800b046200ec00581bf00f64de43ae83650076021c04c8e93001637fc98d8df31bee01ac0cc8353018e37c4085828f0356383423280cf0e3e1c8c41d882b0e961cdc0e08143028a0b642bf83da851f002c7498df300d602640dd874f0ea220ac40e87370e4a051406784d708c211942d18e0c818f002c6fe8dff1bbe2c9c08a8def04fa48ec133935f17b206ac5de863b0c82031c706407b8076002c03d8231810e380a03dc03b001601ec0dfc0871c1101ee01d8e930d1219f4183836500f6021e147823100e21b5c043933301aa06fa147c1151bda48ea03dc3db02b216342148099069e3a4c03d800b1bf637fc98d8df31bee0b740cc8353019e2cfc391933b10561cdc37d824f8216050a042c08507b503260648e4e8497002c70042479d6a18fc770423180a6027436b928e837f061c9454085884e0212064c2dd1d4502160428c3e80f701ac0368e48807700ec9bc807b046200ec0648ec90016380c08193791d6e3b9c03a86d70882021c74a827b00a24bcc02b82651c4606fc7714231819208c4081803b00ea1a24220808700a60b52118c0c90016) (q (ReplayFast.packedGroup 6 0x396c44a48858ef212da056c86b015a3d4c43140ad917602b42b4856312c102b605688890a3606d447e87990b6902b619480df01ba036c012809b013a05fc0568127110a19744b1888891770c7443788bb0ad2146c47e87991f8a06d415983290d26028404f8363065a256c4658ddf118e196c72f4fc58a3625662b485b4922719744ac48fd86521a4c41b872722f2244a18ec31d1f8923ee050809f0cb2195447d8ddf11f93f168ce886a9f67026c04f91bc9f5b14cc266431d863a21d27a9c09b013a39c62bb813b0309396e04d809d1ce105a63588168921f144472d47778ade149c742463d8e764daa18ec30f115245f448790bb063a028404f8ddf115a232c8db82b30ac21a4c4ad431d863a45f418788a9121e231c131802f003a0844434865b013e028432780dd005e08a419480d1003a07f485990ab216e232c31e85ef10121ddc1398237235e3d4a451c693067245fa18ed17d061e22a448780dd01b6474c122826301360d74451831d1fbe3f1416691991195228e1318fb31f5a0b348cc88a29fbf09a41328fdea177472436c4fb38136027413482651f653f167e282672175478e2e685eea3a70d2c1b251c981ba036c050834b0075243e04d809d121e39c62b981c90305243e06e80df01b60094050809d121e22142bc80ad06ba00ec36c49638ad239c2487c0dd005e08a419482630d26026c04e865d12c6474c2bb8889239205fc1ae9199121e146c8f0c6fd20b34db4360490f8142027c487897920b226128ccc0a1003a027c0179198a393049c8e451d392c61974194809b013a0614093813b1112472673888949cbf397c37e4e718d26146c39386fd0ef239c24b1c09b013a15842b6856b030a04ec4b149598142027c32b865b12b144162138556a1a7126425c507d805a007409f5059848a109c882905905ba434a83dc5cd048a109c3234fad8136027c04e8fad20f6099c83e51c78e421d5c2f6490d867224328dec20b04fd46de19c88aca3530b8c48a86bc909b2134371519d8136027c13e495b86523c224acc95b1bbe25628cccddf0ca2084434682d4a31f1a7c17186bb122b1c1441c49138142027c32b865b122624522acc5830ab1244e6ef8912a31b1c0c25c518b8d5a1b228bec02d01b6054274fce9f096d45c63498e5aa2470a640f6822a9ff3017405c4f11971e2de41c88b729e17195c32f872510a23bea784c657048a1c8c3c6831e83e707cc0fa869088670794115433188c60dc41ee833108653c1e2de85a08dd301b40ec86e89e0b119c1b8860707b93c0e04c84650f513c0607a80fb1e213bfe0d481649dfb18d412d4efb8d421b8a77cc1a501d93bde0f382589de7461c35e4ef186560d5a173c07305cd3bbe2b985271dd7127c9074ee780c63782772c69322f20cac98a4e399c720f52771d3750ab13b862b986d885cf01dc28042df85be19cc173471d8aa610b235fc267014a1c7435f4edb8c7e10ba0aec193021e057276cd36f01493b563cc8726908701344214ed3813e0a6c0764ed18c9a4792767c29d04511cb61fd84b501021cb40954ecd824248ea5adc06b16b53b2e03180389d931774763c6b30d213b1614281db04ca09321e3c475078d3b0e293852d077d3b0619c917922fa1b9275ec5790166061a75dd17b0dc13ae610c90da9d6f172c2f74eb5892e143425c4eb38fb2214a758c56f0db13abe2b784cc9d5b04540b24eab8cfa1b6274bc3271d2d0f1e1be83ea877b0ef401183c69d53040405c4ea580ba11541bb83be9d431a342ff4e9f8ef21c9a74ec5830ac616c274dc82f1061394e3298e529d331f5c40085ed0cea12da74bc33306453a5610582d49d231ad42844e8d8d6a0c02745c49f09a13a261d784d49d0f1b2c36c4e85893e133a741c2bd05a51dce3aa87729d0320bc3604e7f876a17fa73ec5d50c9539ee3fb85ae8ab7160c2ad4e579cae1fe273cc8370d7539de14d83469ceb20bc35d4e71a6da12e433886ba9cd70ed49ec4e698272134a733c5d90bae00e2727c5651c9d39969c283569cbf4db48bc4e5d82760b5272dd3150d7539660f3825a9ca7026404b8e529caf4db435d4e5588e612440764e538b9a191a728c2b306720c92727c4990ab9393614d92669c9701b43db92e911a2003e976800f0441392604c84670f5102b62bc80ad01da026c0c14e4786ea100c1f44e4580ba02da721d30b0f6139061eb826d010538fe95587149c7b176c3254e3b8ae6061a71cc26d010138de71a912907f6448a71ac3f707f24492719d0030c0e3fe2718c051016d378e0528de3037938be0d381509c5b066416e814282df04540cf816f02c938ae10882bf05a12cde1ba84fb166d389e20e808e9c4b06c42d0428f8bc60a3a711c5e50d21388604d81849c3f15dc36c4e1987020dfc3484e1788b605ec05b4087810e44d270ac47107d5383e24f84cc9c1b068c96d4e0b857a0b3a704c073035a03b2703c0811c0b4dbc0534e03835e0542700d20b06a937fe95592909bfb158c37e4dfb81ce07326fcc29125d937de07584929beb15d436c4df3827e045c1674df18bb619426f7c529093e48c26f5c36b07a91d8633587510ec1379e0a9803507d137960de80a71bc74c2c3a64de186f20f0a17dc2fb05ee1a426efc5d50ca13356397871899030d140954b9b80b22d2643386d8966f11e41f44805a656) (ReplayFast.packedGroup 6 0x7840ef867aa05f1374445439b80e216941cd8305225647ec817920d1e5900363da92e923aa4bb40068144a41b0fcc07280d3092637d42a2502f8b4a40ba8fdc5a512e70c1407280e100ee01cc285851f0a2625cc8f4c59f0a0140be1f9912b01ca034c8178492a2ff173432985eea29b1b044525141808e1fa2894c57520514366345867f0a0942c62a29035898e1b62817cdf52053009c00d9021a32204fa80cc6c107fe1d7c41b4965812a1fa21cdc965228240641fc839b0d8220dc3cc85af0ac244ac36c48e38b9617b21cdd01907f225941cd830500ea0b34471901fa03e08d411c90d8a03f42c411b90bea0330c148bf912b060a01dc03a90f3203e44a2484c6b1121125961f9912b060a0394069901909264084285851f0a32144c4b28973204f15d47424f9b88a63e6a810c07500ee406c811901f846e238c36088370f3216bc2b086d8a0330fcc89583f70f91403606981d28f930394069849300ea440c80c9035204203e411b87c91c9640ba3e4c0752032181c14a846b00e6402407280d30926110c07180e100ce009c014809906e21f2431a863f203e096c131925f0db2064c2bc81652019392e22886d887370fcc89580e501a601dc1cd902909260fdc881902687370e6c1f9912b112d0e6e1f9830501ca034c03b807500e64504452851f228641ac871909d07ee063424980f7227a1b04227882d229a445c8a4917b08d60a54303823706e20e6c725935307b945061f9830523321512833c44300ee01d4039806707ee010c86f906721360a5407b818d00fe1c243858e492616450422980a71fd1207e015801b103d42ee85c90baa3cf392c00883dca0f701dc03a907b21bd4726049803d014e1c6438a932b25421ea403f8217028546f634c86e0a36f158c4475199827621828bfc51f114945f61999224a29f15dc9ec513f81c2009c8c88164a257039407080710b3e18ea66ac0a719aa04aa720c2951efd005e00b80051c81243632d890ca1eb158c98350d79c86029a855c6af061642aa857d0af0472435a830d3c905550c1689f8304a0ab224c43e85131115242603b8073093e1412182c30520aa24248a2807521ee219411b912ca0ab0c1448490f5228a01cc03a905510ca08dc83050f592121374182914510ca01d403b90f5046e44aa8a2c07700e601c47cb8f4309ba3e4a484c073060a24224b7c073121301dc280888a91bb25bc484821911b944fe07280e10b3d225e06980e509261b0e3e886d8860b18c489f86c30d8e142c03a80730056006c8a2852b112621f444386a10ad216bc3fa917b0dca0cb4182886d0c5a219444b83c304320e4c86e51458d8e039407080750b42439489f80e101ca16843638077228a181c8a7513f8c4e226a89cc335242644661aa879b10b1440e22b86d8a187226c43e83d3111542ee03a80711eba435411c90aca17308dc11a90b8a16f08dc43250b384163a8416750ab80ea01cc15e8302a0f701dc0388f77046e444a725c2871c951ebe14387ae8fbf1f7c110419583260654906504d86d60fd41ea476180a21d8220cc05708313fb6011802b006200dc8bb84d09fbf473c1f54fc581d203640e94ed588aa39c61bb84389cbf0a2c07a92ec8f9310bc335873b0f911afe14286be8297064c087814a9cb701ac0cd936a870b0e1434848418326043c420476181fa022a152c0990c7e0774152876104410a961528df1849a1dc43a8866a854b0a9431ec63d0cd526260a98306930f20bc40085ec930b127c4bfc6b50d21255e32c895692fb014c0464979899e13544b3c4a1078125761c9895b8b9a17b24abc3910bd924a60d18ed2924f0e4c74c490f8e421d6c22649038d6a13fa47ec2c1026a0b522abc5630b06155a1d9c0b304f90e8e1d183b3007123ce02e80bc91db028404f8df091b344fc7bf83f7228d231e7ae90dd07ee437a437c65f0c150f1686890e10c7e439a056d19d010f0c7404388ed120645f406e801d005e08a446c80ad043224a43108927042207f4826890301ba036c16e834b218102b6476809b013e43447e5826721a9021e0438e5b10c5021e0568087078a026c04e8e7111990f160568087078a261c437831d12ce23fc050809f090a231c6ef88bb1319231e472894912ce23fc018801d005e26241e18211072623ca45dc5690d2e22ea1e2c0ad010e0c74463862f11ca25744b388ff006200740178989078a08441cb88f383fa430a463c0df111b03442494087863a037c068895b010e231c479888d2316258c47e8492921b07f42fa488d92b62232479c0df01b6026c04f871711e6166c7f6910304ce4462463c31d01b603440e78366810f021c46085831189021e46390bb0af215dc2b0831d121e21bc313808691ef195483d4087a2fa037406d80a10696021c4bc895711ee24344b0897d06521a5c7854957884e160c4ab4979930a160c4bf49638a62462a47ec57911f9256e26b886f063a037c06e80db0b360d2c4ad83392271256e2c2858b12f1243e06e802f045123f620d80a1013600c400e862d0786117a456c68f05a1222676a85b090d714bc8c540ad815a222443588ac91971a7448748bb856622ea435c86b2175231e050809f0c9d22ee19c895a90d70c7443588bb05661a4c2b0895b065a0d8245dc0ad1112232c18e80a1003a027c0178ddf0ca21a3410882ce9113))) (q (ReplayFast.packedGroup 6 0x1c43018ee110c1211e71d8860885701dc03881e10856211c7c8920d00e201dc0398f3d03c210ac7908f4d031a042c0a2873507e60394069849308860d14985807100ee01cc79e8f4d02163d1c78a8459109e3e227c6c09703ba1bb27a3c0451e5303cc0534f2180ee01c44238f910c060fcc07280d31e423ca4795d19109253ca60388077108e17147c84f2181c2034c2e281ce908f21841f98847095600ac00d807700e212d47c483bf0af247ea423c07100ee211c78a860301a6006c79080b71e4f116c36c4f218a16049c443888b0aee3a12423c07100ee01cc79e810b1e4e3d1c0c988471e413c9e070802724753c86022812a9e3f1cbc3a14b498056006c2b78f8c92f301140798cd48857078403880770856180c0938f1d090e01c403b80731e7a0fcc00d8f9109b6145c2878f93114a221c2db862d12f11f2634584d288570fcc26b807700e241547c88543060a224c2bf888e83c30fcc03b807103c23c9c21587c91e422d2479586031e3e3ca2795c3f312d2039406984930d8e3c7c792c5450a863c8e2ba849f09a52d263e4842b03c201dc03a807300e2019c00d824b1e4a3ddc7ae8f391eea11a40cd84e106d623647b6860707ba1ee47918b491e253c8e049828701ea1ca2790cf270b8247ec79385c11e410a36143828c9e43078436c89698afa0394070807700e601c401580270d0e19f421e8ef52476142427087c312d10a361468f648f933c9c1f9807700ea002c3e48f2121be406c3638f2b0db13c867938f210b823b0a790c7c9001610ac79383f31e423c8c03b8f9b1e3e40427cdc0e501a6124c07081cf23823c7c798d1930af2134a791c7c900160fcc03b889721353c8607280d307e6124c79180430f923c9c0f08077036a3c8483d9067228d3c860c880f701ca034c249807700ce3c84917903d204611b411b807f0e123c0c3d4903701263e6a795c0270036131c09f85730a893c8e21587c900ee3c9c89d850b07fa1b1c786c759114a20d43604f05850e1fa23e4cf0507ee0784234842b1e4e0fcc03b807500e2019c786819b09c21f2486e88d92222181c07c823723ce000a3e4c3f31e4e0fdc78284870f923c860058f1f8d8e42c23e4c00b0f913c662c987410e793c36005807320ca4024363848721613c160058f2707e603940698f1d092510ae1f9802b003610ac1e091c91e0a0fcc78f4f0583c215f403b80731e4e0fcc015801b08560efc25f85090d0613241e085fd05a910ae8a08f2703c215f41f9807700e610ac26486c70a823c14343867d0a113c16793900f08573c142b8807108561b62782c071085647241f9838903c201cc78284e10f923c62782c071085607848e483f307121f24038846900e63c6491b844f08b2066c7958f0d00e201d479080671e623c8c78292e91cbd48de04980991e1a1154795522f80ea01dc80d82872045485612291748e071c0c360520f80ee01cc345867f0a11472679391c9241b17048fdc07700e2180c36c51c983c2456e447858311254506038824b0db20fcc015801b1e4e131422b83bea2571a3c3418508a25340747bb83fb227540761fc83f51ee93c9e80e83f30056009c00d91290ae215cc2b783bf1e4e04fc895502d8d3a1aea793c027003604fc03b80711e4e3ca41fd902c9e4f0fe41fa8f26a25340740f0857d05ce0fcc07280d30926115c8949055225701dc0388f2d20720fdc8185129a03a1b5c1f980e501a644a4249400381f208dc14387a916b61c24001807ea03b01c480e90d384961b62820c6370db1407680e81e0a0670394071802b1dea4a1c01d501d8afa0394070807300e200ac01386d91dea48ec960901580761dee379858087370fcc82a41e187e607841cd90150ef640741fb83f9208240cc2db915ca0833b0c3bd501d8ef60e6c0f09015203a40fe2db8ec2a03b002c1f9807722c60fec8ad901d0db140ee9148830a06700ac00d84cb1f1b15c41df477b8736078480a90331f191cc6398877aa06740a48d547af84661eba814c0e501c201dc03986870cfa14142d1501380e216027c6c3f300ee01c47cb8f9307ea3e34809901d8056006c22b84cb077d40561cd85bb0b82404e038863b0db1403e2649028a01749442aa4f9d8aca434a78ec5c10db13b0e00586d89d771aec75d882c91bf0fdc03a90ef11be38d21cdc39b11250786038807703c240ec21591ab0736078403880771e5201d480d88df204507861cd81e11125237e11b88de83c30fcc0f083f707f23b0c78e80e501c2168a78ecec300e210ac03a807300ce410480e900b206617148098f2f1e3a44fc8074f2f8056006c1e08f1f8c42430a78ec10f031a03dc221844f08b240fc7ce846323913b0e038842b00ea01cc033802b00361ddc78e9041203a402c81985c51d86207c809844f202a03dc9e6885b207e01040ec870b227e0dc4807810f0dd93c763bb8071085600ac00d85bb0b7e40c41df8459227e3c6e0bf886083c301c4797912b1e3a0c142978f2d07ea078478d8f269e3b44ac0388f2f073601c48fd83f51e4e07844498f1b80e210ac1f980670056006c3bb85bf2336207c1df8f1d1e563c7c2218459227e02642318f0d22823c6a8fdc0711e5a16ec0388f2d08564832895c0711e5e0fcc895830520aa150c796512b80e201cc78c902f0b763cb20f0c07100ea3c8414a8f3083bf) (q (ReplayFast.packedGroup 6 0x1b1c1c4850b048e3c341ff4247825a07841c580a910ca204c09383f300ea00fc3d285b30eee086c2dd8f2f09c2110c84990991f8603e412345b383c20e2c054812d0d8e142c1f985b290cb02a4409812d07e61dfa2d9c5b323ea453242ec6210785207e09680a90d8e0e24285838b03c2049c1f988a52186226c26b869b0d7620bc41a88370fae1d643cc83ff007e16cc10d8887111e206e2b28499096d16ce285810b112615142d984ab07a222da409c0712066120a3e6c85d060907064178565093207023d7c0451bc91c6e0ec87ae8dd3488c36044a9831a03ec5ad4247848e1c2c985803f014d0f2e0c6810b1bfe22dc893400f831a03dc0858247046e0a1c384932b25564a8c3e683d3079e003a0e0c7d7096d050e2548690825b0e2c0a181e1021607041e5903f07e60e2c1fc83f7001645748cd87a50716078401f83f907e601d487b900522ce44b40498371048e1c2438586e9068a04b486641438716050c1e5c57d09c225ba0a1c143060a22920a1c3f3071607041fc800b01ca034c24981432206237a0a1c1e103820e2c1fb83f9021601d40a18e3521de091c38492ab116e38b481d4143871607041fc86c1106e1e641f980e501a6124c22181e10016049c070807500ce1e9422b871b1d0a166c44583cb09c20f3c87b9005028616ca38dc075103e407c43243d199021cd21cdc39b04b70394070807700e647a20e0c1e103820e2c26e825b00ee01cc44585010afa16fc38d425b89ba049c1f9807700e6222c280857d20521c6c3bb825b0056006c3d283d1227e0efa38dc97311250f460938f1a84b7222c1fa812700ea01c47458f5f110e147445286271136181c7c741c183c2042c1c5807104b63d3c0c681c107a20f3c231889b111605147ca89090e6a466c443930b1f160e3c02688831e52114c78b41c180e2078412d885b1e9e01d47b1838b0e360b6416e8f85031a01d40388f630216039407080671ee20a1c07d86ff16b61cdc26b84e1228a168407180e10b4a070238dc85b031a01c408580670e364b0c07d8f708e3701d40388f63050e3dc212dc0710c6e0e2c1f9825b00e216fc173885d1f2d096e07280e101a61c6a127c6810d1e0c1a10dc7771115070640981c0815301c4127825b01521cf48ea87b904363d2442d807100e63ce40c6838b00ea3d7403b80671c8223647b6846b01f61bfa10dc38b00e23dd41b5901d1ef601cc79c80751eba0394070807711b211ac30383dd09ae138410d40a980e2093c1c5825b203a3dec1f980e501a6206c2e2849300e2093c1258f271e26392c054481b80e2093c1c5825b203a3dec0f080731e72042c1f98f49031a051426b84e110360c142a140a9871601c41278f7908c6026422181e104b63dd4026836b00e63ce408580751eba092c03380a91c8244fc7b68f4501ea064c9c5425b80e2092c8818896815301d40388f5d01c6019c014822326163e342178f670c6a096c13180a901ea3db210dcf071ef9050e02280930216063479480f30e321c5495086f10f52086c0a1489783c2049c1f980e501a600ac00d8493077e1ddc40d484f89b2222a40dc07100e6093c79c838b205e222c7bd84e10b763df23d2c0e501a611642498b490db1093e127807d10c9093e0f0824f07160fdc03a87a521ba091c88847a583c200fc127807f00e2092c1f9802b003642ec2fe91030781093e427824f0e164c2c38487a503c200fc1c583f900e2092c1f980e501c6034c03a80730052206c44b904f20d63e842e284930886113c83680a920d2416c2358607051619ac31f82630c6a096c82b489787e60e2c1fc80710496039406988970b8a22ae8818492912f01c4125838b07e6225c2df82e722962176270888a849f1c24955870b03c200fc1c583f900ea01cc033885b1156427483590e32336093c0c6810b2292118c1b8885d0dd922ae0f0807307e61c2c985838b007e0fe407280d319aa124c449844308b239e4455857d060a453441b8799236e16ba73cd0471e523e8266ac071117b092c78e48ab83c2216c38492ab0716042c455909f116f066c270814491570784085870925561c2c01f838b00ea019c3e6824f031a0f2c27083cf0dda439442ec21b0f51213e1c583f700ea437438887810e121e9495180e300ee01c401488d9222211ac303828b046e0aac97f866b04c63bf487f412d903e12ac096481b81a6006c70b86d88857131436c438b88560e2a3bfc0e501c2034c2e2871b9e56073a215c07700e2180c1f980e501c2034c36c91ad092615e40e7438b80ee0e2c84b842b071601dc03a90b72121138e34e84e30efe39e21c5c38b031a01cc03b819120f2062c82280710c0646ac03b80710c060fcc07280d3227e124a1c5c42b03c203dc01f83f301ca03840698077004e213c24984430e3622f48fd85750af2115c0b2885d116e206c1c58cd50e323ca47f082371155335607b803f00ee01cc033932b00fe091c82f92a10216093c10a86f09037038c070807700e63fd483990891e52042c40d871922a24a8471648bd81ca034c1f9849308b647ea38dc0e501a60fcc249842b00ee01c430181e100ea1c6c7938fcc8e3701cc03b807520a6042c07280d30926110c07b803f00e2180c7948cd50e321c6c25592a1100a1cdc3e690f3037a135c29d83050afe1b642bc88bc9e2b08d485e484f80ee) (ReplayFast.packedGroup 6 0x15ac58e505b81f61c6a2d6c33520b616b42d3879d8f3a0d5a82dc33522f23dd441685a92431415e58c856b15e94156031805f09a5414e1519196a0a3197c321926f1df52ff65fe856317fd2bfe57e856315fd41268fb86c09de7194c779895aa08b196c3924885910a201a7c9cf930d75410e237815a9b8b15942b48dc4a07f19641cb8e9ea07b14641c984b6a06f15942b48b0ea03311bc80c50338f661e82817c063078540a632f86a10dc1408e1cb8e98a03b07f48c4501b8aca15b42b48d72a033121c0ad4fa59f4a201a809c5cb0d364622808c6b306053a7e34b8e9ea01f14748bc50098d361af2802c05b01790e161c1838497eb194c5fa46438ba2197c3214d879b0e196c32c8bf89b0f307c32e8d8697eb195c32a8bf49feb17fc31783be920f003c4834fe180b602da7e6c6550ca636227e1c101016d3eb68c386c09f4b1de425e4e819d323a027d0c65903bd3e6e8e585ee921324242804f93905e1f9c8b74f8f8d62187a7c6c6a30b164c1a7bec46f1dbd395e72b85b09b5f16146d74e698aea0edc7344947801e251a497c00f125d3dd619a8e649e9b03a40a84f45806600d413080eb1dbd3ca607380e91e513d0e0d483469e7f1f9c73d4f3d806648ea79dc4a500713cde35283350dc53cd633786ba9e67480c7274f2f8ef2201a794c2611e4300dc76f4f1b8a3614746aa4f158d1619fc27f4973834e046c0b248178d3225cc40b4f0f871212ea786c2330c1536362c185851b1934ee28a851f1a753c0624c85570d323c02783c4a70d2136e62c58db89e0b129c0a68e909e03480435e4efd8a3612f2014c02901c6098276cc0e703a51efe91486ba8f231e4415987be9ccb39948bc4ec3841a17fa760c19f01d93aee3928e9a9d6b1a648c44eada52a0a0273cc1ed053209826a5c5190a3614346a54e738a3214345124e6f8a2a2902673c65f19cd39b693186e29cc71a947604de381e6378a3d7c0f30f5d1afe07a86be9cbf024c72f4e6181ee06f2405c28510152576329895c9c8f0694783455b8ac6156a706c0ff1c191f4e01e87d29c8315bc7d642eb83de0baa71cc1ab071538d60d5816484b71ddc12d4e318342054a717c0f91e0138b619a92129c2f15a475a4cd5823638ba5a4c0ff1c2d1f2e07887ca92d3025436580991cde479473680971cc64de47308e730d0a19f45a4483d82d600d4365928b01d23b7c0d4803a805700a436580e304c2009c070923b257601cc038843d07e2043c03b86030056039476f860508c6404c03a854d050e25a431d85a309ae064c01d930f263620f41a54c818356048a47dc65d11f5219e02c88668df30a6437c4b718ac615ac4a740178c0e005a5a4c6070c3e22724c3c47909d2391a4b9d36d0d7925be0f282289213240c18d48df8a521332003c1fd0cb63ada000c0070002004471c42eb85d608b246cc1e5045922ae07c8016912f1a3c18143d986d60f623efc1010175005e00b87de910706c42cf4865958a0c9c56b484f8aca15b45794847933a266428e89aa903f15bc26748138d6a1acc1f647e9872e0e4c5b844b1807a12c2149c41d0ec1087e0ec8293043d03f607e8e308f9b014c0ea47a583ce08423bfc1ab1d591d062ef80388deb1a6475d459386ea2382258c0f11db201fa091c12324750e6e85782371e290e2e23b859e848f046c936421b8bc210dc32541e18cb217b20efc69b0b96261c35e412d8cb24622007c0e501a601cc03883f30716003c21e812d03be0fe41fb9077115604b4007838b03c20fcc03981df07f20fdc83b8071087a1e94093884700e601c421e91ac83bf01cc0388f410736077c173884f1e85077e0398071087a46aa096c07300e2003c21e838b07e6077c096821b0efe3cd210dc3f301ca034c24983f307ee01cc038843d0db201cc038843d0efe115c824412d83be003c1c581e1048e00fc1fb84b1043604b4221807300e210f403a8067227e115c22890511f4a410c83a809308c63c1482e44b187e603940698492848f077c1f980e501a6124c0f0800f00e601c41238f0f008a024c03a8f37087a0e2c07180670052110c79487150f4604b422b84511e7644fc79f836b1e66118c21787e90c6a098414643cb8af2061a123c00f03be086e0388073087a0fcc07280d31e4e124a0efc00f0b8204b60398071087a1b62054c2bd05a9003e0ef800b025a0fcc3bf81e10716091c09680a9024e0fcc07280d3001e12c42498f23238107062ba84d2801f07840ef885b07160fdc123812d00ea019c2d285bb0dea063407b81c121e2003c1e541c18b4a07840ef838b07ee04b4285810b024e11a427088b71116086c39e852f110e1d04452859303821b0237ac07500ce4294847819b08d2138400190948b6705c405b41df848e04b4054838b03c20fcc0ef84b12382049c24f84d30aee2182258c7cd0a85077e09680a903be1b1c45241df848e04b41c581e1024e0fcc03b80750d72077c86185410ade134c34083ff8d16187a0efc12d0a161b0441a8759105a07840938777110e1a4c42d810b071601d4038806707fe0dac02684b10d32077c2a68f1c83bf45ec0ef86f523aa22dc71686e4848f04b428580a907121b1c4529019025a02a436381e1048e063408583f3007e16cc2a1854509ae12ac1e8c3d1028916ce1f98b491d85091e1f9802b0036207c42e812d0152)))) (q (q (ReplayFast.packedGroup 6 0x4ec6514ca58ad616d2014d33326720ea4014827a989f329419c8c4e8053017404d813b0052328a99cd33300ba02cc1df803704f64ce41308ee1053600ea99cc05d01660efc01b80ab2671363e2c28db49b1b36346c7533984f637dc1304d2b9a56197c694533786660c9c372926306453a9e41886f5207620dc19987991d4e339c814c56b0b5d328e47e82d5057e00e2626c6f52076313419c8ca2989b313432f8c4a9947328c32f8ca0987320c481d882d06660cd48bd8c39205230da673cce719d136b625b881b092e36b23adc6550eb54cce02e85d51cfa1934752837704ae3b5447e91cea66308e41198f5ca65f0cbc1938e64a64f04ec16b53258d6a129c1628690a62f1b8c77e86e0a62315dc8bb80390266133a97bc519196d499616b82d5057a0c428a3c20b05013bf679b83331866160c6184e6d86660c9c73683229a5b0ccc97b4c77a28e31da67dcefd19f6345428c8d2c9dfb3bf428e851b19f145ce36093110e01228e98b86c1105e1f5c40d8c451146326a655c51d1955364e19991729b1f363c2c58d92a403499452d858b14a139ce7399200a63b435485c8f6c800301bc0005319992e0ce46204c3b866a0ccc61d53179882228c64b4cc799a6338c6638ceb23ee32da635cc8518d631dc62e91f719194c4e3c38852a6234bac41783330fae30b440d8c30a61b045c08c86909dc7326c7718c98a61315e422f5305a47605fa97fc2b325fb08648f952fb823a141297ac5671f194bce2cb814f0a114bc61998ba4a5df082c2ff52eb866a1c02973c6cb1dc14b8e055827ca5c32844506850f1425293e5218511149d4b7e34c8ef2a5bb1a6434a8ef309663aea969d2d314994b6e4e9851d139d4b66525851d145d290628e8a40a5af33cc28b8d08a5ab0e4c92852d39462143c52c52d18a0a380c27f52cf8b9a255a323c2410c8d12c613584b0a59b109c8b450cf94c6159c51f46478846191a865d0b5219618fc86752cb86ea0fb26b8c4271ae14b2609d9282a3c71a648f152c783f24b0a69cc3971a714ace09392b2a3db47b486452c386220b3a771c6a30b16126c77186e09af735ec2b285671acd35ee6cd856d1af534e61c98d3889130e44486447b891211ec07652bf8aca370295ec6290db94aee2bb84cea56f145452952b58a36291a959c0a3030d3d369118f4ca55f1ac434887418bba1d02956d08900714aa634f901ca54f0e9426952a380c60f0452bc0370421201e4038a56a3c7194c0fe91e2a03b1734329901c8f7f1a643df4fad9f5a17ba5c5c569171541669a9905910a54a6626983890be9469e19591a6a52f194c8f152958a2a293a948c5291d094a3e0318848a51b12942ee9064a517160c53152898f461c528c6d18d0d81301632d86531809478e35d918723c54a1e2888a50a4df20043eb91e324de12e2941c31105a14a061cb83931a6549c61859270a4ff0cd41aa527d96fe159c5cb480782b206023afc75f100d49de2958e84a4eb172c41345b18d2e291a1a8d35306a216c2938c13b05a149be0939380a4d70e5c92852678ad22ff2932c5830b0a293a68bc5831a2d496632f8bdea4af17343225251a396256a6cac5690ac63652922c103030d182e10c860aa47f04ec0c34d87884e112a5facbf51b0d2d9e5ec81fd16cd3cbe1cb881b1e5e17d291ec1270a1612e291cc5030a0a11e42cf5201a402288a91bc57d2075480e9018a289e1f159424c82d50bfe049c787522f81d2124a914c4a52329488e23b815aa4331294348520d868a1ec2904c30b2441480e2878a50a403144c52051fb826e083c16a51f7871e1464904881aa3eb47248f4c05d0309469e15191388dcf1c9442886e6a03720d43ae860a8fb7406c8d3475b8932109c28c838f096e112c3ad87daa3cf0e3c40d4d659aca197432a8c049acb359432b8beca39306040c280ff017147060108037077d46de67b838f1a01469e8d3856b0ac635728d3cd5f0ace364a763c5d31d8d427684e86550cae2fc22acc4990ab1306660c86550cae2fca60ccd810cba30628c9c51b0a3a28a28a6c69f0d3631ca8a4d1e509fd451e646851918b9451618d91a6a28315a42b28dc69dfb3bf4686513b85460d5277ec51f19e53646637851d18b1352e2b485651a3d34f65358a310a32293243ec00f10f934ee69e8d4b1a7636426ddc5691df934f669e913b1b7544fe2b18d9a9a7b363c6d185171a7944ee288851d1a9136ee6ab850f1b7536466c885131a89449e2a184cca233068c0c050ff8a2a147c51250f19452145c52850c381b2166a710c09d1c4142f635d90bb8d3e1a746214f4da3ca056c7a68508a16f15ac2b18a34a16306040c280ff03a53df67be845e98f31a7434f8c78981304ac60481bca15f0ed41bb843aa14b473c06d859e9e7f15fc79f916e984b309432a865717f53096612865d1b15427e0e38364a13b304c32e8d789a2f161468b5099a2321b8a84bc5850a2a1bd284ac1590ab9424e2b485631b3142461bb843ea11f016405a4b219642196c5544daf8b0636ba844c6b30bbe1a4283dc58b0b0636ea83ccb1d0ac62c5a836c68b0d0241b283bd0771a06159c68f50778ac615ac6804a878ac62a1a83ac657181d41ce56c856315b541b6113861e9b6f162c6db5069a30e1aea40bc8170c85419e34991e0a0cb1ac4348505f8ca6195c552505d95f6) (q (ReplayFast.packedGroup 6 0x15cc2bc90430aee15845f58ea70a8a33aa5f5c6c1106e1e6434992591a5616bc2c1909d17d6326a60dc66d040e15cc2bc85d522d22dde326849301ae0962336c577041a00a43108ff5187215dc2b98cfb0af2158460c8c1b184a447c5bb866c983330641998d82983320c441c879b0d262e9481d8ef10b56306467383271d7530e62b985790aee158461c875a8cdb0cac1aa91970f3e1a5c3368e8f1c3a1e3c6698269063d30e62b98579208615dc2b08c39057a0b542a2812719be355a6ddcdbb0ce632726ddc5831b764d3a66fc6c1106e1e6441787d719be16bc2c186df269e2e1c6ddd1b71b75355e5d2903b19d7337c2c19106987315cc360882d22f615e42bb8343187233ac36f8efd11464c6462391b70672160c64e4ceb8ae615dc2a28311226d331e06a922e991b069c0a94c6ba21e3f9413590c097ff0b04982467398322ffa106c029041a15cc0e48c6a841b0d3401486730aee1b643658c8d04c60a0494e827d041a081401d937904c23d14046842323ca3ca423792e50506190491d858107b61bac2cf846b12d24cfc06682ac991b15dc36c86cb0d0e31ac0e3808f08521604062803b1cd6410a062d273018a099c2aa4c6b8db21a1475f8c6b0bfd19ce0148cc70ce61b6410586cb18d6151422086370b0210a49a082670aaa32160f3825e98d7060c0c39279278d19ce66380290af236fc0e38673040a09f46fb91e104c119ce6638dbf02f2070c0e385790ac219cc1b092211bee0d2a339c5fd0c4215140da835d0612478433993411a7a1a4c8c98ce31aca2fae1948eba8ce737543398d57191a33ac19c91528ce731ac5f58c851dd219ca6ead0431ba947868b484928eb729ac53b8a63149a28c43ad8a3ea2d311bc73e4ce399c633326dfccc7005236fc1b3510794c2197c52f4dbf8af20b34184817f06ca06a41a58db581ae37da6b8cdb51ae236fa85cc2cd06cd331e0148281198e1b6434285ff1d7e071c2a2808f0c6e10a42a3934104d6160275fc02b0306061c04e9377022a49e4030803b1baf0ddc01c4cc780520a0431085610af2331c0da81c302f2151416a82d70d1e1a0c34682bf05820af41ae85ff037e48e46d58e7d217234ec2a28dd514d631ac8628bea9bab1b0441b87991b9b16d466fcc1917fe337a6d5c3771b3711bc21c4cc780520d9c7fa83090a8a15e48458561050218846638d3d26821a4c41892d9105e195c39283291b07338c657851d1999338e28d9106998f331c60c8cdf17fe375c6c18dd51b8e109c32f916897ff1a4c36091e1105e1f5c1948bff17e62f9c8f38c0c99bf32fc66d8ce7259a33a2663ccdf17d631ac1b2925b190a19cc2c186971d7e331c1228daa990b338c6e68d9b1176321266fc69306ca0cb4380903b0b0642749b491e10652338432f8cdea11710fc2eb83770bfd3fd62bc85d51cfa17fc1bb91ef1fea10e409b80e9260940c601080371fe931ae8188583198e0ce4635503199c60ce46424f09821605126eeca030a3627f26abcda31b060e3c6ab433ba14643bc7c5912520620cec8454673984a2fac2c18cc706524c1c33986a11e12377260ac27b06ca301e14d826097d72fec60a8c0726622faa805c6cb24b6402a9bdc63f04994dde01b803324764a1407493759dea00ea5cfc383087100a60148b9f0aee04ec26984d50d0e127c7708542a6e70c0c17f81ad02a54dc634585fe9b23364428f8c5ca6cb44ec4bf522982ea1b6289dd34d24512fae8fb8beaa22f0cac89d50a99ef6445c11b90e2973f2e7c8548ee10d1247ec9b245518f1e209c2a88320a6d3304c32f8c10a6cb121c7545345853a08aa897c47907d542a65cf93692152081c12f912f0af21d8422986d926ca4d72897d0a900b62e7c7544b7785462e445d48b77174542a68548029013617fc34685d923f644ba778d36b1de24d129b4d0a9173e00a436585d50bfe016c73e919126d14dae193833306ad4da605c80d908714d8619388d292ff0af44bf53598652234a3f8c7f105f942a601b8b9f0ec242a49ac857926c2097c22993658db2155432086050c7e4b6469e53618bae00dc21b90b90ca14d7e34992d90cae3aea854cb9f0ec242a42bc86d926bb151431b535b8a8a14029accb9f2153008c7544c47988a160c6234b9f973e02bc04d90a90d1a1764105912f85aa04c443e8038a15300a49774b9f8052175c9774b87a15244bc1a98ba496ef2e7c5bb875b170d31766298c590a3631729abcb910a322e8a9aad19526924d52627c6b3267a1a4261dcc3b189d4d5609882d0a63b0ccc61452f7807e0202785c6971e1545ce085818d16b542be1ba8fde989b0dd49a44b3fa15e4f4459f4c3998723132451d173114542e673e825e9eab4c747aa90b9215943c687f90f0a23f33ec199935525ee33aa883c51f1951431688f90c504ca441a9aacd150666334a9a7cccb0666342a785c3331e154d3635a8f06a69704c401c40298052203a9a4c2bf058200e299cc3a926714cf6161933c901f01744074c1b97d6306c28c8c06a68f03a41f55345979a197c5e744f189e2139c3485259a4b22f829a0d2db1a794cc660d858318294c76998931ca67b0b1401c533388e6124a014c20b005142be19a833916993a96511851b14510a9614a82a4800701b4001402980ba026c99980291d4a0ddc85780e52671205e32a8816a673) (ReplayFast.packedGroup 6 0x13a436e4dd58652375274cce991ce90bd6348861f245a0bd2425c02110950bd614e82f504514f6e02c80bca7b30afc16753d78aea0ed42664ee99dd200e290cc3390d3e245639889151061412e32c8e808e63086490c42658326062c0cb904a840309ec339404181f20a140ed804104ca08e4154873104014ec69d7823927613026085818d18114e1e2bb9386a7ab111c1348bf8a7a7016c75453d1a6ea0ddc01d53cf8eee15bc29393cd80c21332882c33905660c7a24dc49b22094f262ed864ca78f15dc26948df893e237a625cca10672312a00bc46b002d4f0e26e8220a78311c41f753bf8aea13529d7c041275d4ef601883c0a77700f405253b7821e0512097c72f025d4ed60c787bea7670dec1e053b1a7920aa29d7c23900fd4eb641e83f0a757137429045938802164a9d3c03d0101315634f869d18a94e8e00f93a2a74b0acc1904fb1812e02547d853a3806a0f028d0d0df05ba44ca713c1051c4d0a660d791a083db07b414c8228a743044c6f68150a73f035c8d74dd9a16206840c04c8d823632326d2cdcf1b4a146c6ec40c788ea0df4063539d82924e6e15e830900be0b429ccc585133d418623685ae85cb01ac03682e482af06b40ab408381f2418404150598a2a41628c6c4970a2246329cbc13b24414e5634d865f0dc14e4e23b8438a7231a3c3418502a71f276428d89d2a4e30af4938538999ca0ce46435387a2ee13329c1c46f0c9521563ae8854a6fb129c2825369861248829aec3091c15452654f91489bb7018c5c348ab850e22aa6c5cddb0cb2362a383c19f013a041c383535582e6059246ac09f013609e446a534f807e043407b815f1d7e02029a6c46920994cfe231837107a94ce62008b36a66304340c5815e9c0f0fec2238e0683eb097412c81f50c9539862d581911cc14b5e08d8e348e5b00fc39652cd883a04142dd9332a4e704042378453016e4966011843891a3175432647bb8fae1eea112c8d10449495e2b58724a45f108c325493f801e24fa096c5cb0259486615982e0a3f7224c8f3c585111547863c7831ea36f472c0f04e578ad2146c72b516980ee01d488fd0df09c24392883c07500e61a3433f8302a1fb3d743038f76a17f03e407b8358a16b0ac433d421f85660cbc17040cf83b2033c10f509d81664c2281bc65324ad2bfe81b8afe92b7194c4ad482981e620a2706c35d1c1941ee0898e30a08b479401d4195831606523f7c0950fdd0036035800c84430634784400580fe001411050318d2a4112806c159027606027fac5670df93f8e03091ef027d3f6e029808a9f8f01841df4f6583f217d278dcf1b1a86147c6d04f3f8b06484a055c0ab05013cf632686f90c3d3c1e04d80a108bd3bf60a68505225e140a778c14d06053ba699e934c9dc70bc434849518aca15b44a84895912a147c4404ed98d1a19fc1804ebfa53e1c2a753c1c91c7536460d8834698ef11bc24940c59b2231da014c029228e0312747c3bb26713a16046824a9cd739dc0d181a90305371e06b8ed89b1f41ec6c78dc69c3b068c0bf4dbfa1b608d47b94ceb82b600ea671c5d92061306e10c8d0497d7331c2cf49478d6a48624a1c20f26a9031631080c486b7061c0c1813119d5083615e8ec8818b2fac285835b018a04ec74284cf0d0e3b846df8947001e250c28a893e818b2fac06284871a7a2fac1ad820d005233ec418882f10721e3c3cd8e8719c503165f58029018a34f477086cb0d1247ec821808d1bee00ea062cbeb0052387477086cb0d12002c8fd904325b2023460d803b0c0a10a464286410c7e03147b24e1d97d6083470e4ce399c606d49b58d8299c7060c0ac934123264b6467182451d2d387667d87db0d264d048c9832b1d7619745194dd5848a09ca67ad2d70a22147467a4beb97d6121c6ea8beb041a00a47709043183600ec45880891bef160406284289baf410c01d4c1b9dc21a142ff8c1b1dc137569738bea9b9b158c79f4beb97d608341ad8029027606140c3819f201a18846dfc35b027638846df8dbb0052061c0c2820d1b9936fe269868b1b7d37360cf83bb2672081c9aa919522ee4c4408d83110a863f1435a83eb0b3e14226dfcdbb09a617fc25191949b770ea425084d29aaf197432b8cc49a57197432b8d069a2f1ac47834ceb813a00e2673c1a31162074a336c66d22a5337e79e825899a70614623c1871873067c91d4c1ba48619ca5f5c35b17d61b6436d935c97d70d6c5f58c198d121b625f5c35b0a8a0b544be9040970f02846eb4b7796ee43f47f18269217d2dde5bb826504d63f6a5bbcfc704ce42d2497c33506662eaa451c333064119ce2c0803b2016151a2d0c4730b4119b68ae86df22bd0d6e2bb85730ce608343368cfb036a34f441888390f364d048c9835b171a147c5b94673914619b42b985790ce645a43f948a38c4215842bb85730af2228c821866d0d8220dc3cc81b50a8a3732451c5790ae617548b488a3040e2dda451c5d51cfa36ac2ff475b80ae0232336cc1b041a15cc2bc85770ac219b467d8621183234f2336cc1b0cda19ce2bb85730af215843ad466d8c4219b42b98579183617e410685770ac21b5c0148beb0ce615145c346738e021bd4360882f0fce1f5c4978dbb024e05fc04e815911460af49b28ee31a2e19ca451c7010dea4c6462388a3067246dc2ac8c9c97d7))) (q (q (ReplayFast.packedGroup 6 0x37de94e8df6a74f03c49d3534d89b24d32a3ec17728f9532e20e897ca7d31b2c6704fb181263ec29e7c49f279d4bce08093e8a2770af489d52dd8ca64b72465c6971195201608588049e5f19647975295a52a298a8fbc56923ed0a9603682a491470c9c45152d38d6a4bca520ca4125a5499e2d292668ab315942ac54c986ea0dfc2694d4d88e252ba6a3cd470b0a353278ccf191e11531e07f8e44a98b100446445b381fe16ca90dc05f2435530e07981bca76f064c9db53bb84ce4eeaa60c05d06ee11541e0538183523b4a44bc681112d04ce09c81330e814a9614e822ea2db0dd49524f35a70217d274cc56b072e146c74c47f98d261bf48b887b30cde255a3fbc51f20521fdc3fc880126da3cd44ab475f8ebe45b2a5fc78705c11aa635483d30b96086430647318d4e1cc2a5ec57711bd52ee34e851b0ad247e20fbc22703ed52e633b82e0a04715b481154b787c21ac424f84fe9d771a4c75d449d8ae612728a2d1451d5d472e34a85cb0cb2472c4ab536ba70a4daa437c5d110dd4ed60c893b49a7f1a5434b8d3ea96b2e7c34854b38bb6177c13054b184164992901c62f0051290690185171481480e5118511144939ce7399203148948d604b9234a95f17143f953ff80c24ffa8a2d1450b8d41962e99064a95b141408992d0a9570c04181829d245952a61858e0aa94f0c3c16786830d91529634394a389821b62a50c68f0942128c8ca943909860b52a4fc5cb28d14d9615e9364a417482c170549d8566209aa4dc7bd0c155266187896292a3172432645a98666419c36087bf107216a44a854978a2a40b2a4ac33326a5524e2bb8186a92313ac646548f859a0c0a96ac65325a9522628f858720912afe55f8a97064e2a5255fc32b06522afaa2fc47728bd313603b8c4c9db7119c76d4b75a9122dd45c0548d9c320fa2788c021006604fa6fdc0d71bf52dd67889489071e2dd2a45c0611bc152263f48f10a90f03fc05d53ed88d216ac26c83d527da1482061c7b10e160f540618080a90b1024464533587f6398499a94368e5b0434396471d88ca1c72a41c05f00b60612a40c069046e0a1c9584f3b82323cea2cac59508e214029f7c73127de182a956c2bd041a4ab2977ce6725dd51fe02c8fc2a8fb03fca3dc059016d514ea298ea105a951e69a493750d21310e6968c42a8ef197432c8c0ea8eb00dc10d825ea8e7146c8b854718066007c108546f80aa0232a36c6590ca635e2a35d34905a951a61cb81e0876f0edc0e0539ba7364d72a33c20928cb04dc16a5463857a0b3c7468209029a00e2a30c30906c1517e1bb8edea7cb0c9c5635287a7ca292277cc0a108ee3be26d8cdb10b0a370a737ce6f14d629342868a589cdf39bc9438a449cdf146c737545d946628dc28d8a3ea8b7039c11554599f2e3e6436f8f84a88701d4a215457871241a2a2ac49f27ad514e1d483bb0996328aa28c3ab277d49be329926ea89f0914159833906520c7aa26c335222d512e341868102764f1ca24c2d51ecb0e247b251278aee449aa23c625005145061959030a27f082409e82d49b47450489f8da2a88b15dc05883b708bd50f6346867f05fd4d5608a9354a65b03eca1e51b5a65a0cd419c89f69c3b06a470e4ea988a63aa4011843e9db70db476d45bd8b7a46d2a21c1e51d95510628a851b1a1150fe1ba83e89c8f11cc723522da45a08aaa1ec28b25d950ee20483c71c2a0e0432554398baa17fa781c1911e0546d623b91b48c3b186c30e8690a1131024470506d858641b484443d788d6181c1eb543781ee02029bdc29126f5003600683d4a86b0414047543383e609829d7c0f9275d50c630c822aa33f15bc26942a588ce0a928c9d193233d50be0c782890f511bee1be86fa9d970de4765542d835e054a6f8c2911be150ae2279090a327008c40e4b5d96ba142269ecd3d1d4b3a948c994298a3e2912a13c2cf2442509602f813ea847276ca10c65d1471507e32c89d09a1f349c28d8d0ea83b343c1998cce9897312c6248339193d312e19a8333186930de6258335066630daa0dc4ed09ca1a42497c92f175a0ce45de54198b961832a0bd38f13c1505699e8e8ca827053ca08c6b50a05503e5ad800d281b00541ea540b8b861fca996d32d13c95026080845b266525960248964a63b1a3416482c7057e0b041c38065007147fe11583069d6712d41fa8a2295830cd498e4a99864e2b024a0c32b15312316759881a9183160c4a048b5893e41921add17923fe45d2012c025013600c400e802f0ac20d6c46085670ac622d424388c4876b15d41da8f06a80f0ebc46f54058136027c13f49618a66207a4a8c79b26d5252e4a889610ace252a710c09b013a05fc06d80d103a615cc710540381ba036c1a35401893e149c28253ff89920f0a9fec683059d1f262ba83b50f9239fa834d06912b54fee583856916394fe656385631591377e04f80a11bbd3b0e1dd8ec2a6df0e5c4ad47cba6de1f2a9fbc1030111461e8c385f0a7eb042c0cd8144a7e7147c5c641478216051a9f8c60d05be4fbe3828810a7db1f1c3f0426d84da4cfa24ec1c90b8d006624e8018a7d74c2c7a353e988b239129f3d30b014d06660cc8f08a4a3194c92853e58a36299a9f1c6b3060d182e353860aa7c345d4120827aa5f74bec96841ef853a492c11481ef059d4f7e0fe917ea7bb) (ReplayFast.packedGroup 6 0x25160008e54928300048ca40ed800203b201cc001007124fe0009176920f0e5c51048f392822b4a46ed1e1105d236e194917091830c9c56948a58ada2b920abc2ef02ad226e74f867122e122162b68397004e19bc338888503c1225e8118e749127360c65b488f884638f2445c0b3213a06142119094910f176c79e487d8aca2ba243bd21f247a48222f4d49d0bd2206a13fc0b304fd164634f93628b1f02f4479805b2871161e6a28d391ab10b9e348828f80020a3a03ac39719e500ae1d2878a8037000409b934a801f044c0a94001800200ac187802b003601d4007886b127d003e00782e6860b3d7c3038f8885cf00ac1828893118201d601590ab003600ac17380750a724e7c015896323f501d601589630c5601d446e90e2803721f400d889300561614182401b805614e400d42e78b0e142c01583050afa0b9c8fd4587800200ac187850b003700ac364868305a2161c2b7801a802f0a5400b40e58ade1502070c6591fe900ae015887c80e715f424e402b914a00ac24688930d3a145426b85870ac21642015c8a50056123403980e501c2222c2cf82e70a16163a039c48d22b500ae000802b00ea01cc1848897220e25fc44588a500e60004184807505fa0cb42469059112521c624b949c85f30be416a486d8276397434793c690c304ec72e868f099d216e8668f97046a43da2c8d1e723f1163e4388e6310d90cde36f82e0842f0acc10b833705c10d061a082d48b0f00ac36c452d8d364d8a1acc13f05a90d260bc836686831a3c40f4077860e1a3c282400190fa18c4000887d00ee01d44528311106220b48bd8349244a15f41a0888b0d6a0b9c907852d0c3e224c44794eb11350d2643b833310e10d064528831105a45ec912858b111d0be634784d28033152c00c425b827634720dbc2331ec5038e3478e5c81a70c9c75d407181660a02033c0bf0101009e32c8e98800719642e591b6800321f42468001110e21f400185292332096a001c0e101a6074c4498001110e009c45288771116525c41780030f1e21b44308577027606040ac936110e1000601388a510fa21dc03a80730002019c19682fd066a21b2033c89301c6222c288902d10721e6c416917b00e2216c03a807300ce06dc91287011d7216442c790bf108a0a5479c41b78afa1efa071c52d11b501c6288902d10721e6c1ab832710e10006000800380e601d417e832d220e225c015897f20b2222a000c0010682146c2d2887701c2034c03b807500e601c442d81d310da411c84d908d1e921a7c8bc82dd1cae20e4234819b0f36000c1ac40018682146c43b81b9036e21b434f9179105e20b43eb917b0f060004438832705f22512000c86d0ad221f41f9887701c6038403b8071097219e41a48e2d1e6e161c19a91f31ee60a5400091328683146c2d284ab004e038c070807309ae21b429f906b0682241a4a2c6bb105a45ec4a24f39a2d2413a75cc07700e601c479c84e11eed251603a80730f7e38b419682fd10d922b609d88ad278d241e483807700ea468416e84dd21c5241e039890720c6137489b48dba46e0b9a013d0ab10ee038c07086310692009c3138335001e01d44a28eb911b5241e03b807500e641ba013c631120d006e015802700363b8409f506fa34241ba9b3d3671f39406e80485cb20354e7e29c8304a3d301848f4511586522aaa715c0631c553b0614d94329a3b15dc26a4915865e2452584cb0f0b162c2268ac63f222933d604e8ec08a1f4e7ca37401199ea34742878d14801b503c008800c9f77024c04c8fbaaa031ad428290d90d0e1a3c4a3539f83ca18a49cf54ff8d2a1a5c6d454d98ade1352774d17709a5251e4a38ee8873b12d4026839c87070e0c1064af18d165362465caef15f62bc442788caa73f01549cf822aa9fb117472254fb8ad62a2275fd3311d7e01faa7cc5e304ae19329b1c69326c5136e26d93b69a6b34d46b183931b09005e0788016a9bf537c8dc54f78ada2b9aa7acb070ada2bea771d33d1dc553ce942817ea9e348841a1407f807e03dc03f54efa1e228c27ebc09701263f5aa76c1ab08ee48ec01a8ef4a3e347c46c4865d184147c632d865917f51eee28791f10f760ff24abc5cb12ad4f5e9eb868b1cfd47de2c191f6a9d71a842c186e4a417482c1ab54e984820c8a700c32f1c024bfa928c69524a1539e5588659157153964cd8659134931266248659187d538e1ba912ea77b4cf401c85e313091fe632c87f8a74b00749de503d86664e12381c703207921062c194d085f30cbc15991791cca463c41788390322042c110878f0f364a848ba93a506aa1d3c04b8285108203ec17c84a8a827165ca09538586ae4e1441854e1829a0492a6fd12f21b15376a6e874ea82b141c5cf8504a4d3037499e9268904b018c2fe88248f3b0cd43ce4161a82a0582a6ed2a1276d505619994dca4d31ad49349414a9bb0ce4557497181e225c2a6dc49f1d5d1676308859ca9b304943a054d78d1a52aa0b1c0f502c55356346861ea6d74dac36054d38c921a42174c2e90685534619987bea8671a0c344868f28650486090816aa99f0ce49a954cd8672484aa61c18b2985408e32c902290df1a84437534f83164d3a99ac043266940f62b4903c9c430c3c7104dd58cae375224dc567093535362038d4ca42f09dc90b54098b6e5022953c575254d)) (q (ReplayFast.packedGroup 6 0x329aa6dc5970bd152ee0808fe0a94337dc1b24d498eee35241f294aca92f2c442b38af4a8f30a8c93f546b967e1b8aa31c32914f1515e193832b1795514e1a18c4b226d5106122835a948f14745234c838aca320a933c4d1000230362b78542897f17ec25f4bfda4ce2ff42b28c0ca8274c3409f540f894e3bf28a2c3a922894f3e49f84cca79b036405a52ada55a35fc2b68d9ea77b15b4541531d8bae4c728a2c5d3077645129cfc49f0a4e504a9c3cdf7007535ae28d85111ad54e06891864ca6d706c491c5365999214546665359a88234642888d0c9dfb1ad477e44bf897e1a429a5cfe104f94d2635a849f22b54cf64a085d71ca94c762ec8ca6a623175ca6f52ef891611f407651fda3fa4c3262dcc5b14a54ad61958aa4a56715b457b4bdd97ba0ca464f52af8ac615a46cb52ad8ad215ac6b14ca197be0ca465052838a2a2952934d2b514c935661d08d58a47b196492b4dc1806e008c1084db79b6e370291bc56d1b39487683d82fca43700dc12c436383860d8a907c1f50c9d46f69ce876f8ede0c0a8cac5690ada2dfa8bbc56715f9430e06a90c2a27744fc89d515b8d221b5c2675145927e313a247c47f091e03b287fc29b296542566c691bca0df018416a500d84120b54775c05905012f261958bc88edf0af4177876f02a53a7628b89ba994f04f46534d838aee1a2c09984ce99b715942b48cda9aa73fd457e4d49a79e35226a8d3cd099d1fbe34c85630fdd353e9e785271a930f04a6d4c5985fe31641814d4788e252326a1c58b22f933e6184939699ef1614a5d4cb58d9641ba658d4271e2232be0a69094994f04d401c4c5d85464d4262dc511148d316619f815298af15ac2b48d6098a7044c1814c51894a3ce25f2c58317c92efe8ad8ae8914b2294a7b8d3096e702bc1e04ae786563aea4b3ca3100e701cc4cc45e9893e15bc2f447bf8a4e536a2f4c7770a4e451224ec4990bd10a1632c8eba80e70a14039849d0f7e28a42bb850b1dd643fa3dfc5771d0e2b9c3df8967177e0ce4360882d22f63cfc41785771d0e1a643498b731aa12efe3608699105e1a4c6aa8b738b9a527424a85770276515c26947bf8f7e2b9e62c869918ae45dc3f7c58323f112760398d3d00e6127457387ee92cf0ce4360882d22f6259a573c3390d8220b48bd8a291e7e289a4b3cd531e7e353a3f7c28500e612743dfc7bf06ca0cb43f748938af23a1a3f7ccaf0d8220b48bd8f3f19591efe65786c1106e1e640da8e9d195912760398285093a0cb41b281b50f7d1fa619490308f7f317436088370f32316474e8c56893b317462c87bf0b06315a039c28500e6279c3f4849d0a16121c4b347e98392224a24ec6c1105a1e0c417869f0f7e1c042be846d093a121c4fc82b305c20acc240878f0ae63a1c0e4813b0302056c71389b502b2486410a9359064a37c431f86051c3d01ce14287ef15ce0ce43f4850b00e51fa6515833905661a7c73186c10afa20bc416849d090e20043c183bd05c215cc7438e270fd22dcc5df8d428fd315cc74387e9112e34dc5dfd17f0466160477047e98fd2163436c4ae7839232c44498ca91b0607242b986c1105e1eb43eb8487194e19641cb856d089a4acc25e47ef850a072462d87ef11270cb41b247ef8d32314c5738897090e3142142c9e70fde27e41428a0d177e224a659cd470b06162c6a44bbf8a1615dc77594ee91270acc2bb917926d620bc0da878f201a228a142c9e713f247a43f78893141a0a14285813b2156207a449d1950d124b223f7c9e723d2224c3f78cb3177e34f41424cb3864e2efe67d8cf91cc6160c67b47ef86862efa142c2b322f2398c975936b231e20bc41c846d0f1e1e6c88288a326a20a143f74bbf8ae61b6474390190075224e1a191e913ce32c45df8893195e1efc2c18cac977f15cc34f8e87196a194c6598bbf203a2d3a659ccb50db219f4342803b07b6108c8f290511966187c9bc850f04f547ee0598579030543d62c190f48fdf03ec3f750bfa156133a623cc47016642fa6c1c50b00e6360a573c50b018a01ce039903a911715e4445487d90fa2b9a8f4cac1187a2b0419c8c92a3cf07cc12f51e18d2a471a8dbce190fc54686031893ea333158474351959c3e23028bbcc590ac6315a8b4c49f1e71456e2b38ae49533134c17c84a309420824101803891832a644608c92a17f15dc26784a319a5311e2bb84cf09aa128c25083c1217e0174623511989a6446468e513b840624fa88cc49f0a85259e2bb813b10c2347440f806312cd42fe8f483c0a16342fc8585107a68e0c626eccc8d1bb142ae09d90aaa17f06a488c50ab8d1e4a0a84dcf1105a93ba60fc8eb6800300047744cf5800233d284ac0012a012bc60008af0928f00044a3506f80024ef2835c00124353b8e0008ee2a0c70004934504780025282099c00102653e2600093809eef0004a354f4980024bba77cc0011df13cf600094629e77000479d474180021d0279cc001255d3b4e00094529d970004a3c4eb980024ab274fc00124393a660008eca9bb700046ed4c4f8002313a733c0011ccd3a3e000931c9ceb00049c3470780021c1a5c3c001170d395e000913a928700044a14e5580024d926acc0012621351600093489a730004747447b800211ea651c001194533ce000933c874700041d14929800224a265bc0011da5) (ReplayFast.packedGroup 6 0x51044008073259e27ea2d6c65304920064088869f252e2afc2c893f922f220e43cd882d0f061a7c197821f06aa08cc4c744af83fa2f02124c11100321a7c35d882f100245fc54b81fd14fd044600c86530d3e1ae4188824922f24a5c41781f90f1e499416793e10d120444140947b23064fe41b7cbd70b21092600c86530d3e1ae418886bb105e20048bf81f924ca0b3c344828100b237cc758907317ae4d8a088c0d7286609ea00cc6530d3e1ae41888b6722f241a494b882d071207e445692c30d1e1a2415886830d1a0b04aa3801923060dbc7a682490d3e41a41c488ad252e07e43298bd5022216444a592072a1d0dbe8bc882d105e1e3c34f92970ca621c42c884af13a648540fe8b5280331ae434f8b67252e07e496186890d061a3caa391e720d245e441786930b9a0ac4413836f24ca049c1888389115a1f5c41686531b42135c00c84af1f3a3b942c88327178d00668bc882f102a394c34f9069252e013c2e6865317aa16442d680191999092644b84af049216426d0c6530d720c4429f8871220236842c855478d721a7c94b81f925861a24932952f8502426e0be86d896cf1a7c35c83110d7654bc41788010f1e1f5c8bf81f924ca049c8bf81f9264e426c7ce8b66aa5f1ae4188869f2a5e173432986bb105e200440a917f12b607e41c492c304fe1a247708a17141e009c508552faa5e4c9a76ecedd1dc1551675886870496134c720897ca3fb47f409f51778caa2f4a172c68325f50926193832b178104468bc882f0f1e45dc601921519a100668bc882d0f0620bc3c7869f0d260acc9b0835b0492527417281110031550e34192fb07be3512aa0c9db242a28126a4c6b1093e149c6a4489b871e226aa9fc1f9071209faa9ec327155939fe1958a928f9339fc1da87c8979f355c5e747c9a63a1f224a1c8fd128617fc346913e9c0f03c47034e578d0e395a1dbc68f076d4c462e9931080e71ae403948858a36221248ac69b12294eee07893ba978b2f1491bcf53246d54667a99518a9b74e7ca6d4d379ea634daa7fc6cb230521862bb88609f7702547dd54818d2653fa953c4a1254d51ce34a86fca7df1a9c9f752b180d24ac2747c68f1d1d033e03680cea85f03e4a4045698ad251caa13c2bd284d381e0248e069caf1a2c72b4805807e20129d8c0fb285d411e07c93b0915708dc4554f499bbe411a4a1cfb31e91191e4a1950e84ff09fc323909c871b0e342e785eca4df01846f94a9d958a0ca454e4aa995520ca456750b586560c9c4e54d39942214745064bd59a722f541948c969a730cac1938bc2985f0c9c617895b140930be1938a0897af265c1938994978b3d4c69c4871985e1aec416882f184e2afc369869320d24a5c2e6838903f221b45e288710652325c85a8c9890e31a4c4e98bd710e22ef25e2cabf185e41a41c4929703f221b42e686bb105a20bc369869306560c9c4e98bc5216b125c85a926ea1770cac4c84ae195c20cac5544c2f8d3a1a7c85d8327185d54e6a9c8ad4aa772b841938aceaa730c9c56155298d621a34a948d4486431a3c1648320aa6f0e4c1c88a32aa6b1ac41f0849f0a524b42a99c69106f2130c7e355319896196c4974f6592c23902012c0d101b6074c012467b9eca22b2257c6930b9a3bcc257867aaa5f07e494b552d9ea654ae43695171cb954a61f2861ea53307e41669298a8bf00ec6e2d1e528be14222a5c68f06434a9c1db431f8d261aec417878f104e0c8418f854b048a2ed21dbc2bf194e0edc6a24da197fa36846e2824519b536866d082452a4f332c2b18ccca12736546ce4da1a126368258acb150ace2be24b0c3b10742329c49f8960a88351044c85523899a548c26a552587c21ac424f94ad1d15548e2508ca6a8c7518c53e488b8712222aa80cacb06522a92a2bd457159552de4ed83291409515e1938adca56f4adc5324d7d8aee35f28cad195171a15ac5bc542587562a62959c3af246f04ec43693c7041e54028bbc65f25d5453629494b6a07f4acc5814b05960a15b457c48cb8da6213c8bb88ca9daf14a47454db98762017c26a4db786223b5a6d7cdaf1b6d32868da9136979b328419583271799100e28184030a11320e6418c7097bb515c5ee4c6998d245c2647d425160131a6338869f0d364534634903f191d31f634d8c7c9b6336c42c18db89afb04ec9484c5798ae48dc6be52b5a56a2b72a90caa706522b32a8fca7f065629e2639cc890a3631ca1acc037006a008c1088358aa3b15dca8a551b86523272a8cc13b115a0b44a8bc3b107423512a8ac6b107c214a424f94ad2521324664889e4aa270ca44e65511806a129496852fb8d1e4beaa87c2cf05ae04dc6a2550d80360b52a85c01b1a8a0b420d6c1b1035a1402a84c1c306c9309e613832b064e2eaa613cc2706522eb256bcad70ada2b522d6c6d30b5953eea7d8a82a84b15b457a509ba1362f52648ca1d139a513c4fb4bb999222edc3298bb89923195c32d8c90a137325ca278d12a0bf0b3c84d82d09643417c590509ba8e250926d3c2bf213530166028c010cae369aa83cab30ada2ac29ded3bd150931f634e869f18f954162b3856b1b854d2e9a5827aaa0751bc12540ff81fe09f2a80c207127d53de1dd83a9007134de2bb813b1b76218426784a312812f8e69b8be30caa2fa269bc6570cba34daa6fc3a9057e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26741c7899a8efb38dc11b82a9a1de0fdc87941cf81ae039c0e7400581f20a1c154877d26564d0c002476f857a1acc17f833f057a1acc3b750ab8c2a424e70c91cf291941a630a8e18a0b7376c1bb8207078540967b58f990c7e3e527fbcdf706c13e96030806305ad3dee0218ff6863b0c2418e4f7992fa51bc3ad82f8842f13241d282168a2729ac2898a5899470c2418e8ca29eef25f4a3782d69ecf25f4a37875b1dd70b5434784d09dcb4d7415e833f23793b7665382d08ecb1d9489e495d87263e944ae4ea581d64c7a744c2cf05a2017c0ea4e7f8c360c0a65fc2cd197d1d967bd83f7228508fe3b2823e9ca742cc105926f05ad39061cb84ba8f770f4c3dd4e2baa0a35dc2b18d7e961f15ac2b38b0e97571b4c5d58aee95432a6c2b38aa095b32b0c2b38ac695ab2b6456a4df39d921d046274dbb9a060e5c6864db783f217c26cacab10ace2ad26add53d155d354e73f8aae986730b46198c35110a30aa666c53b21c532fe103800099531af49b69472893b1f5c24e4c91a8922a6225dc8010fae17b433a84ba9907144444b4c278ad62f6e28a85852091222e7ce881b024e222a5e4c7611eb92ee62e68ef32a7e45fa5d5c6551aa501d61c8807495b3159c56c424d849a0c9c5e448cb8d9e232a54bd0931b2a4afa50ecccd112e32fa4f5c655178126be6dd82f90776328a28bcca90a2e3322497cd5f0a2a356a44fcf791efe18fc7b346258ec20a022c8d3b520b512ce40f84ad8d0e3ac2212c2031eed0dbea3f8280849b546c5ed4217876e0b42088c38910d900660888019042e292c96c851b091a29a210bc1110032142c35c82171351044600c8111049a10944f789eb0a3a0dba212c1111326044400c824d13d6279434c85cd0ca63bcc35e92dd23120e241cb882f065607e44f4881504fe27221b7c62f13cd093608880190a1609344c941958ca63aea088c19502221a7c00c836f0d7a20bc41688390f1e45ec3cd8425095a48548da9117136112b696d8f370cbe18944ee4425803204441b7869f0d7a20bc4008425095a0cac32b8591096615944ad8a5c895b276c85a92dc884b04440ca836f0d3e1af4417878f13a648544fe436f822220c4417878f19210656088869f0032142c349819506de12b485d86bd26da1094a2a867b0edb195c32a89d0884b109434f86bd26da42ec2858693075e264432b85910ac213347448119094219ec1da894127ad12b64cb836f832a00642858d36832b044434f80190a16065435e882f10021e3c1b7849f095a1db43c5838912b655023b6d0bb0d3e2fd43b644ad8a1648421b7c019095a109400c8111095a2afc34f876b0a16264432b836f0edb1af49b686930cf726847fa899a895b0064285824d8d72085a0cac111139a286495489b282231ae41268195062204420cac195049a006434f86bd105e1a4c4d2899d0b9a3bcc256949d13290926508851b142d065600c850b0d72092433d8249049a1a7c35e882f100206543df838912b626920cac24d00320654212436fa30a48c20cac249049a1a7c35c81951349092635c824904163ecc4a183a9077635149614249849a00643b582491346147c4cc42499bde09244d1899b0ad60dba3b5c9a30a2a267a33dc20b1f660d044a194df2585065632985cd032a462415892c6884b267c28b89988493194c124424d849a1ae477091b5068636da126c24d0d3e1af441788150d72006428582171d4a39bc21292690ca617347799189071207e413f945d072e29142b58591064e27f2212cfb30416499421292c2849b093400c4425826e550a126c6b90a16085c69c8a110d3e20c44178815049a18bc50c424d8ca617347799189072e0e240fc827f141d085e2bb813b217d065635e882f0d261734779882707122a5a00cc01913e6006434f86bb10721e6c50e89c5032a277c88b832f1411065600c8a1d138a26a4131889f0d3e1aec41c879b105a1e0c41787e70f1e282419382b3065e4d84997821f06b6085c1718355032a0854120824d021e0a9c3b5876d076648d495087450e6e28f40a2815f037a10948b745ad96ce16b218fc67b264d006600c8993003226bc4f2892f0d720c4418f492f8032264c00c86b9062224bc90189ee925f1b0441788151002194c2e68fad12b607e41c4932704fe27ac81189e8863f1ae418f920317710c7e35c92030b5a0c7c19591e31906419a18fcbb70b9a3eb40fc8c2717560b3c833892f05621a6418f4da1890a00a2626d46f12fa4992617c6830a8a4bea5b3c8ad1ea60ea43234a97892a390220cc08f0ec225f4922401988322a5c35c83110032044434f86bb10721e6c4c7944d13212a5e00c84190d3e1aec41a875d14fe21bc3108ade90df086443741119f66082ca5890b3059e537c088494b8752351220cc0190d7200a431780188493195451c4111a4ca3bac6f940198032269400c811104921a7c35d882f0f1e5502124c6b90622106476e82491dc1106600c811108321ae4188945308361512438c237221d106634f86b90d7620e43cd882d0f0620bc40083110aee3d4c993813b259222b485582030412133ca7882b105820e2420c8c4d170e312c6178f7322660b848c78355226a0d5c812803f08c6063404c942e8b5b4c9c09d8e2b11590926344824b08424b0a088ca19003316b42468487003204441249179105e) (q (ReplayFast.packedGroup 6 0x1b642c081ed267615322ecc5130ade3a1c36c8673090e4242256c15d02ae12b426482d50d123d22256c15d0a6a055c31b84ad004200dc8948ca2895b05740ab88fd0a6a0c74a7b86370db214d4187863302ae18dc6fa815d061215bc26582d50d061a342c98317998e187c134d1431651057629a830f02ae057428584ad0a2505760ab853502ba008401b8ca3061e0c241348543098e121c743831705021b6421f947b249a00ea18bc1570a6a05740108037194609a42638e87061e150c24386d9087e19ca134c15d05f2008431b82691f860a0217cc5d90bfd09a60ae802102ae18dc29a803719460afc18794a30c66177c01086371bea02f41a68eaf0d22166430b8615055d057629a831d061e055c772815d0a163abc289415d8a6a0c3c0ab831d1dca057414082690a8615bc2438e8705f251f460a426989a2219c266415d8a6a0c3c0ab831d1aaa18cc77288fd069a05742a184d10f1618dc09e82c9017a42ac3a086910b32185c157415d8a6a0c3c0ab831d1aaa23f4184856f1d0e0be409e8ca7090e02f40ae8eb10a8e1634214825f0aaa09a45fd83911841057634c83690ade3a1c0aa8bf5017a3ac441e896907e2151c2c68429087a097c087804f00d6155413481db15421bc48b88743062e05726aac5ff0d1a175c6aa4f7796ee3ddc7c58f6b204a3e5478b93d51eb53dde71b82392196277a7a4c42b02ad3b9634784a11aab329c16a4c19927e499a29acf7702ae14d43658eb12235200e0f688d08edf3d24763453582ae43c429a82cf0ade306229ac8030a6a021c0ab90f10ede018c6aa84872545316660c82d0895b12b4757476fa1e2055c2b795448a6b43c44018535090e17f4951453582ae4da409a82bd21e215bc29a86d90c4219f489e8c588a6b43c440181570a6a3abc3408ee528c114d60ab90f10a6a200c9ce876f0c6544f69238360a253132c36c50f1a1e20b3c0ab8689223543c687881570a86144c31b911b9bea331c8a18366a1e3200c31694710c4e055c2dc8361039e476c71887f3248e4c3c6fa45138a2653ba6aac20707523b72401c8031aa93a7674e89c69dbb351476e480384060d9c1b088030396301c243934a9007068c4014513a1e2144a3b2d1290ec944467b083f51ebd055e0ab901fa8de023c9ae80d701aa040c8e9415782ae407c88d9110a03f407c6d38367061e1504520935d1652444e0db898ea03f055c80f911322370c3c74386cb020e46b462a8c771cfa18ca889d01f02ae44463659178a03f055c1b3830f059a0d9494983091d0e0d347a081e7203e082c386501f9e8229042a086331c7a11441de8e4d21653d069e488d10c65315663b8e3c97d3193432780a1051d16e6187836682af16e40ab87610502369c7bb830f0a82290412f911082af055c62a85b91b4e4d7412f8be9294e290431b8f41036e290431b89ad16ee3c9ca434f418452039c8a14be9a236055a594cecf06c906de80f8f71036e3d6a152cb3b165e463459641579e8216e49ae8da706ca3b3c1b38157061e150452086370db2315412f913d0bfe0a9434685d705aa444c4338b7716522fa480f9024a27b4bcc88842a58c424f042a08a410c6e1b649ae834d0bfe0aa434685d705aa219c5bb82a5139208644d64f4186ce0c3c2a08a410c6e31542dc8da704be3d0484480231f8644465bb89909e830d9c18786330b724d746d383651d9e3d0434194d49e830d9c18785b926ba259c62a8da704be18cc30083651d9e055c2a08a410c6e1b641a682d506b2219c1528ec180c20f0a72cd463151e2cd496a8b2c98ab16e41408c551aaa0c3c2a08a410c6e1b648a191ad1e81355613d83611d820b3a62ac5b91b4e30522dcd46f0b71295e5208a311456288c5108c55112d16e652b91bd06ba0b1c184913d230a44445208637069a1b640839143235a15842dc80e7198e492463b8e591e4e115c90393c1055e28c46598c5523f2459c8b5910d0c7e3552157c2a924020abc7cb5207a22229041a6862128b20d644b39089055e0aa28deca57227a46148888a410c6e45e68bc8360a2230c3c8885185a27a295c1018209230a290431b86d9235a2d240e7918f84c209f28c2d13d14ae0c3c36483610cfa45e60d19143a35a200a89eca572237171429e4f2f9456288c5108f2f144d444631686c90d06417a7a0c45b198d38be4da8a2d146227e490c89e694af0d9485c8367061e1504520929302ae446c8f59369069a295c011806300b6083c31989670c020a9631b86d911c2444415482af1e9e3dc47a08f6b1f323e540c682a494af42e41b3830f0a8229041b2929302ae446c52b8637069a3f0c4cc913d0c424f0415482af1e9e3dc47c58f411e5a38bc026818d0216495289ec367061e150452086371f861b6485c82c706ca4a4c88d8a5723d60d34108835903ae238488882a9055e3d3c7b88f171ed640944058f2ca2370d9431b82030412301c13e8fc39e4e3f0a63bc45118ed43e622b83bca0d34f047bdd06921110abe71b8287055e00f47bd4d1580be07a4348906b0bae084252bc5fd14ad227e68a8237113d345687c8d152235444e36c911188a210fa154c2a91ec524a6494827d1e4e4d2a157c0f9046e0aba7b6d11322220fdc7b6513598fa45c2880ca4b14de29847978a3c94af295c1e150f3a4960d8285fc035004604fa859c33b1332) (ReplayFast.packedGroup 6 0xd6668b8c5100710c8636586330d6238f42ed938329690c661e38e7c862f3a2c114c50b03c907d608583d083cb268c4d5816f8fde26820aec6cb0bb622d2067c157019e05740b794ff23061f24343867d0d0a1a246d385ff05aa0ee409f81131b8a00ec603820082df0574067816f02ae07d42938fe30bfe1a1478e416f82ba033c18e830902ae18840b785ff03ca3f8c16a8683234a4bea0f2c62129b617a42158eb107520c64897867d280105760678487019e07940ae81f585aa1a2478e415d83ca033c2e280cf03ca07d4184815d1b4e0b241b28ea5182a0d6421d86731e3907d63658f1c83cb0c240ab81e505aa1a0c97d82c10d1205741de8da7019e0c7418786330c320f94a94806503ea07160e2914283eb0d9493693910b2e4e4c1a58e3d01ae305405d40419f1644948648041221507960ae83bd061e0c240ab86330d620794343858d0a8e1604a568b75046618642a641e5861e033c0ae8da7061207d476781e5108e06da0fad1ad06c907960ae80cf0db215840ab830f0c661ac46d3835d271a1654a0a8e3d182a2fd4a318ebb152105760678487019e055c184830f1a9218ca067c30f02ba033c3e485451a7a18dc36c830f0f92151418481570c4205bc22b85fe82df1a2c346867f0bae4c4416a91072959033e187815d063a033c16a83210a8a34f418482bf03ca06dc34486d903ea0d940e7816e83eb34f42a28228819f033c03081f5027e0b7601a83c283eb033c0ae831706ba476c9e88df4819f0c2416e81cf061e033c2a28d3d1b4e07940db863702ba1b640b7c9670c6e520431985611e4e122c228828118aa07d40b742dd86ca0c3c06785451a7a0c246d381e50c6e057436c8229836e18dca40863312ce1584793848b0502315492d816f96ee3962067c2c902ba0c74184815711fa04f418b835d039e476c18d82291bea05bc1f8858d26ea151c2c0843d07b615344b4810f06d2013c11982dd019d0c5e0ae8365271a0d946fa937f0ef50576187815d063a12b42a2831708573b4c4d7431782ba0b5418784ad0a8a1a24215830f02ba0b5418482bf03ca1a34341868902ae18cc26a8065062e0404a4244d585aa0c74a9444ad8612055c0ae82d50d060b0434784ad06ca06fc9c881a5247112b6341868f24da4dac9c84229845208bc01b937522d105760ae82afa3b61fca0aec30906ca12b418782af0a8a04f447e8157093e0d94164831d02b90abe1b2938d061e0c240ab834d055e34f46d38fe303ca06dc29a8059017a098c30a84d516e918567c590ef224a432414390468a6b0c3c69e8fe3271a055c1a6800509ab4c442ff4005836e18cc5ba86011f1643bc89291ed00090abe1b28309055e12b6926947a855f04f447e8157093e0d94164831d061e05766fb8f390c661b6426584ac82af05740ab897d011a023c3b0801f038e53cc1b241c98bb20ef49d2884b027621848d084ce82bb057415781c90c5a05740ab82af03920c3c29a85d9061e04ec62c41c982ae15042a1813b03923a9c014805d09aa085e09d857703023d4c6fa83a5042e3af49bb82111945135609d85770392060401493a3250a0d92157c15d02ae135415745d98aee15e41de44d5861e1b24316867d0d06464416882f582760ef2157c15d02ae0bd401482af0276218433d84ce85eb05740ab85770af200a41de415d85ea05740ab84d5061e22b429ad3010a7913560ab854102764f1c1f1c6870db10bd60ae815705ea22b49808e7320810bd617a815d02ae0c3c1668d1d055d0bd60ae815710da529c157ca41208105760ab85770ae614f40ae81570c5a00a20aec2af02ba055c2bc82f524420b4487986830d1a1b2431985d90c3e0d9c1f1940a85eb0abc1a48156855f0c3c319815d058e0c240ab86d705ea3dec15742f58aee15e452b42af8612055c2bc8573061e057416685771ce60bd415782030412135484f836509262d24075918e89ab15cc2bc8c0725c63a9424942af8af215cc66385771ce60d34a3893d3260a502c06480eb12de0aba17ac633069a4f2490b81ed0b320aba0aec15702ba0d2416b415d82ae15dc2b98e7302ba0b5434686830d1e529c31985730af21b5c6638ecd09aa0bd4152909f18ed13562b985790aee0d3430c9485036e071c5ba833a854b1a34341868f063a1b5c74782f502f60d920aed4a726ba055c0be828102f2049c31985770ae639cc2bc856106ca0574821896724b62ddc15281b70c323dda152cb2d166a257459c415da79207b40db8b7523da0a920abc1570a6a0c3c0ae8f67181a3de20f2cb29039e08a20aec535063a0c3c0ab815d059a18540f2850b0a2615bc40f84d50cf71a1c25080630c2f37d41e04615840e17f41078c1883cb14d40ae830f0612055c0f286151d0e185c36c86370a86121c848803b253a49347f0461782ae14d4187831d02ba0794031863328e2370495181490e8237d433e85d88c2b15bc2ba89a3133618544d541e582ae14d40ae82cd061e18cc18e81e509a62a643438df51d0e07e44d58bf50d261a6435d936d0cf609a655492972a01079629a815d059a0c3c18481570ade150c7f684d10d021a2c2ec86d7249207941344615984e267a2ecd0890c3d057629a830f061205742ec86211c5d176629a830f0612259a256c2f91aa905760ab8535061e0c240ae84ad0a263a742b785d904f6))) (q (ReplayFast.packedGroup 6 0x38aa483c68307c24bea47dc4c911751f761e3864a8e8732cc3ee44d5878e1d0c26a48f19446241c51548bba17e3b02456c50b1c1e144a3eed02b2142421c3ee8f86907704f49e743b5915a20ec1da48ada2a23e041fc9152913f0eec4a5483b87f60fd47c145958a82165240fc81f06720cd464a481f98560ccc61f435f86860d7a3c5c78b19a51f466bb90131ae91e2e05c80d524751dee50f832714150c3e2f09475061d1d0e2f0864a8d931a9437194bf10a51afe62183391a5a326230ac6bf0cb2196c5f645e98bd218546d446bf980219746b04681a6320ccc19a8c2c8cf7244c47d88f08ca3196c32c8a9a8c2b0e3c1c98d888bd30e441c98d668b7323fc122892c8b6b196ca1045b18d2a16c22cbc32b15c51656520913686773514a3a833a89f71a547cd44d587d60f1c075920e895b28542c18a1686bf46d41af43b59f0a0fdc8aa435f8b3248048ab433b8d1a0c3c6a242af8b320aba18bd21d06bd0c3e21b865085af33bc1948c1e855f363c8a542178a06103428441c58d06106c20492fa82af1a24062d46f12fa0b52002d01f000902b670c8504800b0014056930102ae07140568005272e4da406282171fee05dc2dc40c5800a02b40e280c526d10a960178210838b02b40029301000a02b40e2868905a20d9c0bb8ff6842f151415241cbaa1e080c104950a838b00141b080ad06ce071c7528f2a818b0d9c0bc86d8815b00140e2868905a202b4062836706c24a740e5848728f5031600280c5038b02b400281c506cd07be32e9066815b001412580ac818b1a2416891b11fed02b60568217000a1b642dc848b0fa102b610b800502ae02b49ae936927360314105919d1bea18cc35a8317061d03160ab80ad27364da49ae8217000a1ad415e81ef018a3a2427d941283df127c09a81e91a2a0ed410840c5857a417a056c217000a0d9c1b0848b08fa24a410b80ad055e00141b380c5078e122c1b081a30db211f470a821b25de0a7465b81b50ac20cec16b84ad0b2e07bca31906716962e445d18b5f11762cea256ca8f164a1b0441b87990b6a374c674921919150b5e16b8597095a2a0216bcf1b164907be32b8a78819f445456840c582ae00141b08367015a068c0da82af0db215841e4833b07ca18840f784d505ae0b444b3834b0d1a351406b829b0412315476880cf268203142ca84ad895a4d5a067c0cf0b2e2c94554869920ce1aec6028835106e1d643cc83fd12b20e4c6e840cfa902033a26ac157000a0d9c19d85450636135402f86b1234646e4a0945958b2a2c942cbc89f07891656352851d0a3e3c6c80e8d9c89ab0d9c16791a327210abe19d800502ae0d9c8d182af09a914d62fe863289f7151498844d5985e0b42256c51d27e50f461349170867737d410b431d8596386218bc2bd28263a2473f430f857a151465842af86364d6a10bc005055e0d9a0dfca270b0628a2002c1bf090e001205ec18b031a0fc4749843c800b06fc00280bd061e055c152854502761a1c9e383a51cd21a1433e831d061e00a410b835d08fa3b2a152d2111a7a18da0dfc005017a0c3c1848157037e3bbc0df86870d9619f418b803b0b020d74241802912ce0ef42c682a50b7618ec0c886f2854b120c36b86370b8e0fd430186f309f6063421e41bf8d0e1b2c33e831700763a949268492800b02f48c880bd000a0c3c0144005817a00142ec86d8800b0c3c05e800502ae010477085448083127c8a74005817a3b8405e831d061e0c240ab8005213e0d9446493331e2a14040df8033003e0b041ac8632800b0d7419d80bd061e055c36c863300821864a4286110202001416382cd1a2e53ca002c157017a48441878d3d069a0012020ce3d06ba02f41848157054a0104166924b1f1e436478a8cd5281205fa020c157017a48441878d3d06120d3416a88670502496c4b380411eee2dd219dc30f0612055c2378b9f0c661ac421c8507006a4b42190d1e525a200d48a443179e9a00d421f42298a3a26720f2c4c91fc5077657a8af915362bec9548ab0819f39645478993137226fc45d89b0817b02f406782cd061e0c240ab81e5041e082c2fe81dd0d0e1b2c33e86d704520d7401d91e5062e00d49ba93cd1ef90c5e0df92d116ba3c92114c365107652820f2c30f0612055c31986b103ba1a1c365883d07e207941ae803b08de479477a8035037e468c28441e58b020d94241818b0de5077618780bd230637d469e81e4817b08a405e835d0b861b643658dd6817b055c18e80cf058e0c841078207041602f4a508317061208a41b2924b059a0c3c2fe84ad23d652841b28777069a120478e91ab09aa335493680351c2a38bc42381dd06761df41e844d58a020fac01a816b108e42ca256c70d1e8110ee36585db06b10c86067815704520d94163830f064212b421d8229019e4014a508f1c88770c3c0ab80cf058e0c841148365087612b61018491180e4d2a21dc157019e08a41848365059a1ddc1a684ad019e08a40ab830f059a1ddc42343178ba60d62114c30f045210ea0eecf8b1e5a3dc47b18f171ed601340ee82670d7e2a9c53c8aab24322a4a114c0cf045217f4166830f062e055a114c30f045210ee2a28d3d0c6e10ea256c3bd249651c477f90b28453055c067830f059a0b1c24f86330d6208a4268915b00c64eca21dc57b0db10f46542838f1505) (q (ReplayFast.packedGroup 6 0x40ec2a48241109e2a8480e890d0712237c81f93c91b3112be5fa86590cb62f045d89105243209049e48bf6842b1a64a80949726c62fd41e88215176e19746334215867208521d1d46303ba00143678561277a2a2c46f838915a2077c5464161874612bc0b094968af7445c550416182c20d0c1888c6f218112be2578abf1d7512bea988abf12de20c441c879b00320f442578215906220b43c1882f0f1e2e9481d846d0d3218d490c82b3220a0b841208215279237c432e8d84895f312488b8bb687a3330432e8bca87470e8c3678561277a53ec54587bf0712077c54695151a910e8e55f81dd8d3220c49b1882f04d240c432c8b2a8287309c90c9520802f2e0c00b40cf979e355c4f54017802e0064a1c8ce307a1005e00c8803287217542c7834300a62fb40ae83af06220b543ad87dd03ca05845d28fe5226e3dcc86d81dd22660fe400b40538286014c8f880cf11b6282a0a1c05302862e0c1a18311187618bc2ca414382861a3444f85fe84d32cd432e8b8083bb36fc86040538286077402982690dfa0ac41d1857b095e40fc9de9507202648640fe8a94895f1a649b18a9d095e309a2bdd501191e316c83343a3800a1a6436886cf0c2a123473786bb105e508c32c865b13a6125c5fb82c1a4322ec2134c2690dfa014a134c14303ba014c002868f057e3d9413482c12a02518ca908c0d20250b0634c83a284d3194495b8651140a36bc73194e680a7050c160868d0d060064134864b24ca014c95e888684d3006455f81dd0d32050c34186891d6209a456e86510747244c9b141dd82862e0c16082bf06860064188943917da0e8c2a08a411941050e0a188f703ba007c01982d5258600145c188cb0c521adc1168a710af6271c8fe85470a9a07f45dd457b9d0e12342bd4abd83363c620eed2c3000a18a40ee48cb9bda46cc3fe80d723a5077647b814305aa04649618b83024e232c34c81dd0d6e1a6436586910b922af475d8a9d184e5404257d4632a42077c8099219072e12ba55ec6150d7a46344178bab1002302ca348bee91ef23f40a141dd8d7a20bc5fa9363153a5404a318e4103b9236e5918b17157a2c3457d869506724bd20a1c14325861bf6314800487a3234473e825901d639c2134c8870a0e38f2029d3db027e3c44029822d06220d0c0b090c121b63dcc11a8c6b1359050e16a8c99028615ec29f8e6f027e014c82041438286326416a86b7027a13041348ba311ee26aa134cbf5122609a434c88db07a22e82260ce8709820b9e36582e68287326416a81270d6e328c0a18b830b320d0c00c8c251876363c77686fc994704f49618e67000a0ebc2ff4c9996ae4b0a0a1c6cb02852da615190fa897f04ec2bb8e5d097e1e2ea388b6919a6016c3c5452d8a5a419a0a1c5d50285322e1bc8bc48dd30a8c37448d5813606dc46a4c7d83e2399c06e822a91ab2ddc46a4c738eda2712489d4fb20ae244c637c1fd154114b6296928693b327644f048cd804a419c4664c698a9e09f262cc48d0c6531565318427147d31469b4926498870f1c3274ba39746271a119c39b1ec208cc7b74c238c0e269a5ddcc2304322eea5e2c1e91c452dfe13d81ed18312da6a4191c896cf30741948cec96b3146c4dc4b41800e505a59ccb31190d2cce6cf88971afd287634f8a1c966331bc44b8c64965f2d045a348db97461aec41787e71362236c59c8b3316562cc42138b2e91b7236c5bf927c96af12340024b3d96ae2daa013cb3d16b21a7c01344bf978a2d9c69b9237058e12fa597cb2f22de2cc25abcb6116d222145b1402796a62d5c0138b5094af295c8334c2f9f9a362a52bca5726c530ae34f82b32351309e55683291525116e06b829b2696116c13e4c2184660b825fdcbfb14052bc63468af0983342a416381b687a30f44606c1fd13212e0e317800496f70c447294b45845a23649ec4a6991c629a43ff4b4196862d144428b40892f1a4c44b86bb16f62e0c417849724e90d6e120835a80070e5c0014c05a27e0b3c1018edc97f714544ff4add98fa2a2c56e8ab917f60acc5654bfb97f6301428a8d1b19b224546de4c058d7620b43c182e104322c7a5fdcd271b9e24546724add95722b2c1978adc97db377c44f94389757196c32e8d6c84d327845918a9103fa09a247bc8f7256e07f44ecc9d90a2a27525d1c9bf0a2a26ea5d0d50120ae419a5bfc5630ad62df258ecba116fe225c5c64a698f061cc252dcd650cba195c40d8d7891ef2fd495b88f720264a0a47bca6922fe1ffc3aa8a0313b228dc47b8a5a84d32fd448989ab17ea31f4134913492274174489905695c704f48b44a1799a6285c8fa4ad191fa54d23ecc2d50af20b0419d80b119a51bf637e8ad115c51bf69fd87d90df9050e0a185fe8fb31f645838b0d1c2e2c722f4c68d1a8a0ee42ff45878bd2161a2f9c6950be52d7634585e10782134a568c32715a12d2e326864f0bc210e2594c0391e76044c2814b0595f21a6c81f4af98d2645c435d8af5960a213c9b68baa82870de40a14aab86662b5241dc135027a00e41bc883a955319bc27d4a9ba6ca144428d8cd694af1a6c34f8c72942f01743c549d398d240c432c8bc0935f4abc6e185651b3d267e4eb8f9d13a5267632c86d492df196432d89d092bb51dc6ba494b8a16140452045978b2e2aaa494c3270daa1e549f04913a026) (ReplayFast.packedGroup 6 0x19bea2b8eba8a93033ca7243ad875a005c5eb44458d3a320a1d6c99b075a2c3c14243ad802e152414285670cb220c44178801162a19bc1d692cf088a41445df8629162515262a4856f1d0d152633d86590d32152233dd199050919be96f8b148ca309046c945a98d2632a433791c6843b087441144af8a3e1fe224bc3911a811096a9b88f08697049c25d433180421092172c2bd05c90afe01a940e83ef177c0fb42658416250a015c4a10055095e19385a880230fcc00842178a361c0a0d6c58317e102ae24f8908804f060c93c8186802f02ac0028017004e12348ce828104f600149ae810108fe521420f841b042e0afc16782d502fa51f40b986d906ca0fc42c086f305360d2c70481ad1c4a099210bc281020209eca3f80b705aa0084a1981cf1829009e00b919d050209ec002935d0d963a1c12b80271c3e3b9425781c590ce106c2684027800a0a042468e87106220b48bd935d0d32033c35c841b10ce107c31482d5056207147378b7f163a009c5978497299e2e22055d35d16ae0014055952d019e20c4416917b140a2ae458c84bd162102ae5ab8331000a005c06786b9050249a42a780ab057e0b540be81770db20d94343867d0c6e20ac7528883042e14fa15fc2810d120afc1188c14815702ac8ce828104f600143658e8704aa08c40be836505aa0cb475288830d1e1a0c81d8e09042e36ba198c005019e2a2c55c8acb243218a458f42d795524d8a160c65912ae0b0200bd35d002d0b062b5851f20520e4496785830b0a112c19883fc83bb1ae4a2e4017800a18a400b4087872e17d200bc1dd0d720014043952b002d09a628f902883bb2d5c34c8269137e2d6406781dd232a20c441782c10fd2009a160cb2b112e2cb20eec0cf232a077459a8329004d09a6418882f10022d5c06786b904d249a45a0928684d32d5c418882f04d20b0440082d71806334495687e885af001c5d9921917850b06418882f2046200416092ad17ee1fa466142c1800e0b045e0426996ae033c62b82690c2a300452b8329199d09a60678b5718ae1a64418882f0fae09a452b82d7024e3e745b383d10652337216bcb57019e315c34c826914ae20c441a875d05aa2d9c34683d1065230d4672886f05ae192c2118f0119b90f465db9219179509a6418882d0f06033c4ae87ef27120f4459c87311b9d05860b082688b6b07f45ba4517a84616d4a0f45118a2e144465546398ada147444d45e9829a52aa2cad3711d5d163e695917717c115ee32e8eba8a931a4c35e8af526c50e6e075923284670f4c1cd82331eb10b0e345868529ad04e62bb801f0272334a0fbc2c303ed12f619c8f3e895f0a0413d82551c8a531c06a91d287ff1f2c4b8430f8d7e47a41e98c36819f1ae490186b9061e0af40678fb30d1a17fc44f862f000a2dea187c0cf061e0a0422c85ff0d0a3c9a1d1d0cd21ee3e5c11a898e861f033c1b782d4845325f426484cb2081084e140827b28f6035c13040cf819e1ae490140cf8c4218bc109935d157e033c187943907464b6496d86571d7608a443e43a38d720c3c2ff898f019e084c1d184af090e151498883ff12fa382c17981b6895f1b0441787d70d720c3c1d194390bfe1a1433f868b23ce033c2a083ff024e3c9c5bb899e8747084c9ae80cf157e0c3ca1c86b90d8220bc3eb869915f212bc5f18d65071e31440938f9d17e2195c6bc430f8746084c9ae80cf0d720c3c1d383b907fe04fc08c8efd090e1512187c6b9061d12be52d8d6510362fc432a8c128747084c9ae8abf042a1ae43ad8389019e1504520863707460ffc0938f1104be460c360882d22f620bc3eb859915fe3aec25e8d8d212a443431c89a887471ae49ae830f9fc64992067c6210c5e084c15e80cf05aa04f409a87c926ba1ae42ff8e67074619ec3df8abf112a2332067c213075e1d6c3e4935d057a1ae406786b30ba60c3c15e86cb0edd0c3e8488673061d033e2bd883110721e6c109935d157e1f2406785491d75033e2bd821504264d743e480cf106220e43cd84af18ba1db44ef457b906220b48bd821504264d7455f87c90af631cc75d457b951a2a3c32f83ad1df5152656a83ad0af512be507865d13990ffe109935d0d7249921d6caab15b10e8e15e867f1cce31f406d940313110c3ea999264842b466c73e421397061ae40298017003250e41d683890baa2afc3e48831105e20e43c787d70f36084c10a830f0746147461e8c2918ba2eba1d1c83110721e6c187882f0fae206c6228bb518ba30c2187cc411766317461642158d72014c00b87c9157e00642ea943907120eb4418882f0f1e1f5c109830f0bd208541d1851d0c9a09048828f0f19590e8e55f80190baa085441888390f3620bc3eb878f10360e8c3268241220a2f1c88b8c9a8747206c19c83351935085641888390f3620bc3c780190c9a09048828c9728f22f0a109c0190c9a0904109910514f5084e5a98b4f16aa050e28e881a80a7377c0438018802f014c00b814282c3196432d8b2a8287058434c83a3000a20c44168783042a12bc613854902860ce415986b107c240ec61582e10afa050410983ff0a111526418882f1002152454e89cb121a0e5c5614549906220bc400800515a2548400389ca895f0854418882f0f1e1a64257936315b2365434c93630ac220c4417878f10020ce446991052432)))) (q (q (ReplayFast.packedGroup 6 0x264a0f9c1f32a3e2dd40b089890d464c1c8f08b990b162e4a0f9c1b725c216c455f8517232e1c8c151875313ba27544e486a913b505561b781219e4e0a02001c0050006048416a91e906860bac4b889991dc226d42cc8cb302a9048609080030db225f40f98ee102fa39cc29e8599196609e442d89b483e704846d3822d12fa0014188892d0d8e07cc739859919660e8a0f9c005230623045158a23145a221c5104155a18e3e1c11a90ea8243001436c857702aa1d6c26584c523d20d0c0904155800a0c440aa81d18d8e3baa0aac003000a0c4436c85771bea04f413d94a5059223f436284c103e6084a001c92d000a0c44001815523221b1c0e44155800624b4002831103a20ef416e81550d8e00141a191e92596460c739915520e22894270896e83a30bd40018005068647a43ad83110d8e048600282d5068204840e885990e850bd6001892d1076464417a483b80060b244968005062223ec45d84cb1bea212c362883a8007001418886c7000621b408189cf136a250c73981b7000a07b495291e92189250e7708003939e24b44a180031ce6166465990cd131e07f44d24003a306229400288f31a7e28ac5118a2d000628824a1c0051d6232cc4a18a80933f15dc54c427983da09e2081c97d0a9e023c16a80d502062ffa16ec01f05b926361c2843893131a5434b8b8e92e3153c140496f936a250e4e789e7234e2832497c343125d24ee49f84d0925f46d41da492d800a18b418849239d2a082c75049219fd23c4c1fb8fe68f9f1f3c1b348ffa1be11a487245b9813e239449d892d11fe16e41998b688b7316e44c64913a35e143c92082fe8baf488402f82070bae3952484ce7704f923de5c88b6f16be2e9c59d8f0b1751236e1058e0a801f1abc15e9221001e081c705467f857a1abc1699221026a236c70542c38cfe0b0a186c53706191eee5b68b630f762d922f4ccf30072251c41e87f08baf1a2c34285d70d6a33cc2f4803881ff03fc9a5489b8d6a226a3f8c2c50fe11ac6031803887731ac42a343a7874e0ee467948f1826a2b8a24ec6b30939227e314913c867b227c00282bd0d6a0bfc19e848e91d31a5491e42d3857a0b4c910800f0406382a44ac895171a15945cb48958ac62e2a351c6a10d462e52169c2bd119a2254169947111b74dcc92384330602039c0a948cd857a382c9108137026205249b948cba73216ba44acf11001f003c9a28c5326e5003e18082ff28b6003a1b1c36306ce0d840e3833d1129227e19f814f05f9139e4db839713710bee27382fa91370b14778489581da11bc9074363867e0d8a443c6950ada000a43ec14d19691d7e1c8875f12ad213e48f83c109a1125e2f38d35072e125a415c1f304f5208e587899a90371ae428f8563216e289c6f792948ff335ac497449da022044c9b944379a9612721cfc39f086d1fc625394e08fbb02bc09c47d18d960e0c71e47cb8d6a0af41678203244242fc7448f3d0f93491c181476fa806184ca1e46bf88661fc2337cc071cf20bfa2a4c393072233f2267c68f128d12fe6ac8e74897b086c1f188930031127668585631a1910de2bc8f07213a10dc0e543e3800a123410d849d0a1612f42bb813b07c6133a25ec49d000a1a0c00b81f903ba19648098629250d1276002821b093a54642bb813b2a5a3a1c0fc86990d7620bc400917f097a1afc0fc82c7027615dc7a985f52532512c1c48687153212fa25ec3ab1e6112760028683002e07e433786290d321aec41788010fce1dbc2a48659097a1a543e4849d0fde28723e4cd77197a48645be44bd897a357a3b7c5e70bde3adc2e486751666155c3e888971b2d19be341801703f21a6494b866f0d7f1964a3687ef1b0119be3418005002e07e434c9297106220bc4008eb70cdd1ade2bc8f5302765092358d00b0b01152634c8b3113d21fbc44b8c6c897b1fbc6ae421b897a1ac400c86cb0bce1adc8c1876f0c0223b42ed93c9043653e4120862900e61ac425e8831105e20b4400917b0a921b4436987c915b6147c49388650aea0edc6538c908a9320c441c879b105a45ec417878f0d321ac400c86350a924c5c3e583351c5a49fc8ba8357032211b407d828b0cd61d4435f892312421ca23e5cab70a3e2ab44208ab48a9320c4416917b0d6200645578549193a326c8da8f3e8f93356c19393e5066a3cfc564476f897a12143b746bf9e7e2b1a35bc6b7090a12f235bc6b1003212f43b793c90482121c3e490bb0d6200642ed86010d62006431a8831105e20b441c917b0f361adc93f8549066a38b479b828b06ae11b40c8866b01f61d4435f88e911d61ca235fd14105461afa35bc6b720622a4a3e4c6b1157e1ac483988311d7620bc32d878f152644145de476f8bce1ae43194557a45e155a35bc6b7156d1c0e1c48db68d7f2a1c54446b78ac62ad2358c4bd0d0712140024549906220bc3c791050482193225ec5e71336152425e8bd7075a07e432c8b0f05ad073e1b08367233a068c0e7848e897b152425e466f8c5229ca25ec0050c5219641d681f91062404c416917b16362aec58984bd159915261d68b570a92207c24680190d963ac435c83bd0c663c7471e8d9b06fa0d0c36d83b512cd15265ab80190d961b6475885610cb20eb40fc82d70d321af441788010bea0e5c43243ad8a92033c1d68017292e19ba33dd2b51d75) (q (ReplayFast.packedGroup 6 0x35c068846b08ce437c870850708f6477a0b6c70b261605b486a41f3a1aa0a2c0828f5d00d204047e5803d0126041c84680ef1d4607cc86f846b0d62438c1fc94370e121c2c9d887a92616436c0c8818b031a439483f904f046a05b60b690ac846b046c0688e03191a1ad417b82351d311ac60f990df08d6435414581051eba01a40808fcb0126041c84680ef08221f6c462938b261624bc031803d0bfa1ac2497c0931eba00f47aa92b0918b041c846819121ca16ec86147db820e42343ed8191031a4394275904e8fb707cc86f846b21aa0a2c0828f5d00d204047e5803d012603bc9c5930b256210440828f5d02023f2c01e8107211a03bc7aa85fd00c61ac63588dc104c60292358c3c127fe110c7a3901683e7435414581051eba04047e5803d0126041c84680ef01b20344751840106ea164c8ec84d703e6261c27784e521ca413c2368191256212a47aa810903d21ac20f9c5930802435414581051eba04047e5803d0126041c8468ea30fb62cdc82781f308ce22568cd90e083e7063426b837501de034495884a91eaa04240f986b08fb704147ae8107211a438c86a828b00d204047e5809301de43942d5846d0d13064442244378fb61a2421b892f112a189c31688c5135e2a5c62e9033000d24be44a8da3106220e43cd87db086e1a2462e88c48d131a243edc6830fb524b694d83608d131f6c3448da317fa2bfc3698437118a248e418903d066620bc0da878f23f60564a7483b28d132ff434488c599b6549a344caff0ac21b6421b868906664034304834307b618c408146098d1219f418594a9040b244c12541638dae1b2c460844304c6231473c8923040a17f413b8c0708be182421191e50db61bac972858d275a1604214864108d60124902816292471a142ff845905012316105827a817b02f424148c18c5a3682455cf29247522262bb813b153121f63198029228e51ec7228922900f3a1c67586d88e4f231479f466f8afe158c39388890f2e06d440341e79cf20af49b4830926ba079c3378c070d6a0c5a315c05527910c3624f887d28210b4e18586af000a22ac315830d05a522aea4c800490c703dc422485b8d2618bc4188be326291a362fe83bc824b1a2c34681248d371a6c80d483b812e37e20e3c365038e03b23ddc1b715211dce31785428ea700141a147438c5a00a457642e18d4a0b8498992128d530c2c43546a38416033a328c34321b516c618580028aaf0ce439845158caa190a27ed1ab17d5020e89890db22663dcc8878043050e0fdc11b808289f3001418844c184163bda245c6db248617fa224c06f0132118c97640778d6a01da081d46f02050e968ef850087470cac82943878272096435981d2870715dc95d8d1d0946285a0e9c13b03a604e412c85770bce1ae49b492650f161ae409d813904b24da493281f9057a4e5c7a981d30bce080c4cf913f127e0e2495d850b070e1a442e48382870f15dc34290910c5200ec1e0927b2992187a12cc3e30031074e0e9868b0b921a143468e691ea6360c099850b03820e2412c807103f20e0e8c386c084b3179c4248e5c83a704e430086b903a6121c242825907060e1c7a98e69189e12f21c3c3a5070e0f94893438383a61ae4300813904b211f476f8383097909662428e690916022c23e8487088619042c08259084650ac8e28edf26461bac893858d08520da423584d70092435c1ee4259807637dc22c914e83a7128424f868f0d0e04e42428d4708fa3b7ca2281d31ea624fa0e9d06d097904e62bb8e8680ab0e8c2428449190a13041d186310c52448c3d2805b00be0154011801f07e6079c12c813901ae039c075923b0872167c0bf864b0812106c78a81d326d239bc27c8d8f07c636ba27cd16b22ce43dc8b1912d1f2e119c30388aa898318bc1d1c3a3190a130401486331b8213162ed8e3d270610e2260c893190911262b98e8719090e8e31687a500be016c1d184490ae6061492986d88893079c12c8c8501d61b2c79543a381ae3bda1b7c5151f2509161228dd50ee640da1afc6770ca225421a0c3af246d09d634a865d10021dd4392890d089209d2187c3270e410bd61a1803a84f327841228a0a846b13d427e81e883e713e427981e882c320bc3f3855682ab1ad42d140c5a5561f1c2708469281a22da001c0050622189c00280030d1203141a1803b08460f6c18786ea8007001418886c70006001418881551c420b347a9801d011a00bc116809f11aa3b84739415590c6000e0b08e1f02c2000c770853c8007000c0b09191125a0ef4a3781f31dc24f04739815524023e5c8ae83f722c507ce0018161125a46440fc8ee11ce63cba0e8d0a3214e0fdc7a74161800a0c443638003058e0014188892d02c207446fa93a310961b1474c41d1877a460c739835e82c3000ca37800502c22662001c0031c3e000c002831103e625f43ad81d083e707cc0028599068646d4900898f218e3e1c11c912083e73ac4001c005000639cc29e835e82ab430c99940039dc250d40aa80030a7a39cc6d382d5045a30644c74003800a0c443638003125a00148c183bd02c34f04497415592fa3c4411681551ce614f48894155800a0c4436380050622000c496815523063c4411690bf12fa0b2436286d90ac246ec34885c903e608d4a8f8b7502c21eec19a91e1168d08d60db92e1066a) (ReplayFast.packedGroup 6 0x3f2c04d8059211e51ec09f802b076e30120b5c0ab02d616fc872416b818a41fc36190e3007a136c8ea870f09da035e0ea80ab007a3a8c9d38fcb230651ea062c1d502d5010e02194368093132c86e86c321c6075405585a507ea0124255856f099a0464328904f09ba4eac3f092ab018a4edc06b90e48ca302ac024856f09961b0c26681190f7e12ac86e836b21c60fd483d908d27da2622024c049090e02aa024c03d03aa51ec7e583c90d86438c05585a50092413c26e865111fe16fc84687a70efe41fa3d3d4dd2985012636190e3099643741fa81d50f9a3d749d387090f8e4d3487292d70091194601e81d528f63f2c36190e3099643741fa80ab0b4a13746f587b50f721ce43898525274e0eb436d8f5c8997132c86f86511129132e055840d0ae2132c1ba84051f8d194601e84ed03aa00f420694fd1f961b0c87180ab128613642db90e4841b00142388ea30f4e23849e0837f041a19423d3cea303e60af4328d1b50ca11b0e0558ea31e39100624680aa877f490c7ae431da776435218dc4010b2621ac014916c84d7439c14590d483ab02ac2b9840c809341fc2858049015616941fd81891c0e4e9c22190e10e1e11bc39b94c3211a16fc18d907b0d6a2e7c28384fe833f123436e4189a74e03c470240ab81560efc1f981891f96107c7ae90d50fa6098c1358267215a015486841899d462e6a055c0ab007a0624229947a831300f42768fcb01261b0c86e83bf07e601a49d380f10e124cac3e3841b0812438c86f934d21ca4354873828b08d64bb482681890c8d02ae1df831d007a067c3e08f5d21c20efc1f9840921be02ac7e5826d09ae13648728473035e166a055d0e1077e102486f84630d86437401e819f0f823d74021806901320fcc04d80ab02ee05cc846907f01ee50dc99a818b0e1243943d48473035e0a0c07640ab80b202ac0ea819fa1c21b0c86e83bf07e6413c20d8409083e438c86f8f5d09ba010c136933f1f961ed43dc91d50e264edca1b907f211a067c9aa46c388260efa323c473107d05168e7859e802b1f1c95583d5002a05120dfc1bf1eb90efe36180ab0c8e14f426b83bf21ba00f47ed8f5d00863a8c3d390df118a1c243e38deb267e11848708e4b09251e9e29e8fdb08e226d40f982cb1ea91b0e3d3908d007a3f6c1df8ea3118e1b0c46447a7807a3f6c3d383bf01561ff440688c70c4e42fc70a480d93321ff63238ea329963d7407b909b077e437432394cb1eba010c3d3803d1f961f6c053871926564e9c463862711920f1c98447db807a110c2238cc71b6a3a7c87047a78c8e02ac2a24647a1c602ac69e918b21c602ac7394431888623221dfc43101560efc73990e2886302ac21843bf81560efc218c431077a18b42a24431886202ac751806120410efe26b83bf21be438c3238f5d0f4e11642278fcb128643823d3c3bf21be0fe4055803d1f8e0ddc8708943267e3f2c3da947d0e6e4234730933321c9191e030803d011510c61df80ab0232044c218864721c614143568d3c8c8f10c405582dd0a8a3a8c35685f7261910c60558113209e0efc86f8061086214f48714431807a137451283f912a10efe03080ab1d4620341ba83bf08861e9c83f86470fb600cc08b8113209e10c42e98d17261a1aac69d8ccc88630dd41e383ed07d644bc18c90e109ae03ac23090e5276e154c39a8223086209841e247dba0fa01843ed880c8c8f02ac0308375101a191c017802d0c423f7a323c0ab00c220341ba86468f4f02ac3d347db86ea35144a082ce8f4f0184406809d022a0dd43238061027d1cfe7ed8f5c89db1ff47ae41bf807a1ff2055c03d09da25bc86e898721c20db439f88c92666439405594cb118e06fa055d0e521be12ac87183f509b24fb451280ab21191cfe4b7898721c21f6c1f990dd06da12ac26b88df10ce3f2c024844707321e9c39f87c70e264cfc9d390df08163d724c3c4ed007a11bc249898706391f6e2cc87da930f13b401e846f092625bc2858439173e141c01a84cd21be261c26b84dd09b2413c4c4d42d21c9261e4338fcb21be0fcc86e841f1eba439c9d3846b0e121f1c826496f899610324a8c08b1eb90ffe8568f5d21aa3d5413583fe92870fe4136492f87f21374136c26d274d2316040882981f243523edd20121c913b62ba840c89cb107c047440d9d461b6218ec41b21c508d620e808f807a023a0f9c40d09da13948db416d9bfe0882082c75b21b903be83f9491209d035e71a907e807b439c0828f5d02023f2c01e80ef03e6035c463808101ae437c235816d21ca435414581051eba01a40808fcb0126041c84680ef0e1208d43d4818b20fd035e06b90e302da43942dd84e9218505b686a828b020a3d7403481011f9600f40498107211a03bc236819127161ea4985874b256205b480b8829054606ea0b6c107211a06440808fcb012604147ae846d01de435414580d721c607cc0348e5f2656106c0b688c7125e0344751805f0fb6413c46284d709ca13b425481e902120c7401c48c59d4642249e0837f059647423edc0d901aa13bc6f3416da74e3d7206bc0ef020a04047e58107211a07cc86e8f5d007a0feca1b816d0e164c2c86a80d72776029486882631ded1ac620487e2846b1c2486a828b020a3d7403481011f96024c083908d01de08d43d4818d05ef3a4c827423581aa))) (q (ReplayFast.packedGroup 6 0x231c07790d521ce03ec14580f5271505b68728473017e16ec01e849308ae103205cc0b921c9045e07980f717923f2a05cc0b9278903be0c5818d01dd03d69858f47015502e69e590df0142438401580b9202d02fe9e590df01424384015901707e616ec2cc80b989ae13ac99f80f5209d029e313853a8143023c0508407022e4f7487240a181723f2c053908d0056405c05090dd009a023c05f84431c4e3d744638188822f029c846819101723f2c015901708de03cc047803d080e045c26b84ef0962413c39a816d261616940ea849282f73d7408dc3f30ec102e622980b881eb475c11040b9814e423404780bf080e0832053c08f014e3f2c2378453076d029e0478e271eba03c4015901701424374026808f0b8a029c463818908361f6a053c0b90056405c05090dd009a023c6a684e9088643940538e3f096102e6050808f1c4e02e41f986dd118d02e6015808f0142405c05c8e271eba4374026818908860f2a05cc093011e00ac80b80b9209e042c2de90e503361c1c141811721be23fc27080f516b5045e21186dd0a4213b2065c8b709c21cf43dc8dea8173046c71840a1881e023e050837d08ea023c7e584530871028605c90e521c6437c0159017032e41fc086808f1f96045c05090dc8173023c7e5845308ee023c7e5803d0196496405c40cb88ee49640cf90dd08ee065c0478fcb007a02dc065908d02f606040ad40cb8056405c871819720fe0434421872f019606bc0ce418188ee00ac01e81811df206f612a8b4a833f023c0508fca832f023c7e5819721ca114c23790e30056405c9398ed50a0e10e40b890dd21be0da484684b507ea4fb20cbc45303564c849c9408fa1c600ac80b80a3008a023c84680f3037a43940cb907f2336437425a819f209e30242d28e38833f4b5c71d8e38832f023c84681bd21ca438c0ce81af01961cbc12140cb8e9e06fa047c08f1eba438c06590df07f24e9c38787390e161ccc38487c70846067c872802b202e466c06490dd09ae12d41b5904d07b2148c1ce846b0d35032e211808f033e43947ae90e3019641fc2df8e38819703c401590170e5a100486e408f8196102c04740cb832e437c871841f01ae032c82740d7a1c600ac80b803d0342022c00f805702a643747458eb28197437c0159017096a011408584dd01ae413406581f4837b00ac80b804521c603cc0c885ab1bca06f4221919b0e9e4374974934d0a0e437a0cfcf5d01e2067a290c50708a603d47e544ed880e102c0cfd0e10056405c7ae803f007a11bc0cf84ed09260fcc04087090f8e104c01e90e321ba4d34a4290de89db3a8c72544db87f60aae25a8a22833f3d7407c85a521c600ac80b803f21ba0fec25a80810e121c3c3e38739269a148486f84d7033d03e67ae84db215a00f424390d51eaa439c07c828b275e1c443c092f905563f2c1318ff889b7104c01e8ea30bfa120436c8457092615bc1de44cb925641fa258c02b202e135c27793f5209d11567ae90ad21aa3d5425840a1807a115472280a106ee072c7fc440f882e1004237844f017e52bc8464401889e141a1e5c02b202e41fc7ae80f121ba1cb4871846f076f106ca574267879625ca09fc03d11924ccc88f40bfa1be11bc01e8ea3027e099c7ae841d259a124c87280bf1f960b6e77080fc84cf03dc133870f0e6e11bc01e82db0836124a16dc5a50b7606f40c890e484cf03dc0159017007e01e416d413fa1be06d40159017027e3d7401f80f704ce1d3c99582db8102466c4634267836a437c09f8f5d01ee00ac80b803f20fe062c285846f084600f40de85a509260fcc2088081269e4374384932b1b9a1f1c95581bf276e37ac82781af11fd04fe83f846f005600f420e92cd092643942e0813f1f9601440c080b6848700ac80b810d21c6210c0cb41d58056405c22184531e8e3f2a0dfd0d5031600f474f90e701f605ac0de90db053606fc87181d521be0df420391e51da2176c70a41d583160254037846b265906fe2d2919b21ba00ac80b810d08de067442185ab0e5643943e3859b23ba135c86f846b209906760159017033a3d7407b872d032d0676015904f202e043492190dd10861cac95593c3276e437c26b86fa82d703ec70840bf88de16940159017007a01140b5908d0b8a33d414181d5017e067486d829b21a2435413380a521c606fc38c41d5a1c6024c0ea80f581ea43520eac46900de4bb40dfd2e9269a065e8cd90dc82d7024c234806f0056405c01e819101e621140de82830e9e3a7c95081a7209e1384784413f8056405c022809308d201bc2d28197027e438c2e2908d01e6530c6f188450e9a098c141929f05b6090c6cd921b21a104fe0159017021a466c86e8117a69a035e906884281571d847e54049881e379a015c04921be132c36180ab022e00ac2b787bf099a1284844402b8056413c26590dd0d86438c0ea87cd1eba0fec06b41178092437c238802b209e132c86e86c321c6075405585a50e1e1ce4200811707d2135c3df87cd1eba0fec29281d50056413c055804921be0fa427b8ea30fc60b2c08cc4870759045e02490df09961b0c0ea80ab06fe3abc85f402b8092437c751802b006a045c08c80c588e21ac2015c4cb21ba1b0c871803d00560fcc1fd873e8057031483f816b037e423426590dd0d86075405585a5007a010c38787372986) (q (ReplayFast.packedGroup 6 0x2d6a024c009211a00f475191030091010e82790df09ae138426e90e50086438a026c02b202e3d74827810b0142438486f84630012423402690dc80870024723908c802b00ac80b904f0216028487090df08c600248468443008643742238fcb002a3d74026c8c7019643940d285bf0c8e01346f580458f6a1ee48ea871300ce3c2200ac02b202e042c05090e108c6002484680510b6646fc83f90e303260fd426e8843002a1caa021d04f0886437c0218fcb008a0efa024c5bf2665011605090e1008a24bc871404581e200ac80b810b014243842318009211a026401e84110b8a4ccc09f90e5033609ac5ad404380124234751823125e50026004819101424384015901700f64374026826b008601141f9841d080e3d7486f80f701024cac2244045808609ac03d90dd0012064405090e10056405c042804501823f2c07984471e8e02e438c8715261615fc9508f030156088403490df209e3d7423884b1034e0122060c04300f603b486f80c10526231a076c04304d60284870800908ca064404c803d1d4603d427784b1209e475403580ed0dfd0306135802b202e01ec86e804d0012064405090e1022e1124974932b01810116022804304d60284870807b21ba0db40159017009a0024232819101fa3f2c08490df022e112405592e92656088c216838f0183020499f80c11eb9042605090e108ca00ac80b803d1d4603d426b84ef0962413c39a8abd04461694218842c81fb0db42238f47251210b207ac8e1004603be79380b791923b8405b40ab84d60284870800908ca064404c806f022e4e2a042c0450142438403d90dd06da0024015901720fe154c9988749010a1c74223838f1f964d3c5e440458056405c03d90dd009a002405090e1008a41fc086855301de04aa022c02b202e02848708009032201ec86e80450b4a02e47e58043052602aa05cc4470f5d02ae2d2826b014243840048465032202647ae806910c5011603d90dd014243840159017008a069c663904f021604a47e580ed0056405c085806b088609ac05090e100f643741b6800908ca064404c8b5b2716088c04ec58b08590116021826b0056405c03d90dd009a0284870800908ca064404c809d008a02e47e580ed01563d7403492ed26564a8404088c708e212c405383ee815702e405540ed81ee2f2205cc26b00f6437405090e1001211940c880990056405c079844710be03d2022d0dd014243840159017007a059c0b281c1003e042405b8044813b010c0da802b017202741499492817309ac015901700f6437402680a121c20024232819101323d7403480f7025e4bb204ec07b21ba0284870809d08fa1d847e584471465027603d80a1007a124c2bc876108bd010e13580a121c201ec86e800908ca06440da80990056405c01e8ea321c612d40218f5d01fa41fc04e816b0172069c4b98d1d14460fd486f847101da05b46da8f2704cd05b6871807b21ba0284870802b202e002407e907f02d60264232819104d6010c7ae80b912e606d42a78e3a82d70284870809900f643740048465032209ac0218f5d0056405c25a836d07e6102c9f690de81fb04342a9884301df3c7c99840c18012136403fc23521c501ee00481910056405c03d904f01de088495091d50e9e1c3c0b580c10376490c7ae80fd00fd05ae004807b209e03bc0159017021602848708465013212a486a40ef89ae1384077407ba48601ec749907e8237197c873410589de164a03dcf5d01ee00ac80b8069014243840048465032202642a98ebf26621d1403d86ff0e9606ec07ec2a121a903be2c990de817f135c2c9400981424384004846721cd02e6015901721c612d405090e1209e042c3b0804582523f2a004d0e7017e436c0c780a121c202640159017052e002486e80ef1f96011407980b9077e01a407e40b98056405c0778fcb01e6002486e80bf21b60a5c0c780b921c6439405090e101320fcc0828f5d00d20fe497690df100a2cdc827410587e6002408240ef8012437405c90e301de05ec02e803d07f2437c979845906365312077c0bf21b60a5c0c780a121c20264015901701de3d74034803f01ee03f692e943681df002486e90e5007a3a8c2398459082a46ac2494009817e436c14b818f0172438c05090e1013200ac80b8389096a010c7ae80ef001201bc86f81291f96046c0b5844301fa3474205893c82d70284870836d0056405c02683990f5609440954129888e25e207ad3eb271503be05090e1013202e487180bf21b6063c14b80431eba03bc079854f1f9503be05090e1031e0a5c724874b02d64352021c06907f603dc92e8042817f02e487190e5007a06c42398cb721a202fc86e80ef1eba01a41fd80f700864cac873883b0316063417b907e81df439c05f90e5036200f42398cb701424384868863f21ba00ac80b803d1d46435420f86db215a076c762880b0ee23f2c0428edb08860b6c24940bf877e43940d8803d08e632dc86880b921c6028487080990056405c07b80bf07f2437c873859326720a4426b9173209d02fe0159017007e43940d8803d08e632dc86894370e164c2c05f831d1f9502fe38583450e121d9c0159017007e06c401e8473196e434405090e1101e098c873937b002604a205cc0b921ca02fc05090e12796437c231806f013200ac80b803d08e616ec249844302da) (ReplayFast.packedGroup 6 0x2c0c0648afc810318b490184870186188431780810ef220dc41840818102266c1c78ae915d603262138816810303240408af302862b92064caeb02862c4a040c6550ba2197c0408ae90a3a18e49158701105e20543228313158d0206213808081870004310862d0c5e121c0048a751af6480c5928afb15da2c1c58b80c3071e020628a88190ed20202042c65f10de215479b40818caa361a00ec00524c9000604280010bfe1a147584001841e002480c86ef0002026c9c38eb0800300043778081010a15bc65f4001810a01dc007856f01921884316862f003a0be42ff8e67026a0002042c077001e15bc310862f01924f0431686ef090e17f4067808514e903262b785270b8d030e5928b17084e2bea05dcc5514ed007606e802f045600c406f83e901a2007404580cf131625d44728233129101de03b80df01a218bc2438009244616dc36c862d0d0a00ec014848b036237dc06187de80ef18bc00285b70902121c03b81b1100d01de4a2862d0902124424385b70c5e00a4310887d0176002491180c900ee0a7440340c98c42464c9c386d880ef18b424385b70c5e00a44a284810b461244310887d017616ec00492230192055437780771bee1b6203bc03b053e01dc27a91e68193121c2408343100d030e4038cb72695003e243800e817f15bc2b0935f25b502ae32b8eba801f02ac007862f27ee02fc9c391ac817f002480c40ab8c5a003c90194ba811f480c3178aed114a216a007c62d001d015e3509098801f18bc002862f005217142488dfb039a068c0d08487019e1bbc3178621001221f42cb805706220af40078ce329ea08ac47b81b7060e1ad4520400fa73e003a02bc0cf00ae0af476c82fd1d1a17fc115800f2381015e1178f55138d0026a7f808f041e023c316862f0c4200242ea80cf0bfe4e0402b83bb240629042a087ba811f18bc046862f0c5a023c05586cb1dc2001454088f311a22bb406781f9106220bc3ba89cf000a0904510865d04e60a8c56940ab8c5a1884317849110f9023e316862f0012023c0728e86811f3a1c3178621001217549c183ef0ade234473e8dab0b6e023c14d85d5098217fa047cdab0c5a18bc520805c801318bc055820b1cfa18842ea93810d96377c72a8ee1041e18b400284d50bfa00241a1808d0622023c3b280bf23d20302004c343011a246c00480bf236a03064388f72817f0d0c59f8f73226244cc1fb8a808157175410a85fe81430ccc34c8ba50d7a20e4351879b0c42121c05080a70cae31745c240a797f2197c5fb40a18caa19744ef409d83722562007c00f26ba52a404e8ddf1f66028204ec09d001e10ac47e813d1cce17fc1d78228801f029c1858623001d029e105809d1706029c05582cd040e083c49f85fd1276467c3b940ab8c5e51bc1258eb10a860aba053cddf0143500c2dc409d8a1618b43178513096618b431785130ade25f404e82cd21a50276316850b0c5e144c2b7897d0c42165453a93c1010b3a1c36c90910e86180c30283d31ae102061258eb080ff1264445407b87ae181c11287b680cf386427f405d876a516433683f722c61b7c8b240518c2e40ba026d0fd1efd012e5a28014809351bc4b8404586124da41b381771259010e3188004807f15c42b983ac807b00b40198cae8057036c0d58125007100560048409002900262728f5d002a028487080990056405c01f90dd0012135c01e90e508ca010c1fd90e309de413c085819b04d60142021c03d21ca0024015901709ca3d7400a804309624754387882925ed010e004803f21ba00ac80b90e31d160aaa01ec009007e43742728f5d002a00ac80b84e909e6438c26884da801300248468043007a03248724043802a010c1f4837f07de00fc86e84e51eba0024846802b07f6438c2e28d4d0382029a01ec01500860fa401184e51eba00248468ea3007a4e9c7e58b490db100f651280a121c2119401e803f21ba0db438487a3013900f600a804307d2008c01f90dd0142438401e8ea30886111c05b8fca808711c400a403f802a02fc2728015007a00fc07c88c8807f3a8c01e8015008a3f2c2c98471001242340158443007e413c0828043104a13941ff403f9d4600f400a80451f9600fc02490e4807f13947ae80f10056405c01f819b1e124f9c39a404588b2017405b4043a04e1ddc3f940158012423486f80150086389c20f80d680873a8c7ae8043118e440c7518009211a01147ae8043118e08c47e583f31c3e1a3422a40438056405c01f80450086028487090df06e20024846826d01863f2c1a281710995011600a8045001242340d0802b10650116004908d007a00540d081cd00564da2021c4d70012423400a802b104238c200ad0df209e010c00a84dd00fd005686f80a121c20dc4231904f002a01341ee80450e6a088c08d842e808b028487090df209e0054026933f07e60dc423180430056405c085806f013200f40a393b703320b6483f90db011242b40258045085e1f1437881db1c9a4342022c0a1008901360159017014243841b884630f621ed411191d5085e051c9db819905b241fc86d80459c9a0f12021d04f21be0284870802b202e3d7401f8043009a011499f404d8086013401590171eba0054827810b0142438486f837108c602641f990e7009243940cd88b70e6a1cf411187b9085e0f7433180519052))))) (q (q (q (ReplayFast.packedGroup 6 0x39632c88010ada0e5c1a58f34817f051c74d80e5025202fc0924129828e04a432986a31349051e09486530da2051c0b388c1140a248c0b241679d36039409486530192276a0a3c6550ca61db43518a3882533a6c40a88010d32051c8bf81f902ce04a45dc80171d36051c4008167025245fc0fc94050b9a17b41c485a502d6222421b416b9d3620540a388010d32059c0948bb922fe07e42e685ed07121a4c392886d02d622144fe8327142105ae4fd8327141d04a631a81471d3620048bf81f904b21a4c9ae812917ae1c920b3ce9b100218d40a3917f03f217342f6838904b203944c886b90b4a272c9ae886d139a505c12b41479d36039435c814713b6480c74d80e51322051e0a38e9b0fce1a4c3518a39106215ac416872522f6281452e8583084e489418a855a828f1a8c4d286a3140a1a8c74d8693028e1c9419381658d0628620a3c6a30b4a1b4c21b89230d6e04fe0028a188253158c4d040e58d26195c09483290e4a158c4d085a504c60392094c2630b4a03944ca412593ae16940948125271d04a62b19048824b1ae42d2850b13b248444c840e58cae03943498801024a28042b18725065627dc00280f527be52dc1a08ddd209104963c786570d721a4c194944f0e4a10dc40d85630dea27b432f8a5f24061acc0e98a5c81cb1a64349858313ae280432b83290ad2290c418882f0f1e1c94a27881b13da095c67c84ac817f160c4d04049817e01245158029133102fe07280498252051c518813f00920c9c4fc40498b96049451786cb0db2158402484fb0cb228848c88998809307e40a38a31069a179c34a8125145e1b2c07a80bf0db252a4024856113ce2b0431389f9068628b419389291c0219642f5823914420a0422e8f80828f179c418882d107245ec3cd80f50d72049443f887b13f20c9c81e935122fa4bc415082a708da064439487510cd61804319412fa4f64112092c125025e197c09fc627145904be4cc813f009204bc0028a0d13f20ccc1938a2b0ca61a54513814714521904770415582b61f0a0a3c5630b061b9a09fc00501ea04bc05f89cf14562834151824513f104be3168124825300145064125933228c444080f5106220bc0148801102a28ac4ad93df0ca6173475a8389139e07e413f88890849046e08d85831a15046e2d284370492412207ac11b0252049436580f4825304bc08d89c7131e04a44e084bd028626cc09f8487137d050e15e919106124e6c102935c827f26f408d89c7106220b48bd858322fa26c2097c98f0cfa464407ac11b138e263c07a8129138226dc77089bf11d23a6a092c129138226dc32c89c70d32263c4e285cd1d6a3bcc0fc838910da139a08dc125023626dc2b389bc823704944c7811b0ae618c420c80431366460c4d889bd066615941ed89b924e20d0a092c98f023615cc3188419008626cc09489c11d0e27142e6865301ea1a5409289b7230626c44de83331f1a0f6c4dd86a9068504964da80f5025227041c891e0823726fc02189b3024a26dc2b5811a824b26fc4c780f50252270434a85791d0e26c44e289bd0666194c87a86a10249046e08d81258c4e270a08dc129138226dc08d80f582522704368812501ea26e4004812f138e20c44178801131e54b4a8c825b02760b1ca2440f58956049436986d10252270409789c70d3204fc4db84e7088a225c4dd850b106220bc40084bb293e049c4e180f51e6904fe09f89ad065226c209fc12f138e04a44e084bd106220bc40a88010d320494368886913620c9c4d9898f06122ee40e5839f138904be3188124825b1b4c2c2850d06a1049600281248257147474041298c5a18bc014898e824b26cc19389b08237472c31889b4822f175c2e98e54807b007c01e410d8d3a0dba029cfb300a5042e01783308213489c94e8c39003e46cc1ed803b0c8253b40d94105813e235207ec5d516b902b625280ac81f30cd481d40f7915a34f207ac2bd120d03c6031905a81db14a4a9240e58c5a28aa06ec6531771035e46c866104f50346952801481971f5c3f3807e81870c241b140bf945607f44e740a186161abc15e875b04963e946f0408f91fa4b42004c5370a52002452c853314d622a42858417011e15dc959813b14e2267c34a8a6313c2196c33783291415023e00485371355003e22183ac801318bc00789a5001233e40474009801e14a452980090a161b04416917b14325254502408f811e003c31789a4811f003c00485290a160d0452989ef0b0a398c502408186225462007c485001d01de1d585750a6614a4a96813b029251c40e08dd9049e4a14858400f801e142c360882f100201dc1c3952d0d3207e48bf8a3d025a29ca03bc6c1105e20041d681f922fe26a2008c1f92a59003e36580090a16387c0b74009890a142c299852914a240b441788010c5e299451b865913460e1ca968ee914cd000624380c90012030c067862f0002003c0088b8304162c5496c90670b1e02845674011800a082c570400f801e032424380c3019e0004310862f001200141058abf01021b3c582400f817e01dc007850b0b8e158436b84870186033c06485f9000218b43178009000a082ca018019157e395404780110a22028475d40bf80ee003c28585c70192030c067862f00120d941058abf017d032631692028103030c00086210c5a121c901808115de) (q (ReplayFast.packedGroup 6 0x3ac42cf40678a521ad424f87bf11be3b5c36b805f03d2026c0338bc4813714a424f8169229a3b240a6814f028902260b18089033e18ca044c04f041202246fa849f057a022476486b5009e058c1e0809b09a604d48ce906a813700ac04486b5057a15dc24f8ec902c6353c056804f03d2026c06c9169239e223206cc14b04f9026e04d8fe11d72477c8e88f04815b022415e861313090226027802b093e1b5c056946f0496036404482cd09a50366027849f0dae51bc12580d9059a0bb49e884d281b302b434286b50c3d022634286b501b20224125861f05da0bcca2f40ad80161b5c027802b05b2127c26b83c907ca0f9c8f29375015a1efc26984cd110649e4277896928de4b0421e86eb049618ec1f882ed08ca043c9c3854d04ee3834146858126364ca2056d19d093e013c36b905502c60f0401591e50d0a0af460282030eb64e1c16680b30bd1013e0278d7d009e065c9ae85291bde0af4015849f015a13346a883a11c1606840ce94050265068635a821304f64244129803b1b220bbc201419d8056058c15e86b5093e06844c240ad809e065c6f7802b0d6a127c36b81ba80cf02b414c8066832f14a40b182bd00561ad424f9291033a3b5c9a486d70762065ca0291690341062e5b993c682971ad40a68c07060d013e15e82d5057a44fc15e804f130a052ca028163033e329c2ef863282970af4027898502c6067c2ee8632809f068c312818b0f7e00ac16c84d70a8e163421e804f00d607041b48281164e25a41f8814b021e1cd437681d903b615349bc85548383070454f803b08e6220a0e0c43d04961ad424f85090c7647940cd9014836300ec176861e831750140b182bd0d6a127c264850528220dd423c912f078204cc9ba827b0536220c0d8847a8267127c4c28df30266062a0dfc1b906ee45220ddc82b042506e6125926d0075068e15e913f029a50140b1819f057a00ac35a8e0b0c660bcc936874122d200ec8f2861e82c70af474a82bd02c6261410594052639058e34286d71d86501c74286d7280e1a1476182bd034600ec0b1808d1d2a4e1ca3e81b38b02069e05e86f28347058c015820b2115022e1259241011506862f28bc51055067e295921e833b0e8476b402b8d961ad424f82bd227e25fc0ae85e30bc206843bb9369033e06740a687f1005638e40d183071cee193a0d1d1230c9d0686365849f12fe17842f1919d194d067e365849f12fe178415e815d227e1ad49b4819f005a0534782830d0a520fac62180e9224639dc183419f893e0af489f86b5233a0b9a0ced0a505cd065e20b814d0d6a06720c5c18b029a1ad40cb819d880a4df20cbc4170317007c0168033032e067447d81e503160b34a81419d832e0afc35a814d26fa0b34a378198832f00d40cb81351d81066625382c51136092c30e4197803e0234253814d058a00d435a819720c6226c12590652459065e00f808d094e05341628035005a00cc35a8ca723de065c9be8b29057e11e47638ef502c619ca0cbc30b0002493a0c7c50f0495062e1d385fb128d06062788e8c82a33e9c26e8ffc823b04740c593a31096054208ec49f25a2141408e818082a305448574181894e00d400f81811d15062e24f8e8b0a0a538c28140b584f602d20c4c5fd1dcd054600f8023268e05420c0d15b0bee213a0bdc2a922220fec1fc90ec82ef086c6254171891a01220b7d399161101ee14a807a82db10844be8e8282d7127ca5641659ea62222094c28f0c990436086862700fd0436503816502d61a84094850b021a280c50085830dc21fec42b416b821a280c2b18a0082cb05944fd8a070cbe2824365919113290596503810d140601fc0b280490c5a28143af89ff025201fc29589fd021a280c298804923ee2802094c1291329059e5018583140104a60868a03025215e42bb89fb140227f48fb804902cb18c403f412980fe18c420c86d900920434501807f0c6e092c28c85b10e3e27f2086c07f025205944fb8bd70ae63a1c07a8a0902ce487c4f180850219059e0b2812900fe2f5c2b985390a5e10642d8824b1dc10596021807e825301fc31880490002281409489fb07220594770899482cb1b2c5048a010ace4942094c00500fe460c34386cb0cfa50d412586c70b620c2c19082f48223002425f410d8c4e281a07ec56f12c2548a03fc07f13fe282c07e8001140602fc5048e7d0846043450040fd80fe282c07e8a0317f6282c3f78a0081fb044407e8a08824b4f7c07a40fd81fa20bc3f3807f13fe28042c5849b090e27ea088c6cb140a01fc4ff8a0b0db2460c2b789fb088a27f203fc11100fe28140148994822301fc3178a0481fb20c4505407f941620c44178801132a03f425e82bd00fe3bbc020849f1cba280c1c481f9017e17c450485c90d9625fa03fca0b01fa2654418882f102a200434c8111139601fc06e8a0880ff1b2c07e89950222272c4fe8a0b106220bc3f387d71402159403f8ee11bb9044650580fd132a15e407a8831105e20049ef8e87141103f64ca80f5141620c4417880113f6044407e89cb0912243402483971afa27f2088ca0b106220bc4008699141245fc9b78ef303f204444fe40fd93f619644ca8a0b106220bc400887501fa0f8c18891b50686072c18f85e113fa192c1cb8377226103f636589fb057a03944fe813b0aee44fc6be80fd1309) (ReplayFast.packedGroup 6 0x2914940807318ca2554699900f0a3a04ac417882d10721b4440087d70f061e6c25b86750cf2012c07c92eb1eea49fc2f891f30c0211b42c84073897a011c522800d250210dc2f38659025601ca023c047110a00342f38073008e0e4c10b86750a361b0441788010be201d441c879b106e1e6421b8e810da202744168783093219e425e806718c601dc25e948901f2162493f91f3129e1c6a03bc2170a361b0441788390f3620dc3cc882d0f0619e433882590c6a12f405892fd16a1011e03a800d097a011c6988c5f00ee32e448a8b7880ef147c25e8c5f04b2358c9e4835b1971011e023800d0bce01ca023c65900ea10dc033851f0fee0e4425786c11f4201dc4178835106e135c40087ad0eb21e641c685f5089611341fe8ca508ca03cc02380a51c860f7203ac437001a12f412c83e30d7233ec03d808119fa310432c80750d3e077c35d8d11105e1eb4447844a810312f41f1888519e2085c24c8d0080f700341f186b919f610dc25e8d031b76412c522400d87c6003403d80d326b2020485e882d22f6036425e83e301da30fca678c9481db0f8c2228c41299e325a06cc0d3010201ec25e83e31a061114522408187c6003403d84bd04361ae467f80811a32221468440d381a6086a03dc21b00f6034e1f186b9010101ee00686990d7a20bc21b8077105a45ec0338285097a096403d87f910721e6c41b87990f0618d4a688d8d0c52012c6d894950162318203dc4bd07c6207c5019353197501de25e83e3064e1a6435e882d106e45ec3cc807701da29143409353199101de1938a03064e32e40968cba801b003403d80d901a618a403b40ed910a280a069c6591f420e5c35c83e3201220b43c1901303f210dc25e85e71d760c9c619832725860ac497e8b5280ef036403d800d086e196403b8659110a034c66840d99afa086a03dc00d0cb20f8c10d806700f6026ca5e951d0712077c5ef407b87c601ec08d8a4480f7003432c83e3072e077c44286291a5100361f184bd00ce00346818bd3187e013c67e851b0d8220b48bd881f1e7e3402006c21b1afa01ec1f98067086e18a400640b18f1e0c9c197821f25fe45d404e821d06a9003625e800d18be0cd481d85831ab9003625e851b001a1fbc631400d8a361b04416917b0d32135c25e83351e7e00341938cbc801b146c97586c1105a45ec7168589106e1e6483083351e7e20e43cd8783106a1d7425e809d24fe0a2c6bb894f129a497c10c9419001a0b7a03dc4bd00ce2fcc02784370c52012e25e8c65066a019c4a9895507c61ae46bf900920762e9441c846d0cd21e6c03b86d106aa4e1407d819124be0864188804a80ef3aec1938a0280cf036403b83e319f201ec03b83e3106220bc40080d90cb6098c2f38693075a07e480985f5071200149b48309057a4e74058849d02ba019a058d52115ee495c58d407b80ee0f8c16c869901b2196c13185e701624d74002936906124e6c15e81f9273a08441f98def2026462424e801503ae1dac5858b1b0cea173c84b858500f6138a058c07707c633e406c407781b2196c13186b901da043c418882f100204cc2bb85e7027649940fc947119a617d4058838904b601dc88c413381b203b42bb82630bce1ae409d878b24c9043e07680d904c61ae407fc3110b5903b632d869904c62afc9b19073106220b48bd865b01da2a2453e82570b4e45f2076c83110721e6c62e93f881b303fc1f182630bce4d749b4830903f24e7409382bd01b210dc32d869910623aec8c49013105e0ca433a87d7153612e424e8cd081b310dc32d82630bce036435a80ff26ba00149b4939b03f24e74093821103d603b480983291bba1b047d6882f0cea1f5c25c8cd1020f0f8430f40ff81da0cac12480ed06520cac5a680ff01da1b04417880104c6001c3148bcc81ff10dc32d86b901fe2b9c67d40ff886e196c360882f0fd203b419580ff03fa478c7d685c90cea324c41784370cb6249c5228d1302c2342a07fc9b5124e2d8a06cc4370cb6098c2f386b907c6086c12c80ff020e03649e4862b11da4b0c0f69529026e1f642d485b505ad041e1f186b9065633ec21b865b04c6179c25e89670a923a045ea40ff8c5203661f184bd01b203b634c84370cb64d8a06cc65b0bce0cac06c901303fa2cf206ccd291a222214682400f81da003c0fc80d901fe2a2456d832b054620c413a882e81ff003c0fc86590ad62afc16b40ed81b2196455186990ad62afc9b140d9954a197422190570cf502b6a8481c68113026c0158088813704ec02780050056013c09c809b0eee036405680b31d7a371c75683b281b315dc93b804f005102b62bb849f278e013c1e0818b20aa0a0204dc57724ee00643bb849f278e0e2495383a9185e026c0c38fc50fe5026e0518a3f14e229ac2b586950ef6243a044c9ab04362692041c0ff06cd013e20985290056098c3df8ed7297a03b402782cb233a026c044831104ca2d1460283df015a0d0c0418177187502b695c93a10749026e46f8ed7009e0b3485c81070f9d02261668962809f237c76b8867050100ae24f86b500560af40b1804f011237bc29480670742026c342915b087e00ec06c86b5248e523c03186b50159036603186b502d202b60a681bf05de244a04dc04f00560af40b1808900ce1ad424f81e90a52322c0b4814d00c60e848e7914d029e))) (q (ReplayFast.packedGroup 6 0x2449ae8094812302040488093012b0f8c488809d1249024e04a8093012e0c249b481e71fa62c9c8404091800a025404c8091123a156c2468a028123020404883e3013a2442048ce870ac207e40028091012a026404b830926d2227c19e8317065a0c8c19286d10cee19e42f7855d12f5027604a80971ca1020605180c71186020405188bf013a025404c8e4f1d6222e2063c0a3012a026445f855b01031fac3ca808081631a544ce40818146020404a8097115e3a5c45940a5812a025c74b40a3914e020406980a30616028c05280950132024c7f580ed2105028e05280a3012a026404982f5068602c406a8901066a031a06ac0a3014a02c41a182f5012a02640498333018f42149148ff08163025404c88ef122e24e4482832911a61e4c3cb855b126d02960518095018e15f406a80a511de245c482832911a6498ca6640a581aa031c2be80a3012a026404b80b1014a3a5c99b87930ce21a943cb855f121502c604a8097016223aa06ac0d5018e38e4357896901220254049920902620c2c15e94a91f6a0e144a0921681ab031c71c80f2818f21cc04b80c7023603e40498fdd02e603549048343120a0ce488440d5818e025c04a80d9266d031e06380d481db05cc90440c7825603e408d80c70d5a1804049809701da3f541a181a902463f4c12385031d2214c41e340ed825a03b4087412d866a4ea2087c90506662402076c093012e0c2c7e940c7818e03b404a80970b0a1a8448c8e6d1269031e30080c7023603e40958093012e3f5c3038fc9021e22847ea410f8126025c08784e1191a3e7a08dc0f90146494c318811b232236d466f411b8c62494c8c88cc681f3028c07980f904ba097c0758f2081f3025404980f902563efa07cc0f301461be404a8093023604ac7d5812d1c263ef42d580f8825b025404986c71f6904ae2378453020218c4249411b92d2025404986270c6208c444e83c71f5e3f043038fb881f3028c31680f881e703cc4b4919108de2d2a07cc095012e24e41268a0311f2260474b865b0f2a466436a40f39f62028c75440ed812a025c49c8a031cda036635080d58c4e2272051c0ed01b2028c7dd80930132025c7ec80d51fe222c47c440d58132028c04980d92006035409640ed81b2028c06a8093013203ac7dd8f431fe2026404981328147035406c809301f203ac0748475068e046c0958e9301463b3409186cb086a192434880f30d5e1aac0a2889d0cc2052c07640f981f2046e06c827c81f3035406c809301f21ab435786ab068622740638661025603b4749811a81f303e473b812b1d9a048c05186cb29a504ae06a80d9012a024c7df81391f8103e679486cb112603e208dc14b028903e606a80d90126141c21c898d006a04ac749928501e60514087814b02a203e408d893881f32dc407c87f50b5d052e08780930dbe3ffc2708fa8828b024c7f98fef1f4613844b6858312d504ae06a80d9012a024c7df8fc10dbe3edc1748fb481ab03648e1812b01aa03a40d581a5035e3eec8fd81830b3250542988c76825703641c591c30132024c7148fbb24763b3464080330d22167c0498099012e3f640758479296604ac44e41398dbe3eda099d003025b1b7c800412b9c6608ac7e7411b8666280a087c9350666246206cc0d912d2387c21b80b3021e03e43ea811b129e24dc48e895f064e1a5c39186590c5a25ea08dc0950132156c2c1879710ae046c48b8933299a126443b89048237025404c855b0fd61e5404b8e9710e5043e04a8099012e24e44bb8a03148a3ccc74b40f9812a025c3c680f9126e3a5c48e40f98fca025404c855a81e73a4c28386ad225614244c680e9024503660ba8e8701b1034e2b980d325ce036606c86d881db3f4480386071ff9036604c8093012e25a406c8e1b014638a206cc96926ee02cc9dc8c0704c200ec075815a81a7026404980971dc225a492992c48163239c3529336814b245c48091a711ad028e7a288aa813b20f44b440818086229a03ac10d00ea299a03dd397134d01de0168035180a51c202fc67f243e1abc318816d04961c5c15e8e0b00ee0b0c02f91911d11017e357921f0c6205b41258e0b00be01de15e818105f61f2202fce0b2442017c90f86af0c6205b4125871710d60b4c15e868b05862124089814f1d121b640be8db512121afa03ac30b14ea20c441c879b105a45ec44e8075064e4bc49a8917d207a11b414580fb0b12226405f863c80eb0c2450d4047805604ec2a18c46801b179c35c821b04b20034023857700ea196403d80891ea6012c893838912ce02042b5851f00ee1b02040c5e7001a1ae41f1825900f6011c10d80891ea6012c89380750cb20e240ef8c7914061af441788010f1e17d40fc80811a524f846444081808e0e1c10d407b80ea1964033821b008e003403d8be70722077c1c38c1680f701d40338047001a02045d787f70d3201ea040c3e30d3e01ec3fb80f917a101ee10d8be50ad619642bb83910a3e1af403bc82f106e1eb43cc844d194a028c0da923e80eb019c25e807517e606b403383e3097a01d45d8869f0d7a20b48bd8e2d17a501d610d8259008e3d4c02585770bce1ae4044800d00ea150c6a8407584361ae40068047097a179c04482591ea6012c893884b27462e1c039c28f0c95012e25184a129f21f7401c4047801a12f421b8075008e) (q (ReplayFast.packedGroup 6 0xaf4002909300c6008a00fc37510260af4002801f287e03ac1cd9431060d007e1ba8813057a001400f802d81d60e6c1f391fe803f0dd43ad8055264a007c01682bd07d6174c16e802b016a23f202ac813057a0014365824b025e0c1c1cd80a28063006c1ba8813057a00140188055029a047ca1f86dd0d220e6c01d40558eb60dd4409806509ee25fc27786cb037d00c600d80310c224b2a018c01b006605342ce868506ea204c15e800501be00c48e7403380360dd401985df1c2900ce019875b06ea204c15e805500b2019427b84ef037e1a42032d43f01d2054a02cc02f00420dd440982bd00ca0fac1138303060e028c02c8ee280cb00cc017802106ea204c15e800508ea0e6c01d83070602510c113830b07da00244c280cf07850166019802f00420dd440982bd07d60fa4113916906060f0c18580091cae033a02ac02106ea0af402a83eb07d2057442e405588ea192a01ad1830a8500c674c802380c252a4932401b803600d41c08023057a00c401b837d00aa00ec4a3837f1be64f0202ac01b07020dfc0118035006200dc15e8005011a015404589471be60e6c1f74055806a0af417882ef1c3210f494283f1014a1602023c3eb26ea011a00dc05508e2238470a94350146006c023c2bd23a213dc30c93e28037026423880052806015470a943511c2028c15e805900ca006c0d48047013a02d40199284813b0014484404788e2026400d8f89000a500c03280551c2a0c2c0fb8039022a499200dc0550132016400294031c2a2384023809d059a006c0fb8e771cd615e42b98cc6813b1fc4a7981850b86339a023c06500aa11c4002940305de3854a1a88e101460af402382cd0fe22bc401c941b02162afc04e404780aa11c4a1a80a3008e026423880052806015402c8281157e019470a943511c2028c40982bd013a23c4308941280cb015423894350146019436c4047857a011a04ec32d06160014745884701ea00244c886e9132d0196002805501320af4238805911c23854176809d017650d4051830b0ac218840328cb712124f2455f91d103e6127c06982cd018e2fd406540d381a634f401f800881a706dc5bb89ac80cb0af405d802105da0014a0194350616034c032828111e21c3406a85710a8a34f40db8b7714f103561d6800881a7039c31085610616001416682091dee2afc9e480c7198e2fd49cf80cb908e419c00440c78ac20c2c79185711a7a00245909066817704dca32948302fe15e4a05409d803e4a1202cc8e100b211c4a1a80a3057a027494240b586b2174c108405988e20014a018e15286a238405182bd0176031c02c82cd00360d6487f80b4818f0c2c00288e10176500c3f8803900b6499205dc471286a028c01080ee81473bd49ba938705de160421e80a307e202960c986f28147489c0d34099a86a11c408080991bee4dd204ec4a70189026604c8e1511c20af400288b127c613dc06240998c32385202ac09910263854470943504960154002940303320af4113861b0c3a00e445a9181284d02664098e1511c250d41258055000a500c0cc82bd202213dc04c906b059d026600294f080ab0af4746805505fd001e8bf8dcb1826001c5ce4093a27e24fa026c3190099015627b861c808f11c40f990688013015404e8a4d13561a5c04980a3013204340048a1f0ef6011c0648a3f14e202c432c8795061e0d7c3ab94688133015405180090ef6029404c8047135501560518009143e01544d540a3814629c4052d2031355028e04e8a4d0012287c07a810d13c231743cf91410aca298a004c0090dfa29d2004cb8314e21a540048a3f000a043407a86010d42172c051935d13ea0864052828101ae153c2a686d90aae1e14400949d293e125420981c5149902965c18a71021a002451f89e1013a0ca44438a4c81472e0c5388009147e19640fc8eb7013a29343ff87e522f6043405180a514d6298c2ac831529d502964d58b8314e2002451f865903f23adc3ff875525ce29dc05d864281472e0c5388009147e19640fc8eb7013a29342b687b328e50026002810d14c618bc5388695135600242bc8047149a3a1c75589e1093229dc0a183290b9a09e44fa86a50f22441204ec0091355024e83c8009086d01561a680c914e200245268047147e0e5c2b685731d0e29dc3bd9250808f12140048a4d090e29ac21b8d3d14c64a2c0658e7a801322a42bb813b240600242a580a305a213e402a80b31d7a061402381092305015609d80090146001450f88a9240629c407a854b1cba27840498809024a001c53b862b14e900269018a71027628fc32c8009009200141c8926503f2015486791cc80ab0024002877a801322a490185772a5a002404b8db900aa0274a38812881470024a284097aa5a54641638096813b29c404e89e1014603d451f86590d2a2d5c50f8093219e1b52051c32b16ae287a04ec9e101320ca4086409994d603d451f856b14e229dc2e686530d2a1c843ab8099149a02744f081fd091217cc51883890012096c4d5409d94e229dc51f8099149a194c34a8a6b0ad61c8c3f2808914b2161424d8a62813329ac2b586530d2a49aa04bd13f1cba080c08840938f3631740864081810220bc04940919dc20032040c0810d7201fc3c780a5012102561c4816481230244049c8310101024643c8b83105e1f9c3c788010102) (ReplayFast.packedGroup 6 0x1af4417878f163e4f241209175159500e63a8873b006600e403682de80ef0b6435c860118b2086c19a903b1632160c588407581f60644011406982ae0f6a032c00500360062031c51d285101865498219154d017e318801a80bb006c12c86cb00363b8410d40598c5e006a02ac601066a0864068913680a30204467404781022112020c081265900fe04086f6807b020425440398102396a019c0810e5100be04086fe805b02049c5402581021fb2011c08124bd007e04082ac803b0204930401b8092003e007801b0b82009436c401b80460c2c0028c4d0046007c185800f004a006c016802f00663e2c01c94d9003a07e400291ad23563d2c4a582ef01ea00241da8d3910620d4c11f8834803b00e400e4033805e00940078023061600cc01cc2cd1dc20352019c00f003e5364017802d00360094011830b09021b6427e940b1c6e15cc423808100d2003c2d2801f003601548ac915d22be0644234828b10c500be243800e805b003c2438023003e0c2c007801b004a00b401794d9003a169415e800109021b6431984fd281615cc35994bb131a00cc4238f9080670fec85390391ff6458c8b08191017100be166848700021b64758803f0b0d00b61fa83f7001e121c040806f004a003c2d284810db213f4a058f991ee23e5c02a828b08d603ec3444025803e006c0ab86030b1a00941fa8636804b1b5c343800f00460c2c00f801b0b1a16ec2e28483004a150426982cd0276046400440258c0618ec234806f0cfa1b2c34392d31e0a142491d81b905de0bcc1f891c520860f6c2148443069e2592007c0230616007c00786870dae00b42a18545008200ac26982cd004900b600f80230616003c36b80f7286a18da007c0230616007c007802d059a00bc023803313564efc3608437105a20dc8bd87990072232c522803d0db2188422880751cfa26a40b79394807b26ac36088370f32232c41787d7134a0e4c6d64039805e008c185800f005a26ac00d82bd007a01443198035251a080c104919d00710146007801b007a008c002801f061600b4166804728de4cf406d80df2806167c02e40478a263a2c69e4033801e006c00f802d28de36d4017898f00661884219817b0efa3e446118f988067003c00f801b004600b4a37830b000a00bc4d586c1105e200466394bb03f20af44d28633006a45fc8368209233a09f44d4843b1cee168402e402f801e007c011802d03f20c2c12d8d3d232200a431980090d8220bc400802f22021f44262402fa2fe051c532402d80460c2c004800f0036008c0178103061600149328127057a5194028803d005a34f421b80cf0c661b6401988670af212541408046805f008c185802e80ab007c00d943503a10146011830b005e00a42cc801b003e008c185800f005a34f4a1a802f000a499409882bd28ca18cc35980330d16187c176805c808f1b0441787d7097218545ea906680671acc15e86911be6184c082402f9356009409083ac805b008c185801f10da26ac6fa83ac801f008c185801f057a150c2a2802b130a003c81a82d4804b26ac0678046801f150c2a2850b059a3c940208823000a17e431989ab02ba1a4c00786c1164254e498a40238046092c00f801b244200945cd8920804b007c011801b04961d9478e9221004a04ec00f801b00461d942a2862d0c4e017a012c01f0036008c3b2850b0496382c002802d131e00bc46d89911eda09bc15182710c5a287c2a19067004a045a017c02d2442007c00d80230eca092c15e86d9098e41f429e854520be189c3e5402d803e006c01188bd0ec9008ea378e0a803f008c31080230d661d6c00f801b057a0014016802f04963a0c03081132916130c348876f1be500be00d801f004600b415e86b305e600cc1bc802f057a006c00f8023005a1acc179803322520b52017cec105a900b6359802d05e600cc35982bd06f200ba016c0630d661d6c15e824b06f2062403b906d005a00e2011c0230bfa18b401480cf135500c694782d4805f018c02840238c660c2c05087170cfd007e00f830b005e00c40118632806300bc00f830b00360af400286b30062499402c93e3044e1884a0280550502530401d405586f2015202cc30b000a499435982bd05da0014a0186210c3e1a142ef837b00ab329ca454031806200bc02c8131057a397403086b30eb60154310948a80ab0af434383b900aa4f8a02cc75b000a016431088ba80b3018435982bd026a130c02a830728060ee46f940558d660af411386f90c262e1c1008690808f26ac01ac99100ce2692018c0a9005f007c185802f0d6614d2017c01f061614d4031875b057a17f401782dd077a37840788459270d00be2fe801b0062080c0178ddb089e4e8a018c063029208442ef861e805f007c2fe802d00c60b3400d82bd040600bc9d18e990e8206c2017c2bd0126006c01782ed006200ce342861e80630c2c0158035123d00be185802b123e150c01d9182805b018c017919d0421007e15e8005003e1acc808830128060b3c11386b30eb6092c15e944303120af48a28076803f0af400f83010d5e14d49fe401f803e18cc29a8023819e002200fc2bd0d5e0c0c92394a8803700c4019801b0eb60dd440982bd000a015400f802328063a6483780388047006c1ba8005057a204c0198031004600b40234023803e0dd43ad80551026)))) (q (q (ReplayFast.packedGroup 6 0x121400d80268033179c2b980011d0e006441882bd105e200400f8a1101ca2d845e993df1a0d0186000801f9ea6007a01ac03b0bce00d202ec5170e490156242800080a718a4000404d9bfa3fd45f9404b8d7201fc85a9512808f0af452280e517e500ee24680008073123421b402f8cb2021a014c21b004f00342b98e8704b1007e2998028803b007c140854f003e09ec9bc8281015e01c413185810496153403682872676007405e86f306c90076365834d06ba16cc01d83f102b6488c9918de908c2007200fc01f0dae11041b2854f004d007e00f824a805b220c0aa401f869a00b41ed803b08461bac03786cb04c616041449323005e056c9118461019a007a017c6d70d9602cc1d98f45059a334a016c35d036500a609d825b10c24aec1c181c92a2e44ea012c559000d000600d8000800b1a2c26740018022033c1078065000a1ae40248001100617f491b86210632207418880151eda263c4d382370099000601c802f004a019400886a30d7200a431088031062005441c879b000200b4a26806080031ae400880290d4600146a980650c4200944018015000210dc01c8ebb005a018432e8ab0807300bc01280110d721a6435e882f105a1f5c8bd8029000200e452280070b0638b4559402f804a001402486991422147435d882f0fae00bc01cc01100a61a8c03280cf041e0cec024851d26ce001a017c0050d32012400886a31422147401280650d7200a4310800115ae200c01780150072306c5b040398a3a20c441787d7071e12dc33a8679106220dc3cc882d0f0620d43ae8a7f15be2b6c10c860b066e09a2017cc3f175a354c0f7402d80221a8c00286b9009200a400094fb2a3e018c8338a830cba29e2012c6b909f10046008805d001900460088005003204fc016802f0aee3d4c09d8165188e1a6428586bd105a45ec01c8047036a4cbc01240479d7a061c9d180af298201ca01cc005002200b409f802f01361a6435e882d22f630d463d8d43000d00b6002802d005f01dc4f7402d800a1ae407f8010804b38b43658ee102cd008e2c18006802703ec011401180221ae40028a19064e01fa008c0050092291c35c86c110721e6c416878322f60c4400c86cb0c6a27bc6258a1900ee484c3808e6506aa03d4236828b276a03ec77080390a8a0154335400f8fde001e00780071429003e0088004800f001c316800f14b900463188006801f001c009801107e6003c4f6401181ea00940428a6100220b644d080250c02035c10c8007066a0d341a186cb2322387c74385e70c62176421290e8804b297c3138006802718c4024401180221584003833505b20d3436c83430c6201a2008c3350d2a00444eb83a301e900464d086530cb229844498a34800f00bc00480070022006436580911341004600486990022004c012901d01e900960088013001226840128099005a00040148341086d00b600982630012012c41840259342480c66e4013802600440048831105e2054400869913421a8c00d8a5d01ba224404b8a3526de290a009cbc7000e2f640088009106220b48bd89a1064e40f4978917d0cbe304400985ab04ae511c0524013800e2f641938009207a20c441c879b26a203ec47a882d22f645f40c892f10516004433280468023002441888390f3620b48bd88350eba20bc3c782d90d32001c008808117b223d45e38327207a4d44978917d03220a2c07d846d004a00b491a929f0026078c0af88a281030024418801113420284901804b0d960202050c011001220c441c879b000e34946708c1318ba2e72040cee100cd012e41c879b000e0282017c9a124062972008c9a1015600bc2bb80111d0e3722008c0b5005e00244d083870aee20c4417880100223a1c6bc8dcb12ae05c2008c081134200bc04d8009106220b48bd882f10023d4c00880b100963384a4a8db2802300244d083871ae6370c32c89572026004402440b1906220b48bd80b1197a52546b440b1934215dc41888370f3220d43ac882f0f5a200432c82c10092546494c952c810300bc00489a1070e001c6918d01012a3e82017c02f0162020205ac485003502c69f491911341020601780ab19ba002401782bd106220bc65e80e5199500be0558009134200bc1938923003618a42468327001210dc2968a350cb22972017c9a10012001c6908d2514221b2c7708d1f110a4644680402586660c9c6c983230cee0aec15c815f0e8e1d1439d8025005e19ac022c06f0c19001e05880b500120f8c3008831105e20042f389a126ba07e48098045000e224c040404586124da44d0804506923a1a05ac00901620f8c05a80b926ba0c24002919d113e0cf205cc9a1001202c41f18309260233e42cc853f149e452c37e8db0816b002405883e30bce2684002939b26ba08440f58a5f0d664e6c184935d0292041c46640b194ba03244d040ab8d460022001c01b000502a61c98048814b1b3c0ca907481471a5432c80b1232e47848e687050cee3082050cb9919ba303c62e8d20813b183c30686df2971026619480aa81070264184801b0106079c634824b2306073a04cd19d0d960236184801b0db20d8422d833f091d020e18481e70105022e900903a81032574a3b865b17e101de16c821b00ee515c64f82b305b2006434f8b6b1896486469793c90482237435e407780ee0b6410d80190d3e) (q (ReplayFast.packedGroup 6 0x4c02082b7056a086419a82d90cbe199c33486a10c021e143c487050f0e20043ae88590f425064716835506ae0a9c0c88033246a1ee402184d7005a00a401f81ff003217c2016c02d083e104c1b585f104723d7c3308f6880831a84413878525f9004e2e58001004e0cd433386690d42125433c801304324bf4170920b0f121e1c2be81910eba1e84a0c8355079201bc1b984df008213fc974802d0005004e33c83350d42004c171878900ca1d740368044802700c424a8001004e01ac0a080130afa140c00140138f3a44e40c6801280cb1c143c388590f421b941ab807506a9005617580148003000400a406380721d4a02cc05101520162017c02f1ab501860178bd680bf00bca35405d805e2cfa02cc02f189501560178c3680a700bc8da4051805e1a02000c6c50001013e0178a10809b00bc50c404b805e286a024c02f13c9011e0008ab30c5a31c4329865918ea224c62f402780021b1c00a4009807e009c004400380060052021c0150062000a01cc05f00010096000862d171d0056000805f000200543188752802b00040118031286a03d401280150072189c46c402581ea50d406080238002010c000805f2369007601180251f0600748aa4025802e00947c24023a2a63e0401191508077189c00040399ee6430411c910e806b18b400040318c620002003c727000d00ae15986cd0da2086439882e10f0a1544003401b800218c429580430036189c356802b02d60f1c17a849f0e2e0b2470c80c4805700c4313802a806349dc36b852b1d1618b4356801b093e013c202928f011d00ae29590271d1618b4356811d0037016424f802b0d6a006c09e80010c122124a54401b8d6a00ac24f82bd00364a4476b86d7006100be0218000805b0fcc1ea4029879a0122013c3cf009100961fb804880470fe4024401f80fa012200ec3fb009100661ca8048802f0fd4024401187a60122007c5190091003608080b6801301ac028400587220122000c009001e1a8c000800d003e003c00e80530d9603d497394f90022005c6e789831406349c48a8333190e40ec15e857d1b5e519c204841b000a240a00bc011003e007400386cb25ce387c0068019002e343c3f74019803e007497386cb1c3e014c00686b9201236943604017803e0074003858300221b2c70f800d105a45ec912941d0a3600d2008c00f003a1b2c00f9191002e4674000847f037a123c00881c32171004600e800f003e1b2c8c88017000211fc8ce848f015a387413b8b4a801f009c00c8025003e0074365800d001e30d41948e87232215842bd8c66801f009400c8011003e014c00e86cb001a1ae40078ced1dc20ce46e7905914aa35f46d280231cc5003e00f801d0d9603d490c8ee11406387c6ee800e804f0064012805301ea00341e88c1c804b007c064801f003a224c006802717ba00740128831105e007c36586931dc210dc02e4027803e00749cd935d054a030a012c055003e1ae490185770002018ca96401f803200344d2401d80320034537803b017e003453240198c5e0002006c01900aa0094006868b0d1e00b41d6801d0406009c326401d803e20c4417880100aa00b41d681f922fe4db4003801d0d2654ec070401f803e00a2016c02f03f200b2017c01d1062009400c882f1002196404a85f4805b00340718024801b179c0168011091a0032016c01d0cb2009402a8019106200ac417880100020af401783ad03f217bc75b85c90072488403d86b3005a127201cc025003a1964418882f100200040178055075a07e42f785c91d6e0af494c86d70d221acc4d3402f8aee54b494c9396805b063c3484027813e024a00ec027004a015400c802d01360e1c00e8cff1a0a20c4416917b005e3ac4681907717b500be3658d07000e162c9ca401d803a387a016c21b00aa00640138083141d009e01285e70d7200640448027005a0ccca7c808b000214cc8ce80fc805b01540128019106220bc4008ac3070e330c2e5800102ca1c0ca964027906220b48bd882f1002015401285e70d720064044803b004e35bc6c094951989009e4ad917f071207e40b283ac804b00a400f8025004e00b432c883126da1a4c00388651fe900b60138055004a2bba013c025005a20c4417880103f20154017899a804b20c44178801005a07e4013802f22fe015451e801f005a07e400c82090406009c418882f100200bc02a86cb1dc207740128a37000e00d6420810c804b1b2c15e8831105e1f9c681893119ee284c35a800505ce04c43f881590049009e0008831105e200401681f922fe009c368848d148a292c418882f100200b40fc85ef0cea17240b08006804f00044188055091a009c522402d8002006402a83ad003e0af416a848d28ca00b415e952f05a900b636b802d08fe201a016c6cb000e22c493c839b235e00b2013c82f11d228ca00fc055002e00648ce805526d20c2485c947d06c24a7436c817901190066013801907c6179c9ae939b28e21e945f489df00320f8c418882f100245fc0fc935c803300d400084850002006400f8e9b0096179c3498bf500721c92013c03b00cd006602a8387004e006400340278bce018403340198bce007c5fa883126da012c349804d01c200645e080a725e1007e973801f0bce009c74d804b057a0194033804711d22742032c5771cba018e09d878a803f) (ReplayFast.packedGroup 4 0xe000803b13e10006018803500720004004800b00f2009c00187530036014c00e90f90db10026300865f001200e400640018c02197c004803900020036a1d89f2800303d40189435006a00e4004865f13e600e400489ef006200340fc80390002009c00481fd13921804a7c822d0006006c1729511280a543416a8ab31d8202a4182400d801a00c401c860111b20004013943500061d4c00d9511006a40bc18280590039003601c80090cbe00c4a1a8001004e00d430085471eb600347ac8661045a00540088017004207c47ab8de10c9a006c63f400d9ea2181c7ac4009801200c401a800301ea0b64029801b009e1a84026810d0b9602a40158a68801319a400680f5066a1a848d3944d04320a8c3d087630f0e1ef497e82df056a0adc035819b047608f404e81fb0062007c0148008801b0034193810c801b00d432f801301ea043401880030432009c19a860105661cc417087850afa1e3c8828241001a307c26a8f150c99003616c80310ea650d41ed80030036009c36c827d27c243e402d8f27001a0072009c0f50b960cd43508219002601ac03793f08027004c10c833500320b7c02186950b96010415b8219066a199c33486a109ae00b430688110f360d5401e8356805b135c0a08027079214042be879d007a44e200cc6950b96))) (q (q (ReplayFast.packedGroup 3 0xe402980350032018ca1a803901ea00440548f81004e007470a911d006e08dc11690e88023002c01c89ee8007004401c80550d2e00d453689f11476000c35286590ada0434193884c80130024580402b8012011a014c00915650096004802480430024542401f80122dd200dc00900a1006600483bc802f00245bc40158012317a009c009158900460048a48801f0024638400d80122d0a005c00104320cd479b86c910a619dca4d40078b964fba001c001000600ec536800b14ce015401880091492003c05480068017002435280310ea650d402a83db0db2460c7708561092e03d40258a3b00c2028a004c01b0085) (ReplayFast.packedGroup 2 0x2c00086a100c650d401c83db0dc646444288853005e20043de80571e1a17c2003c063286a00e400d83db006a464401480090042004c002c001000d000e01c8003002200d40028025001a007c00b85cb0d4e00040f0930300bd001601c801b0d420004371800b10a2003c00a802b1002001447140118006)) (q (ReplayFast.packedGroup 1 0x1402440018076018ca1a80390006000402a83db2322269a000c00700c650d401c800100ba0f6c8c8898e800300d401c800b13de00e405480530b96) (ReplayFast.packedGroup 0 0x31000200e401a803b004603d4026804b021a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41525 : (runProg 6 (evenMask 217) (s41525,get4 s41525 0) p41525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h14 h28 h63 h64 h76 h84 h90 h93 h94 h104 h109 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41525 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,Z7024,(R u1 Z4 1)⟩,⟨(R Z885 u26 26),(R (R (R (R Z4818 u12 12) u76 76) u93 93) u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 Z1845 104),Z5271,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2613,(R Z5992 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z4004 u12 12) u76 76),(R Z7333 u28 28),(R Z163 u12 12)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R Z4909 u14 14) u84 84),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5481 u109 109),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2956 121),Z6320,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4315 u93 93),(R Z7648 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1390,(R Z5015 u14 14),Z1390,Z1390⟩,⟨Z2237,(R Z5600 u109 109),Z2237,Z2237⟩,⟨Z3333,(R Z6652 u119 119),Z3333,Z3333⟩⟩,⟨⟨(R Z701 u94 94),Z4651,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1701 65),(R Z5142 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2403,Z5734,Z2403,Z2403⟩,⟨Z3550,Z6848,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3825,(R Z7120 u88 88),(R u65 Z22 65)⟩,⟨Z940,(R (R Z4838 u12 12) u76 76),Z940,Z940⟩,⟨(R u116 Z1864 116),Z5301,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6064 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4035 u12 12) u76 76),Z7458,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1187,(R (R Z4929 u14 14) u109 109),Z1187,Z1187⟩,⟨(R u121 Z2117 121),(R Z5516 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6408 u88 88),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4393 u93 93),(R Z7702 u88 88),(R u65 Z430 65)⟩,⟨(R Z1470 u61 61),(R Z5043 u14 14),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2264 u12 12),(R Z5626 u109 109),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3384,Z6735,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4743 u12 12) u14 14) u76 76) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1740,(R Z5172 u84 84),Z1740,Z1740⟩,⟨(R Z2452 u127 127),Z5770,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3616,(R Z6907 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,Z7167,(R u1 Z38 1)⟩,⟨Z1023,(R (R Z4859 u12 12) u76 76),Z1023,Z1023⟩,⟨(R Z1923 u109 109),Z5433,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2738,(R Z6168 u119 119),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4092 u14 14) u109 109),(R Z7522 u28 28),(R u7 Z305 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4967 u14 14) u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2169,(R Z5536 u93 93),Z2169,Z2169⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6480,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z493,(R Z4482 u109 109),(R Z7748 u28 28),Z493⟩,⟨(R Z1600 u93 93),(R Z5091 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2292 u76 76),Z5667,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3443,Z6760,Z3443,Z3443⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1761,(R Z5224 u93 93),Z1761,Z1761⟩,⟨(R u104 Z2491 104),(R Z5817 u109 109),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3661,(R Z6931 u119 119),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3974 u12 12) u14 14) u76 76),(R Z7245 u88 88),(R u65 Z70 65)⟩,⟨(R Z1075 u93 93),(R (R (R Z4879 u12 12) u76 76) u109 109),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1977,Z5455,Z1977,Z1977⟩,⟨Z2837,Z6244,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z327 71),(R Z4171 u84 84),(R Z7591 u28 28),(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),(R Z4987 u14 14),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2207,(R (R Z5562 u93 93) u109 109),Z2207,Z2207⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6568 u28 28) u119 119),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4560 u109 109),Z7819,(R Z623 u14 14)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z5116 u84 84),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨Z2348,Z5711,Z2348,Z2348⟩,⟨Z3506,Z6811,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4782 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1799,Z5243,Z1799,Z1799⟩,⟨(R u121 Z2550 121),Z5890,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3725,(R Z6985 u88 88),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3783,Z7045,(R u1 Z9 1)⟩,⟨(R u90 Z907 90),(R (R (R Z4822 u12 12) u76 76) u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z5277 u109 109),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R Z2634 u52 52),Z6008,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4012 u12 12) u76 76),Z7370,(R Z189 u76 76)⟩,⟨(R u7 Z1137 7),(R (R Z4914 u14 14) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2071 104),Z5489,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2960 121),(R Z6348 u119 119),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z387,Z4334,Z7657,Z387⟩,⟨(R u90 Z1421 90),(R Z5022 u14 14),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2241,Z5608,Z2241,Z2241⟩,⟨Z3351,(R Z6700 u119 119),Z3351,Z3351⟩⟩,⟨⟨Z705,Z4688,Z705,Z705⟩,⟨Z1712,(R Z5148 u84 84),Z1712,Z1712⟩,⟨(R u63 Z2411 63),Z5741,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3577,Z6856,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,(R Z7130 u28 28),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R (R Z4842 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1885,(R Z5419 u93 93),Z1885,Z1885⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6080,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨Z270,(R (R Z4044 u12 12) u76 76),(R Z7485 u119 119),Z270⟩,⟨Z1203,(R Z4933 u14 14),Z1203,Z1203⟩,⟨(R Z2131 u109 109),(R Z5522 u93 93),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3034 57),Z6424,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),(R Z4404 u93 93),(R Z7714 u88 88),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨(R u62 Z1509 62),(R Z5061 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2270,Z5633,Z2270,Z2270⟩,⟨Z3390,Z6741,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4747 u12 12) u14 14) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,(R Z5188 u84 84),Z1746,Z1746⟩,⟨Z2458,Z5777,Z2458,Z2458⟩,⟨Z3633,(R Z6916 u119 119),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,Z7194,(R u1 Z42 1)⟩,⟨Z1041,(R (R Z4863 u12 12) u76 76),Z1041,Z1041⟩,⟨Z1942,Z5437,Z1942,Z1942⟩,⟨Z2764,Z6184,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z314 7),(R Z4105 u14 14),Z7542,(R u7 Z314 7)⟩,⟨(R u90 Z1317 90),(R (R Z4972 u14 14) u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2177,(R Z5542 u93 93),Z2177,Z2177⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z6500 u88 88),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R Z518 u12 12),Z4508,(R Z7755 u28 28),(R Z518 u12 12)⟩,⟨(R Z1604 u127 127),(R Z5098 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2299,Z5673,Z2299,Z2299⟩,⟨Z3449,(R Z6783 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z800,(R (R Z4769 u12 12) u76 76),Z800,Z800⟩,⟨Z1765,(R Z5228 u93 93),Z1765,Z1765⟩,⟨Z2507,(R Z5824 u109 109),Z2507,Z2507⟩,⟨Z3668,Z6959,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7251 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R (R Z4885 u12 12) u76 76),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z5459,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2843 63),Z6260,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4197 u93 93),Z7597,(R u71 Z331 71)⟩,⟨Z1368,(R (R Z4994 u14 14) u109 109),Z1368,Z1368⟩,⟨Z2220,(R Z5568 u93 93),Z2220,Z2220⟩,⟨Z3317,Z6585,Z3317,Z3317⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4590 u109 109),(R Z7839 u119 119),(R (R Z649 u93 93) u109 109)⟩,⟨Z1659,(R Z5120 u84 84),Z1659,Z1659⟩,⟨(R u62 Z2360 62),(R Z5717 u109 109),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3519,Z6821,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4802 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,Z5254,Z1813,Z1813⟩,⟨Z2566,Z5918,Z2566,Z2566⟩,⟨Z3739,(R Z6994 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3792,Z7075,(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R (R Z4828 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1855 104),(R Z5287 u109 109),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u116 Z2642 116),Z6036,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z194,(R (R (R Z4020 u12 12) u76 76) u109 109),Z7416,Z194⟩,⟨(R u7 Z1145 7),(R (R Z4919 u14 14) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5495,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6360 u88 88),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u1 Z405 1),Z4347,(R (R Z7689 u28 28) u88 88),(R u1 Z405 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5030 u14 14) u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2245,Z5612,Z2245,Z2245⟩,⟨Z3357,Z6716,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4734 u12 12) u14 14) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,(R Z5155 u84 84),Z1724,Z1724⟩,⟨(R u63 Z2420 63),Z5759,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3593,Z6865,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,Z7148,(R u65 Z30 65)⟩,⟨Z969,(R (R Z4847 u12 12) u76 76),Z969,Z969⟩,⟨Z1895,(R (R Z5423 u93 93) u109 109),Z1895,Z1895⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6108,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z291,(R Z4069 u14 14),Z7497,Z291⟩,⟨Z1235,(R Z4955 u14 14),Z1235,Z1235⟩,⟨Z2145,(R Z5526 u93 93),Z2145,Z2145⟩,⟨(R u121 Z3058 121),(R Z6448 u119 119),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u90 Z472 90),Z4428,(R Z7733 u28 28),(R u90 Z472 90)⟩,⟨Z1555,(R (R Z5065 u84 84) u109 109),Z1555,Z1555⟩,⟨Z2276,Z5653,Z2276,Z2276⟩,⟨Z3417,(R Z6747 u119 119),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,Z5211,Z1753,Z1753⟩,⟨(R Z2477 u64 64),(R Z5791 u109 109),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3644,Z6920,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,Z7219,(R u65 Z62 65)⟩,⟨Z1049,(R (R Z4869 u12 12) u76 76),Z1049,Z1049⟩,⟨(R u104 Z1952 104),Z5443,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2771 u119 119),Z6200,(R Z2771 u119 119),(R Z2771 u119 119)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4122 u84 84),(R Z7568 u28 28),(R u71 Z318 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z4977 u14 14) u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2186 u122 122),(R Z5546 u93 93),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 Z3192 62),(R Z6520 u88 88),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4524 u109 109),Z7769,(R Z540 u76 76)⟩,⟨Z1609,(R (R Z5104 u84 84) u93 93),Z1609,Z1609⟩,⟨Z2308,(R Z5683 u109 109),Z2308,Z2308⟩,⟨Z3472,Z6793,Z3472,Z3472⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4773 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1771,Z5235,Z1771,Z1771⟩,⟨(R u57 Z2518 57),Z5839,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3677,Z6968,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3994 u12 12) u76 76) u93 93),Z7261,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1092,(R (R Z4892 u12 12) u76 76),Z1092,Z1092⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5467,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2940 57),Z6284,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4212,Z7609,(R u7 Z335 7)⟩,⟨Z1374,(R Z5003 u14 14),Z1374,Z1374⟩,⟨Z2225,Z5587,Z2225,Z2225⟩,⟨Z3321,(R Z6600 u119 119),Z3321,Z3321⟩⟩,⟨⟨Z680,Z4603,Z680,Z680⟩,⟨(R u1 Z1672 1),(R Z5127 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2388 126),Z5723,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3525,(R Z6835 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4808 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1817,(R Z5260 u109 109),Z1817,Z1817⟩,⟨(R Z2584 u52 52),Z5960,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3756,Z7003,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3808,Z7099,(R u1 Z18 1)⟩,⟨Z926,(R (R Z4832 u12 12) u76 76),Z926,Z926⟩,⟨Z1859,Z5294,Z1859,Z1859⟩,⟨(R u116 Z2649 116),Z6052,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4029 u12 12) u76 76),(R Z7441 u88 88),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R Z4925 u14 14),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R Z5512 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6380,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4387 u93 93),(R (R Z7694 u28 28) u88 88),(R u65 Z422 65)⟩,⟨Z1458,(R Z5036 u14 14),Z1458,Z1458⟩,⟨Z2253,Z5618,Z2253,Z2253⟩,⟨Z3375,Z6731,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4739 u12 12) u14 14) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,(R (R Z5166 u84 84) u109 109),Z1734,Z1734⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5764 u109 109),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3610,(R Z6880 u119 119),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,Z7154,(R u65 Z34 65)⟩,⟨Z982,(R (R Z4853 u12 12) u76 76),Z982,Z982⟩,⟨(R Z1919 u109 109),(R Z5427 u93 93),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2723,Z6124,Z2723,Z2723⟩⟩,⟨⟨Z296,(R Z4083 u14 14),(R (R Z7512 u28 28) u88 88),Z296⟩,⟨(R u57 Z1253 57),(R Z4960 u14 14),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2159,(R Z5532 u93 93),Z2159,Z2159⟩,⟨Z3071,Z6464,Z3071,Z3071⟩⟩,⟨⟨Z484,Z4443,(R Z7738 u28 28),Z484⟩,⟨(R u63 Z1566 63),(R Z5069 u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2285,Z5661,Z2285,Z2285⟩,⟨Z3427,(R Z6754 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z778,(R (R (R Z4758 u12 12) u76 76) u84 84),Z778,Z778⟩,⟨Z1757,Z5218,Z1757,Z1757⟩,⟨Z2484,Z5797,Z2484,Z2484⟩,⟨Z3651,Z6925,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,Z7232,(R u65 Z66 65)⟩,⟨(R Z1070 u93 93),(R (R Z4874 u12 12) u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 Z1963 104),Z5447,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 Z2789 62),Z6224,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4136 u84 84) u93 93),(R Z7584 u88 88),(R u71 Z322 71)⟩,⟨Z1341,(R (R Z4983 u14 14) u109 109),Z1341,Z1341⟩,⟨Z2194,(R Z5553 u93 93),Z2194,Z2194⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R Z6544 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z599,Z4532,Z7799,Z599⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5109 u84 84) u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2318 u61 61),Z5696,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3500,Z6799,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4777 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R Z5239 u109 109),Z1789,Z1789⟩,⟨(R u121 Z2542 121),Z5855,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3710,Z6976,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3999 u12 12) u76 76),Z7275,Z141⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z4904 u14 14) u84 84),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u71 Z2021 71),Z5474,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),Z6304,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4227,(R (R Z7633 u28 28) u88 88),(R u7 Z340 7)⟩,⟨Z1384,(R Z5008 u14 14),Z1384,Z1384⟩,⟨Z2232,Z5591,Z2232,Z2232⟩,⟨Z3325,(R Z6628 u119 119),Z3325,Z3325⟩⟩,⟨⟨Z691,(R Z4624 u109 109),Z691,Z691⟩,⟨(R u65 Z1694 65),(R Z5138 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2394 126),(R Z5728 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3545,(R Z6842 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z864,(R (R (R Z4814 u12 12) u76 76) u93 93),Z864,Z864⟩,⟨Z1827,Z5264,Z1827,Z1827⟩,⟨(R u116 Z2590 116),Z5976,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3760,Z7016,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R Z7026 u119 119),(R u1 Z5 1)⟩,⟨(R u90 Z895 90),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1846,Z5272,Z1846,Z1846⟩,⟨Z2626,Z5996,Z2626,Z2626⟩⟩,⟨⟨Z164,(R (R Z4006 u12 12) u76 76),(R Z7356 u28 28),Z164⟩,⟨Z1129,(R (R Z4910 u14 14) u84 84),Z1129,Z1129⟩,⟨(R u104 Z2067 104),(R Z5482 u109 109),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2957 121),Z6324,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4316 u93 93),(R Z7649 u28 28),(R u71 Z365 71)⟩,⟨Z1391,(R Z5016 u14 14),Z1391,Z1391⟩,⟨Z2238,Z5601,Z2238,Z2238⟩,⟨Z3337,Z6660,Z3337,Z3337⟩⟩,⟨⟨(R Z702 u94 94),Z4652,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5143 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2404 63),Z5736,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3572,Z6849,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3830,(R Z7121 u88 88),(R u65 Z23 65)⟩,⟨Z942,(R (R Z4839 u12 12) u76 76),Z942,Z942⟩,⟨Z1871,Z5305,Z1871,Z1871⟩,⟨(R u116 Z2694 116),Z6068,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z247,(R (R Z4036 u12 12) u76 76),Z7464,Z247⟩,⟨Z1193,(R Z4930 u14 14),Z1193,Z1193⟩,⟨(R u121 Z2119 121),(R Z5517 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6412 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4395 u93 93),(R Z7705 u88 88),(R u65 Z431 65)⟩,⟨(R Z1471 u61 61),(R Z5045 u14 14),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2266 u12 12),(R Z5627 u109 109),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3385,(R Z6737 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4744 u12 12) u14 14) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1741,(R Z5176 u84 84),Z1741,Z1741⟩,⟨(R (R Z2453 u109 109) u127 127),Z5772,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3619,Z6908,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,Z7180,(R u1 Z39 1)⟩,⟨Z1025,(R (R (R Z4860 u12 12) u76 76) u109 109),Z1025,Z1025⟩,⟨Z1924,Z5434,Z1924,Z1924⟩,⟨(R Z2740 u61 61),Z6172,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4095 u14 14),(R Z7523 u28 28),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),(R (R Z4968 u14 14) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,(R Z5537 u93 93),Z2171,Z2171⟩,⟨(R u116 Z3105 116),Z6484,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z514 u12 12),Z4486,(R Z7750 u28 28),(R Z514 u12 12)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5092 u84 84),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2293 u76 76),Z5668,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3445,Z6761,Z3445,Z3445⟩⟩,⟨⟨Z787,(R (R (R Z4763 u12 12) u76 76) u84 84),Z787,Z787⟩,⟨Z1762,(R Z5225 u93 93),Z1762,Z1762⟩,⟨(R u104 Z2495 104),(R Z5818 u109 109),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3663,Z6943,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z3976 u12 12) u14 14) u76 76),(R Z7248 u28 28),(R u65 Z71 65)⟩,⟨Z1076,(R (R (R Z4881 u12 12) u76 76) u109 109),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z5456 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2838,Z6248,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z328 71),(R Z4182 u84 84),(R Z7593 u28 28),(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),(R Z4989 u14 14),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2210,(R (R Z5564 u93 93) u109 109),Z2210,Z2210⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6572,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z625,Z4564,Z7827,Z625⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5117 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u62 Z2351 62),Z5712,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3510,Z6814,Z3510,Z3510⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1803,Z5247,Z1803,Z1803⟩,⟨(R u121 Z2551 121),Z5894,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3729,(R Z6988 u88 88),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3784,Z7050,(R u1 Z11 1)⟩,⟨(R u90 Z908 90),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u104 Z1851 104),Z5279,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2635 u52 52),Z6016,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4014 u12 12) u76 76),Z7373,(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z4915 u14 14) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5490,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z2961 121),Z6352,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4339 u109 109),Z7663,(R u1 Z389 1)⟩,⟨(R u90 Z1424 90),(R Z5024 u14 14),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2242,(R Z5609 u109 109),Z2242,Z2242⟩,⟨Z3352,(R Z6708 u119 119),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z707 7),Z4704,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1714,(R (R Z5149 u84 84) u109 109),Z1714,Z1714⟩,⟨(R u63 Z2413 63),Z5748,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3579,Z6859,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,Z7142,(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R (R Z4843 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1888,(R Z5420 u93 93),Z1888,Z1888⟩,⟨(R u116 Z2700 116),Z6092,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z287,(R (R Z4050 u14 14) u84 84),Z7489,Z287⟩,⟨(R Z1205 u56 56),(R Z4935 u14 14),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2136,(R Z5523 u93 93),Z2136,Z2136⟩,⟨(R u121 Z3046 121),Z6428,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4405 u93 93),(R Z7715 u88 88),(R (R Z462 u12 12) u14 14)⟩,⟨(R u62 Z1515 62),(R Z5062 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2271,Z5634,Z2271,Z2271⟩,⟨Z3412,Z6742,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4749 u12 12) u14 14) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1749,(R Z5208 u93 93),Z1749,Z1749⟩,⟨Z2461,Z5784,Z2461,Z2461⟩,⟨Z3637,Z6917,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,Z7199,(R u1 Z43 1)⟩,⟨Z1044,(R (R Z4864 u12 12) u76 76),Z1044,Z1044⟩,⟨(R Z1945 u40 40),Z5438,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2766 u118 118) u119 119),Z6188,(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4108 u14 14),Z7553,(R u7 Z315 7)⟩,⟨(R u90 Z1322 90),(R (R Z4973 u14 14) u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2180,(R (R Z5543 u93 93) u109 109),Z2180,Z2180⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6504 u88 88),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z519,Z4516,(R Z7763 u28 28),Z519⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5100 u84 84),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2302,Z5678,Z2302,Z2302⟩,⟨Z3469,Z6785,Z3469,Z3469⟩⟩,⟨⟨Z804,(R (R (R Z4770 u12 12) u76 76) u93 93),Z804,Z804⟩,⟨Z1767,(R Z5229 u93 93),Z1767,Z1767⟩,⟨(R u57 Z2509 57),(R Z5828 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3670,(R Z6961 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3984 u12 12) u76 76),(R Z7253 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R (R Z4887 u12 12) u76 76),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z5462,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2848 u56 56),Z6264,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4199 u93 93),Z7602,(R u71 Z332 71)⟩,⟨Z1369,(R Z4997 u14 14),Z1369,Z1369⟩,⟨Z2222,(R Z5570 u93 93),Z2222,Z2222⟩,⟨Z3318,Z6588,Z3318,Z3318⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4591 u109 109),(R Z7850 u119 119),(R (R Z650 u93 93) u109 109)⟩,⟨(R u1 Z1663 1),(R Z5121 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2362 62),Z5718,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3521,Z6825,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4803 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,Z5256,Z1814,Z1814⟩,⟨Z2579,Z5942,Z2579,Z2579⟩,⟨Z3741,(R Z6995 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,Z7079,(R u1 Z15 1)⟩,⟨Z917,(R (R Z4829 u12 12) u76 76),Z917,Z917⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z5288 u109 109),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u116 Z2643 116),Z6037,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4022 u12 12) u76 76),Z7420,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z4922 u14 14),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2078 104),(R Z5509 u93 93),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6364 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4348,(R (R Z7690 u28 28) u88 88),(R u65 Z415 65)⟩,⟨Z1449,(R (R Z5031 u14 14) u109 109),Z1449,Z1449⟩,⟨Z2247,Z5613,Z2247,Z2247⟩,⟨Z3359,(R Z6721 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4736 u12 12) u14 14) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R Z5159 u84 84),Z1726,Z1726⟩,⟨Z2423,(R Z5761 u109 109),Z2423,Z2423⟩,⟨Z3595,Z6866,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,Z7149,(R u65 Z31 65)⟩,⟨Z971,(R (R Z4849 u12 12) u76 76),Z971,Z971⟩,⟨Z1897,(R Z5424 u93 93),Z1897,Z1897⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6112,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z293,(R Z4071 u14 14),Z7506,Z293⟩,⟨(R u57 Z1248 57),(R Z4956 u14 14),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2147,(R Z5527 u93 93),Z2147,Z2147⟩,⟨(R u121 Z3059 121),(R Z6452 u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z473,Z4431,(R Z7734 u28 28),Z473⟩,⟨(R u63 Z1557 63),(R Z5066 u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2279,Z5656,Z2279,Z2279⟩,⟨Z3422,Z6748,Z3422,Z3422⟩⟩,⟨⟨Z754,(R (R (R Z4755 u12 12) u76 76) u84 84),Z754,Z754⟩,⟨Z1754,Z5212,Z1754,Z1754⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z5792 u109 109),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3645,(R Z6921 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,Z7220,(R u65 Z63 65)⟩,⟨Z1050,(R (R Z4870 u12 12) u76 76),Z1050,Z1050⟩,⟨(R u104 Z1954 104),Z5444,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u62 Z2777 62),Z6204,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4123 u84 84),Z7572,(R u71 Z319 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z4979 u14 14),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2187 u122 122),(R Z5549 u93 93),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 Z3193 62),(R Z6524 u88 88),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z541 u76 76),Z4525,Z7772,(R Z541 u76 76)⟩,⟨Z1614,(R (R Z5105 u84 84) u93 93),Z1614,Z1614⟩,⟨Z2310,Z5687,Z2310,Z2310⟩,⟨Z3488,Z6794,Z3488,Z3488⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4774 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1773,Z5236,Z1773,Z1773⟩,⟨(R u121 Z2535 121),Z5843,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3706,(R Z6972 u28 28),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3995 u12 12) u76 76) u93 93),Z7265,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1098,(R (R Z4894 u12 12) u76 76),Z1098,Z1098⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5468,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2941 57),(R Z6292 u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4220,Z7614,(R u7 Z336 7)⟩,⟨Z1375,(R (R Z5004 u14 14) u109 109),Z1375,Z1375⟩,⟨Z2226,Z5588,Z2226,Z2226⟩,⟨Z3322,Z6604,Z3322,Z3322⟩⟩,⟨⟨Z683,Z4614,Z683,Z683⟩,⟨(R u1 Z1674 1),(R Z5128 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2390 126),(R Z5725 u109 109),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3527,(R Z6839 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4809 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,Z5261,Z1818,Z1818⟩,⟨Z2585,Z5964,Z2585,Z2585⟩,⟨Z3757,Z7006,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,Z7100,(R u65 Z19 65)⟩,⟨Z928,(R (R Z4833 u12 12) u76 76),Z928,Z928⟩,⟨(R u116 (R u104 Z1861 104) 116),Z5296,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨Z2655,Z6056,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4030 u12 12) u76 76),(R Z7446 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z4926 u14 14),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R (R Z5513 u93 93) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),Z6392,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4390 u93 93) u109 109),(R (R (R Z7696 u28 28) u88 88) u119 119),(R u65 Z424 65)⟩,⟨Z1459,(R Z5037 u14 14),Z1459,Z1459⟩,⟨Z2254,Z5619,Z2254,Z2254⟩,⟨Z3376,Z6732,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4740 u12 12) u14 14) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,(R (R Z5167 u84 84) u109 109),Z1735,Z1735⟩,⟨(R Z2449 u109 109),(R Z5766 u109 109),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3613,Z6894,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z7155,Z35⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4854 u12 12) u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1920,(R Z5429 u93 93),Z1920,Z1920⟩,⟨Z2729,(R Z6128 u88 88),Z2729,Z2729⟩⟩,⟨⟨Z297,(R Z4084 u14 14),(R Z7513 u88 88),Z297⟩,⟨(R u57 Z1254 57),(R Z4961 u14 14),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2161,(R Z5533 u93 93),Z2161,Z2161⟩,⟨(R (R Z3092 u52 52) u64 64),Z6468,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),Z4464,(R Z7741 u28 28),(R u90 Z485 90)⟩,⟨Z1574,(R Z5071 u84 84),Z1574,Z1574⟩,⟨Z2289,Z5663,Z2289,Z2289⟩,⟨Z3428,Z6756,Z3428,Z3428⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R (R Z4759 u12 12) u76 76) u84 84),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1758,Z5220,Z1758,Z1758⟩,⟨(R u104 Z2485 104),Z5800,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3653,Z6926,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3895 u12 12) u76 76),(R (R Z7238 u28 28) u88 88),(R u65 Z67 65)⟩,⟨Z1072,(R (R (R Z4876 u12 12) u76 76) u109 109),Z1072,Z1072⟩,⟨(R u104 Z1965 104),Z5448,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u62 Z2790 62),(R Z6232 u119 119),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4142 u84 84),(R Z7588 u28 28),(R u71 Z324 71)⟩,⟨Z1352,(R Z4984 u14 14),Z1352,Z1352⟩,⟨Z2196,(R (R Z5559 u93 93) u109 109),Z2196,Z2196⟩,⟨(R u63 Z3229 63),(R Z6548 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z615,Z4540,Z7800,Z615⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5110 u84 84) u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2319 u61 61),Z5708,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3501,Z6802,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4778 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,Z5240,Z1790,Z1790⟩,⟨(R u121 Z2544 121),Z5858,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3712,Z6978,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4001 u12 12) u76 76),Z7308,Z157⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R Z4906 u14 14) u84 84),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u104 Z2058 104),Z5475,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6308 u88 88),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4232,(R Z7634 u88 88),(R u7 Z342 7)⟩,⟨Z1386,(R Z5010 u14 14),Z1386,Z1386⟩,⟨Z2233,Z5596,Z2233,Z2233⟩,⟨Z3326,Z6632,Z3326,Z3326⟩⟩,⟨⟨Z693,(R Z4627 u109 109),Z693,Z693⟩,⟨(R u65 Z1695 65),(R Z5139 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2396 u109 109),(R Z5730 u109 109),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3546,(R Z6844 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z876,(R (R (R Z4815 u12 12) u76 76) u93 93),Z876,Z876⟩,⟨Z1833,Z5266,Z1833,Z1833⟩,⟨Z2596,Z5980,Z2596,Z2596⟩,⟨Z3762,Z7018,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,Z7031,(R u1 Z6 1)⟩,⟨Z897,(R (R (R Z4820 u12 12) u76 76) u93 93),Z897,Z897⟩,⟨(R u116 Z1847 116),Z5273,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2631,Z6000,Z2631,Z2631⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4008 u12 12) u76 76),Z7364,(R Z166 u12 12)⟩,⟨(R u7 Z1132 7),(R (R Z4911 u14 14) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5486 u109 109),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z2958 121),Z6328,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4319,Z7654,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1392,(R Z5017 u14 14),Z1392,Z1392⟩,⟨Z2239,Z5603,Z2239,Z2239⟩,⟨Z3339,Z6664,Z3339,Z3339⟩⟩,⟨⟨(R Z703 u94 94),Z4660,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5144 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2407 63),Z5738,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3574,Z6852,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3833,(R Z7128 u28 28),(R u65 Z24 65)⟩,⟨Z943,(R (R Z4840 u12 12) u76 76),Z943,Z943⟩,⟨Z1873,Z5308,Z1873,Z1873⟩,⟨(R u116 Z2695 116),Z6072,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4042 u12 12) u76 76),Z7465,(R Z268 u14 14)⟩,⟨Z1194,(R Z4931 u14 14),Z1194,Z1194⟩,⟨(R u121 Z2123 121),(R Z5519 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6416,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z436,(R Z4399 u93 93),(R Z7708 u88 88),Z436⟩,⟨(R Z1473 u61 61),(R Z5052 u14 14),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2267 u12 12),(R Z5628 u109 109),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3386,(R Z6738 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4745 u12 12) u14 14) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1743,(R Z5183 u84 84),Z1743,Z1743⟩,⟨Z2454,Z5774,Z2454,Z2454⟩,⟨Z3620,Z6909,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,Z7181,(R u1 Z40 1)⟩,⟨Z1032,(R (R Z4861 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1929,(R Z5435 u109 109),Z1929,Z1929⟩,⟨(R Z2741 u61 61),Z6176,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4096 u14 14),Z7535,(R u7 Z308 7)⟩,⟨(R u121 Z1277 121),(R (R Z4969 u14 14) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2173,(R Z5538 u93 93),Z2173,Z2173⟩,⟨(R u116 Z3106 116),(R Z6492 u119 119),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z515 u12 12),Z4494,(R Z7751 u28 28),(R Z515 u12 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5095 u84 84),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2294 u76 76),Z5670,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3446,(R Z6769 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z794,(R (R (R Z4764 u12 12) u76 76) u84 84),Z794,Z794⟩,⟨Z1763,(R Z5226 u93 93),Z1763,Z1763⟩,⟨(R u104 Z2498 104),(R Z5819 u109 109),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3665,Z6950,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z7249 u28 28),Z87⟩,⟨Z1077,(R (R Z4883 u12 12) u76 76),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z5457,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2839 63),(R Z6252 u88 88),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4184 u84 84),(R Z7594 u28 28),(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),(R Z4991 u14 14),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2217,(R Z5566 u93 93),Z2217,Z2217⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6576,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),Z4582,(R Z7829 u119 119),(R Z646 u93 93)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z5118 u84 84),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R u62 Z2354 62),Z5713,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3512,(R Z6818 u88 88),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4800 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R Z5250 u109 109),Z1805,Z1805⟩,⟨Z2556,Z5906,Z2556,Z2556⟩,⟨Z3733,(R Z6992 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3787,Z7060,(R u1 Z12 1)⟩,⟨Z909,(R (R Z4826 u12 12) u76 76),Z909,Z909⟩,⟨(R u116 Z1852 116),(R Z5285 u109 109),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2637 u52 52),Z6020,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4016 u12 12) u76 76),(R Z7413 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z4916 u14 14) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5492,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2962 121),Z6356,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4340 u109 109),Z7682,(R u1 Z392 1)⟩,⟨Z1427,(R Z5027 u14 14),Z1427,Z1427⟩,⟨Z2243,Z5610,Z2243,Z2243⟩,⟨Z3353,Z6713,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z710 7),Z4716,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1715,(R Z5150 u84 84),Z1715,Z1715⟩,⟨(R u63 Z2417 63),(R Z5753 u109 109),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3589,Z6860,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,Z7145,(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R (R Z4844 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,(R Z5421 u93 93),Z1893,Z1893⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6100 u119 119),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z288,(R Z4064 u14 14),(R Z7491 u28 28),Z288⟩,⟨(R Z1206 u56 56),(R (R Z4952 u14 14) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2138,(R (R Z5524 u93 93) u109 109),Z2138,Z2138⟩,⟨(R u121 Z3047 121),Z6436,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4416 u93 93),(R Z7727 u88 88),(R (R Z464 u12 12) u26 26)⟩,⟨Z1553,(R Z5063 u84 84),Z1553,Z1553⟩,⟨Z2273,Z5636,Z2273,Z2273⟩,⟨Z3413,Z6744,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1750,Z5209,Z1750,Z1750⟩,⟨Z2467,(R Z5789 u109 109),Z2467,Z2467⟩,⟨Z3641,Z6918,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R Z7205 u28 28),(R u1 Z44 1)⟩,⟨Z1046,(R (R Z4866 u12 12) u76 76),Z1046,Z1046⟩,⟨(R Z1950 u40 40),Z5439,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2767 u118 118) u119 119),(R Z6192 u88 88),(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4116 u14 14),Z7561,(R u7 Z316 7)⟩,⟨(R u90 Z1328 90),(R (R Z4974 u14 14) u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2183 u122 122),(R Z5544 u93 93),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 Z3188 62),(R Z6508 u88 88),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z535,(R Z4521 u109 109),(R (R Z7765 u28 28) u119 119),Z535⟩,⟨Z1606,(R (R Z5102 u84 84) u93 93),Z1606,Z1606⟩,⟨Z2304,(R Z5680 u109 109),Z2304,Z2304⟩,⟨Z3470,Z6786,Z3470,Z3470⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4771 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1768,(R Z5230 u93 93),Z1768,Z1768⟩,⟨(R u57 Z2512 57),(R Z5833 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3672,Z6964,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3990 u12 12) u76 76),(R (R Z7256 u28 28) u119 119),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1089,(R (R Z4889 u12 12) u76 76),Z1089,Z1089⟩,⟨(R u7 Z1997 7),(R Z5465 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2937 57),Z6268,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4200 u93 93),Z7605,(R u71 Z333 71)⟩,⟨Z1372,(R Z5000 u14 14),Z1372,Z1372⟩,⟨Z2223,(R Z5572 u93 93),Z2223,Z2223⟩,⟨Z3319,Z6589,Z3319,Z3319⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4595,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u1 Z1666 1),(R Z5122 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2365 62),Z5719,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3522,(R (R Z6829 u28 28) u88 88),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,Z5258,Z1815,Z1815⟩,⟨(R Z2581 u52 52),(R Z5950 u119 119),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3754,(R Z6998 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,Z7092,(R u1 Z16 1)⟩,⟨Z919,(R (R (R Z4830 u12 12) u76 76) u109 109),Z919,Z919⟩,⟨(R u104 Z1857 104),(R Z5290 u109 109),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u116 Z2647 116),Z6044,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4024 u12 12) u76 76),(R Z7436 u88 88),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z4923 u14 14) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z5510 u93 93),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6368,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4356,(R (R Z7691 u28 28) u88 88),(R u65 Z418 65)⟩,⟨Z1450,(R (R Z5032 u14 14) u109 109),Z1450,Z1450⟩,⟨Z2248,Z5615,Z2248,Z2248⟩,⟨Z3372,Z6724,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z4737 u12 12) u14 14) u76 76) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1728,(R Z5160 u84 84),Z1728,Z1728⟩,⟨Z2432,(R Z5762 u109 109),Z2432,Z2432⟩,⟨Z3596,Z6870,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R Z7151 u119 119),(R u65 Z32 65)⟩,⟨Z973,(R (R (R Z4851 u12 12) u76 76) u109 109),Z973,Z973⟩,⟨Z1900,(R Z5425 u93 93),Z1900,Z1900⟩,⟨Z2719,Z6116,Z2719,Z2719⟩⟩,⟨⟨Z294,(R Z4080 u14 14),Z7508,Z294⟩,⟨(R u57 Z1250 57),(R (R Z4958 u14 14) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2151,(R Z5528 u93 93),Z2151,Z2151⟩,⟨(R u121 Z3060 121),(R Z6456 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4435,(R Z7735 u28 28),(R u90 Z476 90)⟩,⟨(R u63 Z1560 63),(R Z5067 u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2280,Z5658,Z2280,Z2280⟩,⟨Z3424,Z6749,Z3424,Z3424⟩⟩,⟨⟨Z758,(R (R (R Z4756 u12 12) u76 76) u84 84),Z758,Z758⟩,⟨Z1755,(R Z5214 u109 109),Z1755,Z1755⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z5794 u109 109),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3647,(R Z6922 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,Z7224,(R u65 Z64 65)⟩,⟨Z1053,(R (R Z4871 u12 12) u76 76),Z1053,Z1053⟩,⟨Z1957,Z5445,Z1957,Z1957⟩,⟨(R u62 Z2780 62),Z6208,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4124 u84 84),(R (R Z7578 u28 28) u88 88),(R u71 Z320 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z4980 u14 14),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2188 u122 122),(R (R Z5551 u93 93) u109 109),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z6532 u88 88) u119 119),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z543 u76 76),Z4527,Z7778,(R Z543 u76 76)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2313,Z5689,Z2313,Z2313⟩,⟨Z3489,(R Z6796 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4775 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1787,Z5237,Z1787,Z1787⟩,⟨(R u121 Z2538 121),Z5845,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3707,Z6973,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3996 u12 12) u76 76) u93 93),Z7266,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1102,(R (R Z4896 u12 12) u76 76),Z1102,Z1102⟩,⟨(R u71 Z2016 71),Z5469,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),Z6296,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4221 u109 109),Z7615,(R u7 Z337 7)⟩,⟨Z1378,(R Z5006 u14 14),Z1378,Z1378⟩,⟨Z2228,Z5589,Z2228,Z2228⟩,⟨Z3323,Z6616,Z3323,Z3323⟩⟩,⟨⟨Z687,Z4616,Z687,Z687⟩,⟨(R u65 Z1689 65),(R Z5132 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2391 126),(R Z5726 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3528,(R Z6840 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4811 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,Z5262,Z1820,Z1820⟩,⟨(R Z2586 u52 52),Z5968,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3758,Z7009,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,Z7104,(R u65 Z20 65)⟩,⟨Z932,(R (R Z4834 u12 12) u76 76),Z932,Z932⟩,⟨(R u104 Z1862 104),Z5298,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2659,(R Z6057 u88 88),Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4031 u12 12) u76 76),(R Z7449 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R Z4927 u14 14),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2105,(R Z5514 u93 93),Z2105,Z2105⟩,⟨(R u57 Z3021 57),(R Z6400 u119 119),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4391 u93 93) u109 109),(R Z7697 u88 88),(R u65 Z427 65)⟩,⟨Z1461,(R Z5040 u14 14),Z1461,Z1461⟩,⟨Z2256,Z5623,Z2256,Z2256⟩,⟨Z3378,Z6733,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4741 u12 12) u14 14) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1736,(R (R Z5168 u84 84) u109 109),Z1736,Z1736⟩,⟨(R (R Z2450 u109 109) u127 127),Z5768,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3614,Z6898,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R Z7157 u119 119),(R u1 Z36 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z4855 u12 12) u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1921 u109 109),Z5431,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2731,Z6136,Z2731,Z2731⟩⟩,⟨⟨Z298,(R (R Z4090 u14 14) u109 109),(R Z7515 u88 88),Z298⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4964 u14 14),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2162,(R (R Z5534 u93 93) u109 109),Z2162,Z2162⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6472,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z486 90),Z4473,(R Z7744 u28 28),(R u90 Z486 90)⟩,⟨Z1584,(R (R Z5088 u84 84) u93 93),Z1584,Z1584⟩,⟨(R Z2290 u76 76),Z5665,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3430,Z6757,Z3430,Z3430⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1759,(R Z5222 u93 93),Z1759,Z1759⟩,⟨Z2487,Z5802,Z2487,Z2487⟩,⟨Z3656,Z6928,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3899 u14 14),(R Z7240 u88 88),(R u65 Z68 65)⟩,⟨(R Z1073 u93 93),(R (R (R Z4877 u12 12) u76 76) u109 109),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1968,Z5452,Z1968,Z1968⟩,⟨(R u62 Z2792 62),Z6236,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4154 u84 84),(R Z7589 u28 28),(R u71 Z325 71)⟩,⟨Z1358,(R Z4985 u14 14),Z1358,Z1358⟩,⟨Z2198,(R (R Z5560 u93 93) u109 109),Z2198,Z2198⟩,⟨(R u63 Z3230 63),(R Z6556 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z620 u14 14),Z4548,Z7812,(R Z620 u14 14)⟩,⟨Z1638,(R (R Z5111 u84 84) u93 93),Z1638,Z1638⟩,⟨(R Z2320 u61 61),(R Z5709 u109 109),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3503,(R Z6808 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4779 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,Z5241,Z1791,Z1791⟩,⟨(R u121 Z2547 121),Z5864,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,Z6979,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4002 u12 12) u76 76),(R Z7309 u88 88),Z160⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z4907 u14 14) u84 84) u93 93),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5476,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2954 121),(R Z6312 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4240,(R Z7639 u88 88),(R u71 Z361 71)⟩,⟨Z1388,(R (R Z5013 u14 14) u109 109),Z1388,Z1388⟩,⟨Z2234,Z5598,Z2234,Z2234⟩,⟨Z3327,Z6640,Z3327,Z3327⟩⟩,⟨⟨Z696,(R Z4632 u109 109),Z696,Z696⟩,⟨(R u65 Z1698 65),(R (R Z5140 u84 84) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,Z5732,Z2401,Z2401⟩,⟨Z3547,(R Z6845 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z877,(R (R (R Z4816 u12 12) u76 76) u93 93),Z877,Z877⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5269 u109 109),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u116 Z2602 116),Z5984,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3763,Z7019,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3782,(R Z7035 u119 119),(R u1 Z7 1)⟩,⟨(R u90 Z899 90),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u104 Z1849 104),Z5275,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2632,Z6004,Z2632,Z2632⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4010 u12 12) u76 76),Z7367,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R (R (R Z4913 u14 14) u84 84) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5488,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z2959 121),Z6340,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4322,Z7656,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1393,(R Z5019 u14 14),Z1393,Z1393⟩,⟨Z2240,Z5604,Z2240,Z2240⟩,⟨Z3341,(R Z6672 u119 119),Z3341,Z3341⟩⟩,⟨⟨(R Z704 u94 94),Z4668,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1706,(R Z5146 u84 84),Z1706,Z1706⟩,⟨(R u63 Z2409 63),Z5739,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3575,Z6853,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,(R Z7129 u28 28),(R u65 Z25 65)⟩,⟨Z958,(R (R (R Z4841 u12 12) u76 76) u109 109),Z958,Z958⟩,⟨Z1879,(R Z5418 u93 93),Z1879,Z1879⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6076,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4043 u12 12) u76 76),Z7470,(R Z269 u14 14)⟩,⟨Z1199,(R Z4932 u14 14),Z1199,Z1199⟩,⟨(R u121 Z2125 121),(R Z5521 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),Z6420,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,(R Z4400 u93 93),(R Z7709 u88 88),Z440⟩,⟨(R u62 Z1504 62),(R (R Z5059 u84 84) u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2269,Z5632,Z2269,Z2269⟩,⟨Z3388,Z6740,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4746 u12 12) u14 14) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,(R Z5185 u84 84),Z1744,Z1744⟩,⟨Z2455,Z5775,Z2455,Z2455⟩,⟨Z3632,Z6914,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R Z7192 u28 28),(R u1 Z41 1)⟩,⟨Z1038,(R (R Z4862 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1931,Z5436,Z1931,Z1931⟩,⟨(R Z2744 u61 61),Z6180,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4100 u14 14),Z7536,(R u7 Z310 7)⟩,⟨(R u90 Z1316 90),(R (R (R Z4971 u14 14) u93 93) u109 109),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2175,(R Z5540 u93 93),Z2175,Z2175⟩,⟨(R u116 Z3117 116),(R (R Z6496 u28 28) u88 88),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z517 u12 12),Z4506,(R (R Z7753 u28 28) u119 119),(R Z517 u12 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5096 u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2297,(R Z5672 u109 109),Z2297,Z2297⟩,⟨Z3447,Z6772,Z3447,Z3447⟩⟩,⟨⟨Z798,(R (R (R Z4766 u12 12) u76 76) u84 84),Z798,Z798⟩,⟨Z1764,(R (R Z5227 u93 93) u109 109),Z1764,Z1764⟩,⟨(R Z2503 u128 128),(R Z5821 u109 109),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3666,Z6955,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7250 u28 28),Z88⟩,⟨Z1079,(R (R Z4884 u12 12) u76 76),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z5458,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2842 63),(R Z6256 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4195,(R (R Z7596 u28 28) u119 119),(R u71 Z330 71)⟩,⟨(R Z1366 u28 28),(R Z4992 u14 14),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2219,(R Z5567 u93 93),Z2219,Z2219⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6580,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z647 u109 109),Z4584,Z7837,(R Z647 u109 109)⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R Z5119 u84 84) u109 109),(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨(R u62 Z2356 62),Z5715,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3517,(R Z6819 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4801 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z5251,Z1808,Z1808⟩,⟨Z2560,(R Z5910 u88 88),Z2560,Z2560⟩,⟨Z3735,(R Z6993 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,Z7065,(R u1 Z13 1)⟩,⟨(R u90 Z910 90),(R (R Z4827 u12 12) u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1853,(R Z5286 u109 109),Z1853,Z1853⟩,⟨(R Z2638 u52 52),(R Z6028 u119 119),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4018 u12 12) u76 76) u109 109),Z7415,(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z4917 u14 14) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5494,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z2963 121),(R Z6357 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4344,(R (R Z7688 u28 28) u88 88),(R u1 Z398 1)⟩,⟨(R u90 Z1433 90),(R (R Z5029 u14 14) u109 109),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2244,Z5611,Z2244,Z2244⟩,⟨Z3355,Z6714,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z4733 u12 12) u14 14) u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,(R Z5151 u84 84),Z1723,Z1723⟩,⟨(R u63 Z2418 63),Z5754,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3591,(R Z6862 u119 119),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,Z7146,(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R (R Z4845 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1894,(R Z5422 u93 93),Z1894,Z1894⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6104,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z290,(R (R Z4067 u14 14) u93 93),Z7494,Z290⟩,⟨(R Z1207 u56 56),(R Z4953 u14 14),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2141,(R Z5525 u93 93),Z2141,Z2141⟩,⟨(R u121 Z3048 121),Z6440,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u26 26),Z4422,(R (R Z7729 u88 88) u119 119),(R (R (R Z466 u12 12) u14 14) u26 26)⟩,⟨Z1554,(R Z5064 u84 84),Z1554,Z1554⟩,⟨Z2274,Z5638,Z2274,Z2274⟩,⟨Z3415,Z6745,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1752,Z5210,Z1752,Z1752⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z5790 u109 109),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3642,Z6919,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R Z7217 u28 28),(R u1 Z45 1)⟩,⟨Z1047,(R (R (R Z4868 u12 12) u76 76) u109 109),Z1047,Z1047⟩,⟨(R u104 Z1951 104),Z5441,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2769 u118 118) u119 119),(R Z6196 u28 28),(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4121 u84 84),(R Z7563 u119 119),(R u7 Z317 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z4975 u14 14) u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2185 u122 122),(R Z5545 u93 93),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 Z3191 62),(R Z6512 u88 88),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z538,(R Z4523 u109 109),(R (R Z7767 u28 28) u119 119),Z538⟩,⟨Z1608,(R (R Z5103 u84 84) u93 93),Z1608,Z1608⟩,⟨Z2306,(R Z5681 u109 109),Z2306,Z2306⟩,⟨Z3471,Z6789,Z3471,Z3471⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4772 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1770,(R Z5231 u93 93),Z1770,Z1770⟩,⟨(R u57 Z2515 57),Z5838,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3675,Z6965,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3992 u12 12) u76 76),Z7258,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1090,(R (R Z4890 u12 12) u76 76),Z1090,Z1090⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5466,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2939 57),Z6272,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,Z4203,Z7608,Z334⟩,⟨Z1373,(R Z5002 u14 14),Z1373,Z1373⟩,⟨Z2224,(R Z5573 u93 93),Z2224,Z2224⟩,⟨Z3320,Z6592,Z3320,Z3320⟩⟩,⟨⟨Z679,Z4602,Z679,Z679⟩,⟨(R u1 Z1668 1),(R Z5125 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2386 126),Z5721,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3524,(R Z6832 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4807 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1816,Z5259,Z1816,Z1816⟩,⟨(R Z2582 u52 52),Z5956,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3755,Z7002,Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,(R Z7097 u28 28),(R u1 Z17 1)⟩,⟨Z922,(R (R Z4831 u12 12) u76 76),Z922,Z922⟩,⟨(R u116 Z1858 116),Z5293,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2648 116),Z6048,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4026 u12 12) u76 76),(R Z7437 u88 88),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z4924 u14 14),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z5511 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6376,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4371 u93 93),(R (R Z7693 u28 28) u88 88),(R u65 Z421 65)⟩,⟨Z1455,(R (R Z5034 u14 14) u109 109),Z1455,Z1455⟩,⟨Z2250,(R Z5617 u109 109),Z2250,Z2250⟩,⟨Z3373,Z6727,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4738 u12 12) u14 14) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,(R (R Z5165 u84 84) u109 109),Z1729,Z1729⟩,⟨Z2434,(R Z5763 u109 109),Z2434,Z2434⟩,⟨Z3609,Z6878,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,Z7152,(R u65 Z33 65)⟩,⟨Z976,(R (R Z4852 u12 12) u76 76),Z976,Z976⟩,⟨Z1903,(R Z5426 u93 93),Z1903,Z1903⟩,⟨Z2722,Z6120,Z2722,Z2722⟩⟩,⟨⟨Z295,(R Z4082 u14 14),(R Z7511 u119 119),Z295⟩,⟨(R u57 Z1251 57),(R Z4959 u14 14),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2157,(R Z5530 u93 93),Z2157,Z2157⟩,⟨(R Z3069 u127 127),Z6460,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4439 u109 109),(R Z7737 u28 28),(R u90 Z483 90)⟩,⟨Z1564,(R Z5068 u84 84),Z1564,Z1564⟩,⟨Z2282,Z5659,Z2282,Z2282⟩,⟨Z3425,Z6751,Z3425,Z3425⟩⟩,⟨⟨Z768,(R (R (R Z4757 u12 12) u76 76) u84 84),Z768,Z768⟩,⟨Z1756,Z5216,Z1756,Z1756⟩,⟨(R u104 Z2482 104),Z5796,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3649,Z6923,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R Z7228 u28 28),(R u65 Z65 65)⟩,⟨Z1056,(R (R Z4872 u12 12) u76 76),Z1056,Z1056⟩,⟨(R u104 Z1961 104),(R Z5446 u109 109),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u62 Z2781 62),Z6212,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4135 u84 84) u93 93),(R Z7581 u88 88),(R u71 Z321 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z4981 u14 14),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2189,(R Z5552 u93 93),Z2189,Z2189⟩,⟨(R u126 Z3198 126),(R Z6536 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z544 u76 76),Z4528,Z7791,(R Z544 u76 76)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5108 u84 84) u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2316 u61 61),Z5691,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3498,Z6798,Z3498,Z3498⟩⟩,⟨⟨Z811,(R (R (R Z4776 u12 12) u76 76) u109 109),Z811,Z811⟩,⟨Z1788,Z5238,Z1788,Z1788⟩,⟨(R u121 Z2541 121),Z5848,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3708,Z6975,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3998 u12 12) u76 76),Z7268,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R (R Z4899 u12 12) u76 76),Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z5471,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),Z6300,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4224 u109 109),Z7627,(R u7 Z339 7)⟩,⟨Z1379,(R Z5007 u14 14),Z1379,Z1379⟩,⟨Z2230,(R Z5590 u109 109),Z2230,Z2230⟩,⟨Z3324,Z6620,Z3324,Z3324⟩⟩,⟨⟨Z689,(R Z4623 u109 109),Z689,Z689⟩,⟨(R u65 Z1692 65),(R Z5136 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2393 126),(R Z5727 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3534,(R Z6841 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z859,(R (R (R Z4813 u12 12) u76 76) u93 93),Z859,Z859⟩,⟨Z1822,Z5263,Z1822,Z1822⟩,⟨(R u116 Z2589 116),Z5972,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3759,Z7012,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,Z7110,(R u65 Z21 65)⟩,⟨Z938,(R (R Z4836 u12 12) u76 76),Z938,Z938⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5299,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R Z2665 u119 119),(R Z6060 u88 88),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4033 u12 12) u76 76),(R Z7450 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z4928 u14 14),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u121 Z2112 121),(R Z5515 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3022 57),Z6404,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4392 u93 93) u109 109),(R Z7701 u88 88),(R u65 Z428 65)⟩,⟨(R Z1469 u61 61),(R Z5042 u14 14),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2259,(R Z5625 u109 109),Z2259,Z2259⟩,⟨Z3382,Z6734,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4742 u12 12) u14 14) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1739,(R (R Z5170 u84 84) u109 109),Z1739,Z1739⟩,⟨(R (R Z2451 u109 109) u127 127),Z5769,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3615,Z6905,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,Z7160,(R u1 Z37 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4857 u12 12) u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1922 u109 109),Z5432,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2735,Z6148,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4091 u14 14) u109 109),(R Z7518 u88 88),(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4966 u14 14) u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2164,(R Z5535 u93 93),Z2164,Z2164⟩,⟨(R (R Z3094 u28 28) u64 64),Z6477,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4478,(R (R Z7747 u28 28) u119 119),(R Z488 u76 76)⟩,⟨Z1585,(R Z5089 u84 84),Z1585,Z1585⟩,⟨(R Z2291 u76 76),Z5666,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3441,Z6758,Z3441,Z3441⟩⟩,⟨⟨(R Z782 u14 14),(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1760,(R Z5223 u93 93),Z1760,Z1760⟩,⟨(R u104 Z2489 104),Z5812,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3658,Z6929,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3973 u12 12) u14 14) u76 76),(R Z7241 u88 88),(R u65 Z69 65)⟩,⟨(R Z1074 u93 93),(R (R (R Z4878 u12 12) u76 76) u109 109),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z1975 u118 118),Z5454,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u63 Z2836 63),Z6240,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4162 u84 84),(R Z7590 u28 28),(R u71 Z326 71)⟩,⟨(R Z1362 u28 28),(R Z4986 u14 14),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2200,(R (R Z5561 u93 93) u109 109),Z2200,Z2200⟩,⟨(R u63 Z3231 63),(R Z6560 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4559 u109 109),(R Z7814 u119 119),(R Z621 u14 14)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5113 u84 84) u93 93),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R Z2321 u61 61),Z5710,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3505,Z6810,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4780 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1793,Z5242,Z1793,Z1793⟩,⟨(R u121 Z2548 121),Z5874,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3722,(R Z6983 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4003 u12 12) u76 76),(R Z7322 u28 28),(R Z162 u12 12)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z4908 u14 14) u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5477,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2955 121),Z6316,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4248,(R Z7644 u28 28),(R u71 Z362 71)⟩,⟨Z1389,(R Z5014 u14 14),Z1389,Z1389⟩,⟨Z2236,Z5599,Z2236,Z2236⟩,⟨Z3331,Z6644,Z3331,Z3331⟩⟩,⟨⟨(R Z699 u94 94),(R Z4636 u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1700 65),(R Z5141 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2402,Z5733,Z2402,Z2402⟩,⟨Z3548,(R (R Z6847 u28 28) u119 119),Z3548,Z3548⟩⟩,⟨⟨Z880,(R (R (R Z4817 u12 12) u76 76) u93 93),Z880,Z880⟩,⟨(R (R Z1844 u40 40) u52 52),Z5270,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5988 u88 88),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3775,(R Z7021 u119 119),Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41525 ok41525)
