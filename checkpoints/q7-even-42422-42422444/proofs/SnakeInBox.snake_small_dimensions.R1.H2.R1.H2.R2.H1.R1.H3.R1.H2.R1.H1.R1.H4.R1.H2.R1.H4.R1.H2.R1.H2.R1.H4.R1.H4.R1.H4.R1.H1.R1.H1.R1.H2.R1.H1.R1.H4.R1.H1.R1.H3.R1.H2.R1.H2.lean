import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s33420 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391845) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 8634058096983858167836) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921925) (lf 1026940568519524428) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742821) (lf 8781587004781436207116) (lf 7315742821) (lf 7315742821))) (node (node (lf 1155085) (lf 1116978478823964700) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 14630469708) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 1130484879725854732) (lf 46734814781461) (lf 46734814781461)) (node (lf 974947) (lf 972891874627551264) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 5100748811) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 8486529189186280128556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350171) (lf 138003608223776) (lf 122610379350171) (lf 122610379350171)) (lf 25636552798)) (node (node (lf 120407060603027) (lf 1117019160754192486) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926090784102505085681668) (lf 1080992560946430010) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007363) (lf 6272523563778688778248) (lf 15504007363) (lf 15504007363)) (lf 3162411))) (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 125355869110316) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 9150566961834990714964) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929895) (lf 936853186164686870) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385041) (lf 15301640199) (lf 385041) (lf 385041)) (node (lf 106114751783085) (lf 128657222615126) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775720983) (lf 1130525561656688652) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 7453277332776530870314) (lf 1728691) (lf 1728691))) (node (node (lf 14295408773) (lf 954868679756480523) (lf 14295408773) (lf 14295408773)) (node (lf 1414163272302936090) (lf 9150449851752004452406) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6241869853) (lf 1130514568285077542) (lf 6241869853) (lf 6241869853)) (lf 3449251)) (node (node (lf 86322065875085) (lf 128653330300956) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503794371) (lf 9150539929242110165056) (lf 15503794371) (lf 15503794371)) (node (lf 125909249589412) (lf 666609712812425228) (lf 125909249589412) (lf 125909249589412)) (lf 3522871))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 1053937981793255562) (lf 136351656640566) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7583965263) (lf 9150612001129799385178) (lf 7583965263) (lf 7583965263)) (node (lf 1080995317913796814) (lf 8191147086930162090010) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1695903) (lf 94563100622859) (lf 1695903) (lf 1695903)) (node (lf 1466531) (lf 136355146301546) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061571222) (lf 1130494776001740822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 1071961176730878000) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429905047) (lf 119856096297036) (lf 14429905047) (lf 14429905047)) (node (lf 105015575691422) (lf 9150548930943806783542) (lf 105015575691422) (lf 105015575691422)) (node (lf 778271) (lf 1130517867491098672) (lf 778271) (lf 778271)) (lf 3244303)) (node (node (lf 12819095707) (lf 1026906483658801180) (lf 12819095707) (lf 12819095707)) (node (lf 48933166948361) (lf 9150666030031676768320) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121016393) (lf 6272586616372495335436) (lf 8121016393) (lf 8121016393)) (lf 3162443))) (node (node (node (lf 9740205138888510980100) (lf 774704907143184412) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125901) (lf 125357211287616) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107603027) (lf 1130480481410842632) (lf 6107603027) (lf 6107603027)) (node (lf 132507192107185) (lf 936839987327189024) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14026940557) (lf 100060658843659) (lf 14026940557) (lf 14026940557)) (node (lf 1396180759362289686) (lf 8855337969871575646252) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 136903762026697) (lf 138001461231642) (lf 136903762026697) (lf 136903762026697)) (node (lf 140754200232120) (lf 999910180702109770) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 118759605059732) (lf 1026938372113596502) (lf 118759605059732) (lf 118759605059732)) (node (lf 5570650179) (lf 119852807847994) (lf 5570650179) (lf 5570650179)) (node (lf 6376005665) (lf 138003206357080) (lf 6376005665) (lf 6376005665)) (lf 3293467)) (node (node (lf 3422871587) (lf 9150485866255372320796) (lf 3422871587) (lf 3422871587)) (node (lf 972891882211803272) (lf 8855419050058031251528) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13355938164705535279146) (lf 7231889365801174908940) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3490133)))) (node (node (node (node (lf 548871) (lf 3309929) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 9150611967044938924060) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1053967664244621388) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 7969687075554907602964) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000834017446539126980612) (lf 475147) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 16107044940) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726246480931749908) (lf 137998104789004) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811059) (lf 828755801064947750) (lf 811059) (lf 811059))) (node (node (lf 1243008891726479364) (lf 117657073008698) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12953526455) (lf 8634112148975479734316) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066907) (lf 1130500274499485732) (lf 122610245066907) (lf 122610245066907)) (lf 17248952513)) (node (node (lf 981871590655615114) (lf 1117024658312331376) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125908377182403) (lf 8043681241621995257920) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 855780695350837256) (lf 1876069) (lf 1876069)) (lf 3309867))) (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 136350985551916) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 9150639019429028773972) (lf 14027448523) (lf 14027448523)) (node (lf 7584211023) (lf 101165404782618) (lf 7584211023) (lf 7584211023))) (node (node (lf 385055) (lf 15436177510) (lf 385055) (lf 385055)) (node (lf 132504104607917) (lf 126458467762266) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038939215151126) (lf 1130488178797658132) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958549) (lf 909831589742592042) (lf 958549) (lf 958549))) (node (node (lf 14295408773) (lf 1026926274868150283) (lf 14295408773) (lf 14295408773)) (node (lf 4094124077) (lf 8043681236124437119030) (lf 4094124077) (lf 4094124077)) (node (lf 6241820749) (lf 1130500274902138922) (lf 6241820749) (lf 6241820749)) (lf 3178761)) (node (node (lf 120956816408724) (lf 7084324429206577840156) (lf 120956816408724) (lf 120956816408724)) (node (lf 15503909059) (lf 8412697187890150195264) (lf 15503909059) (lf 15503909059)) (node (lf 7449927719) (lf 6493920523659648335884) (lf 7449927719) (lf 7449927719)) (lf 3473723))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416811) (lf 14227767354) (lf 59926672416811) (lf 59926672416811)) (node (lf 7583965257) (lf 9150639022727563657306) (lf 7583965257) (lf 7583965257)) (node (lf 1076488969238724782) (lf 972878684917268506) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1140957193) (lf 963864887586111532) (lf 1140957193) (lf 1140957193)) (node (lf 12416606373) (lf 9150404810258172526636) (lf 12416606373) (lf 12416606373)) (node (lf 66526426882133) (lf 138001461198870) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781943) (lf 107764891713604) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659209) (lf 131948912148491) (lf 10134659209) (lf 10134659209)) (node (lf 175926223011888) (lf 9150611981338590085174) (lf 175926223011888) (lf 175926223011888)) (node (lf 122610245099727) (lf 16845881528) (lf 122610245099727) (lf 122610245099727)) (lf 3178773)) (node (node (lf 14966841503) (lf 7822284264148849655836) (lf 14966841503) (lf 14966841503)) (node (lf 5436416009) (lf 1053952271081635912) (lf 5436416009) (lf 5436416009)) (node (lf 8121098313) (lf 7453178237092054122508) (lf 8121098313) (lf 8121098313)) (lf 3342667))) (node (node (node (lf 13490004101) (lf 864776894657298443) (lf 13490004101) (lf 13490004101)) (node (lf 1062946280693907620) (lf 136352327729216) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839151123) (lf 1130494775062216712) (lf 5839151123) (lf 5839151123)) (node (lf 132507057660081) (lf 1071953475719790624) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 936845489248239752) (lf 963870385144250422) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015777091751) (lf 1026915279751970860) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117012018962530504) (lf 1130517866014703642) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 761917) (lf 1071975471321563224) (lf 761917) (lf 761917))) (node (node (lf 1269787) (lf 1026940568519524363) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 131948912148538) (lf 14161584323) (lf 14161584323)) (node (lf 1585318752055656480) (lf 1130517869235929162) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3522845)) (node (node (lf 15235063971) (lf 1035913683047907356) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 9150620998433449492552) (lf 58829979639883) (lf 58829979639883)) (node (lf 130307900137643) (lf 104465953816588) (lf 130307900137643) (lf 130307900137643)) (lf 3490135)))) (node (node (node (node (lf 548883) (lf 3441003) (lf 548883) (lf 548883)) (node (lf 10847144912193109417990) (lf 100067101294636) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 59928551661581) (lf 1080990361923141708) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 8781442893991406600212) (lf 7315497005) (lf 7315497005))) (node (node (lf 95118293049477) (lf 622603) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 125358553464916) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 1130500272888872972) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023651) (lf 909828290939273254) (lf 2023651) (lf 2023651))) (node (node (lf 14295408787) (lf 125353654517818) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 9150666019036560490540) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 1130525563267301412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195139)) (node (node (lf 18143888236565) (lf 105563585773596) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182341) (lf 954868679756578880) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693605) (lf 936853185225162760) (lf 7315693605) (lf 7315693605)) (lf 3178801))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 12214435894) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695947) (lf 9150566962934502342742) (lf 1695947) (lf 1695947)) (node (lf 110620845065368920025317422) (lf 6494019610548032061466) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187979) (lf 16107266160) (lf 1187979) (lf 1187979)) (node (lf 1080969475564880044) (lf 126459138850916) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122610110881943) (lf 104463537709076) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147479) (lf 8191291210914331230250) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777044238822162438) (lf 1080969473014235200) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094009373) (lf 981884780365316150) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 1130517867088445482) (lf 14832853149) (lf 14832853149)) (lf 3293449)) (node (node (lf 1302559) (lf 8486276978811053899804) (lf 1302559) (lf 1302559)) (node (lf 126458200129730) (lf 8486529200181396406336) (lf 126458200129730) (lf 126458200129730)) (node (lf 16040911015) (lf 7453151215494289850380) (lf 16040911015) (lf 16040911015)) (lf 3375425))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 15435874362) (lf 59926403915789) (lf 59926403915789)) (node (lf 131955422773448) (lf 9150639028225121796196) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129856946225) (lf 972881983452151834) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2214731785) (lf 1035922481624170540) (lf 2214731785) (lf 2214731785)) (node (lf 12349489300) (lf 7379562415175108132908) (lf 12349489300) (lf 12349489300)) (node (lf 8120901717) (lf 1130534358420930582) (lf 8120901717) (lf 8120901717)) (node (lf 1693419988264583256) (lf 130854635896942) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14563860617) (lf 981901273039798283) (lf 14563860617) (lf 14563860617)) (node (lf 106115691389105) (lf 1026926274868150330) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610177982622) (lf 138003206307928) (lf 122610177982622) (lf 122610177982622)) (lf 3162391)) (node (node (lf 35736342732817) (lf 8633941003393546321948) (lf 35736342732817) (lf 35736342732817)) (node (lf 13490495625) (lf 8486457146985404858440) (lf 13490495625) (lf 13490495625)) (node (lf 61030211084363) (lf 8781343810401557757964) (lf 61030211084363) (lf 61030211084363)) (lf 3490125))) (node (node (node (lf 106507) (lf 981870486713761803) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 119860189937736) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 138001461084168) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919390896) (lf 122058139484192) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812127763) (lf 1026920779927552054) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 1116987273641558060) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 137999849668640) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056413) (lf 7969930296323065118788) (lf 2056413) (lf 2056413))) (node (node (lf 50031738724379) (lf 1080983764853276683) (lf 50031738724379) (lf 50031738724379)) (node (lf 1859779) (lf 1117010363385823290) (lf 1859779) (lf 1859779)) (node (lf 6913040483) (lf 999913474338046032) (lf 6913040483) (lf 6913040483)) (lf 3277089)) (node (node (lf 12013887651) (lf 8043735265026314502172) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 963886874261880908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207851638955) (lf 999900281742016524) (lf 129207851638955) (lf 129207851638955)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (node (lf 126455515504802) (lf 11543347244) (lf 126455515504802) (lf 126455515504802)) (node (lf 100344827939109294114897932) (lf 8412679184486756958292) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175177957) (lf 828753600967917590) (lf 16175177957) (lf 16175177957))) (node (node (lf 774704907479523466) (lf 14362001419) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 62126769446957) (lf 136353669906516) (lf 62126769446957) (lf 62126769446957)) (node (lf 972894631594852500) (lf 1130514566540247052) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056403) (lf 1071957877524906022) (lf 2056403) (lf 2056403))) (node (node (lf 10537312389) (lf 131948912001035) (lf 10537312389) (lf 10537312389)) (node (lf 33539064422427) (lf 1116992771199549494) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810525) (lf 101166210785318) (lf 1810525) (lf 1810525)) (lf 3260675)) (node (node (lf 33537051025421) (lf 117658213859356) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026937276495052932) (lf 1116998268757835840) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 125909316706469) (lf 7969876220142187741192) (lf 125909316706469) (lf 125909316706469)) (lf 3309873))) (node (node (node (lf 2483134469) (lf 3539321) (lf 2483134469) (lf 2483134469)) (node (lf 783720904639398026) (lf 125356540198966) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1958095) (lf 9150666042126304673878) (lf 1958095) (lf 1958095)) (node (lf 132507192058063) (lf 7969759136447480545306) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302667) (lf 819749699509993516) (lf 1302667) (lf 1302667)) (node (lf 1080969475564863632) (lf 128658296356966) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14430134423) (lf 1130525562193559572) (lf 14430134423) (lf 14430134423)) (node (lf 974903) (lf 999900284157935664) (lf 974903) (lf 974903))) (node (node (lf 12282159251) (lf 116557561364556) (lf 12282159251) (lf 12282159251)) (node (lf 105565935550638) (lf 8486457137089800208438) (lf 105565935550638) (lf 105565935550638)) (node (lf 6376087639) (lf 138001058758704) (lf 6376087639) (lf 6376087639)) (lf 3244301)) (node (node (lf 2080595991) (lf 864776894657544220) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852101) (lf 8634112159970596012096) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121016421) (lf 8781316788803793485836) (lf 8121016421) (lf 8121016421)) (lf 3522881))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (node (lf 90673421238059478307602444) (lf 109964048269376) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1080978823360086160) (lf 9150666050922397696102) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7584194641) (lf 8191291202118238208026) (lf 7584194641) (lf 7584194641))) (node (node (lf 5436088337) (lf 100059450884107) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 9150449846254446313516) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 1130496975293464602) (lf 14564384981) (lf 14564384981)) (node (lf 140754200477912) (lf 999917876880851032) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14564139157) (lf 1053958870366240852) (lf 14564139157) (lf 14564139157)) (node (lf 140750441922736) (lf 963880277192015930) (lf 140750441922736) (lf 140750441922736)) (node (lf 6376104025) (lf 111063426048074) (lf 6376104025) (lf 6376104025)) (lf 3162395)) (node (node (lf 1335331) (lf 7896107269240841109532) (lf 1335331) (lf 1335331)) (node (lf 119311039013061) (lf 8412679177889687191624) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030076604459) (lf 1071933684510359564) (lf 61030076604459) (lf 61030076604459)) (lf 3342673))) (node (node (node (lf 1155211) (lf 1053928081825431563) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 131954818023496) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 999873891919446024) (lf 14698569923) (lf 14698569923)) (node (lf 974965) (lf 118760007204896) (lf 974965) (lf 974965))) (node (node (lf 14161191059) (lf 1116992772475125814) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 9150548925446248644652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955624935450) (lf 16845881376) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 140754267504860) (lf 8781623070961850581072) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 85232590831888008332066826) (lf 1080989262411497483) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 1080989262411497530) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772459235) (lf 1130525566756962392) (lf 15772459235) (lf 15772459235)) (lf 3227943)) (node (node (lf 11611185315) (lf 9150539909450900865052) (lf 11611185315) (lf 11611185315)) (node (lf 1053955576127045770) (lf 1053958868151468108) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224435015574619766954) (lf 999903580276899852) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3408225))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 8855419025868775440412) (lf 125905692565637) (lf 125905692565637)) (node (lf 51132727140427) (lf 1080983764853276748) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742797) (lf 8781623033578455236620) (lf 7315742797) (lf 7315742797))) (node (node (lf 42334217805837) (lf 11543085067) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 15301640268) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 1130485979237498892) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 1071971067906097184) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 9328754746) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 8634103141776224976940) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439179) (lf 138004682096672) (lf 121510733439179) (lf 121510733439179)) (lf 25636487262)) (node (node (lf 120407194820755) (lf 1080992560946429963) (lf 120407194820755) (lf 120407194820755)) (node (lf 97926681079912863791333380) (lf 900825483691229248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007331) (lf 855760904141242376) (lf 15504007331) (lf 15504007331)) (lf 3195179))) (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 58827026571307) (lf 126455380754476) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 8855464092651374805076) (lf 6375989323) (lf 6375989323)) (node (lf 7584211051) (lf 972881983183716374) (lf 7584211051) (lf 7584211051))) (node (node (lf 647185) (lf 15301640203) (lf 647185) (lf 647185)) (node (lf 132503030849709) (lf 131955757547606) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641470487) (lf 1071933684980760588) (lf 52232641470487) (lf 52232641470487)) (node (lf 1126035161941164210) (lf 104465954062378) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1745045) (lf 963875879145439243) (lf 1745045) (lf 1745045)) (node (lf 11584825526706189451290) (lf 900819986133090358) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 761941) (lf 1130517866820010022) (lf 761941) (lf 761941)) (lf 3482023)) (node (node (lf 121506572230797) (lf 131951865233436) (lf 121506572230797) (lf 121506572230797)) (node (lf 14430101705) (lf 8043744292016778559552) (lf 14430101705) (lf 14430101705)) (node (lf 1062975421309026468) (lf 6051198665889813790732) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359035))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 12885426234) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 8634112174264247173210) (lf 5436448841) (lf 5436448841)) (node (lf 1080995317913796782) (lf 104465953931290) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1695919) (lf 94567328743468) (lf 1695919) (lf 1695919)) (node (lf 1466515) (lf 136355548954736) (lf 1466515) (lf 1466515)) (node (lf 1777753) (lf 1130496975025029142) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 8781532981377116962864) (lf 16712130775) (lf 16712130775))) (node (node (lf 118208171532435) (lf 125353654517836) (lf 118208171532435) (lf 118208171532435)) (node (lf 1581121) (lf 8412697182392592056374) (lf 1581121) (lf 1581121)) (node (lf 6376087639) (lf 999895882152001584) (lf 6376087639) (lf 6376087639)) (lf 3260687)) (node (node (lf 14966579355) (lf 1053928081825677340) (lf 14966579355) (lf 14966579355)) (node (lf 4899512329) (lf 954873077803089992) (lf 4899512329) (lf 4899512329)) (node (lf 8121098341) (lf 6493947545257412608012) (lf 8121098341) (lf 8121098341)) (lf 3195211))) (node (node (node (lf 9740205138888510980100) (lf 819740903416971292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 126456722931776) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933443) (lf 1130488177992351752) (lf 5704933443) (lf 5704933443)) (node (lf 141303419363537) (lf 101166881308704) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11879456905) (lf 100064886882358) (lf 11879456905) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 9150485875051465343020) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564368585) (lf 1130511268944838682) (lf 14564368585) (lf 14564368585)) (node (lf 2056427) (lf 972891881472720976) (lf 2056427) (lf 2056427))) (node (node (lf 972878684649324680) (lf 1053959969877868630) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 6644392003) (lf 125351037075514) (lf 6644392003) (lf 6644392003)) (node (lf 6241853473) (lf 138003609010270) (lf 6241853473) (lf 6241853473)) (lf 3375389)) (node (node (lf 11208532131) (lf 954848888547278876) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 9150566955237920948296) (lf 1663051) (lf 1663051)) (node (lf 13355929156955920744490) (lf 7453250294686092181516) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3359063)))) (node (node (node (node (lf 155659) (lf 3342697) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 8634112140179386712092) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 51132458688525) (lf 1080989262411497548) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584194605) (lf 101165002129428) (lf 7584194605) (lf 7584194605))) (node (node (lf 81000834017453136398098442) (lf 1138746) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452267) (lf 16643981388) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400518164) (lf 1130493675819008012) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 679987) (lf 828759099599880230) (lf 679987) (lf 679987))) (node (node (lf 10182981046450943836164) (lf 119852807700491) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184567) (lf 8855473077860397006892) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 138001058660388) (lf 122610245001371) (lf 122610245001371)) (lf 141303889133760)) (node (node (lf 981870491076804746) (lf 94568469331996) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377215173) (lf 8412616123096857378880) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693667) (lf 104465953783816) (lf 7315693667) (lf 7315693667)) (lf 3326251))) (node (node (node (lf 873787397950750852) (lf 3506547) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 90067113590792198824411146) (lf 12214288438) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712335) (lf 9150666041026793046100) (lf 1712335) (lf 1712335)) (node (lf 7449960551) (lf 104463939665946) (lf 7449960551) (lf 7449960551))) (node (node (lf 647199) (lf 15704342535) (lf 647199) (lf 647199)) (node (lf 132503030833297) (lf 128657491050586) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564384979) (lf 137998641659924) (lf 14564384979) (lf 14564384979)) (node (lf 2023543) (lf 972881984525893674) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1026926277485690944) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 8412616117599299239990) (lf 4094124061) (lf 4094124061)) (node (lf 6241820701) (lf 138001058709546) (lf 6241820701) (lf 6241820701)) (lf 3211529)) (node (node (lf 120956816408716) (lf 7379472334386467536924) (lf 120956816408716) (lf 120956816408716)) (node (lf 15503909071) (lf 8486484164185122619456) (lf 15503909071) (lf 15503909071)) (node (lf 16040911075) (lf 828743704692031500) (lf 16040911075) (lf 16040911075)) (lf 3506491))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 14362001466) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 9150666044325327929434) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974385) (lf 999900282681540634) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 981879282806915083) (lf 2214731789) (lf 2214731789)) (node (lf 12013838485) (lf 864785690750566444) (lf 12013838485) (lf 12013838485)) (node (lf 5973401673) (lf 1130514567211335702) (lf 5973401673) (lf 5973401673)) (node (lf 16577650871) (lf 114361961480272) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416376981) (lf 131950724382796) (lf 12416376981) (lf 12416376981)) (node (lf 175926223011872) (lf 9150639002936354357302) (lf 175926223011872) (lf 175926223011872)) (node (lf 122610245099679) (lf 138002266783818) (lf 122610245099679) (lf 122610245099679)) (lf 3195157)) (node (node (lf 999903581552459926) (lf 7896071240443822080028) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5973286921) (lf 1117002666804346952) (lf 5973286921) (lf 5973286921)) (node (lf 1621357445350457416) (lf 7674539165976971395084) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3375437))) (node (node (node (lf 13490069641) (lf 864776899690758172) (lf 13490069641) (lf 13490069641)) (node (lf 1062946280693907596) (lf 13422395464) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430150867) (lf 1130496974085505032) (lf 14430150867) (lf 14430150867)) (node (lf 141303419117745) (lf 12752191520) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1204243) (lf 981884780365135883) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 1035922479140929580) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 1130525562596212762) (lf 1794139) (lf 1794139)) (node (lf 1711431637323710524) (lf 1071978769856446558) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 50029859676187) (lf 1026940571136852058) (lf 50029859676187) (lf 50029859676187)) (node (lf 15235326147) (lf 136347495530554) (lf 15235326147) (lf 15235326147)) (node (lf 1585318752055590944) (lf 999910175803162698) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3178785)) (node (node (lf 11476983971) (lf 1053928081825824796) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 8855491107652069310536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962059) (lf 909828289194442764) (lf 131407411962059) (lf 131407411962059)) (lf 3359067)))) (node (node (node (node (lf 548899) (lf 3457387) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 11543199788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947140) (lf 1080992560946430028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177963) (lf 936849887495585812) (lf 16175177963) (lf 16175177963))) (node (node (lf 6346382602072256233604) (lf 1138764) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 126458065109076) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 138001058463756) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023635) (lf 936849888703545382) (lf 2023635) (lf 2023635))) (node (node (lf 10537312403) (lf 126453166161978) (lf 10537312403) (lf 10537312403)) (node (lf 2039993) (lf 864791188308705334) (lf 2039993) (lf 2039993)) (node (lf 9224371956933029609626) (lf 1130534359360454692) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3219847)) (node (node (lf 18143888236557) (lf 109961632350236) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276696404162) (lf 1026926274868248640) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6778560549) (lf 972881982244192264) (lf 6778560549) (lf 6778560549)) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 129204361732267) (lf 116560447045686) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972619) (lf 8634103164865969160278) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090855) (lf 828755800259641370) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1302673) (lf 16643981323) (lf 1302673) (lf 1302673)) (node (lf 1080961229026328720) (lf 128658162139236) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16577667287) (lf 138001461182484) (lf 16577667287) (lf 16577667287)) (node (lf 8121147447) (lf 8781650071668893925418) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777044239291965446) (lf 1116998270033264704) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691372719) (lf 1026920777310109750) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832803997) (lf 1130522265135022122) (lf 14832803997) (lf 14832803997)) (lf 3326217)) (node (node (lf 2214846491) (lf 8633850931400998748188) (lf 2214846491) (lf 2214846491)) (node (lf 126458200178888) (lf 8634103152771341254720) (lf 126458200178888) (lf 126458200178888)) (node (lf 16577781927) (lf 7674512144379207122956) (lf 16577781927) (lf 16577781927)) (lf 3408193))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307651620) (lf 15704342586) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912791167120) (lf 9150666049822886068324) (lf 114912791167120) (lf 114912791167120)) (node (lf 7584211025) (lf 999903581216423962) (lf 7584211025) (lf 7584211025))) (node (node (lf 3288473609) (lf 1053936880133685292) (lf 3288473609) (lf 3288473609)) (node (lf 101167016476820) (lf 7822284272944942678060) (lf 101167016476820) (lf 101167016476820)) (node (lf 66526426865737) (lf 137999044313114) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956299993) (lf 936856486981271620) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14564139159) (lf 981901276328181844) (lf 14564139159) (lf 14564139159)) (node (lf 106115624272048) (lf 1116998268757737530) (lf 106115624272048) (lf 106115624272048)) (node (lf 122610177917086) (lf 138003608961118) (lf 122610177917086) (lf 122610177917086)) (lf 3227927)) (node (node (lf 4362346525) (lf 9150449837458353291292) (lf 4362346525) (lf 4362346525)) (node (lf 14564335817) (lf 8634031099575349706824) (lf 14564335817) (lf 14564335817)) (node (lf 61030211084331) (lf 765688905285763084) (lf 61030211084331) (lf 61030211084331)) (lf 3178833))) (node (node (node (lf 221195) (lf 981870490002604060) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 125357748158536) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 1130514566271811592) (lf 14698602707) (lf 14698602707)) (node (lf 9445818464107209818288) (lf 130854232637472) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10134659219) (lf 1053942377691824182) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 8634031084182186917932) (lf 105015642742935) (lf 105015642742935)) (node (lf 50033349713947) (lf 138000118136864) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105581) (lf 8191291225207982391364) (lf 2105581) (lf 2105581))) (node (node (lf 50031738740763) (lf 1080983766665396314) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 1053962166686400570) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 1130525566220091472) (lf 7181475939) (lf 7181475939)) (lf 3195173)) (node (node (lf 15235113123) (lf 8412670146501176623132) (lf 15235113123) (lf 15235113123)) (node (lf 129207314800843) (lf 981901273039798348) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234498250) (lf 909831587729326092) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 126456052375714) (lf 116559775957036) (lf 126456052375714) (lf 126456052375714)) (node (lf 1695823) (lf 8634040113371674230868) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 855780696290361366) (lf 16175177901) (lf 16175177901))) (node (node (lf 774704907278172292) (lf 14362435670) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11215908654132681342992) (lf 119861129461846) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990909030104334484) (lf 936825696159399948) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056371) (lf 999903582021730342) (lf 2056371) (lf 2056371))) (node (node (lf 1286293) (lf 131950724382778) (lf 1286293) (lf 1286293)) (node (lf 32439015923739) (lf 7379562420672666271798) (lf 32439015923739) (lf 32439015923739)) (node (lf 761947) (lf 138001058676774) (lf 761947) (lf 761947)) (lf 3285391)) (node (node (lf 18143888187405) (lf 119857237147676) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276696404100) (lf 7896161332227578953792) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 130307497435301) (lf 7969930263337716285448) (lf 130307497435301) (lf 130307497435301)) (lf 3359031))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 126456051843126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845519) (lf 8486529214475047567450) (lf 16040845519) (lf 16040845519)) (node (lf 132507192058031) (lf 8191120065332397817882) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433739) (lf 94561892663307) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 131956831289446) (lf 1466419) (lf 1466419)) (node (lf 16577716439) (lf 1130488178931875862) (lf 16577716439) (lf 16577716439)) (node (lf 7986798679) (lf 909831590145245232) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429642899) (lf 117653516156939) (lf 14429642899) (lf 14429642899)) (node (lf 105565935550622) (lf 9150539923744552026166) (lf 105565935550622) (lf 105565935550622)) (node (lf 778331) (lf 104465416757296) (lf 778331) (lf 778331)) (lf 3326221)) (node (node (lf 6375596059) (lf 900805692213379100) (lf 6375596059) (lf 6375596059)) (node (lf 5436416069) (lf 8855473088855513284672) (lf 5436416069) (lf 5436416069)) (node (lf 6913040457) (lf 855766401967898636) (lf 6913040457) (lf 6913040457)) (lf 3547567))) (node (node (node (lf 319495) (lf 85771235328007) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 116561118134336) (lf 97318390292645) (lf 97318390292645)) (node (lf 131955422724240) (lf 9150666053121420951658) (lf 131955422724240) (lf 131955422724240)) (node (lf 7584194609) (lf 8781587012478017601562) (lf 7584194609) (lf 7584194609))) (node (node (lf 5436219409) (lf 864791188308672523) (lf 5436219409) (lf 5436219409)) (node (lf 30239992635415) (lf 900814488574951468) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762043081) (lf 1130500273828397082) (lf 136903762043081) (lf 136903762043081)) (node (lf 140754200477880) (lf 1071975470918910040) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14564139145) (lf 1080980468130512980) (lf 14564139145) (lf 14564139145)) (node (lf 140750441873584) (lf 1026930672914726970) (lf 140750441873584) (lf 140750441873584)) (node (lf 6376103969) (lf 138002266832970) (lf 6376103969) (lf 6376103969)) (lf 3195163)) (node (node (lf 2617548835) (lf 8043681221830785957916) (lf 2617548835) (lf 2617548835)) (node (lf 114912455598217) (lf 8634040106774604464200) (lf 114912455598217) (lf 114912455598217)) (node (lf 58830516477995) (lf 828753600296828940) (lf 58830516477995) (lf 58830516477995)) (lf 3375445))) (node (node (node (lf 1269899) (lf 1053928084040663068) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 136352864600136) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1130525561388253192) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 122058542137376) (lf 958563) (lf 958563))) (node (node (lf 10403111059) (lf 105557411708939) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 8412697176895033917484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765561280206010400794) (lf 138002265882656) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 7986864223) (lf 8781650092559614853200) (lf 7986864223) (lf 7986864223))) (node (node (lf 85232590957989897410068490) (lf 1080989264223535204) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 1117018059967332410) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789635) (lf 1071978764957499486) (lf 15369789635) (lf 15369789635)) (lf 3260711)) (node (node (lf 125905692565667) (lf 8043744272225569259548) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053962173398212746) (lf 1117009263874179148) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 9224444022773874507946) (lf 7674755338759085572108) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3440993))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 8634103132980131954716) (lf 15369281669) (lf 15369281669)) (node (lf 59928820162635) (lf 1117012562409111628) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742765) (lf 828747003763834900) (lf 7315742765) (lf 7315742765))) (node (node (lf 80999653353768227677749252) (lf 11543863340) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 15435874380) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632900) (lf 1130488178260787212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974899) (lf 828753601907441700) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 116553870163979) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515703) (lf 8855464070661142249516) (lf 1515703) (lf 1515703)) (node (lf 121510733373595) (lf 1130494776941264932) (lf 121510733373595) (lf 121510733373595)) (lf 17249018097)) (node (node (lf 711654513434574986) (lf 1080992562758418538) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111478853827) (lf 7822320312737077985344) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772442819) (lf 828753600028393480) (lf 15772442819) (lf 15772442819)) (lf 3244331))) (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 128654404042796) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 9150611997831264501844) (lf 7449731147) (lf 7449731147)) (node (lf 7584211047) (lf 1071961174986047510) (lf 7584211047) (lf 7584211047))) (node (node (lf 385035) (lf 15301959780) (lf 385035) (lf 385035)) (node (lf 132504104607919) (lf 136353804124246) (lf 132504104607919) (lf 132504104607919)) (node (lf 65427317907479) (lf 1130534357749841932) (lf 65427317907479) (lf 65427317907479)) (node (lf 991349) (lf 909828291207708714) (lf 991349) (lf 991349))) (node (node (lf 10537312389) (lf 981890277923356683) (lf 10537312389) (lf 10537312389)) (node (lf 1414162721943142426) (lf 7822320307239519846454) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 761933) (lf 1130522264866586662) (lf 761933) (lf 761933)) (lf 3547567)) (node (node (lf 121506572181645) (lf 136349911810076) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503843529) (lf 8412679173491640680512) (lf 15503843529) (lf 15503843529)) (node (lf 129757741613220) (lf 6124985642184786214924) (lf 129757741613220) (lf 129757741613220)) (lf 3391803))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 13422362682) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 8855473103149164445786) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080995317913600174) (lf 909828290133966874) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 927837191354318986) (lf 954857688331354156) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12282388643) (lf 819749694074175532) (lf 12282388643) (lf 12282388643)) (node (lf 5973401685) (lf 1130500273559961622) (lf 5973401685) (lf 5973401685)) (node (lf 16712130743) (lf 7969930285327948841008) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782145171) (lf 128649974611979) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738221944865) (lf 8486529194683838267446) (lf 35738221944865) (lf 35738221944865)) (node (lf 6376087631) (lf 1130525564072607792) (lf 6376087631) (lf 6376087631)) (lf 3293455)) (node (node (lf 12819095703) (lf 1116978477548388380) (lf 12819095703) (lf 12819095703)) (node (lf 5973352521) (lf 981894675969966152) (lf 5973352521) (lf 5973352521)) (node (lf 7584129097) (lf 828747003226963980) (lf 7584129097) (lf 7584129097)) (lf 3260747))) (node (node (node (lf 1188989884648439812) (lf 85765799510027) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 130303739076749) (lf 128655746220096) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933395) (lf 137997836353544) (lf 5704933395) (lf 5704933395)) (node (lf 141303419363505) (lf 936845484885409824) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14026940553) (lf 954863185889493046) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091763) (lf 954857684640301100) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711885013) (lf 1130514567479771162) (lf 16711885013) (lf 16711885013)) (node (lf 2056411) (lf 999913479236993104) (lf 2056411) (lf 2056411))) (node (node (lf 118759605059720) (lf 1080981565829988363) (lf 118759605059720) (lf 118759605059720)) (node (lf 1614019) (lf 126450682921018) (lf 1614019) (lf 1614019)) (node (lf 5973352481) (lf 138004682752110) (lf 5973352481) (lf 5973352481)) (lf 3473693)) (node (node (lf 11476967587) (lf 981870486714155036) (lf 11476967587) (lf 11476967587)) (node (lf 50033081294923) (lf 8634103157169387765832) (lf 50033081294923) (lf 50033081294923)) (node (lf 13355938164155175485482) (lf 7969759128750899150860) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3408215)))) (node (node (node (node (lf 286731) (lf 3359083) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 8855491083462813499420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551710733) (lf 1117018059967332428) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693645) (lf 104463537012756) (lf 7315693645) (lf 7315693645))) (node (node (lf 86321394720901) (lf 12885426187) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819226791) (lf 117661971955796) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 1130494775330652172) (lf 119311307530437) (lf 119311307530437)) (node (lf 13651122103079349665842) (lf 104465954029606) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1243039678052057092) (lf 119856096297018) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711622839) (lf 8855491092258906521644) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 138001461313572) (lf 120410684874907) (lf 120410684874907)) (lf 3162371)) (node (node (lf 981871590588432522) (lf 100066027552796) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111478853765) (lf 8486403099391829803072) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778806341) (lf 882806691161735176) (lf 6778806341) (lf 6778806341)) (lf 3391789))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 105565330604086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 8412697199984778100822) (lf 14966989007) (lf 14966989007)) (node (lf 61030076833871) (lf 972862187813208090) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647215) (lf 15704342539) (lf 647215) (lf 647215)) (node (lf 132504104607889) (lf 131956025983066) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967054551) (lf 1130494775867523092) (lf 14967054551) (lf 14967054551)) (node (lf 991351) (lf 999903582290165802) (lf 991351) (lf 991351))) (node (node (lf 10256632915856606773254) (lf 1053947873035026443) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362575917) (lf 8855337975369133785142) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 138001461362730) (lf 6241755165) (lf 6241755165)) (lf 3227913)) (node (node (lf 990878240020267148) (lf 8043555121041219354652) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117661570236610) (lf 8634058116775067467840) (lf 117661570236610) (lf 117661570236610)) (node (lf 15504007335) (lf 855765302456254476) (lf 15504007335) (lf 15504007335)) (lf 3522875))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 14630469690) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595529) (lf 8634112179761805312100) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211053) (lf 909831588668850202) (lf 7584211053) (lf 7584211053))) (node (node (lf 3288473613) (lf 981879286095626284) (lf 3288473613) (lf 3288473613)) (node (lf 12416491669) (lf 900814488306401324) (lf 12416491669) (lf 12416491669)) (node (lf 8120901719) (lf 1130517865746268182) (lf 8120901719) (lf 8120901719)) (node (lf 1117028512710705334) (lf 118760007991384) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14563860629) (lf 136348770959436) (lf 14563860629) (lf 14563860629)) (node (lf 1441187618913386528) (lf 900825483422728250) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122610177982670) (lf 114361558278224) (lf 122610177982670) (lf 122610177982670)) (lf 3227925)) (node (node (lf 35736342749213) (lf 8043645193033766928412) (lf 35736342749213) (lf 35736342749213)) (node (lf 14027399365) (lf 7896161336625625464904) (lf 14027399365) (lf 14027399365)) (node (lf 1621361843396968520) (lf 7969687071156861091852) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3391821))) (node (node (node (lf 109960827576452) (lf 85771235721244) (lf 109960827576452) (lf 109960827576452)) (node (lf 1062944631225090188) (lf 116561655005256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698586323) (lf 1130500272620437512) (lf 14698586323) (lf 14698586323)) (node (lf 1153054011731837136) (lf 114361557975072) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1543675923) (lf 981884783653765174) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 1053936877918847020) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398212635) (lf 1130534358689366042) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105595) (lf 7674755369545411149892) (lf 2105595) (lf 2105595))) (node (node (lf 32437539397651) (lf 1053962166686400523) (lf 32437539397651) (lf 32437539397651)) (node (lf 1663171) (lf 1117009263874179130) (lf 1663171) (lf 1663171)) (node (lf 1585317652275527712) (lf 1130525565817438282) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3211553)) (node (node (lf 12013854883) (lf 1080949679992700956) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 9150639012831959007304) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962027) (lf 936849886958714892) (lf 131407411962027) (lf 131407411962027)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 105564659515436) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114947084) (lf 1117021358502264908) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726117) (lf 972878684514615316) (lf 15906726117) (lf 15906726117))) (node (node (lf 702640716170477700) (lf 14227767307) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622125) (lf 128657088397396) (lf 35737416622125) (lf 35737416622125)) (node (lf 990910679573217476) (lf 104463000838156) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023603) (lf 972878685722574886) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 128649974464523) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711688377) (lf 900819985864540214) (lf 16711688377) (lf 16711688377)) (node (lf 9224362949183415074970) (lf 1130496976098770982) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227907)) (node (node (lf 51129505521691) (lf 10469605404) (lf 51129505521691) (lf 51129505521691)) (node (lf 954873085387358340) (lf 1035933474257207360) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 59930162274341) (lf 999903580008464392) (lf 59930162274341) (lf 59930162274341)) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 129204227498147) (lf 117659958689846) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714443) (lf 8855491115348650704982) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090831) (lf 855777398023864346) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433745) (lf 16644137080) (lf 1433745) (lf 1433745)) (node (lf 8855301943827497320592) (lf 131956697071716) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14564384919) (lf 1130514567077117972) (lf 14564384919) (lf 14564384919)) (node (lf 974951) (lf 104465954111536) (lf 974951) (lf 974951))) (node (node (lf 84023517546408279781031942) (lf 109956263641099) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691372703) (lf 1035927976699068470) (lf 106115691372703) (lf 106115691372703)) (node (lf 121510666338460) (lf 1130525563669954602) (lf 121510666338460) (lf 121510666338460)) (lf 3178765)) (node (node (lf 2214846487) (lf 9150359765465805717532) (lf 2214846487) (lf 2214846487)) (node (lf 126458200178882) (lf 8855464081656258527296) (lf 126458200178882) (lf 126458200178882)) (node (lf 1108016365720846502) (lf 7969660049559096819724) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440961))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 16107044922) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1080978823360086160) (lf 8855491124144743727206) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7584210993) (lf 7674755346455666966554) (lf 7584210993) (lf 7584210993))) (node (node (lf 5435957257) (lf 1080958477897957420) (lf 5435957257) (lf 5435957257)) (node (lf 11946721428) (lf 8412580083304722071596) (lf 11946721428) (lf 11946721428)) (node (lf 8120901705) (lf 1130493676758532122) (lf 8120901705) (lf 8120901705)) (node (lf 141303956299961) (lf 972891881070067792) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12416360585) (lf 1026937272601968724) (lf 12416360585) (lf 12416360585)) (node (lf 1153027620231119024) (lf 109956263641146) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 122609909481630) (lf 138004682702958) (lf 122609909481630) (lf 122609909481630)) (lf 3277079)) (node (node (lf 4362346513) (lf 900805692481929244) (lf 4362346513) (lf 4362346513)) (node (lf 14027399305) (lf 9150539933640156676168) (lf 14027399305) (lf 14027399305)) (node (lf 59930565173291) (lf 101164465258508) (lf 59930565173291) (lf 59930565173291)) (lf 3244369))) (node (node (node (lf 352267) (lf 1026906483658555403) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 126457259802696) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 1130517864806744072) (lf 14430134467) (lf 14430134467)) (node (lf 1153054011731607728) (lf 111063425695776) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10403094675) (lf 1080963973643681803) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 9150539918246993887276) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287955625001034) (lf 138000520839200) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105565) (lf 7969930299621600002122) (lf 2105565) (lf 2105565))) (node (node (lf 50031738707987) (lf 1117012563684425818) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235375299) (lf 1117012562409111610) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 1071971068376105040) (lf 7181492323) (lf 7181492323)) (lf 3162407)) (node (node (lf 1351717) (lf 8486457122796149047324) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 1026937269984591948) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224444023324234498218) (lf 936853185493598220) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (node (lf 126456052433063) (lf 117659287601196) (lf 126456052433063) (lf 126456052433063)) (node (lf 5436465227) (lf 8855401042256591503444) (lf 5436465227) (lf 5436465227)) (node (lf 15906676909) (lf 104465953898518) (lf 15906676909) (lf 15906676909))) (node (node (lf 139275) (lf 14630469643) (lf 139275) (lf 139275)) (node (lf 11216124826914795126800) (lf 125358687682646) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 990910679573102740) (lf 1130517865075179532) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1859795) (lf 828759099868315690) (lf 1859795) (lf 1859795))) (node (node (lf 14295474325) (lf 136348770959418) (lf 14295474325) (lf 14295474325)) (node (lf 1414163272303001642) (lf 7822284278442500816950) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6241869909) (lf 138001461329958) (lf 6241869909) (lf 6241869909)) (lf 3293443)) (node (node (lf 85837127663781805736280076) (lf 125354795368476) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13893181635) (lf 8486457142587358347328) (lf 13893181635) (lf 13893181635)) (node (lf 129757741859012) (lf 5534689831825006821388) (lf 129757741859012) (lf 129757741859012)) (lf 3408183))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 1053937981860438154) (lf 128655075131446) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1712209) (lf 8634103167064992415834) (lf 1712209) (lf 1712209)) (node (lf 131407411994831) (lf 8781415875692177211418) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695883) (lf 94567328596012) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 136354877866086) (lf 3959873587) (lf 3959873587)) (node (lf 14967038103) (lf 137998775877654) (lf 14967038103) (lf 14967038103)) (node (lf 7986798647) (lf 972881984928546864) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282224791) (lf 119852807847943) (lf 12282224791) (lf 12282224791)) (node (lf 105565935485086) (lf 8412679167994082541622) (lf 105565935485086) (lf 105565935485086)) (node (lf 778327) (lf 138001461411888) (lf 778327) (lf 778327)) (lf 3162383)) (node (node (lf 6375596055) (lf 85767007715356) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 8855491103254022799424) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121098343) (lf 693631310576697356) (lf 8121098343) (lf 8121098343)) (lf 3195205))) (node (node (node (lf 1122313) (lf 10469212171) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 117660629778496) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 137998776573974) (lf 1728595) (lf 1728595)) (node (lf 7583965233) (lf 8781650062872800903194) (lf 7583965233) (lf 7583965233))) (node (node (lf 9731940489) (lf 864791193341919286) (lf 9731940489) (lf 9731940489)) (node (lf 65424633159703) (lf 7822320301741961707564) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 138001058578458) (lf 14564384969) (lf 14564384969)) (node (lf 1153058410315055288) (lf 1071978769453793374) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 101165137297544) (lf 1117009265149542484) (lf 101165137297544) (lf 101165137297544)) (node (lf 1597507) (lf 1080973869248479290) (lf 1597507) (lf 1597507)) (node (lf 6376071249) (lf 114361960931408) (lf 6376071249) (lf 6376071249)) (lf 3244315)) (node (node (lf 2885984291) (lf 8412616103305648078876) (lf 2885984291) (lf 2885984291)) (node (lf 119310502109321) (lf 9150548940839411433544) (lf 119310502109321) (lf 119310502109321)) (node (lf 13355938164705535475786) (lf 828755799320117260) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3391829))) (node (node (node (lf 1400971) (lf 1080949681804935196) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 14227767372) (lf 7449468967) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 1130534357481406472) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958547) (lf 130854635290656) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 105562444922938) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 8634058105779951190060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287405265141786) (lf 138002668584992) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 210014640652382)) (node (node (lf 87421711769747) (lf 1117018061242564708) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042054213) (lf 1053968763756265530) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 1130534363252768862) (lf 15369789603) (lf 15369789603)) (lf 3309863)) (node (node (lf 15369281699) (lf 8412679153700431380508) (lf 15369281699) (lf 15369281699)) (node (lf 1053962173196812426) (lf 981902372551442508) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 8191264172823892541452) (lf 1941613) (lf 1941613)) (lf 3490145))))) (node (node (node (node (node (lf 548869) (lf 3228009) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 8855464061865049227292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 1035953265466703948) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194661) (lf 855768601528057876) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000833945388945089052676) (lf 12214951990) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 15704342604) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632852) (lf 76973665943564) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811091) (lf 972881984123240484) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 116557561364538) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 9150611975841031946284) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 1130496975964553252) (lf 122610245066955) (lf 122610245066955)) (lf 17249018049)) (node (node (lf 8043492070650799079562) (lf 1117021359777448042) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907571876035) (lf 7896107289032050409536) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772442787) (lf 855777396815904776) (lf 15772442787) (lf 15772442787)) (lf 3260715))) (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 32438747488291) (lf 131952938975276) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449862223) (lf 8855491114249139077204) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897103) (lf 765696601867157530) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 647179) (lf 15435874315) (lf 647179) (lf 647179)) (node (lf 106114751766673) (lf 125358956118106) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856315822162) (lf 1130485979774369812) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 958565) (lf 936849888971980842) (lf 958565) (lf 958565))) (node (node (lf 14295474325) (lf 981890281211904064) (lf 14295474325) (lf 14295474325)) (node (lf 4362575931) (lf 7896107283534492270646) (lf 4362575931) (lf 4362575931)) (node (lf 761885) (lf 1130525563401519142) (lf 761885) (lf 761885)) (lf 3383707)) (node (node (lf 86321998758028) (lf 774704901707366428) (lf 86321998758028) (lf 86321998758028)) (node (lf 15503909065) (lf 9150548936441364922432) (lf 15503909065) (lf 15503909065)) (node (lf 1892455) (lf 6272559594774731063308) (lf 1892455) (lf 1892455)) (lf 3440955))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 622650) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583965261) (lf 8855491117547673960538) (lf 7583965261) (lf 7583965261)) (node (lf 1080995317645164718) (lf 936849887898239002) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187857) (lf 963864884028997643) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 7084369473998944649260) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 138001058545686) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 8781623053369664536624) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870386419851410) (lf 128652189450316) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1441187618913386528) (lf 8855464076158700388406) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6376087583) (lf 1130534360165761072) (lf 6376087583) (lf 6376087583)) (lf 3326223)) (node (node (lf 14966579351) (lf 7379562406379015110684) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852041) (lf 1035937872303718472) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121000009) (lf 855768600991186956) (lf 8121000009) (lf 8121000009)) (lf 3293515))) (node (node (node (lf 1188989885118226438) (lf 85771235573788) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 792728653582860428) (lf 131954281152576) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 1130493675550572552) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 972874282441244704) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202705) (lf 963870381587218443) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 981879282807177260) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 936833392740794394) (lf 16711885001) (lf 16711885001)) (node (lf 892989) (lf 999917877283504216) (lf 892989) (lf 892989))) (node (node (lf 118759605043336) (lf 1117010364661170262) (lf 118759605043336) (lf 118759605043336)) (node (lf 13624713411) (lf 128649974612026) (lf 13624713411) (lf 13624713411)) (node (lf 1585318752055656528) (lf 1130534361507938372) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3490077)) (node (node (lf 12013838499) (lf 1026906483658948636) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 9150611991234194735176) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407546245347) (lf 855780695619272716) (lf 131407546245347) (lf 131407546245347)) (lf 3424599)))) (node (node (node (node (lf 286739) (lf 3391851) (lf 286739) (lf 286739)) (node (lf 10847144912192639614982) (lf 9150638988642703196188) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388872717) (lf 1053968763756265548) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 828753600833699860) (lf 7315693613) (lf 7315693613))) (node (node (lf 95118293082253) (lf 12886040640) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 119860995244116) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237829) (lf 1130496974353940492) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056439) (lf 882806693175001126) (lf 2056439) (lf 2056439))) (node (node (lf 1220755) (lf 125351036928011) (lf 1220755) (lf 1220755)) (node (lf 1581241) (lf 9150638997438796218412) (lf 1581241) (lf 1581241)) (node (lf 9224371956933029675210) (lf 1130514568150859812) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3187075)) (node (node (lf 1286173) (lf 10469457948) (lf 1286173) (lf 1286173)) (node (lf 125907571875973) (lf 9150485886046581620800) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 936849886690279432) (lf 7315693637) (lf 7315693637)) (lf 3457325))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 109963377180726) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 8634058128869695373398) (lf 16040730831) (lf 16040730831)) (node (lf 7449960527) (lf 828753601236353050) (lf 7449960527) (lf 7449960527))) (node (node (lf 81605370723245044590002182) (lf 15704612970) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 136354072559706) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135804653084887) (lf 1130496974890811412) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147495) (lf 8191264189316566958122) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777031044682629126) (lf 1080969471201902603) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575901) (lf 9150485880549023481910) (lf 4362575901) (lf 4362575901)) (node (lf 14832853205) (lf 1130514568553513002) (lf 14832853205) (lf 14832853205)) (lf 3260681)) (node (node (lf 120956816359564) (lf 8412490002516081475612) (lf 120956816359564) (lf 120956816359564)) (node (lf 126457663258818) (lf 9150566950839874437184) (lf 126457663258818) (lf 126457663258818)) (node (lf 16577847527) (lf 7231790286609372577804) (lf 16577847527) (lf 16577847527)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350157) (lf 15301640250) (lf 33538393350157) (lf 33538393350157)) (node (lf 132505178546321) (lf 8855491123045232099428) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946257) (lf 936853186433122330) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5435957261) (lf 1026915282369413164) (lf 5435957261) (lf 5435957261)) (node (lf 12349489316) (lf 1116987273641410604) (lf 12349489316) (lf 12349489316)) (node (lf 5973385289) (lf 1130525562327777302) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 122058542874718) (lf 2039929) (lf 2039929))) (node (node (lf 12416376969) (lf 963886877818667092) (lf 12416376969) (lf 12416376969)) (node (lf 1441187618913386528) (lf 954868679756480570) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1004422578034032798) (lf 138002669437008) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3277077)) (node (node (lf 2214846493) (lf 8412580074508629049372) (lf 2214846493) (lf 2214846493)) (node (lf 14564270277) (lf 8412670170690432434248) (lf 14564270277) (lf 14564270277)) (node (lf 1925227) (lf 8191048000041778364428) (lf 1925227) (lf 1925227)) (lf 3457357))) (node (node (node (lf 1138699) (lf 954848892238331932) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 117661166649416) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916739) (lf 138001058430984) (lf 14295916739) (lf 14295916739)) (node (lf 1153054011731837104) (lf 118759604551712) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1812111379) (lf 1026920777309929483) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669463) (lf 1080958476085723180) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909905947) (lf 137999715434528) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056429) (lf 8191264203610218119236) (lf 2056429) (lf 2056429))) (node (node (lf 50029725442067) (lf 1053962168901124186) (lf 50029725442067) (lf 50029725442067)) (node (lf 1728707) (lf 981902372551442490) (lf 1728707) (lf 1728707)) (node (lf 1859683) (lf 1130534361910591562) (lf 1859683) (lf 1859683)) (lf 3244321)) (node (node (lf 15235080355) (lf 1116978477548535836) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385855918090) (lf 9150666034429723279432) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411765419) (lf 972878683977744396) (lf 131407411765419) (lf 131407411765419)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3539307) (lf 1138821) (lf 1138821)) (node (lf 100067236438178) (lf 109962706092076) (lf 100067236438178) (lf 100067236438178)) (node (lf 100344827939107644646129676) (lf 1117024657037197388) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726061) (lf 7674755343157132083220) (lf 15906726061) (lf 15906726061))) (node (node (lf 774698310208405636) (lf 14228217940) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446959) (lf 131955623329876) (lf 62126769446959) (lf 62126769446959)) (node (lf 990910679573217428) (lf 138001461116940) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056419) (lf 999900283486847014) (lf 2056419) (lf 2056419))) (node (node (lf 14295408787) (lf 128652189450298) (lf 14295408787) (lf 14295408787)) (node (lf 33539064487979) (lf 1026920777309962294) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 1130500274633703462) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3252619)) (node (node (lf 15944730714125) (lf 116558702215196) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026930679425286276) (lf 1053947873035124800) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076771388835266596) (lf 7674728314962298044424) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260721))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 129204361715875) (lf 119858981978166) (lf 129204361715875) (lf 129204361715875)) (node (lf 1827023) (lf 9150639020528540401750) (lf 1827023) (lf 1827023)) (node (lf 132507192090799) (lf 7674611231267590848538) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695889) (lf 819749693805658123) (lf 1695889) (lf 1695889)) (node (lf 1080969475564880016) (lf 136354743648356) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14967038163) (lf 936830094205911060) (lf 14967038163) (lf 14967038163)) (node (lf 974935) (lf 936849889374634032) (lf 974935) (lf 974935))) (node (node (lf 10671546515) (lf 1117002668079775816) (lf 10671546515) (lf 10671546515)) (node (lf 864796144030826654) (lf 1116992771199696950) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826911) (lf 1130534359763107882) (lf 1826911) (lf 1826911)) (lf 3195149)) (node (node (lf 6375612447) (lf 7379517370382741323804) (lf 6375612447) (lf 6375612447)) (node (lf 1646665) (lf 9150611986836148224064) (lf 1646665) (lf 1646665)) (node (lf 7584145509) (lf 8191020978444014092300) (lf 7584145509) (lf 7584145509)) (lf 3506497))) (node (node (node (lf 73735) (lf 3506559) (lf 73735) (lf 73735)) (node (lf 90673421238057828838834188) (lf 16643981370) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131955422773392) (lf 9150639029324633423974) (lf 131955422773392) (lf 131955422773392)) (node (lf 62129856716849) (lf 8191264180520473935898) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288604689) (lf 1116987274916986924) (lf 3288604689) (lf 3288604689)) (node (lf 12349374612) (lf 8633941012189639344172) (lf 12349374612) (lf 12349374612)) (node (lf 119311441764553) (lf 1130494776270176282) (lf 119311441764553) (lf 119311441764553)) (node (lf 141303956054201) (lf 1071971072872398928) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14563844233) (lf 1035944471856726100) (lf 14563844233) (lf 14563844233)) (node (lf 140750441922744) (lf 954873077803057210) (lf 140750441922744) (lf 140750441922744)) (node (lf 1004422578034032798) (lf 138001864179780) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3293463)) (node (node (lf 10625612834976808796176) (lf 7822320292945868685340) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14564270217) (lf 8043744296414825070664) (lf 14564270217) (lf 14564270217)) (node (lf 61030076801099) (lf 104463000141836) (lf 61030076801099) (lf 61030076801099)) (lf 3293521))) (node (node (node (lf 614411) (lf 1026906486276390940) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 128656283091016) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 1130522262853320712) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011597390000) (lf 114361960628256) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 12013707411) (lf 1080963975456096310) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 8043744281021662281772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287955625000986) (lf 16845832224) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1941725) (lf 8191291228506517274698) (lf 1941725) (lf 1941725))) (node (node (lf 85231410240267290920763402) (lf 1053967666459263076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 1035953265466703930) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 1130534362313244752) (lf 15504023779) (lf 15504023779)) (lf 3211559)) (node (node (lf 1315075282931302404) (lf 8634031075386093895708) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 981897982089117834) (lf 1035944469373550668) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224444023324234301610) (lf 972881982512627724) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652258) (lf 119858310889516) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6376005711) (lf 9150548947436481200212) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 936849887629803542) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 14630871130) (lf 253969) (lf 253969)) (node (lf 11216124835161333678096) (lf 126458199326806) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1761367) (lf 999876090942701580) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 855780697632538666) (lf 1859763) (lf 1859763))) (node (node (lf 1220741) (lf 105558217064459) (lf 1220741) (lf 1220741)) (node (lf 1414163272303001626) (lf 7896071254737473241142) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6241869901) (lf 1130511269750145062) (lf 6241869901) (lf 6241869901)) (lf 3318163)) (node (node (lf 85837127663780156267462668) (lf 126454307012636) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14430052547) (lf 8634031095177303195712) (lf 14430052547) (lf 14430052547)) (node (lf 129757741858980) (lf 5682263784414951669772) (lf 129757741858980) (lf 129757741858980)) (lf 3424567))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 1053936882281627786) (lf 131953610063926) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843434569) (lf 8855464095949909688410) (lf 62127843434569) (lf 62127843434569)) (node (lf 131407411994799) (lf 7674638252865355120666) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433759) (lf 864785690750451723) (lf 1433759) (lf 1433759)) (node (lf 1499315) (lf 131957099724906) (lf 1499315) (lf 1499315)) (node (lf 16577650839) (lf 1130493676490096662) (lf 16577650839) (lf 16577650839)) (node (lf 7986667575) (lf 999903582692818992) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429708439) (lf 119852807847947) (lf 14429708439) (lf 14429708439)) (node (lf 864796144030826654) (lf 8855401025763917086774) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 778319) (lf 1130514568956166192) (lf 778319) (lf 778319)) (lf 3211535)) (node (node (lf 10671579287) (lf 981870486714007580) (lf 10671579287) (lf 10671579287)) (node (lf 5973286981) (lf 9150639008433912496192) (lf 5973286981) (lf 5973286981)) (node (lf 7584145481) (lf 6125012663782550487052) (lf 7584145481) (lf 7584145481)) (lf 3342661))) (node (node (node (lf 1188959098322862084) (lf 10470121500) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 95119232770189) (lf 119859653066816) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 16845881461) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510795824) (lf 101166210138144) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456909) (lf 900819990360948790) (lf 11879456909) (lf 11879456909)) (node (lf 1396180759362289702) (lf 8633977040986658373676) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 16711885015) (lf 104463940362266) (lf 16711885015) (lf 16711885015)) (node (lf 136905708208312) (lf 972885284402954308) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 118757323341960) (lf 981902375839809622) (lf 118757323341960) (lf 118757323341960)) (node (lf 5033730115) (lf 1117002666804314170) (lf 5033730115) (lf 5033730115)) (node (lf 6376071201) (lf 138002669486160) (lf 6376071201) (lf 6376071201)) (lf 3277083)) (node (node (lf 2886000675) (lf 8486403079600620503068) (lf 2886000675) (lf 2886000675)) (node (lf 119311039013001) (lf 8412697192288196706376) (lf 119311039013001) (lf 119311039013001)) (node (lf 13355938164705535475754) (lf 855777397084340236) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3424597))) (node (node (node (lf 1663115) (lf 1116978477548142599) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 14362001484) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 666609718516678668) (lf 1744981) (lf 1744981)) (node (lf 958515) (lf 936859778536783904) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 109955995090955) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 9150566939844758159404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350219) (lf 122053643190304) (lf 122610379350219) (lf 122610379350219)) (lf 25636552814)) (node (node (lf 120407194837147) (lf 1053968765970890854) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042086981) (lf 1080990361923141690) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772475619) (lf 5460866824533992112136) (lf 15772475619) (lf 15772475619)) (lf 3326247)) (node (node (lf 11611185285) (lf 9150548916650155622428) (lf 11611185285) (lf 11611185285)) (node (lf 8634058124478159274122) (lf 1117010363385823308) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194667) (lf 8191291194421656813580) (lf 7584194667) (lf 7584194667)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p33420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd6c19c504b8dca40aa824c025048140c61448240a05712f42ab4fd78dca1b8c2128f6b1a7d2bf603d8fd68f331e648028fe11aaa2bf46958d550f322bf414686ed00ea40ac1ad8339067a0b6417981b1039207048185047957e089452a504580be000c096502d8856353a3c9c83d0f2540ae6aa879915fa34e2811c07f0852031257ed0051fc20a3437886e50dc60ba41a08217017203040d881c9038200a40ec81e303560ffc8118afd19ea336c6488d091a52351469f819309e2092c4d64afd80b240e4815902d15fa09141238c8aa05b09dc67d8c9919ca35b406b8193084e3fe2815c6f103561b946478d0719b233cc6978d35049a064c27889aca047071405c8fe12056330a3ccc28d2046078c816828d1aaa1bb43cc81b1039207140e0835b06720b64822471b8e3602ba5dec82d0ea52eee3718bbd0c562eea822c079204240e469c903184ee331c67b8cdd00b203c406b812d2062410e3a99041905a1d0238dc71b0e851e6614686ed1f811c7e38f8798a07f10ac698503d8bb22aaa81dc5d9199540e6039807519b140de66d81b9198940d666c81b91985409e41d8750a047408c146869b204e085a7fcc0591ff140ce02c803301a23f4602f80af1fa21ca2818ccc71aa6016421380aea05f0a34816c2e9042d2bf613d80750dca1b8c21285d915fa08b43c187130e7e02bc06b8cd309e23402815c0251ace00a437286e3018207240e283ff198a32fc65d8ccb199e09142ec84f115f940a658686251611408e34d9023204f0ba416750258dc628943158a22a047006c377828d00f240841348fc9012d408637181eb0481407e1e68396a03b0d0c0eb501b86a20ba419c501985b20d0c806471b8e361d54096501784ea016c0578fd50e820d0c38b83390ef2405616c820aa0270d0c16c83389fe33fc43ba5011837204b2807c28d05f9403614d8f670415402e41d8774a01320f43ad500781e213c40bc50058dde1b8c135826f00fa0a243e2c1e504811d7e41e873e801305e43ad875f0e261c6c39f87c5015e00241f54fdd81e201647ee4fc38dda3f0a801c33d018a0d0c20d81d7015e3f443b550018dca3ffe03d81889ffb02cc1574ffb8e1e1ca402f4ff981e202bc7eec73f0e821c4c38b875b0ea605e429c812e9acf07047dc443f81ae3f7402d81d70ed61dbc3b8870f0e2e1c6c39e87750e5a1e5c057820d00ce017c14f85a7087e00d46bb8f3b1acd3fde3aa881b0ef53fd6096805f1fe71d447f8c83b0e513fbe18783388edb075c084876d1fdb20f43a54d559fda0c3c6aa4fed86720c146aa4fe18dc601f47f04feb8e3e1df27f4c3270dd53f9e4288fe59086203a7f1c77d015e1c7c3a24fd78dca3f5a7f0c28904793f7e39c87170e9a04227eec1b10dca06cc0da8ced19a23f6e03d8fd69fb3077c1054fd781f606327eac29b1fa702bc3c88fd190761cf27e7c04b01253f3637286e308463f2e7b58d6e9f9302cc05a83409f8f0a347e2c1e3042d208618386da8e471c8c4104fc3816a038c7e0c35b06793efe024806c86770d9419d4fbd80920f6a7ddc6f10d320e2c24a4fb98dca3ede03d818c86771a6434783af076210dc2604339867602fc19c47a181820cf2392c7250f413ed60f681ef0d453ece3d8834a9f63050417e4faf8d5a1c027bfcf7f0f453eb615f82d09f1f1bac2b58f8f10813eae36283070db93ea6362870706161b727d3c7050db13e967ad802a8e4f1c9c3d84fa383ca3e8602682069f3f1ae43804f9d88d63e227cdc34b05c23e663d8879b909e1e6a7cbc0c30aa93e5618982d09f27159c7c8c7dd1f1f210c3fc4f8d823a06a27c5c46b09b23e26299811d092d3e1e187812305a11b4635286d09f0b1b0c26f870706221b72414c8290d191f7e41a87de9f0704043514f818fe61ffc3d547eb909e1faa7bfc84f105d1c86390879f05c11f8e42787e29efb0ab415280c49ef707cc145823a9ef30a2411c481f909a213c40f4f778ace116e41988350ff5114622880b708b53dd62ce8f738dee12527b8c6b905bd3dbe35484c708be12127b6c019004e0e5225bc4bd096e04127a0c36d1e813dae03f843106da0ffa7b4c29d1ecf1dd441d87909ecb02cc05b85529ec70ebc36383ac9ec3206c3aa4f5f817a00aa7aec6eb100620d44224f5b83ce07a43514f598d8e10c41d74f5788620eb27aac66d0cee0a147a9c43b01893d46348869d09813d3e38386e09e9b1b0436f4f4b885a11627a4c0e300d93d1e0878f4583f200aa7a1c2850c8d3d0603f843107ed3cfe63984f118f53cf626086c71e753cde03f83671e6d3cee21583cd0aa30d941d7454d8aa203042a64f3388563cca1edc0e507b601b279cc42b07aa0eba79bc42907ed3cd621583d507593cce1ea84589e6311d423b86a11e5a0b3a797c6eb0692210442187b29e5b08140fe802a9e57147c1f386031e5313d437587eb1e4f213c41f4f25851608f2791c1eb04713c8630183e70bc12006421880084a7094c78fc6eb0f1e208c4234f1d8a3e0f9c27d4f1b8b623c1278cc51b09ed3c5e07c810303513c5637f8f13905e3c46427884c983b13342688c1c9e1f1a9435986d09e1b11bc238802a9e173c2c3028abe9e1708045134f09857a3c1e193831c9e0b07ac143821e9e07146c29c846709e93c06304852508253bfe26684d5170d3bf65d384cb171d) (ReplayFast.packedGroup 6 0x70485a8d1ca147015c85150838dca1b8c8414fcd884e44247e651178bb242ec681510f8dca1b8c7b58d0ea16b443c85a51159ed6356a85ac2d90382030405f80b90dca1b8c10b80292169443e8748169094a070488791138bb234b2888c0bf1f89443e0e080c1017e4436371910b9aca44262d88648a20f034483a8cf4a20b02fc05c86e31fb2082c82ad05519e53fd602b90450fee1df4105800f000a3fd2822c0570e621d5c8225103884e3f32820d041042144067b58cfa99df33cc8718ceea1ff0fec6ad4a658382299287ed0ef190543ee37286e308463dac66550f9838202fc05c80570dca1b8c8508cf901a2017c394872b107620f439e873721f2029413a82791a7a34b485390ef0482090c64b8025010a063c0c550f9838233e406881c31ac606c402b86e50dc63dac6ad8077084602ba80ec1b1016602fc377826d19de407415750f784f2077c03a86e30e861dec05782130b4e18b43248fcd1af943d614190a89a132ef43ae47c58dc63424694807d0f8943ce17590b6a1e30a1432450e383ca438a877c0790dc6097411e50ed8e7e02ba875c74b02113fbe3728fef025a01ec075818aa1d301f486350e781be0aba872c18f0326416c64950e38dc601f412d823ea05f078c81750e180ae0324042806121bf421439c50dd81e204b286dc51b08ce14e427b4fb983820a0c19e418980f61bc43728281055e02cc06f81891f7203d40d750d9860a0b4286bc3270691435613f8240a18f1b8c86350d395fa1a6c347815d21260bea868c8510f4b210c3d250cf80ae03440da81d7025a2ef43b750cd81be098c157505b80f2416a865c6f103521b8c4c38a0f1956416e06f826320b5432641987b4a18f07ac1438240a18b1fdc38e50c38502085a860c6eb1062210c42050bf8032010c0d7818aa17b052c1ab50bb8cce191285cc2811f89116e22d8568a16f0d4419c509d8d36427284fc30f059d408642887ed90861fb27d9cbbd0f091e8e81287a3109e3eca419c83510653fa66708a6595fa3322456cafd19b91f763f487ff10ad194642187dc894b129468386509157046c16846518d360b448498cdc894b1b8c37684a505261944532830f06ad19466708afd0dc6294c34d868f064e19448128a3d20420bea328c6e314a60c9c39344a599f2338462f86e314a61b9455586ed06b234f453283451a92129412190a71a5a092481087a3109e20fc7f444a59a7a35241a280d719c22bf466481b50dca1b8c55588ad0dde28944558d2d04d609cc84f8cb301da40843d686510f76216425250218dc6294c81283051479129637f87030d7212942a290809157338457e86e314a622bc34d868f04420c843d687bb10b219446b286ff05161ae48108301147919463d687bb10b21fd43d1884f107e1b943718aab0ca2109c21287010d0613f2328c2770dc6317c52986e5155622b4455906b0ca23fa67f4851f150d42d61ff8d5aa167090469650b186a23372393c3490e4e1e8a857c6b70a7a1c02856d0791ab542ae6ad84251ac9429e03d86e3214d42a60e08340a14f08fc11e8025017e3ee2852c1d9047d428e1e1803500c52bf60df8afca13f01ec372909ea14301ec372802f0062325c659909f81ea06840c55025857a0c7a426c84f109a3eba3a5c74b107a1caa7e0c2930d2e1a3c7e08d550f3216d4812509da1260b42826ccd90bb233927e1c0b31f853cfe79f8c629f8341341488d070dda0a4c7e0417382e6151c675509b8cee1912826c2911a0e0a4c37180c1038a19242d8904ca13310bc062509784e609d468a50838846420a84ac1c505d60d02849c0f51acd3f3e05980b91f9d32ae65590931902064464250938336064c6544cab9956334c0cb8c88a1230c541868338a11f33ec0da8ccaa117422c1a05073a0e632ec0d98cbca11b06c467981b3036a336457e8cc29fdf04b407880ed19511d7e11680af0ebe1e0a3c0c83b0f01341e1828fee9917341c6458c8ea1170c0c19e47178dca1b8c7b58d2e8e1f016c13b80af0e821c5c3bc873d0e1e1e448298fd905b20ce41a18625053d405e03e82890dc608f4120824303b2405a844c82d0ef1341e12682471a0d421e3b79085905a1cb2837c05b20dd420e7b58d20a10301640579043026941f607580f120f941fe42787a2a0fb359c66b507b81820d0283cc6e50dc641de03f83faa0eb035c0698c64a0e706d40dc8cd28f271e0c3c9829ca0e319542d48c5499170914645506f8062017a836c83d0e6d41ae7e9829c9e4f0b647ec48258d1a1bac7938824a0d3417438050678d4a3ebc82ec6eb1e4e213282dc04d01253f5603b905d00b607148258d350376416c0578fd50e820d0c38b83390ef20b64108505d81ae33ca82dc1c5209634d427881bb00ee016c57e82430e2602bc06380d3019a31ac647905b20b91c4e121807700b61cfc3a087130e2e1d6c3e187790422083416c800f00263f241a0817907d602ec0c780830132323a832c07500b6077c829822d0eee20f43c15041a0821de2831c05b20a5412e21b904aa0c33484639905301a63da282fc1b3032602bc043873d10761cd282ec0790086024a5bec6e30c462df282dc6f1029206a282cc6f1008601140d64b0b8c462c2a828c42920a1415e3a080aea0ab0764120505383be0832828c079209f1b9437183faa09b1bb434d868f05fa)) (q (ReplayFast.packedGroup 6 0x9e413e8d3d1a5a359412090ef0c8a00a464b866707fe357c6ad840709e22a021a3c3af05bb0edc03142db8f2e0b7416d90b301e2015c3b0820d0efa1fdc21f8d5b084613c41a34761818202fc37185a70c9216a46b2471d824e126a1a3cc5f00e606c402b87450e3a1d84057817901a6063c19790f9068e00543d9836106c6323642188270d191e5e85981b100ae32343cb820a991b030405f80b90dca1b8c13a827904fa34f46968d65048243bc3228029192e199c1ff8d5f1ab6101c51847c580ce00b406080bf0dca1b8c19c82d9087e33ec27887c504ea09e413e8cf519e6340c87786451912199c67e840715011f1602b81b1220a1e5e3be87f70eae437221fc6e50dc63daa107c2430455019e678802da0ea0724646820f1a4e41f406881b100ae10fc033805f21460edc1e5802d0062347c6928cad06ca12441ca443f8e5220ec3a8853d025d083e06880571926342c107876f0ee220b440d872d0ea61de43a1879700be06c402b8003025e127c06880c1017e015c03383b7087e1f1413c90530c4f169c1d9443f805e0014000802d01a206c406080bf00ae1b8c13a8ca5053e02bc106818f0c96189c322843e841f324c06881b100ae075c0c7820f0ea21d5441d881b0e521e443a1877b00be00b40008005005e32a4652c1b1018202cc05f80b90dc609d414d829f015e0834121864b0c4e024c3228ca4995302cc05c80951921083e0d880d103ae063c68586ed041e0b6419c8c9306b607240c480b30172015c65480f1032604bc29e8ca11a22013404a4ca999aa33ac29e812f01da0b346544d0b992603440c481b1017e02e402b86e3208a1ca4396883b105a1d443b7879503ae342c66d82750536090c122823d19b1342e0c781c9036203c40c88193025e14f46a28ca1197209d414d82431f9d324e10782d9039203440c481b10182015c85b8cdd1aa601cc0788c931a1600cc0ed90450e5220ec3868751002a04bc1ae849f094215846a88d4f07a60eb2649c18919ba01cc06881b1018202e402b90e321ca34ac7ee8279015e108c8278d4a841f06240d887871926336c66e8351041d324e0d8878701a2015c03980f121ba433c3a88755031e064c41d881b041e1ca43a1877b208a42841a88c92a08b015c8224c939926416c6855075991a03440c481b100ae41d468e878719c234f407890dd219e1d440c78193107642d464b872900c2416c0198d0ca0eb323483a8d1ca23742143ca5075831203440d880c100ae1bc43768ce1216601cc078911b031e06a40d5907503ae012c1ac876f105a1c543968753025e127c88f8061002a0edc1ae83aca23f02cc05c80331a1a098c04b4c8d868641d4646511ba16a062467080f10256072c06881b100ae1b9487c80610e5220ec3a88d05025d43e605980b9005a00bc04a8c96a16702fc05c86e303b2077c85950b5825606240e583b7216a445c6af50b5878e42d487c5117818202cc22951078322064c6598c970096025287cc3b701820ef46ab908386ca0eb283ac18905b20ce467080f10256072c0d880570dca153424f812f0ea220ec3949075210642d62568d60a1070edc06080b30aca114c6af507581a23f3602b80669a0b127c2a64c8d868603440c481b100ae3f341078cd700e643743a887551076206c39487430c5a02bc6468d05208b00cc02f4c8d81a202cc05c805700be00b40178c8d20b6024c68b825f212d299601790b48c5b420c532420f81a206240d887870c5a336c1078cd521c6336413c8ff4841f03440c481b1018202fc02b86e303b63fd4822827d0fee33b43be820e8c5b06c43c3907501a2015c86e875110761ca43168c91005e017a3c3c0d104ea3fd2316c057036243743aa881b0ef61d4441d872901a2030405f86e30c5a3fd402f827d000a00cc3c3820f841e169c32450b5832602123c3cd3721c6344a316c057036243743aa881b0f0e1dec3a1807301a2030405980bf0dc6077c13c80af0426169c1578649048608b487b862d03923592850c1b1018202fc37187c503be09e405782131fae169c3248d469f9b3f343788189035641d602b81b120ea43743a8883b0e521d5440d877b01a206c406080bf00ae1b8c7fa805f04ea09e413e800500661f1410790ef0b4e192469b507581a206240d880bf1fea09d413c8cdb21de33627e6c189031e06c406080b900ae1b943718cd700e603c486e8753105a1d740bc8fcd07f634827e6c4f114cb349c0e48d1c8313070487c8d1d018202fc37190e922361cdc7e681888e6f01d403b8716831343a40e08d2d0382428439b90b514ca07040d880bf0172015c372818903160094075812d0eaa206c3a180af04f608642d88d648e6f0174068907501921cdc67a418980ba062488381c10312442c88d81b100ae445c057510b84e634f20c4d11b038206c406080bf00ae1b8c0c48737222e02bc13d910aa22f42d453281b100ae1d0441687530a7a04ca80ec30505f51cde0b484a5018202fc37180d101aa33f46449051222e33ea0c4c18f21d205a425281c10362015c37886ed010203240d787370486088c12580af0e7a20ec3b58189203a447616683568e6f032485a8a65038206c40608057010a438439c8737076e20b441e87530e7e04cc057849f04f635942d883b2a237070c0e08d62a233030405f86e3084a44246be50b5a1f2) (ReplayFast.packedGroup 6 0x1b8c3a38f6b05ba0044078904f19950b763a386e30dca3dac0c4802d21d240e40d88057015e1d0441687530e7e20f43e1873d10761ca40338cc720ea127c16e904f1a950b76060805706ba001c16e83ac8e8f00b48748d2a8e5b1cfc41e87c30eb640e40d886e50dc61cb40bc80111a5a35947b5904f1ab51cb605980b9031e441c67c422f8e8e02ba115cccf09e2332a033c02d018202fc37286e3045e072410780671ed61f14855420f997e09ec886406780ce08bc0e38189005a43a481c81b1018202fc02b86e50dc602bc39f883d0eb61e0c7b587c502de083c0bb800f01e208c481d8cd0841f08bc3a0882d0ea6072429b81b10dca05d4682416f8392344a033c22f038e083c656816f00ce340a0b7c02d21d2329c056816f02e2063c6788189207206c406080570322064c5b3842520f2332c65a8c9920b63f3c6878243006607741158785105a1c543968753002a018483a835d076e127c1d64b6782e21b8c7e583e907ca2d9a653c717084a34da107c22f039200b48748cad1a2208bc0e48cad031200b487490390362015c37286e3015e1cf439f883b107a1ca43c18d131ed61d840b8818f038e07246788189005a43a481c81910326083c6b29013031200b4874903900ae08c400290b500c1083e6538c8320b6083a689c02d197f43a4696422f831200b487490390362015c83e8cb9215a072c6568d5504f602bc39e8741107620b43b58753045e32fc6678d131a0132fe117802d21d241f40c490ad039632b46aa827b197240e40d886e50dc613c47b58ff9199508be0c4802d21d240e465c81b100ae41f485681cb195a355413d80af0e7e20f43c186e50dc6063c0b8822f02e2063c0c4802d21d240e46788cb90362015c83e90ad039632b46aa827b015e1cfc41e87830dca1b8c2788f6b19f606440c98cb51932416c7e78243197d42b60e290a09973030405f86e50dc61f14881911914c908be6808f6b0322064c6b68cb9194217647e78243045d3f2e37286e31f95428637286e31ac63dac2788d5aa0fb1c5c2788d34a02717646ad4d119a5a09ec6b24d059a22341483a4d1383ae404c86e4cbf831200b48749039045608bc0ee8d130bb2443a107ccc3190632fc7e781dd041d41d602b812ea0ab030405980b90dca1b8c1fd8095193213c4650504d805a43a40c48ced894a4134676504f8bb20fc27fdc0b3017202527eec2d9042d35466aa8d649a4b1d846804d1fa036354a678c02d018202fc6788d3d0f8a1e62678c02d018202fc3718cf10c8a1e6468f86551ac9347e01680c10dc602fc67886450f32347c87486e3208e34b268fc02d21d2030437180bf19e219143cc8cef0182359468f84252159347e0c4802d21d240e40d8805720d534466b181c71991342e39e80ae99e31bb43778cad0cdd33be8858d2c99d741ac69682451a1932b601680c1017e1f163719108805b1f140e2802d1a391e5e0ef8ca4832b3fec39e402d995a030405f86e3032a19242d387c5038a1e5c01681b100ae3fa467c90b31ac601cc0688ca519ab1b943718423222932b606086e3017e065432287c5038a1e5c656827519f2358c69e8667198b15846af4cad8f8a071468e41958f8a07140ca8ca99aca09f468e41958f8a07146b287c5038a1e5c0ca8d6294cb3dac6b6419599521f140e28a65032a32b468e8cc5038a42ca662c4270362015c03980af0e7a20ec3c881c5194a02fc05c86e31a5a34f411e82430c4a0a72656c7c5038a062467041958f8a07140c4819519c129962138ca903121b943718a65094a335c6568f6b209932b60c481b1018202fc05c80570dc60904877802903b23214038802f015e0d1e652873d0b4e20ec394834694cb109c65481b100ae01cc057873d10761ca40ca8a65208a33ba532c427195206c402b8073015e065439e883b0e6a1f140e28073017e02e43718d2d047a43bc1218a65192d06562138ca90362015c03980af0e7e20f43e187830eb61f140e280c101721b9437183fb00e6109c0d886e50dc633e468e90b318be356c27885d916e608b41f783f106320c6c37d819499531f140e28c9381a233e23e2c797005a06240d880bf00ae32ec6608ccf00e60b6c87d87c51986324c668827d0b52329406980c921fa3312649c02d031232ec3cb8ccf01821b8c05f8cc121f60b6c03981b100ae192432285a71926329413a8cc50cce32f42b08ccc994b3f8c10647c5805a1e5c66790fb19820b6c0c48cbb00e606c406080bf00ae1b8c13c87c519a2192432285a7041a1df43fb8745015e324e06980d5198a199c66647c5805a330413c8797199e43ec16d8189197601cc62e81b100ae1b94371843f199613c42ec8b730df60c6418d8cbd01a202bc39f883d0eb61e0c3e1822d07de0fc40cac61100220d841b18825032a05e23cbc02d038e072466442db817e02e437181d903be090466140678dca1b8c2129100805b019c0168cf880cf02fc01687611a020b6c033818901821b8c66987c50f2e09d413c827d19ea33cc6818fe1055219123cbc18919a601cc0d880c1017e02e402b86e319ee0d4467a80d30f2e340c32486450b4e192c14f8795105a1de4106905320a91e5e67a8427202e1c3c67942db805a06243b082db19a51d860e48cf885b702fc095802d1a020d0c03380c101721b9434d868f0dc61f1418082db04ea))) (q (q (ReplayFast.packedGroup 6 0xfbc6ad4d4b880632b40034d11880e2502201c007050243a401684030682406c68782d905e610e46aa8cc780e6015c695827b015e1d04416875321ba331a5b7c6e50a7a2dba37dc2a9012d100e20184370f29100e00390e908723444033807300ae1b9437180af0e7e20f43e18c5f1a5a35447b584371ab6358c1f7c5d91ece2dcc1f7836106c60c6c18c86fb0806101441247958376358a003c00700ce40b43ca90411aaa0a0c016833d06a21b943718d4f1ed6039c6a580c500fa25bc821c5d91a554106141802d067a0d4481c8d4ea05b1e540038283005a0cf41a8902c8f2b001c0168a0b1fb215843ca4fd9805a0a0c19e835119ed3f3e82080ae9ae709e47ec40078dca1b8c0038d5f1ae6106c81c816e9ae7001c6af8073005a015c3728fcf1ac633e421681b32072155c654849f015e1d04825882d19921d4c6b94fcf800e357c0738c5f1a3a019c039802d00ae1b9437181bb1f9e40e46548d51015e1cfc41e875b0f061f0c7b58d5b2076031413f8d2d03be17648278b73045a0fbc008836106c60c6c18c86fb0c2205e42968824a0771b94371807d222625ba81cc6e3050a42ea7e7c0071a2710ac6af4a6581ce1cb2003c007086e344a396c07d04fe0312003c06700e6015c37286e3000e29946b18d1d03763dac6ad8fcf19523544057873d0e7e1d0441d883d105a1ca43e187531ece0d74008872d076e0f1c1d68d61093e12d40978cc89f9f00b437182850c8a19247e785a71a5a0f2413c901294cb1b94371841f083a2992809c057015e1cf441d872900c600146524fcf8dc601f411e817b85560312003c06700e6015c37286e3017a030c20d8d6318be06ec7b584391ab632a46a880af0e7a1cfc41d883d0e6a1d6c3c187c31ece001c008801306c20d8c0bd817906563f3c696831b0bb208b41f786fb0c22100c4124fcf8dc605cc11e8c970486101c0444f67a09e0fac696840702e6325a396c0570e5935f664b81731a5933c621680c480cf1b94033802d19e2154a6b9c0f120e935be6a88d6d852200b419e86ed21160d6a6b2c6e50aa534de0579043025d347e37686ef0dc60a4484d4d138dca00b42a94d0f82d206cc8398cf91a0b0bcc1a04d038dca1b8c1ffc07f07fd33c621b806696ff2aec3158abe96fb2df43128b8096fb2df45bf4ccb84ee09f468b4cb98502031265ac28f213532b614787c49927015c2d38ca4901f203c4218b6790a21bf2505c6e50e8b10dc2a9416b8dda1bbc371828b0c8a062433b40678dca1b8c7b5816b00ce0344680417384fe43ba033c06702d635f46b684251ac61d1469a85d902e6349c68f879882e7019c0b58d7d0e8a34d403981690dc61e546a2870f02e6294a3cac02d05061e5419e474580e600b402b86e300fa431c1448d2704820d0413e81d905b2082c3be87f70e8a324c0574797816e0ada3a3c2d906810fa603f842901ce03120b5c6e30dca3dac0b543478dc6188c3128b7d02e2282a16ec589040d0656017808882d713c40339103037601cc6b7816b032a34bc6ad828d050608c41a3419582d613c416e416b80ce13c46b7816b1a5e09ec88181bb00e6015c0ca80af0463034467d419580ce13c46b7816b1a5e09ec0dd802d00ae1d0441687530ef2356c1a082d9032a1d1c690416b80ce13c46b79103037601cc1f4816b04610fa606980c91a7e43bc64c43479a421c3c69f42dd8512356a118c0570dc601f486382411a4200a40ec81e504fa343c0578033068d065602b8fd882d702f403384f11ade440c0dd807300ae1b8c86382411a42079413e8d0f015e00cc0ca40678dca1b8c033816a82eb42143c2416b85ba2d9c0b5842f05ba35b40ba8073005a1b8c32286671a8a062469a8c9304e6034c37186490b4e015c3e28d2703be414c652877907d220b43c2823082d70b745b382dd1ada35cc20e843902d634d43cb8c9383663402648c29f1ece3f623cbc6e30c92169c16e8d6d083a035403980570f8a349c13c879682d71b8c322864b05ba35cc06a817500e600b402b86ef00fa431c11e82411a4e090c0f280c505563514137827520d6023c0b5898e8f2b0d446a9474785e6437411542dd8dca1b8c27882dd0176030c14890fe87f7034c0648c9085bb13c401680570dc60b7421786450c92192c33385a7031241e46ad8d2f1a7e0cf4069827306860a7c3ca882d0ef2414c3e28d2085bb1b94371843920ee13c46b4856119f5062637786e300fa08f412080c503ca06220bac17102ea0b741fd874716cf0a446b14747999e00b46b18341067a0b641a190cf1a010fee37286e300ce13c416e817502e200b41158d5b05220d0419e82d90686433c67d42dd85ba358c14890951aa50b7627886e50dc6019c6ad8291212a352a0c4c0e104dd019e03f843507f500b603380d301a200b467a8189203633da0c4cc9300cf00b406080bf0dca1b8c0338f6b0f8a4132033ccad05ba072437286e300ce05be7b590aa80cf05bc65680bf018200b416e81c9041e071c033818921d240e40d880570dca1b8c057873d0e7e20ec41e87290f8635947b58cc91ab642d4827872d800e01820b7c16f05bb00b487482dd195a02fc060820f1aaa09ec678901b1a550b76656802d19e232e4033818921d240e40d88057015e1cb480d81c51aaa062401690e9207206c402b80af0e7e20f43e180670dca) (ReplayFast.packedGroup 6 0x1dac144870f00ea01dc697470f800e12944568013191e1dac1448291188a355402b80af0e7a20ec394875b0bb21c3c690476b8dca01ec016818d01d60094800818f15fa004c02b86e3067a0d04120834305b21c4c03a80af0e7a1d0441d882d0ed61d4c0eb812d1979323e4568013000e336c6728cd7191e10946b74c8f800e339403b8013005a015c05790170e821c5c66c882d05221de47938340915b004c003802d0d361a3c141833d06820d4445682fc8027001c01686e50dc6338403d818d004e004c1fe8d5a8027001c7f48ce10dca01ec016818d01d600940098795094a01dc6478d1d21d234b467785d91aa20a3c64c8c9100ae324c0574c99883632b2649c0570e8220b43a98fdd0259323e0038fe9191e32460da8cf8991f004c69e80071fd23384372807b005a063407a8cb30f2a41bc394883b0ea21cf413a807701d6015c057812f0836108c24f85571ac50fee1fd8cd0988b34fc69485d91a8d1f0e37880e1035d1e5606880d319e91d6e372807b005a063407a8caf20de3452033c3e714e1004e00384a50dca1b8c0338d510026176488a4013802609fc69643ef8de21b941f74717800e33b2389ccc3219e33ca1fdc5d91985019e003802d0de21b941428ce100f640040c680f50872019a1f7c07b2002063407a806780ce03120b7c0d101aa33f2033c0df035d018e21790388027001c01686e50dc63384696807b20920632003c02d0dca1b8c0338007018e034c06a801300c60fec6a0807920a208c40b58d5508561e5481e8d2882d70a4484c40638026001c0688fd88027018c0338007019203540098d5f0dca1b8c64b8d5120a240f46ad4063800e034c69e8007019235f2009c00701a6004c21790391a79004e00380d51abd001e033802d000e004c20d80ad02d605bc6aa879900c60fbc3ca8713194d100e02b8c9082df001c6b6816b802605ac37286e302dd05ae009841b195a323c0b58013015602b420d802d00ae1b9466a8d1d1ac6155c25e849f199203c483a87510eaa20ec40d87290ef6017c82980350b4e332a0b5c0130dca1b8c0b5816e87df004c20186e50dc635dc2128f6b1ad1018e7eb8d468027001c0338c4500261d6c6aa879907de018c389c05700ba1b943718a4d155618ac11285d90c463dac8304063800e004c3ad879907de3554622840300ce01cc0b4802d00ae1b9437180630f861e5468a8aab0c56188c38b8fd5206a02bc389906a8f87004c2018c450856018e698828900c51d6e0038d6d0025018e016834105b20cf41a180570dc634c403e90c71fc20904691824303b209d48064013988a100c003806700e6015c37286e31932018c8748cef015e1cfc41e875b0f061f0c6498cbf1abe35447b58d5b207617648278011002605e4116818f0486091c64b80e1013132fe65f80629927100c0318d5f085e32b2031c4031932019c03980570dca1b8c6498ca9015e1cfc3a0883d105a1f0c3bc80631abe34746a88f6b1ab6414c82785a706be332e79d8d5680c7100c64c807300ae324c65480af0e7a20ec3948007005a357c6898d2d031202d465a8f3b1aae00d403183b708a532d634b868f0b6905ae21c8007005a05ac6964c99836633e2647c4031abd31160038c8f1a0e34e23cac2890311100e00386e50dc610f4201841b084210747e58d1f2229100e21e800700ce1b9437686ef193219cc2018d550f2a195c5564795800e326420187991aaa0fbc0398169005a015c68b8795015e06ec81b904b1a891e5601680570dc61d0441687790f2a34a403e828904820d040ec90148f2b1b8c3728f6b1a7e019c81e4403887a001c37686ef193219cc0338c8f19961e5401686e5080632646548c8f087a001c37686ef0ce6019c03980570dc6354468e8c450cae32d403e85a720d6329412190a48f2b323c21e80070dda1bbc64c867300ce1e54665d0e9188b1b943718d511a5a195c7b58c448f2b10dc3ca86e30dca019c64c843d000e1bb43778673191e3dac65480c3017a01cc02b8d511ab6195c623906b0bb2090c663c23d1a59326621e8c99000e10e468f4c99887a001c64984391931324e01686e50872324c201c1b90805324e6478439000e01cc01680570dc634740b582751a5a077c64986490c8202ec05a864b20d6090c1238245192e34340268096996b195c3e24c998dda1bbc3718cb4991f001c69e4c459ab6176462347c58dca1b8c623862b18890fbe6548ccb1aa9083e84b82791a2d001e033802d0dca1b8c0038281041e106c1f787c51aa2109464780e7018a18bc4b74c8fa0f235a21f7c41b084210746568fca841f001c140802d1a1e083c003828121d2019c0398169005a015c37886e50dc60fbc19e834106860b641798cc70f8a3554647827b015e1d0441687531a96039c1f480c500f225bc0d585d910e633ec0c98c98991f00b46988cf31986039c07880c5219e01e40c98c8e998f01cc02b903f198e09ec0578741105a1d4c2158d4b80ae437466643ef841e001c1408067005a344c3e28d5f1aa2039c1f483ef0189331e21c842b1aed083e0038281005a343c10744038f2a40ac664420f841e001c016828106820bcc16c901b080643a46638cad1aa1083e016820f1416358a1f7d03b1ab5083e03980570806001c140820f015e1cfc41e87c321d2019c37286e31a96317c6968d511ed6)) (q (ReplayFast.packedGroup 6 0x33e469e8059036a055403b80d7196603b40ad8d6109e6070c6b188ad0f8513ce0168cf9000e31c427986f10f064002456c42322311e563a0802d15fa05a400381e11fd231c46ad8d1d19f234f40da84f302aa01dc06b8275196603b40ad8d610f2a40040e18d6319aa1f0e2508d368f2b1bc46b08cf9000e31c43c1c1af01ba01b42b283d51abd1dd637190d48ed7001c6374741805a356c0038c7100f61bc437286e30e8205cc13f8241004a062c0d781551a911d0667c8169094a34b42ec8d5100c6357c6a4800718e2056c2b28d6089e7011403d86f10dca42fa0f0c05900b6330204fc07700b6001c371828500c631d404f841d015e1d04416877903c2084c0ec81df048231aa0f0c2850dc6169c21c8648805b338401690e9000e1bbc37181e118e2356c69e8d2d09e635442ec876b01ca1dd40368045008e010c82c8269191632ac4d94775800e0f54638476b9ab600b48748d2d03c213cc6a885d91a7a001c63886ed0de21b9437786e30ce6357c32b8b81188e05c46a4820f14191d8609c81048e9f078c10343ef8dca1b8c022804320b232ac4df89c307ce26f20f0c00707de31c43b0802d0e9e001c63881e107dd1d8621680e307aa114a0f0c6ed0dde19b4071828121d21b9437686ef056e0acc1ab81e104da010c0368309043a1d6e1d3854c8e9f13cc01645d18aae33f40678c888aaf03640658c9c87df00b4874800718e2356c69680e309e635442ec83ee89e710e46564223835202520f0c309217100b60168ce0831301f4792402d805a356c376835919f206248558d511a7a035c0d98d1d04ea016c62f80730d2e1a3c37686ef0dc619bc2da82230caa16a483884f309da2eec6528fcf0bae17441a281e10d722092111cd511a7a1a5c34786ed0dde19bc2da86550f8906266a48d3d19f2035c68e827500b6001c63886e3031210ec11180e507aa0f6c68681db0aae192c6b280b9017e19242d3820d0eea20ec3c8829d04860914663473f851619222abc43b0366016c37286e30c8a190405f85a70aae412c106849f19921df407887f70eae04ba1edc04700d9088e21d86ed0dde1b8c6b280bf2135062667c81b3000e31c40398d630846088c21783db051606240a781ca87b7001c63880e5085e34f406b805b04ea02bc3a0882d0ef234b41ed8ceb008e08c21edc27500b61b8c32586410b4e414a118c3d500d906360a78300805b00b467040a9800e318c204840719c60f6c674402d831a06c405f80b9000e1a5c34786e300e631c468e805b216600b46548d51215602a46968d7d048200a42da8f390b52357c0678ca4815300b48558d511952063468e90b31ab6001c63881b1016617643a781cb0ec202a41ea823100b6001c6388073192e032c057873f107a1e0c036822d008e092c68640a9831a34746ad802d1aa217643a781cb0ec242ac65490b300b6001c6388073036202cc05c80a9015e1cfc41e8783045a090c3ad8043012d1d6e6af8d5b0de21b8c64b81ab080e064c4f5474f8166071c1f7402d9ab6001c638818d016602fc05c86970dde1b8c0318d5f005a088487182411afa34342cf801b080e01b454183d10b26355a016cd5b00c6357c20e818d017e030437186490b4e3474859805b00e606c401680a919491cf60218ffa8e2f34c467985611a69083e0aa81a8831b33840c6820f0dc601f413f82410036001c37686ef18e2354407180c514161c4c38b90a11a2619b432987c48e2f038c1d2806c8e27039c317c42b0189100e0738cf0841f001c372818d19da34b46388d5b1aa2038c2ec820f0aa60fbe0038c710dca1b8c850822307aa01b4022804320b232ac500420f886e083a118c04300d9063667086e50872154c03182850dca063407180c500f2356c8508d5f1a22325a111cd63198a33e2107cd631a26158467c418d800e31c2054cd5f01b233e204fc00718ca036463a402d9a5a09e468e401389e2354a003c013000e00b4146834105d24274009873d000f1b8c3728f6b002600b437286e3013e01ec0c680252062027c57e80130152001c6aa416f90361d3a003c16f000e129484685d9211d02a600988ad1ad9027e456816f013e02a40098007005a015c3718cd719b6083c03e8fe105120904121833d0682076480c420f800e05bc04f80a9002600b4371871719b20a4419e834106860b64201864b087219120b7c43f0026001c252802d0dca083c874828d067a0d041a182d905e6088c0b782310c5e01ec800818d0f2a063c07580630e2617646aa42238026083c016828d06820ba487483ef044600b4009834100ba434a111c013005a0cf400384a50dc61c5c66c82730452088c66d84390c8a3df415488bc87df004c107802d051a0d04174833d0dda1d6c1ad86e500f600b40c680eb004a40040c78013051a0d0417982d9067a0d0c874805707de1c4c05b841b00ea400c0578c9319791d6e009820f0e7b00b4146834105d2001c66e420f80261a6c347820f0c5e2bf43ca870f9f7243d41a882fc8c5f03440038cd2841f004c01686e50d361a3c371862f04e20cf41a0834305b21c3c03d8afd2002063417e818f004a03ac1a88241041e1c4a387c013005a09c419e800719ae09d48588cda8c5f1c3c0098007094a1cf43178d548e7b1c3c20d8c8f00f600b48008013212622b414880c50f86347a387cc8f0026) (q (ReplayFast.packedGroup 6 0xd0c19b481b9fbe0212409d0851f992036070809682eb08b40ba805e90171bac3dc834a86d70dac1b486a28df7017c7f986fa90130a4419f48078e0a1b82402c7430f7e159a17fc78f0e850bde17b869505fd200e0dd8ff88fff016c65247fd8196417a3fbc1b520651fce7ac84c08fd3047c7a347e780e243823f0ceff1df91f660da90748f0f06d43c3419580e206523e8c27920c9017e02b805e80cb015c032406180ae01822cbc6a70b2d05de03981768417016c105408980e20222116c075045905e60398178810b01c404243ed80ee0fb2109c05b0425083602d820c8423016c108413580b204d2097c059025d04c602c813082670164099412d80b204b21f5c07707d5021e03880868f9f111c780448b8d52122a244c6a90911121e3548486890b1aa424247cd906a20a23e4c8350fcd1e7e41a879e8f8f20d4401473d90861cf23e2c8430f991e36421878c8e2b20b438a47c3905a201a3a6c82d0e991f0641d8d0a8e1b20ec38647bb90761f023dcc7bb0f711eb63dd87ac8ed31eec3b447bf8ffe1ff23dec7ff0fe51ebe3ff87e88f2b1ffc3f0478f8ffe1f423b3c7ff0ecd1e2641188128f07208c3e7477d904620123bcc84f10191dd63d7881c8ee71ebc40547718f5e1f623b7c7af0f7d1d663fb88088eab206c3b84711907a1c423a9c83d0f791d4641e87728dd7212c375474390921baa39ec8410dd51cd641f86ea8e33211c3754717908a1baa346c82b0d19005638c80148e2b1c5400a47118e220052386c70d00291c3e02d8d728df703c402c9010845306cc114462d80fa3dea2fdc07d1ef117e60728f3287ef01fc1fb409b80f2026a04bc079012d0fe603f83f887fb01fc1fe45f58dc617d2120c07d048108e603e8238847701f411d423d80fa08f22fbc07d1e4508fe03e823e8a231b9428845f38dc617e2289c6e50a25145637285148a1f1b94287409580f20252049c0790125026603c80988ba31b8c2fb45578dc617ea28bc6e30be5061e03d8186830b01ec0c2418b80f6062a252c6e50a2d00261f1800888171b047d343fb86da3d5a1f8c0471e91001e0038c7a87df001c63b4363800e31ca1b0c00718d90d1e0038c6a8637001c63242db800e3182115c76f03ad08a603980ef032205da111c5850055083e38586f883c3208c3c7417381a641ba054c6c30db1027e12281f6811709340fb40138aa615542398514801300b434d868f00122bf43874009805a0a0c37886e300120d0419c80c1002605cc7f081ab055219146aa8cb501160784252408b805a0024141834101821b8c19c80131fc20aa43228cb51aaa02a4016828300120d040e490b7013d004e107808b041e129401682830012004a107c02d001242dc3b5820f0446010c01682830682030405c83391f921b8c37d86448447410c6aa420f805a002485b8cdd00121bc401681ab041e42dc1418341038a1dac0e480c106721b943718d2b0bb2355432282a9044626fc11289ac84471a3c34c8cab0452088c0ab84c0845334040c98ca084471b945b782250a7a2bda107c02d0506004e1a081c9216e004a04fc01319b9002604f868f0d36002410782fc83c31b9437181e104461b8c0b883471419088e3718b7c841f1a6c0a482d083c31f143128c42815f1ebc3e440a98c461f1204fc76b00130b64016828300ee1bc437286e306a243cc19e9073017207241158009094a02a487181731fc21dd40d582430036027c8488155195627444e18a01141e27ac19384f109da4154206906681530b64004802d05060d4419e80b301721bc405480af0086055411140af805a0a0c1a8833d01660abc25281c905261bc437286ef0dc61a640d5826d008e42440ad81552196125c65586a513ee27444e18a0113d614741939055081a3cba054c2d9001200b41418351067a07240038f3f01171b943718aaa801308ac016828306a20cf40e480b921e641cc0f080770de2002487181731fc21dd40d582430036027c0aa8fef19561d443a9883b105a1cd43ae808b19a6401c692408b848601dc0578c850152022a057c07701e205e482a83e70117032c045409f800e318c6328f3f18ce318407880390326032c04281790e6a018e41d8758801300b41418351067a072406080b3017243cc83986e3013e002403182790bb208a466b8d271aaa0fbc278864900da0e9c5b74063805a0a0c1a8833d0392345413e8d5500c61c5a004c02d05060d4419e90f320e602e404f822b039201dc16d85d91aaa018c10785d1015e334c6928cfd19120554078842309e2101c6558008841f00b41418351067a1bc4107873c815f030483981e10de206ac2ab81551fde1d5440d874321ee18b405742db99e634d40ad855f1a65027e0038c6918d609e42ec809f18f908ae016828306a20cf40e480c1016643cc83981e1052601dc37286e3198232ec65e8c5d05b6333c1158423055e090c2058cc307f609e45d6822d16e60c9c3c2878906360d2441687f70f661de43e3884304260fc441386b506c20d8c346440b805a43cc1418351067a072465d822b18ba32f414986f10dca05cc0d58c83032627344df89e5064e10342058f2e87f701dc3718cc307f609e40318649199a169c06c8fe3042500b60168d488e8301c4066824d00720212279c015218a1df2016c741005a05a4003879521d233bc7f48c711ab6) (ReplayFast.packedGroup 6 0x5c470447a78172007c0a38d2b02561e9a704c07900f638b4704508d82e201e403d8e291b8a066c70247a7857a1e9c359886f09a2422e17086d10e4a20e283ec3f106b51e9e35982bd065605c418f87210f4d38b6716819b1b99333e05c80bb0682333a83cc7ad063d41963ca88371e1d23ce03f807d0c0a183c83288f2a0eb14dc8334ccf803e02e40a5814720b2222c0918ccea0e714ec27b4ccfa0e201e403d8ccf12a621cc7288e79032637da838c07f00f641be2398514999f333c0b8886f09a23b32667c07f005a02f405c807b1ca238ac2af8013199d41965b788f092a713444a9506189a225627cdc3271f35417e26888e49f371acc15e8f9aa0b301e403d811b034d415636186dca0a70aec16847cd8f9a214a828c0bb01620aca689cd130e2d352e6a58484a09f1b0c26f87070db9381e703819b1b8d39260c881931b59385603c8de99c2a37a40c98e6a9c2b01ec7214def9c2a39240cb8deea09b0a1c0f58218a0970a0481e5049809e025a821ca9114fa0dec53650418c0a18ac39e8851205940fe30282250e6a41fc18e41f183e207cc351503d83c6086281dc5550166115a81cc0e708ad40de0788d08a06b01dc21187c083ef076c0fb5033823e0b5a818c1c1030940b635a86fea05710e41d9501b84fe406a16ec24305b9406e12d901983ca08e280bc6c70b0216d2426c84d105d40562b98596a023101c2008daea01b1a94803cf0f065a4302801c32d05323cba800d02109ed3fee1fb85568f2717643c9478b8eea1e2a7fcc5b1043d3fc686f80849fdf1efc3a14847807e211a7f4c07d051203127f1c53103591d2e1e084830e9601827efc0ed01e2367a3a5c74b02153f760808fb69a6f1c443954d0980b234da0bbc1b902ee34240974fd980aa00aa7ebc5811fab1b243514fcf816e02d43224fcb818602dc10c801b00d93ee632b829e9ef706fc07d81469ac310c46b04f7983820a2419b4f758f7a215c3f887890c46177434086fc8573037c04b42b1857202d41584f699e1e3c4c3804f6785060d027aec4c51d993d663748f4788be3d1a7abc53d215e3d4e2b48f498f7e215a7a3c4c5215e121c79fc7df10a53cce18983569e4f0c4c4554f258e0e3c8e18886e09e031b1438286da9dfb11cc2884d7d81ea06126bbc6230dfd35ce34a8f949adf125434e859c9adb11b424a4d69864e0c826b2c6130df1358e21480e108ad35861b683ae9abf1c1437c4d5b9a96122a6abc6190ced0e6e690841687270e4c00e839a9aab013c6a9c3670729354634f85a29a971e543a14d4990ae1c026a3c52f08da125a66bc60119ad17862ff85e09a8b11b424d4d4184020b5269fc30f05ad34f630f86fc9a7308042cf4d358d960bea699c38b1a6311ac24c4d2f87161272696c7190f12178a1b4c69d0b3e167402a8369072934ae23584969a530afc1694d278d96050417d45e18c461782692c5790a2d348e2bd859c9a431de43e54d1f8d96050426c84c09a3b0e2c7ba44f98a7613e268bc7951a2b20dc3684d138fbe121a688c6ad0da1343e144833c9a1b1c2437c4d0b9066121c34186d09a0f111c30484149a0315f42bd802a99c3149c6704cfd8ef21cd267dc46d0a1d05ee151817a99f343241a54cf583ea33ce09382d484ab0a6412a4cf1861e0d6a677c2a90ced33b60ac81a899d715e42cf4ce983ca08ea671c07700e2338a66bc07700ea335a671c447082933860398071065e074c0ce4cdda1b6336e3f78cd990661b4266bc5730bc50c9615e832499ab0a248544cd386ca0f3c1d64cd1809e0252667ccbb1ca533360de8e1a9997066c0424cc9806a034c1e18060998f15fc28b4cc5819a102401d808899871524239850e998306fc07d8184997f04040c2417581a609e40ef8174997b081c16082d0941f0d9425e8a0e96df18545b74cbb830a3ffc081850e8f2709140ee8792996b07242aa42238b0e088a2d5c5ab0b5e1a8a659c079035932be29986f8995b0dc41b786a299573fc41064ca9809e26fa653c36b072932960618456994310ac1d74c9d8a6606aa64cc46109e9325e05983369927037c1314c9183b641147f8820a991f0afc1674c8b856632263848356990b107c3e04c83838a031263ec02f077a103c0308c7ba1be021a63bc04b012d31d63098c738af21672421c27903be01d402d90572112210a638c285055d31be02180948cd319ac33486f898db0abc635c0c308a5098e026826298d3012c04a4c678c3609b2632c2830392100a131c263012d318e0e48b7c98c3191c3228c5f8afe17ca62ec635018931163ba877e988703cc0a3416b838a05aa5ddc5290dd52eb617a82f10d452e0613a85a90caa18c25bec2911ea52dce21b84bd07652dbe2bc85f295fb1d3439c4af79fee0842507c437075921264248108941b103c0434a0b805e017a500c42b075927de0978ff7042527ae215845293a302d4059833c84cb099437c49cda0fe1cd24e1c303068126fe1b28394937b00a41cb49ad878e3f32456cf5b040d213e02180dd0461212e13a85a90caa3da41064849a04e1d22423c483021521161b283b49087082c16c833682eb091c01781749083421403045518872154241fc42b076920f630b826890771ee43754835852220b621c80c48f2709cc3c9822c9057181c39e4829809a025a413cf5d0b2d208e3a48108903b))))) (q (q (q (ReplayFast.packedGroup 6 0xcc483c4c778dee06ac63b81a8a15715dc2ce4d538b3e167402a8d52a15315e411985f4a0f3184404190758e321e0c20c50618586045c16a47cf8a3614ec27a42ff8a4a0bfc3e7505f8c4215d42ee4eeb870e0e3c0154cb1809e026a62fc07f00fa317a4b9c86320e20c3c77589731bde22c445488b492e7218c83888b11dd625cc454c5bd115125ce77580bb061e02f445a88a90d8625cc44d86490c4a32c2775c86320e20c3c05d80b91dd61b041a088b1116a02f405d807f00fa170c4528b6f115e19143118ed09dd7218c83888b110c63bac2e1908b11493bae1878def116938ae3608def8e0e1b6a6e6c70709ca1b72655ccab00c1218e431888a996302f405c849f0a7a155476e4973817a02ec03f807d0d221b04685495f8a461aa46f749478b3e22e634f82ce90c7218c45c88b491bb180c46e493980fe01ec298851291730c3c38388b891f31b0436d48f38d420b42474cfef0ad123962968938917302ec05c834106ad1a3634687950909221e2948e1490f7186437c4863917201e403d888711ca327445c8887061e218c4728017004221ec091820705ad21ee3d388730a361a9415e807f00fa2dbc435887a91cb4164431886f0a46134435983290d4a38ac436486386521a9403c807b11e6218c827905f11ca148c3a187950356069c298810711f1221e45c83290d4a0c3c2028527110e251c47988e50dd61cd43d387690fd623b40b890db11d2257c03c807b09b225cc6e6495f8a4e130c4718083033e041c0b04947910e149c45c83290d4a0c3c4a3860f0dd61cf43d6883112be3c3c266894f1962254c0b89024996301fc03d847320ea12924afc405061e22e44438cb10d4a149c19489470c1e1cd478886eb0f5a0af4359831f02e21e9c77590af12bd3bae3d380bd017201fc03e84d90aa63d447754d0b8be6155c309864699631a942938329128e183c37587ad057a063c65887a71bde342c18f4def857a21aa658c86b12b1251e359852706521a9403f807900fa01ec46f873d10621b44658894716de25543d3896b02e2250c0418dc499630af4293886a928f063c03c807b20c21e9c68589471b89237e3088cb0910f149c45c83290d4a0c3c03f807d09a2221c46f86b30da220c4417873d1e2217f4302860f12ee390c2e848df89a2149c352807900f623cc478873d19be20c408386d11bde1ac42e388e909ba237a775c5571c87187c37f49738106238a443c52709a20ca435289730e7a20c4787888692e701fc03e8b6f0c0a22ba45cc8b91c8625ca705c4dd098125ce46289731dd62182702ce0b1c0a064c6d54eeb8d662314195852b0d4a134436888310e7a230e84a88c292e71acc26885230da220c432889729c8722e4187807900f61e9c466851b20f23bac05d80b900f605c41a08e42a14b184c2e850798f4e233415e86a50a662184461832b02e2425483c86ea9dd73bac4304e2d9c5a1baa84ac07f00fa42524b9c07900f606ac0d38531020e25cc46650958c1a180c4678b6f11a5423629685211281422e03c807d0c3a4252838c07900fa0aa4850504f80f201ec64e4eeb824e06b24a3c083128d394e45285b9115139463758769033d38ae3088e1599b21c5a706c0bd017201fc03d90710aaa144a685d08b10f5337e29186a509a21d0c38b87951a1532c603f807d0c0a183c8464c6187ce13d24b9c461090d23e6243846111d91e9e03f807b0a5e1e9a46ec573044a0f9c2f147a788da1452202c405017602e482c87a70682007c05c814711ba413c70a888091bb0c547068880880b1e9c82c888b003e02e40a380bb066e23742028e0d06262202202c8f9110225cc20285190a4241c44ba44059266220419582bd00fe01ec65887ad063e05c44ba847318c212944a6885110ae14dc0e9873d0f7e15ac2028e74996301ec42c8c6112ea05c47214c6180fe01ec23984a50a6e3e7a4b9c07900f61aa464a8cdf12ba065c0918cb091f302f405d80b900fe01f426f90550de61bd438290710aa631842e8897311f221cc43e887b0a76188c77548f982e223e24b9c07b1ca2394c2af8e2a91f3249c4b9896f0c46074c73e48dd803e02e40a3886311f2137c70690550dea41c446e88ec9c1b052c70650a18c3609aa84ec605044a0c8c2ef87890f51426e3c485dea12f02ec05882b6a12b08041364cfd99fa177a3d3d0590f4e217a848cc610ba1381e82e86fe90d70ca481f47a790d61e9c05c80bb0682381a847c7190e46197a846c94716de250a845c17112dd414e34f82d49c1338244c2860b11a538262ff860511a9381e70686f5217937a62e188b09baf375c30386011309375e4bb85ff12f521ae82c80bb01720cdc4358dd710c521ae3d385190dee1a9482c888b025601e403e82bd0d6637a4435832705c21e743cf87a50e7a1ed478483490526092413588609bd302e405d83371baf01e4706814b1bd1333e6eb8e0691bb01ec43188dd02e2074c71547a78f4e054c0a684c320b204ac8298ccf1c92218a667c88b0f4e05340a9908d003e02e43d38147098641c4445812b1c1223b23d3c0b9003e051c83890590176333c3d3887306823832724c6b32115383603c908f1baf392470681971bad423e03c807b1c0d1c8639088529c0f381c7154e2d8f5a4092704c6b3057a422a3d3c0b9003e051c6678d2b20b2222c3d3886320be) (ReplayFast.packedGroup 6 0x17245f24c4f989e171c5f54a058c3e19ba4d9ca050c1e26ca616c53b1859481628d85251809480e36485830d4548062218566a3ff171c52c51fd9f162f6222dc45b0da147ee30c90aaa3f31b1c35151f78c0218144d751f38a4e14944f7456389c6125a2acd1f30ac615648fac34b21d23e7a8f9cf0f19f220bc2ad917ea39f149429389e69fcf18ac8e78fe7205944c630d91308c87190c33851f1a39e3f9c8f451ef8c1e1cf28f6c45f186116362c68824a3d718341bf8d4aa3d318ac35a86fca3cf10d433646e189ce1b82861c01b2185479629e86fca3c714a438c51e18c3e474a8efd0ef231d43c68788676a3bb1ebc35b845f0a7a129a8edc6c905f902a626f80a89a971aa46a551d98d96050426051d7887a187c33951d5809a026a8e9c2930ce142ee1b990baa3a31c643c491cea39718048e551c9818602dc8e451cf8aea18ac2ee51cd81ce0aba604c7c716f92c0e581860f0c1a2bb2581cb030c2230228e5c6050c062ba28e4c2af236d471e78f8256a38b020c3a1878f082d278e29185270a4a278a8e1c04d012947064fc852d17f546fe0e9880aa37b0a4c13451bb8c06180460651b9812a09b28dbc429086a19ca8dac481090946ce21483f8a3630db421883f8a35f1adc8345189816a02dc8c451ad8b822ac28d5c17113b946a635b854320d1469e7a48566867f030419f4c2d8a7a30b28d2c5c30b8a2fb28d1c6ad19b146867c08322a2971ac48a5519f84fe09028cec025004e090406183fea33702fc0609188a3330a248cbc1c106794656072806ca32718ac61d519188ea00aa8c7c6b90dfd46361ba83670b39462e0f981e50b3d4626120802907fd336e35684d119b61f3a8c3c7bf0ad946163ca84889d731ad431286fc9cc73adc73185611d712f3626684d517991f3e23087cea30711dc35151819e2242ba8bfcf111f3d122e268848aa2fb454c0b2483b90760d32426c84d0da117962ba862b0bc9440e29e84c503a642bc7a49102a2f7133c2628bdaa2f3074c67cccf91e1d45de312902ca2630aa4898517580aa09ba8b9c4cf09a22f9a8b5c6a722d5306e2658c1aa2e307ac1438240a2df133c26884c517b945b686886fea2d718042b98d2ca2d31ab470a5167851619128a5c4cd1c2944be2628ee6a0f314b483c4f698d723da2086c03f0219447e21a912ea17f035c88f509d80e242fa81dc32921393ee606d8fb89d7f10b481d4b7d8c02452a044c07916f900e601c80888e23016c388480f8c46203a0fbc03303ed28360678a0c82ef03c40bb4ccb806e332a27cc51b09f133366668ebe99c718246714c7d819e31f23f3c02f0fcd0fae20e83ea830f070c0c35115806e445287dc70921f542a630b90a8a02b180480a4dcd862a3732682c1c51a09417e2ff905e9ff30a3c7fc480983922022675c61919d50656064819499cb01cc37186e500ee3dac67251658dca062c01386e31ffe03041ff81c10059349630a8d248207070c08150958c2242528b1c11b1ee942de02190b68c5b17b431645f7850e17da130c5e904c2458c04b801b003a08ec06183f8a2c702d405b823b22c300a41fc515f88760a2c062515d886e12b4669515b888e159a8acc4d709290436241810ca2af078c10d51558af218542cf51539886059a8a8c0e10131453e21d914d8392154a4e5c3270656272a8a3c51d228d2dde2e185bd16ed452e1bf9014a29345248a586090c0e30228a5d149189e183460951498bfe180c3008c0aa28f14ac29489e4a27f171489f51458d961b241d8514394f616f453a514194e644fe2e48ab69fe30dfc1be8a6a8a1300bc7f84103820614225bec0dd16f931be06e8c6ea27b0794103513b88da144289cc1c31af944de351836b226b160c015513386ca2802898c7090ce50fae1af840107d544be2f783f89fe303247f8805e8707040c2868fb6808301041dd8593070544b638283130db5190e157861b056d190632080c30c8544ae1408218a23f066c88f51298a3a118424251278dfa3c4c3684fef9fde15b20c3c50b030d44963288484a24711f43514163820e058a890cd470729447e1268084a2330a64196834e9a2b129c3d78d14a22b066c88a471180ea077c38851158196021a085c0370196042a044c24d0111444e1128f08a21f1ac4368510d81a609d43e08d090e52000c02f510b83be1ffa831c27920c50d8e30d86f8801300241b151098aee167a3fec0730ff9042e0cd810aa20f1ab437e471d8a661c7281bc1b9206d2bf629786f88217021c57e810aa20b184c1fc51038a4615a27c8cf910915440630c859ca1ff00d403090fd87061d4c39550fb85520d6a87cc51b20d10c2e362830b1bdd43de22f8484a1eb446c14e50f39f3e43be1a490e98f722162872c5310df1438e30e82011aa20b3a870c61d0b49437613a87fea1ab14c40d749fd899a27f2869c1db04fa0832420c8410fa9433e00e802300523c3424c50cb9ebe0eba863c439075d34161468d04a18b02dc05a8648a1830d9c1fb50bf84ee033482b45098a123eda85ecfb5042d42ee1ba86a28ceb142c7a046718ce21bcc33a50b781ba01b285ac4350bd60dd41fc47f18f121fc2859c169063d42c623590ad8d961a8a41fc83f07c13dd61828fac901f17fc29d8f750d0e1a0c40785dc9eeb14ec2ff8f750f9d120634384810b2d3d1e2918f46a0f3)) (q (ReplayFast.packedGroup 6 0x10dc1d74c75857231d2654d2a5009a488465482b923f6203404b80df218a19c2952c2b90c324a2e2d1869f249148866918ca9057218642bc85a3009a48849025277864e0d2a910c097016e0fda902c5790c3234942f981e525ad348e15c86191a4547b61939024a26f0afc8564f1586524092654cca90d3e08049244c218a623082654c61905724a2a610c47b03022e9c5d7d22f0a292e9e29892950a220fe40c08f5e96eb49dc8f68c20969705fc2884aff964a1344597467d8cee4b1c337448d94f6110c54542b985721864884804f00f22bfc33e8243259e0ae42bb86192212013c03c84c325ca14cc1c48491091a412405980b701be19c433b861f0c661bb490981a902d244dc01592d103021a8c7ea86ab0d8e3c549028b4b174e40045d74b4b96ea0ca437f922110a208943d28b4a8cfb0ae430c9109009e01e433e8aff99520e240fe92a495933cb496892e08cfb0ae42bb86192212013c03c84c325ca14cc1c48491091a4ba49679049016602dc06f86710cee187c31986ed242606a40b4913700564b440c086a31faa1aac78a8ad9159e2c3c57f920515920c9c33e5137804a079c7db9137257e4aca974d2e905714bae36492c50d454ba630c92e784024422972c2b909d21b1c2bb8d55009e01e48b18339005a0d9425592e3a5a21a8a970c11305a12d2e8128b4aa5bf1aa482052dd86ca4b4296cc619047e4b5c69252b388da4a525abc4d516ad0ae602792b305724b6296dc6cb23054b6695992cf00f2186433886770dea4b646aa8367086a42d4860859f024e3cb40c081a8a5b3186495992cf0ce2013c03c92d503fa166496b90c5012d4b5e2f9863704714b562cf869f0af615f416a92d3822600aa56ec4d115b94b4616082c3005545a63529168a58b0b1496252cf809e2032966cae3099e2bd2965c1c702c94b262399294a57f153423692bea58f10bc22952c5858e00aa961c42d08a54ace10092b2851f0a3c10c52c18d5a3c5295fc54d0a6214540bf8555087610b433851278d5a449a886c05b22194af629284430ad94aee29e8c30a5674acc1c48f8b07614ae6193870121a20c8295bc389023a4ad2910d22116e94ad683082d5058200aa959c04f0c320e542bd859ea563049c16b52af82fe06a2956c17d034d4aae3658477058e1a8a954c20119d54a9e29d8a36a54b14cc786802b022a125a951c20104dd3ec63658fb0a543046c16b5221864e45b4190516fa4422cea5d0d16f171e133c5d0516f89a245ba94fc31305ad4a6629d8bae96eb4a645ba529d81ee03e4351527b8d5a49ea94dcfb7034d4a668008b70a52f450c53c52958a62143a69cc5790c2e34e2949cd5f0a620fda946c44325194a4623d8510910f1a942648886a51f11245f08bc4a51b0de42678ef0a51708042d1528988f20fe2943c6c70b694a163498494992f02d464b528386ca0ec2940c5b90b8e482c53a527f8b8e170c53c527d87ce2ffa1bec37f06f948e691c8734a4f71adc35c8b40a4f343a437f50018d6e150c23390010df90df61be8bcaa4ef11842338c1e9e3b14cc24b47f18fe23c7260cc4cd1831452e352914a8cfb14ec35c8f9f10a241a43f6867d1e3149d638492739efa0d6a90ac51f242949c636386a3226b160489a526fa40600aa936c46b1a56126c26b8055072e00a410347dd8fba12a289bc6c7226d49ae34584f6909b1ab442651a3a15e468c4294cdd899a3372934c4d71a55208e3868822a4cf1e343d9526588ea3f5a810c5230a7641cc8108f9e98131a9c604525f860e497a8efc62323bd498e35b84670a8640043804fa789ce3e9a7a9cf530e01498638288218d8a208292fc12705a1497626d86dea4b70ddc2cb5259823a139424b4b0b8c562c2a84dc7190ae6426a92bc4330a9d49563f885dca4a700a423e4c0998121c5a8e5c7e30e692c0e8e58b02a4a332b41da524f820e130c243524d8e8a1302925c0b70aa9492608d82d49e2b3c543684cdd8d623372923c4751e5949160608456a11f0a64196908ea4870a6452f5241861e22aa91fc4750d4548f62b38449182d48ee1838faca4731fac27b5129824a081416a4f9386f2110c2678f93225148de2738f249d7314f475c45cd8eb2173291aceeb0b3948ce18686dea4630e3c2d04b678e7a2d9a917c43307f13dbe1bc8f6ea45b05a40d4423b83ca08ea915c5770b41489e30c91089eef18642d24bf98a46489a579cf770da12b9657286110c062bca572cbf90c0a2b92914c01b00520e52913c5250a362fca7eac5771fa948961f38cdaa0e711848395223952617045364b398d661abc59c5221899e2cba8b7c4d517092f368b78bcd2441122e291848aa443307c2658bd4a43f10cc909521d8aea18842ef4e158d4a3852772c3e7241d39ee06f82b29cef39dc77285651cf539de2af855d1ced486e2b08ec4a43339e477185611dcd32ce03d8cb2963f1b4435986b1163d485e06180b7056508ee13f823aa42b1cd43f58f1ca4270d9c1fc480f87ce203a576caed0c0618142ff8aee97c3111c2218be0961f2c3c301860515e12c3e58786111829484629e84cd234e441a907c4431ded4836299811d09c61272877d0ef0dfd482e2da920988720eb2903c6230bba1a0437f4c1389ce3d32586c3750b392bb65768c130c222c32576c6090c162bb23f7c4a70f921fba627cc4f0b86) (q (ReplayFast.packedGroup 6 0x66c6ea50fd806a0d7c20490fd27730324030505d8516090233cc5ff0cf21e242ee92070cf6417233cc8550e3219e437f53b788560eca393c7271e114ed6354852b0e794ece50093b1803a01b26eacdd503223712714c1971c514ebe9d68ab7158616dc55e53ada75a2ad42de8ab0a75b16e42e18aba915322a445853ab859a0d6a9d4c02f010903c6078812ea74f07c411c53a5886643029d1c1f10bf5446e88d829aa7430f34899539f8166030422a539d81fe051a909c42924251dbe00c876e9fa701d40398dc09f7309dc7e98fb88edf009c1cb473b8ede1cea90cc61d0b39276e29d89da9cef39dc90c428783d60a1c10b539b88620db41da53998e9e4e5e15f830300a20b429cac5a921a61dfc3b985caa7270a143cb8f42a43f0dd428a8511243e16829c8c4270842159a9abc61526ad0b8e02c805b05c54e3e3798268a71b186c134538b82820592225c41d08954976361925ca7131a5434f86db0de6167a8d1c4cd23454e1e968802b021e0b42370c3130e0a1b82985c305057e4c2c9b653858246138c24c43758d3a144428a8375245d1f363e68700a7071b942988d5ea7030cbc1a5537f8d421a54260525f857e497a9bec57f0b6946de8db86350a2d4dee1fa850ea6f30c0c7d6537786561cf29bac303191d4dce15493718e120d629b7c05524e94db61828d22a6d71fe442885670ca61bf284dc6a721354d1e26493471a214da62788e2ea6cf182454353658bfe180c54447218d721c847cf536398a2183460a536180fa01e41338884a01300c4077819101a205e480480608083100402042b9837a128415c535f80fa0a1c062535d879a283a9adc0ef036605e20f9c23d047207cc28b474b80621d2a9acc1b9025d459e2f79166a6af15e42fa513b8a5e44ea9aac0d300c14d4e3978060a6a343a493b50b3857a42ca234c0ed08d212a28adc52522b5436e0b890da8ac714cc08e8562a69f138c6a3508781a2075c8438060a69b0e2c880445b8a46134422d534589c64d1269bcd3700c14d2e15e82dea693186c38482a90cdd4d1e418865121ed4d161c58d6ca68718649a0c38b21554cfe0f88240a67b16c414750bf806e42fa7dcc2771f714bee30992faa4b314cc92c40898392022201cc0cd0071332e0658cca99c71494671521b8a62486a0fdc61d03f535b62978d6c8e37016438d480380e6200a99dc1b505714ce61de803500c14cde3bd872f00be0014106503780e640da99ac63307f14cce0238fa4a3df1a9c8f74f498ace3d243804f8d82d23e327b7c5291edd4cc60298394a65f074c2938568a1e343c4336532da65a316c3048c14a65b17fc3018c16854309bc13682a104814cae29d8f9ea65302fc0608644a64f051417e5325a58a4b6a991c6930d2a041206ec0dd012d4c862bd83890b3945be298916ea63f069c7bd815ca6271a7c34882faa0134024395524783920cf28b7d2950a2a330c0e180c498db491c8b7414b829631b41009312a56f0e4495b531d8a4a452a98dc46d08e23eda98ccd0f038206aa0fdc57d03f6167a98bc6330c76090295dc53b25754c5683b802ca6271864136859f231615e498753118afa4ba291fc6cb247d4c3e136826f05460902986c53d10092b261028ac8a617078c7d85309a3f61864983d109260b01544df53038c3244248fd805507520e527ebc2bf1fad0d1e31b90930ce50b6e1b0834705b54c062388f2ca5ff0e2497ec46f09354bee31985f4a5f31a1438052f78c2218145cb51838d8e460a97ac5230a4a2fea979c611088614947f74c6d8236052c63681aea4eb01fc93a52f18dca4b1485652efa0de144c976c42d0aa94a6e291856c835b046c0d65291a50e0fea90dc181252142b623990aca18b4a1c1d64fc181863f02849c27f050a17d27eed01b0be93db66a98d2499d709fc11c4c6d8c3231b47ee8ceb040a14cc37a8f6d137e47ea7eecceb0a664bb2675cc6d0dea18648848ceb1edb19f4862866e9ccf13449114c71a436399a636c5312126052c7fe8c6d1156046c161929a98db424c7fe8fdd0a6214cc9778c6d0dea052c30c82cd034e3edc7b691fb18e219b27fec0bf1ff93f760a5909325e20abc0598fdca5e3052c05f8fdd823614c40d38fdd05a94bbe9768cea98db039c6364c71a18a31c2974c6190b3d3f0605b82ae868f3f847e08247068d283601d8a0ca1271c240a586191ace4ba437c8709212544760f2823ea12706ac0d790932239094e1128252a5d314c4384814b25d14bb630c85791aa64812974d24102360c3c16181a706ae49f60e08fb6986330c493e8c36a4eb0d9c0154d67861e4a825abc4d116ad270e097800b0f810ae6076812e82970ae4384814b0c3214cc09386f90d3644a416a8201012e203406f867682970ae40a58201009a270a6aac69b2481270e3848079012e02d405980b701be49d44e1835882970ae40a581a51a7d0cee1448240829718648848709216e1be434b876b0b4635540d4814b02b20cea6aacd55005a3db46b352e58bb208b2970c029004a1b947db8d6701824b1e681802ca57f0dcc1fb52b38a66049c24d869d08de11c479685a2a48f135457f5137a26e4b6c923528b838e057a277c7a5191a13bc18f4d2382823ec469a8ca9851a086263ac1a102cd0ae669182b90c3232a463a928b009a07f403c8c2100554a961488648a443) (ReplayFast.packedGroup 6 0x3a7a46ac95b129624c448d88f7130a23542948327057a40fa4a1c0b10176422c15a93f100f201f418291631286252c43e93fb11aa020c6ee4943860a01f4447889b1bd20a6444582251d39226e9f888ae912f0c6484593f115da004c4b98d3d26ea458c08384f5113622a444b89398d4a117c2648d130a562602454c8fd10ce0ca443044f5857e1b942398fd526150c6600b802112aa24e418c82ff92e60bfc9ff43198a5222a44a180130d4a01fc03d84f506321c5c39e87f909a225ec2988dff0a6e129422e84731a9633641bf86b112c137fe9978567088e21f24bdc52900fe01ec28985150a6e11742b38d4b088e0dfc4bd431989ea0c9c18c48878d62221a6fec60d0c0625da6fdc07900f63f8a4a7c4d1099a253a4abc07d12b238a44ab448788be13242434de9a11622126ebc8d527f626244a549558026256c2e18954915322a40094d6b9e1e3dfc7844d3da6f225ca685d071111d32761128d2c98cf01f471488c2931301fc03c807d00f6020c6f18dc107ce05c448b48fd865e0cc419588fd05fe22f2472d08d10e6147c436486f90de14ac472486f90de2606294886c92fb22bc9f888a4928717f462f8dd69273004c4a585c3128524de1c591589267149428d894091bf01e403e8c669187394c00945df91be230a27ac0131256170c4984319802624442e1891a85ff41c48458199914a37a4009d413017a02e403f807900f6004c3d389750a36253418c85331102177c4c3860307ce0bfc4b3854f0a723c0c6b58dfd1cae1ef40cc874285ff13d4a0985df130e0bfc1e68013123b11ac9c245df802613d427183190dee1e9c05e80b900fe008c03e8c5f0be6154c1da8d1f080a3d4217fc01309ea138ca0983190a66220437a86f7129a1e9c4ba851b00fe01e403d860307ce177c48e8377071625f435385731266177430f866d1312111c17f8e55033237ea499c60300f201f440888150f8e1e3c80a841703ea020c13688d6923b1e9c4ba80bd017201fc03c8d3112ce153c29c8eef1dee103c6fe45df8246004a27ad41300260c6429988810dee25343d38975017a02c403f8079004601ec49b83af075a114c2218c5f09b2261c1f38e551dea37ec1df81971dda124c70b4319a826253400987a712ea02f403f80790046005c03d831909ea24dc1d6844308d613647c5849511020e5c9f8898707ce39546fd81931cfd13d6a0980130f4e25d429d941300260c644a685df0f4e25d428d80bd017201e403d855309ea2624a0784471bfe39646b88f8f0326327444044f58f4e25d405e802309ea25f41c591fb22b20ed22efc079024624740d7832b110113d630686a700fe01f439e873510a21fac27a89871c52184c4c085d10d6a34f227ad3bb23d2259c1d38980863302c44f583cd07a6048c24e431787ce180c92a84f48027504c4ae85230d5202f405c807f00fa01ec18b86e327e225f418c85370026154c37b853118be1744440894d1302187c30686b50dfa24749bb8850863302f4011801f002e008418c85df12661a442bf90cb076a382c0a0840492670c644ba853b27e225f44ae80bd0162008c00b807d1a164bec4c48457129a0e64223837f1de5177e011801f0d3a11f468584ab074e3aba18cc07f00fa01ec70684a50dee1a742f94317a82601fc03d8319062e14dc29e93f8862f504c4c383191c1a253430185311102257429186a900fe01ec18b845d08be12944b384ad1d5e0e9c4c091e910a21cf4197940312650c5e4ae85230d5202f405c894d0c0624e42aa84ad1d5e0e9c4c086b50aea18ac8f488511fca323439e85df062e2472757c94d12ba02c40118017126e0e544f5928c9273148c354807f00f6129449c84731102259c48e84c50d6e0cac8e584a68633261c4ae86a9017a02e403f807b12ea154c29d8461129a0f9c72b891d00fe01f479583e706323abaa09c0bd0046007c00b80212826432c1da941586264972a09c0bd00461b04a0a83ad09be504aa0ac4e70d82504e18986dea823185c62f540f8c0e17fc4be93f1130d400e3059002a81b01e403e90a0a817089448e54098176501e05c833c9077149c19581d310755016486822512dd500e91b88b4a803368c2c98daea7ff081c9ba4d0b817a02ec03f807d1a154ff60118017072d4d864579361044a222a9fdc8d5130a089448d53f992ce4fde23984a4a4b71a54167468788ba1a1c92d93bea7eb186c6af53f38c0614b439e49c98a4e27224f9c5270a4627ca9f8c07d00fe2dba9f7c26d27db037c04a53eb8bfe385293cd27924ed437e19885270e79065686f8194a7d341c443153e7a0da44529f2c72900bd4f8e06a9338a2e745cc61253e1a2e62f3a9efc44f0ced4f7631d866e9f73036c7dc53db8d720cac70351bd864e3c241a4822123794f66047826ea7af0c9c79753d587c6331a9e9c4ad07f50ffe1b9850707fd4a7694e802aa27344e42874eed8b9e0f9c1fe8eec937b006c4de53d18096026a973c61d25cd4f3e30e859ea64b4c9401553cd88e64afa88dd11b20892bf63728afca79714ec88347dd8d6e1f7438053c988be1adc857853d098a1f729e3c19b006e032c04286112229037602180dca78b4b1c1b3802c9a3f11ac68f53c380a612529e0c2bd06394eee2338c609c5315fc97d4dd5a77638a46ea53bf8a66126a8acc46b22b14ef63198cc6a777)))) (q (q (ReplayFast.packedGroup 6 0x36ac174c2e91b59258e1ea93b11e7125866d19401272904ce57b8132906b004c2d488351b711fde005800d13ed07be6dc80c3016a10842128db31b620e9c8d88e2908b107b606380e31afe039c6d98da10fee369405a8219018e038c6bf80e71b6636843fb8da503da07bc01480b719020ed44478958903b0b641a18c968fef01d413c8c910fee0b6420f84211b5636b46db8db910130d44404424584e6091440e911a92b70a4c21e806b01d108be2108db2815f040c21b81c91fd232040578db107f6142c8c484bb1f6e17c47c140af886e07247f480c70512016403b841d045e02bc2b28db522ba12b46d79011075a0d7c1f680290b9e09024acc5651b691dee24f80e507aa10ac04f85a912ad027e3bb877b0ea23d8409780031fbe36b403d83db03823fa46d180c51b4e0a0c04f8da892af434c1ed8da292ab003c10649539b5231946d647d38faa1f4c5de89c29297038c062494382a636aa4a0c27504f236a45328da6927310bc2aa493382ce24c61758dac92570db479a492786d63f6248dc65d0895245e0f181ed05a9244e6d38da31b52099c1228a20921b320400d802903de07b448680e5122336d46d985651b4124361eb888f075a242605b806c920f035403042ed85da36aa481d0c300d923f67e28da28f1709ec116878b0c6123de1748daa91e30f447df48ed80ea442a474cda71ef2367a472cdb511c7056c6d548dd81ae06dc46648d581ca234e0098c628a0314046d390630efe1dd431885cf0bb236c4468c50b1ed5140621b81c919020a247f481031b4206d46ce84bd1fb633047bd850105ea225c9d348cd8caa16a413a88cd00ea00346d3884b041a0a24121877f047a1dd42e78630919b09d402d87ff20d607640ef82430bf6369a3bcc5a9119a1de2467c4310caa16a413a8fe91b4e418c3bf87750c62173c8d848cd8002003465548c980ee107480948c58e523f32461c2911b5922f6622820c915f36840d981b71b3e36dc25e8f7a9153053c6d541dd8026194c32a8db31b520a0c389409f83ba027a44dc5250c220cb483a4897811e06ba449cdd51c09223e25984ab0d4521f606881d690ef2b4c2688ad890e7107c684486fa58a34d2436c5311695219e4338e17081236ca433c40f080236c2420c0d51082112a430c01d075d217e02a839888971004225477984fa404a393c63326f9175630990930c6e19ba27fc32f064e26ea276d0d714890cde3068ada86330cb419789aa84a7354c1c9419989fe4e9200bc52b0a5a2fda009c88b03320c64009801704a60ca42c480bb017201fc03e807b12fa1814112833d1d5238d427684f120cd0c666f480168333066400b93f104a6004c352907110c634f48b1812311520c644698861117a231450c817108c2180c90a4319833241c400b886322c634f4091886f11520c6412980130d4a175430283371226219c8fd890306ee0f9c8e245d5833241c400b886322c634f4091886f1152041c18c93f104a6004c352895712fe11848fd85df0e860ddc8c24337844a0664838886322c60c24129807f00fa01ec7528e3307ce05c44364319802e004c0cc833720e20c64442858912fa094c44983e70c0615d443986a5193a222a19bc017111e0cdc1968de8866f004c00b858912fa094c44983e70c0621cc35291d085ff11ac8fc41ad879a167200bc01705fe223a00bc2530332004c0d688730b720cdc39386a5017602c400b807d00420d0c4618885040e0abc714832d115e1cd483f877911164d842ea832122c605c442f487389d624ca393c07d0c02183c4698e2911a1175646e82251e12238a19bc3370332186c12984eb00f201f41358293126606b4009807d0332230c71488af0c02222c19384ef8d4a3cba19bcd0b033106b60cc825309d6004c352807900fa01ec4618e2912ee0bfc495833711e21acc2778519035a2392277c911057a0c9c81f88cf281a0a4c79783490e4e43cc2ea84ef0f650cde48884eb060a0afc8b1887711ca05c419b42ff802e008417f4337817602e419e8d2724c625820ccc19904a64fc484583371bae416443e433784a6004c9f8908b1c12224c28f86a5066e1cd43bc889b017602c444582b310e60894442487384a60f9c03f807d1e4219547504337a1160c6682c88a884a7094c3d3889e84a701e403e831904a6422c30d8d0b281a09b444988c3052607d471488971bfa0cdc47e8327121a219c2988872912f14644378873823632ca19bc07d118638a400986a50e2e1f1c9eb8907122e2df44884253816202ec12980130bbe21cc45482af066d21ce352811b22c637ec4768933119a254c803892689eb0c1469443378632094c03c807d066e13d437a8e0d128223344399405124e020c0e98dd289eb217c18c825310de177c0098885066e13d40e9888e89eb13d421e8d570cee19c437b861f112e25bca02909b12d5225e352807f00f6144c8378537129e23a227ac6a50e7a1fe403f807b0ad63fbc29b894f27ee254a19bd3f118cd094e18c830f0e120d6c4b99163115221bc9ba81f51a7a041c2ef8013002e00841498207066e225c12988cd118a13d449c88c8912f458c483890d09ea24e44844337a7e2458c4b7895909ea24e44b1425380261a941294319913e004c35280bb017202c418c93f12116225c15a8943066e235444d888b111e2214112807d0532) (ReplayFast.packedGroup 6 0x3ac0978d091ec200049a9413181fe367415380eb083610dc218842b1b6e36c46d981bd00ee06c4684842b1b6606c407f8d9d00b2106c21b8db7037a0a9c2188db100ee1f043948027093e12841d88db5079e0f5c6d793391afd04b609684371b6e03fc6ce841b037a10ac6d981b101d60a9c2188db100ee1c6a096c019025a084c6d98131232a35fa098c21b1b52009c09683ad08ee127c1d780ff1b3a03ac09884ad1b6e06f409a8f611192169c07f8d9d054e320499b8da5106a16c40808db91b3e109c81b4131843636a44648027025a0eb46da81311ec21cbc1e58fcc8437084c6d98027025a0ebc1d6801f013e0a7407387130e8e1cb40f74213804e04b41d785a7075a0a9c0d887591b6e12b46da80ad1afe1dcc09883c71b521d5c7b0821b1fd61cbc6d28061000a084a3b9c027025a0eb43ac8db7095a36d40988f61078e1cbc3b947598362009c09683af0b4e0eb423b849f01fe367415380eb190206f420f908100e61fdc6cf8da5020220d2096c3b7025a3d8439787751afe1d646d2821b1b521dce4648fcc8bd70f348518dae87ff03fc0128c810842107c6dc8db71ff217ac16388d107fe041210dc025013e0a74140821a8eb31dd46bf812d1ec21cbc3ab8feb076e0a9c3b987591b52028c14e477587aa0f5c4884759876e0a9c3ac80608ee74d543acc005041504b607f8d9d025a12de0da8da085d71dd46dc413181fe3674075849f026104b607f8d9d01d604b214ec1bb01fe367415380eb003e027c06287131296031c6d98d7f1b4206d4096871b1ec20004397877284370fa46dc85b1043103fe17580ff118636e207fc2eb01fe36a40ddc2831b5903fe17580c301fe03f40138025190206ec6d28835076a051410d41bb83760bac153829d1b6e109c2d488c911da369c1448dac85bb0f2c6da429d91920a9c0138019004a23142108425096e36cc6d885a7097a28049ae892b076e36bc6bf865519922584398871f0eb20a7416e85ca918b0bac6d680c3016a22ba0ddc2eb018602d407d8d9f003e02ac0dd8db71b5a318c6dc88af813e1dd2175cdad013e0d041758daa896f03f407d8427084a36dc6d884b7273520d62d685b30d4517ae01380251ff216c42f582c725b625fa153c2a704e2009410b896b054f369413a8da9013e007c13888351b5a031413c8da7004a17ec1538d0e906b36943bf8db304fa36e421d8db70fff15846d0477f84fa36e404f842f12811dee49888ae81ab16a406a47778d9208542da43e9884210946d983e91b611dce1e4806083b310e404f82850026252a020c27503b608343bb875303b210e425693d322ba0eb46d88daf06ba01023a3c28521310ba60688060846309ec97240ad815a238c48840af92b23682056c0ad01ca4ec2056c4371b4248841d684ad1b6a02b46d28565015e36ca099c09f04e209dc09940af8026027c0728fbd07b64d7c65c922b2802244a056c0ad046236cc21b8da1013e004c057827104ea04ce4a58da8815f48842d38437075a127c25e8d9d036a36b40d888ed206e369c0578d9e815b08c46d98da1086e0eb425e8d9d036a127c91085a7013e02b42108db91b5a0a443a38132846310dc1d684bd046236e446a8dac846336846ce81b50ef5027e04f8db31b4236b40e481d98ac236da0d8c0d91b41027e04f8da903b235fc1748da501661dcc0d883d5273e255c3338db8836307646bf80b303620074118477383b235fc472877f0ffe07646bf80b31f7a01b43b9801d03611dce0ec8d7f013e36a43ff83f10ee636bca0083bf0b96192c9cf47ff83b20f546bf409f83b235fc1ea809e8363169c79c409f85d2369413a81d91afe06c406080b31f7a01b41ed8daf280200746d181db273e3ddc53983bf1b6a3cd40a88f39093e36742d3809f041907660ec80d11b411de67f98fcc83b323143bc8db100ee0ba46d2897b1b6e07640d888351b722604851904500be36bc6d180051e76169c3ff90dd130b09e46d4901b1b4d26061748da500b606c406080b30e5240d413a8da9119f199c22c48c592f636dc1db83d31b6a3f3439490271b5a07140e08d9d1b3e12847ef93588ef30ba46d281d90362445c1db83cd1b5e00d43bc8db9118a09e46d385ef236123161748da500b606c47e8807314c91de613e877888ab15fc2f785b483b3030405988cf1b7225ec6db84231b620db40ec83b71ac24cd422a41d9919e36e405181d91189233e21389f683b3402c81380ad05d2369446785a720c608346d381d9001e26046ce8dad039236846db87d90846127c2508db107f60f4c6da4981817e071c6db84231b6217bc12048cfa04e36b40e281c1039236846ce8fdf1b6e1f64211849f273636c2464c0d71b410bb613b88c885d30ba4176898085d30ba46ce88cf1b410ba647182e8919f35fc4c28033119e368a4c2c0d1130a1bec532cd9f038236b2174c98105d205824fbc97b1b6d270e2138421084a36dc6d98db107a64f4a4c2c2d9130302fc48b8216919f02fc7ba8fc49193195414f483580ae09f42d487ff0f8200149f24775802603147f48271051a0a0c6d38da51b52077c41a820d0efe1dd45c085d9119e36c206ac27d086e10ac2188db71b6636c41e480d50a8223224bfc439076907b613d8db904e636a42d881ec92fb07140a3497b839236b24bbc8091b5925be1438da692d7)) (q (ReplayFast.packedGroup 6 0x31c0208d7f05b225ac7fa8da4800b36e40968db6800304c46ce84b71b5a00046d280050262367405680c7008235fc02b8fd1000600cc38d8da305b203fa002c0ad00ca027c03a807700e6369c6d88d9f03d640c42fd8fb70a0a225a000c1311b3a02b406380411afe015c63f820b1b5208441a180010e521cbc39887550e3e368414d829f036a21f430587c10a4e0cc40398e50800302b406380411afe017c1068001000908466d680ad016a027c19e420d826212dc6ce4005841636a40988d9d015a031c05b80411afe015c3e090571fa244343949089000a127c7e6820d076e189a105cdad0262367405680c7008235fc6d081b51fea36ac16c8351041601d403988e8841704c46ce80ad1b4206d40738db3018e02dc0208d7f00ae1f047e88729000600d44d68d091b5e36d424f8cd283df02d410b41d9808235fc01a80ad018e010402f8d7e8267078c4934131826212f46db84b51b6a157c6d041319286019404f8147008224ca057c4cd09a22e6a056c285015a10dc0ec8db6815b0a140568d9d1b5a07bc04f8212815b0a740998db303de02b40988da504ea01046bf8065013e051c16c82a70e52402c387820b0422369c00285a700fa4e6c42280c51b6236bc14580af1b710a9e14e81331b6601046bf80ad11924f8c7e68daf076e420a14ecdad050a07bc04f829d1b3a084e0dc81bd1b3e36dc03d8212853b04cc6d984b5097a36d42ae8db6850b0a146d3809f053a3fa46d6429d808235fc02b80ad119204c46d28275086236c421b8db7206a1e440998db3087236e432b829f06860a146d3809f1a1e36b2142c1331b6607bc05681311b4a09d40208d7f1192015c04f807511da415c2d3908527c636bc1b28285218e0ebc6dc80c31f720d0c4218dac850b01046bf80ad076e0a72099c285085604ca142cdb91b5a10ac45781ef815a04c46d280411afe232404f841b1b5a3fa46d382851b660a9c0f78db91e7636bc01a805f0e52402c2d49062850b0a146db8dad084210746dc8db100fe318a0f7c09f054e36e42128db12046106c05681311b4a23240208d7f1b5a3fa46d385a703de418c1fd900b0e5217aa153c2851b6e234c6d642859b5a027c20f8427084636cc6dc8db10522408a0eec225148904c60ee80c3026107760ee8db3013e10ac00980c483b307646d541dd815a0a4c04f8013018a0a9c0208d7f079202b432e843d052616c41d2867114f102b60568da883b31dec0de8d9c83770a1c85c826c815f10f41de886710820d7c48386210e521eec1f640ad815a36e4009809f03b2369405781bb01890766009809f197210dc6db82810026027c38987ff1b6503567da8218815f010406a8d7e815b004c04f8285105901060568db903ba01040578da5121a0a3a057c0ad1b7207646d481dd01ca36cc32e82dd1b4602bc3eb871f1b5a1f5484488c904ea076c14f881d04150b7602080ad1b7207646d481dd01ca36cc05a88c90872368481e8da500b609d405788a91b3a06d40358d61076636c424f841d0fa502be02080ad1b7207646d481dd01ca36cc32e88c9087202bc03583ae815f0d941b68daf1b620eec2254041815e369c0568db903b236a42d88da50b5e169c0ee80e51b66004c6d080651902256c6d582dd1b4601044ac42dd808e079401582c9195902be0568db903b236a42d88da504ea169c0ee88c91b4222a46ce81b5015e23b20eec0ad1b7210e4099c013013e230c06240ad815a16a46d285a7026602d44868218826702b42d381331b6616a46d28da103ba0f5c4ac41dd80da3f2c430413381ca258a07fcfc71b5902b60568da1086e36dc21585611b6502b60568da5122e03fa056c0ad1b6e36b421380131b42027c46e8da90506252a056c0130266368404f80ad015606cc6d68d9f03ba1402056c2dd1b5223246d688cd084236cc1ea80ac85bb004c04f81bb12950a9e6d4865d119210e42188db91b6208640f181eb1b461e4c6d3429d9192204a117c5790b45028e14080a28263027c00981310189086e0db9034826b04d41e98450826b04ac0af412d8026027c0968285080504b66d48dad1b4235fc0968da5013e230c47b8340825b230c04f878705b20d046d640ff9b5a0a34051c8f7042d019607f8d9d096e04d46d282a7014601942d38dad043604b416c809f0681086e14182891b52369c46488ec826b04b416c80250262085a051cdad014635fc20d8065004e007c04f80af018a3fa414881ef1b723cd411740af80d603940568db3083e36da051c0af014602ac20d80650b4e03fc6ce82a701d6009c7e683b7075a127c0978f61266e36942d88db913860b72057c05d083604b416c8729201604d46d9841d0842107c6d88db91b6e0ffc6d280af1b5a36ac40480e8826b009c20d80eb015603fc6ce8729204e04bc24f83ad013e0f4c6da84a10aaa36da098c28d1b5902be03285a7013e418c6d68fe91b4d019607f8d9d01d6009c09883b5075e127c0578db307aa35fc03280ab014604bc7f985ea80cb009c09883af015e36cc1ea8d7f079a36bc01a80ff076e0ed424f8d9d01d604d46db81bd025e3d843978064826b02bc6d9801f12a6009c09883af015e36cc1ea8d7f01fe367446484b70269084e63182ea83631de409740af804e04c41da87ff1b6e12b40574135804e04c41d783b7076a127c07f8d9d054e) (q (ReplayFast.packedGroup 6 0x6ec002480989b2138c1fd83ad086e1394500920918e60ec46238af718922d2c26184d91a2220bc41b8f110f7e20248578bfc98932d2c0618c49189630142218c771ded312e77d84431809311e1fd83ad086e2d2c0619209140231746238c49189611243118efa988f0fec1d68437018648245008b4b0eae3bdc77d8c4718ef17641208eb0988f17246234c7389b2138c1d683fb086e2d2c633c53d1535317634f86950d361a8462cc5170c2e4e9c2ab41218222048401544c7898e477262bc1b3201124e60e48938988b1adc8f24c438a3e4eea61ec0d31f99308630991b692ff00944bf491189c62442467c0e7119d1dee384877a8bd70c342f54c0984be3e8a481c0e312050b6e80282da97c30aa49c64bd7805e4ee25dcc43522cd2e6e0c8935a96fb135c6994b4b8a5e33ea585c61518e52bde30993bc94cb01c47e949f7837e3f6a18dc0e119a1001e37786ed0cda0f5437283a70a9a001c18d83d30abe0fba346c6a90d19270e239916e9373184c96b49ad8c364c3a4d4d1052525269e3068c08930b17fc90349818c16423a4bfc019184125ee2918f9292ef0c9c18f43478c260d1a4b7c531255d25ae2928d0692c714748394961858a480a4adc5c7235925661b292fc92af14f45eb49558aba3b2a4a9c3cd13d50a76285829c929701447d240f1837203c24a1c247275125060e08fe892670a2c2f78ce8915f1c1c457493186ca407a495c1230421245e29e8f488fc7186c65744a98e120ab430c93de88d314f4834445b8a763d22115c45f0d62134429186d108b620c441788370ca21f8c3df848721ee12a42348567007e06d408480d90e9a08aa489c46d0ac52446090838d093124363548d12920f1adc86b90e90e0123f69ce8c43092d23de1c2849491db14840b89238903f1bfc40f865e91d30ddc85548e5a19249da122c7090489238e47186230c4a0a645dc48e3961640a246ec8dd18b218ac62d48dd8c46189462b48cf885e233a46ac6010c1e2b5a469c305270e047c7d648d1a2de0fcc062886d8a9621b212cc331010614b478f8258919b1b0c9e686a29193184486f475f8be6145c1458646851b01d43af40d585f60bf414680d490871c1442148c585060acc0598f6691870c1c64748af86220b3c34a86dc8fe30f9c3f885dc91530afc89b48979f320b7a43ec11b02cd08be30a822e90cf0af4646473ba6164dd201dc03b07021cec04346818ade1a0472185f490c330dc26c8c28908b45a4688884d1072156c3dc92769087137c82a4841899a443a416c1c70aa9028e26280a2903b3df49b843dd87ba0e4a409c52920d1202629292008fff1c2431346618cca198437c47f78e0e3cca3eccfaf10a21e943f6926b063d1f5e3ea89a9064e269a3eac32d065226e23e9c33106562b3a3c8c6a91ab5062e0c2818b0386143a3c3c7870f222a0a3c9ccad07591e46821878706f229ca3c3cff1208506ae0d5804b035103e607c91908eff3f5c937477b8c362bf23bcd13920dd1dd66809218841b080437b820d1aa20b523b9c47b08f23cb23acd2d1258e1a8a3abd28f17c2300a3a3c5f3086a4302396c72d0b6e16fc539472d94ea1714558471b8c3631da387c32b1c291bee8c98c3c8c5b184c7a093bc8c4f1b8c6b245eb89ce1b1436f45018e12186c67744b78c6e3172225d2d105a9100e82985a087ff15dc91843e9a72e4dd2169c2bf060a047c16943b583fe049416a4355857e0c14693433d860a323a176c02b021e3dd2175c2bf060a3ec2173c2e7042a40bc9e292db124d0b9615f8577226e489a16ed37513a10a9e1818356853f1bcc1aa429d8386495a142c6930d420bea13ac28f0be909161548354842709e4476421189b234aa106c3890722124c95a420b8586044c6a041f7866218448e241ed86621844041852d238d07ae2ff921c83b30e2c24c869d220104d630e85a282631a443498d1c825b187c9ab40ffa2aa487a074c225057a0ca418e40ad8c3e474c1a440ab8992028e22f837f0a52121204fc113035101960ff812905a9017e37a81ae8083203400e91b2806703646424005850242e49bc82ae8007190432384350be5000601982d9000a36940988d9d000202b400190b91b4607b44b74033800600146d28001026236740568dad0066369c0f68da303c6028a019cdad000a36940988d9d008235fc05680c700ca027c0f5805f1b3e1bec0198da304b617ea02fd0310bf63edc2988896800b36ac02f80411afe02b406380051b4641143958751000236b413a8da906a20ac412181f680bf3684056800104f2369c6d6827d1b721dfc6d982751b5202dc04f8c81055618b42b08db71012453c2aa82e52159001600082751309000e6d480011b5a09cc6d382771b7209d46d288f71e350006000804101fe02b407480051b6236840988d9d1afe02ac6d280030e52409c805805f089e04d202fc3fb1ac2127c2d389550fb100160988d9d008210942118004800736840558da5026236740208d7f01fe02b407480c700be07642f580031b5e3cec89985a7093e4cdc7b087d8815702ac05680b511fa01046bf80ff1b5202ac05680c7016a027c822812d1b4e09146d6412d8e621c7c07f8da9015602b40638f1b1b720bb41a18c971b5903fe0558001015a02d404f80e707d236cc6dc841f1b6e25dc6d540ab800202ac0988d9d015a) (ReplayFast.packedGroup 6 0x1fbc1ea939b01861554147904d0aae35348958cef1afe3b44731835305d935fe10093ae9a9b085c0f183d11aca455c0aa814f025632a4989811b209a44ac0238d4c9acb011c10b81e3021e238e00988e2985739c46f881931c952dfe5488aa7133a2a74527914702e2498a471c3a1005519e631186788fdf055c10b42ed91c62dfa10bcc2b05da078c164902f029e04ac0238d65042e444405d80c302b60e9c2d985ad1a261fba612c6a70d5230923f7c54f0fdd3596176902f029e04ac6a74d5b9e1a126a694d23f26490bb60f1804705a20afc10b80bb0e19053e0f1804705da05240a78d2905a203f415f8217080a4e1c05f83a9028d0bb60f182ed1952356c0aa8e1c9ab70bb4615cf7522ad1c361d092d085db078c1e88d5b1a9e42e4023821701760e9c68a80c30b620f5c17683d50b6616b41d092c70e1a05841898c2a9ab7078c023902f07423546009938685db0f541764d4f8d9234ca6a6cc6f220242843a742ed87a2078c023933d0ce2412c85c828123f616cc1d0874f1a660bb489894069a93048424c4d33857e4072694d15702923dd2689c6e51a25345678693849a271a8c685c47b1a1530ae7108e1b1c4630ac7124d0b88f200aa684c4d1152d0dce1b98fd69a0f0c3c1a94cfb865e202a677cf4d0bd6455a674cac314520a645344c2b8cae30aa625c57918961d7a615cc1d18721314615422d83be09e41164cd98c2e161c11a85f4998f149429389ec991711ec082491b81b60eec48d48239ea24a1a40dc07d22bd1f560e08cbe81a7034c87a8cc88edb3c3c789918e8e9326942dc899e82c7058c1d78d610ba21bdc6614715a4423d420f7c1ef00d91c36022929c86bb060c2a58efc84c714b429489d6832f11cc26041738c2619ba0b7d1c10a5614a44f741638b0a0fd42ab410d808e32f202dcef90caa3b1200ace1304c6058c6608e4701de01cc7d682d705a210140f382c3002a3adc82d901b217237b47538e93006e065c0ef805b02de05cc0868d8f0e1a0d7401580551da61c440a384b50e963b52388c0bf016607146458ffc8e1b03bc0398822821b384c0b182631982391c03980ef1f5a0b5c1688405002a3adc82d8ded21723a4c80d8ea703be016c0b782c303ce1a543508d4f008e0fc49998151197a0d7476a8eeb021a3b4a0b9c0cb1cd905be01b824303fe4b441ae87150e72332c736401585a20b5c0b18fad080a098c6608e471c263b2c3a481ff1f8e4b44749835d02de005406b8e6c82df098c70980371bda33a48e1401580b6090c07780730eda37b412f8ea703be1c4400a872b02de05cc084870d1b1d1db6077819710351d2616881631d961a5435082d71c26098c6608e4701de353c3a493a31bda3a9c01b8197019a091c40d474984c60134674809282c7384c70f8e6d04c60b4435086950eda37b40b18ed50e9205723b6c1b501da353401b819b019604243b6874d06861ce40428087278e090c3ea8525198e3cba66accd9034d098e76582d105860b5c42582631051212e0d381af0a6249f2414cfad0671098e67482631d6e3eb47e38e931cda0d6c06b86f5035233540e08ea70682077c1488ed71052090c4254ce9816a02cc7d683411d951d261eb90b68e1b063c637416398de130c0958162821b01cc01f810d0e921c3467481df1d2533a67e38eca99b343544fb4cc781da033401b8d4f02121d3439c8085048e3a9c9d18eca997301d4139905699672904655c4d11465080e30e820303f63baa64ec6950d3e16d2583cc9d181a18445834c9d8c1e18345784c978c1e183450c497b8a7625ea648c6b50a761c0244bc897069532363d287ed063e1a2c78c4c859f0213e224ac46b09b2125468f83652441320621784588fb314ec3ec4c7f886a0fda63bc7a50f3e176c16f4c338fea1ef43d68857186531ce8748fae8407080c2ce4c5d96d218345bc4c59a3fe2982625c63f198d080e68082030b4931260fd92348fb305c429087d890df02ec96286cb201e21ba505c0c91415311e29391be98674be44bb4c3183a64e022b6d3b50ff21aa41bc8443099e1e442b6819b20e92ff60e99276973b2e7473286551d052e7632e86531cd11f9623987e49393148c4e44b4b9506181c54448e58ba608b2430cb9d0c562e7a404c1d324f11fce4728d108fcb1f9428747ef9cee0f540af47e588e63bf466087f28f5f1a5434d86a1267d176e812831d01e23fdc83145d781fa25f223fc69f0d2a1a6c35081f122e241742da43b183161452002c4d909c60fec1d680c324121a7c34a869b0d42316440484e309b213941d680bd0242001423f86b109860ec435284370186482415d82410bad11fe26183b1075a10dc50083fb0a7629bc7728a7e87630ec41d680b7017a48245008c3118650016261847f000a1ebc430400587f628041d680bd086e176c23380b707624824261851b0a721adc3f784a70f921fec3f28005247a2f2a3f2c5390fde1f943538c0c8fcb14e423382bb0fde129c3f28c8d0ae630322edcb4b17f9175e2338539094e1f943f68c8d1e06175c2ed8eb2988714ec4264c3397b6172461a85c7000a30ca618c6b108ce14e468a4bfd98622f745ff92bb241d1ebe29c84670d6e129c3d78d488fdf119c3f78c429013136427183ad07f610dc5a5880914e1001634f869523f6489c0a58619072202542da8671258a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x276415e81b91716271c77f85270b1506e64e4882303a60af4359834b23ea3e6c44b87b30b7212840dc4823857a1acc41191a30abe1c0439085b910a231dc42949c993ba074c4e449d989fe1a945ad8b4d13762d54623424989fe34444268249106220bc41c87a51ca21ee481289db02e22ff45c44823857a130c35991f524f23e6c44b85b90a6e187c09584a10412277c41189d893931e8c7238bde83a313fc3528b2b136e2c6c5918c4681e304cc27f80f1145e2d5c5e68ba127c2127c0e881d311cb13444eb458b8b1618345c1458b8d4a16e470e8b8c83a30af4359834b1f36225c3d985b903731e942ed40f1826613fc59486b30da220c441788390f4a1e6c3dc92c104920af481293c11c920b8c16f81b903be09e40e880f117fa200a078c6b30da220c435289c713922e1438791ef0b1623947d980f0849313fc5a691791375074668888390f722134960842710622f3c4ee8b8b276a33e41a485d3049207441464b558c1a2d52594cb2b162a26dc59286ad0a56255e591870e826704cc00280fd0266255c261810d82360c3c69f90fb021a059a4abc0fd0266255c52282bd1c9204ac593c11b061e34fc87d810d02b9255e099895701f92bfe19491ee92af2bfc384884d0a762ca437285310236490469f8363035e0b047d0469987ea145a099cb271cae2d6409991a31f162e1a099ce63026639c2237c53b12ad04ce261811d12063e2423784710d421a7434c86931f1614cc8278dad02664a02738c2bd0a663c3c41887a51f1a25da731d1a323f92d6672b91a31f162d6272bcb270d66291472b8e6317423da436891a30a6e14ec4188b8717121e94734c53121663bf2731ca6d031e13444014e57864e2962401c2bd1e1e3da4401876c964f2cac58a8e5723463e2c5934e5796360c9c57f8845164718345914e5382d221443d290249ca33c4483f8f9f0a6e390c8124e4b8a7643e2723d1f50f4614dc721c169227518fe5f18f8b0a3618fa712c1710a4238b270fc2872521098e1318bc284270af4356876d1e1e33e4418882f10723da40db87a50f361ee421393c105be435c06b8212900733e44188839084e39243d287b9204a4f041a4827b01ae200a5efd1ab17bd387635c873d20d21e74428853705be0b8437f82090256187c411463f97c646a45ee463d8c7a18fc06244fb844a13ea0f8c1f1047d356e3b78d5a89f70f9c2338171234213ea70bc86b0a4a2f2a709c0551e1933760b88cdc9c1b0c146fe44f5824613d26fec1231f5936a62338da89b4b126c6d2847108de07fc7a244ff89fe37f45a64e0b8a6606ba704c01b0471374e0fc8f0c959b374c5a6832d15992b468018a1680cf019c53b43198632271c1988ad09c0b0f8c2524dff865238526fec3270656271a19bc60f066d1636295852913a9162e358845f057a16342c5858f0d1937ee6a586831c2937c63598e149bdb0f8c57b4de99f56493c91d4dd78b7229d26eac02524a5374e194832715a1026e04d8cb10096126a117c09b196201341174dcda1260ad606f82b49b93048c24d4db99a164dec0154db784461a8a6dac4d91a8d36ce14c8a169b6304949694daf840218744a34da59b4a0b52679c12719e61a849df4dad824e33cc35084969b57149c5794da9865623b26a2c52f1a89369e0b491ec9b4b1a8424d4da3824e240a6d0c6170df1367e7c486a119e536762fe859e9a9f187c3b64d3d89a24194245458d8b1a352a479c12711e64efa65ec52b268d2426194832b1369123e7a185f4848b17f46a78b02800b091469e8f8705861a8448481231a7e0c3c002849b00aa00ac97f8cbc800b091462881231f0e1a7c4848d3f0dee123c2ce8207003a00126bfca7b156e16ec55e495986520cac4c542459a7a314426c84e31f0e0b0c48481231a7e07fc0158959048a1bd41878fad1a7e175c1ad8d4d87e20572122c30f02463e1c69f820118a2138c34a8dcd048a03f269ec1231a793146091830f1f5a25cc0918d3f1f0e1a8424c8055061e0b0c34a8dcd1212314401583891a9a03f26b7c05519793596194832b1355353e28b85f305164e9a6a6c05521f6081a677ca450b8e293a628c911189f4e1c1c28d1492130b047c346d987f63492270c38b09c21b6437986f51add240e299849c8f331a4434984e11a3916ce2be81e30b3d16c6022806c8a0f194c32e8ec6843f313c62891a518b507be169806c81fb03f493f9141156903f6561913f14f501260a7804907a20d9407e806d016e05540ad83af0a0e0eb207ec36507a201240f7821f01fa085403680b1027200aa07ec04907a20d940f7821f072a16c41d6814902a203040a380fd273a125c37888348b630f4448181ef043e01240a783ab0b61087e1e8836525060ebc25f84b9018605240a0821f24523ed4378821083df0f441b281ef0b664a0c91083af1e72030c060821f245213641a08e768b670f440f789030092053c48485b186ca0e542d985b1075a11ac26c850702221e647da87ef802600aa3ccc7992789141e1ca8d2b0dee44241cb41ef80920f44036836507a2451402480b1016e4b141d783ad05f608542d68fc31a51053e02381e3029e01b40f780b5207a1b240588f75057e0c140a48d4f11a63f0c65642ed80e201dc6e442178a0e10cc95f414f842e05546b29157029e04ac0f1821919524c4c05f82cb26da) (ReplayFast.packedGroup 6 0x5347664285827a03e4237895b089a0d542aa8305054e0a148a887d713b2325c5418a9d0c2214f461589ae93b311bc47247d78fae193419583311595272625283f9059e257e014801d040d04f6182813c858b0f348ac42198d9e16e43a481d314c504f609e80bf08de0bdc10c82c5017e08640f182ce850b11bc4ad8cc1050a35f4182815d07be0582142c46f12b603e4227844d017e257c30d8305050a27242c549d78b72183454249c999820bdc10c904d2096006c8dc495f88de256c07c80bf089a0a9c7fe858b13920c14142ccc105ee0a1410c895f004a00a41fc818a939311bc4ad80f9089a0c1466082f7050a08640128029220a062a4e3c6a50b72271c5288a2315521ab41948e4a91cb239454e91cf229523962dc89ab263a2a12199c58d15510a9e184833301f20a9c19a843911c9271e2dc860f144526ee89d843307610cce07c89bb066a004c237895b06661c2433686711efa4dd49bc81070dee046c002930b1afa271c5bf939b086e144a4e3c5b913563d1c54949bb81f20a9e38482a6936f16e42928a84935716e454f486d88e621b24afc219209a161c2fa495b92b6375c4ad8a72853f1c2414f866e92af05840b2804523292396384801324e50ec6236852f076203d428a48c9855a19da44bc70900263df49ee80c48e4f38a43198727269217da433c51d0a522a02411c0b324951f6630986330cd90cce19a83330fb111be706846e8fd301946e9478b8dca11b43514581802616d434e85830b0204841e983cd09311dee78692ea88df11bc3c5846f074e1e141b186c900261dec2da478b842a0e843c547d9889a113c06247cf8a4614f43529068831b063417c478589a21334546463f803618fa32cc2771d7918fe0ff82d5009626b2237c2bf08de048c86c446f8c7e11bc30f865925811dee2c1877a88df18fc3c286e50a9a11ba3c2c2bf0d921e1410a8cad0f17004c4694785857e1b2400985b5195a160c469446f8d9e13a432c86e508de35e23bdc58111a51a1e7df815e88df11bc2e38c2c8cb3174c53784c914d9193619787d68c7f0ea400982eb042a234a300d3c3092d174e2e384d315211636356851b0a762bca2c5c6f70dea19ba24dc94b093514e60e480c481f31b3c9d780f90d9e162a07cc6cf01fa163407c85c30d4a2a8c2e98a9709c6048c52a8d470c0214e4556460189c6351c5448aad0c1a36a22e9c0f9099a1ac429385c30d4a1b4465e88310b1e4ddc52a458d81f2170c8b189a2845714f4115458b874e03f212cc61104b114ae1c2812089ff060464540f9a2c603e2124c53d0d4a092223ac5250a462fd21b1c61f258109269b583630e7903e607c914901f226741248b790656149c35293770f6611d45fe8bb488eb4de4083916919be130c6288c228493267429386a50492293c1958475188e298223ad379020e45a466f84c318a22a421bec53d1ea50d8e32c864d24210cde29e84cd224d03e61b180f9239e0014352847509fe0cdc4e089cf06fa26ba19bc2bf066d13fe2de86a517622c041be8b76866f1b8c364857f05fe1a8c236833688eb1a945bc8bb5140e2c145fe87b31192302a07cc0f906c61b3c38586170dc60afc9d6899d15fa15fc17f833686c70d8c23a84ff26f2041c5108a91149e0ca43058cde89ff27cc5bc8a0718462c1435684d10e1e128e3088c0a88eb0d8c07cc6e300260afc9ba83e926f24eb44ce81f90d9215fc07c8d13066d0df6305829927ad0d8e4ce8a9114c2293c0e984d10fe50cde5278a9d19ba2a9a131c2bf1eea0c143f482ce849317fc5594209865e4ed207cc0f923f1074623a927082db16341314163888e41e2099c0fd01e22f9c5978b5f0d4e04cc0b689e10656149c0b181b917c61dec7288ae30c1e1cd20dcc32b265614ec0b88c8d10a1058e07e80f117ce2cbc5af813302da27845ea82bd02c62f8c293832b0d4e1ae40dc8ae3066e11a439a906917ba41fc29b8473204a0df45e581691c0a07da0dcc6a7179618349ed861f269105b607e813301e22f9c5978b5f0e120af4353816d17aa14cc3138bed03722f8c3bd8e1715c506e60b68bd50a66189c5f685730c02049c15e86a70d72146c995853b10d621443e68ae31002186c65786870d3633d20b6c2bd02c62f8c37285310c4e0d8c5f6895f15c5058e35386b9265614ec23088510f9a1fb42b885730f9e2fa46f68bec826703c45af8be7171e058c4f083270d4e04cc623416381e22e3c5af8be70d4e2cbc0b68bd50266049c2998b8f16be0c9c59781630c7e391c2ad81a91ca63e7a0b6c6a70a4604cc0b1c3270d72392c234873520d22f8c5ee907f0a6e39a2099c60d179503c60788005037204cc0b188e5148a4f845e68527057a130c35986a509a205b43ce885105c20b7c2dc8f9f0dfe04ac10481d117a108b619587d883a314dc30f8f510756405c862416da6ee18345e1416383721acc078813301fa192c6888831105e1e94788879b03a2291415e8f6906564b0472482df204a4f040b681630a4e077c21381bd0d661a943878aff0c0208b43c587850ae22ef443384a3025d058e3d2832b27820884812861f179e2f7c9da90af0ba62f645f28e2902c50746688883113ba26ec960861f2692275c6b289ab0b1a47ba0dcc0f102662cac00289b7164a14ac3568b1518da255a078c13309fe03c40e882490986)) (q (ReplayFast.packedGroup 6 0x17fc3058ade924f489c0fe91fb00aa004c2bb86c716460eac19c93c50d4611dc4934aa19bf643dc50e860515412d66198832f14292d5e1b18b5489f70af427d4b55a74219b25a6d30905f52ca652989a103722aaa592ca21156603a46774803844a35aa2e9c9c11006273a17dc2fb01261b3c2e942fb8d9e03f459285a705f62ca2597c6cf0b8e04ca1acc09314710bee30d90fb05521c2417d8358965744d42da45d38ba603c2592c6cf012603c435285c7164a2a445598a21149e0af4435852915052ca662c80930d9e03c42e98cef164a084e1938212964b024c51785c714712c8e0098b1b87524b4258ac15906ad2b5e10a82f8957f013402881ae8ddf0cb41938a1285ef4bdc50c860315ad04f609e85bd26ca2afa09ec13d18aa180c608428f8a4a146c5e285c9180509262938248827b17fc3048c0e81f303e42e48a1703ba29da07cd047144d024e14780f90026024c1738b01060a3eb407c828f01260b9c19e813d029e0bdc08386ef0b7a2a4c7a38a9e90771874951413d851e024c17380f9002604f42618355071604c47dd83e108562c5415f883b24a12c562d085a50d3a3dca1aacd090b7a0d5209ec28f01260b9c07c8013027a2c061c58aff03fa081468a47cf8f9e299a41dc4d716fa3eec08b883a95ff004c2d084030af61f72571c61d18911bbe57f8a9685ef08140fe82bf00261b2c17e814510761bbc502413d81f20cf4147809305ce004c5718093067a4c2c356830501f2081410082bf051e0bdc2fe813d05a2126c0838aff0b7a3d6454f4aff9e8e2a8a3e7c5bd14c504f614286a50e7a1f3c42885bd15fe04f454f42f785ee16723e7ca970f9e2a8a57fd0af15192bce55c8a851552489454942858ec216f414247618a462a5a1cac0b519490b9e17386cf252d0b9e2e485c115750b6e1948a14812703e404982db070e004c3bd833c85b703e42bb85a10126004c1d0877a812703e497380f90d92004c04986ef067a0afc656877a812703e42bb86c9051e004c884859d00aa0b9c06180b705660f6c15f91630ef60dac049836705b600b2173c0f9221215dc2ce82e722c61d82173c01307520154962839525e20b9c8a68d1e95c70e1c3bd4acb9f9e320224dca490652286a0b6c019072226dc99080130b3a1a7434b86910935005e0b685c1002d281e39e93f30c0a286224ac6a50b82288c4cf90791509045608a93be851f125407c8a07051d09d68268274940b004c5024a078c32004c1828a07040a07f417b9101070e4e1a503c3050b3e0b4c17b4a059dd634042ce49f3871648324f0c635218126c6291852514f916ce6889187106d0c261c584e306110bde00982f70272340224ac0f9051e18648558387244e004c3bd435189a22b92199cd1122d220c48928ae48603074c95e429f936218444f4428f86021b3c07c814b0c320a3c2d9932113e60d444f086ad0da220dc3df8333053e29621a8c46b24424762199c351066614bc24a49f38d5a130c26c86d106a220dc52c87bf053f264c14f8a6e93c313542668a6e86a31ab42e08351153e267c29e8daa8b670c142d9468fa38609aa199c351066516ce07c80130d1e04e42d98d01040a0b4a2d9cfad01f21864367830106d216cc3478e6702920fbc5d68ecc920f285c4c981ed14d51a3e07c83010c320bdc88093050b3d16ce30c84e9057e16ca1a8c5c108862a12199c5c106650bee3848351140a4b02147c3010d9e03e40a589e1051e001417d4309a642004c2ce869d0afa352217dc1390c320c2439d870900260da45e683e926f234040a483ef175a0d5a147c005051d0bde34f8906851f1864184873b0e12004c1b483e926ea4de415f810f03fa0bec680828f0d1e354c17b86f9066a14d40c284a510464b0c7aa49e186021cec36789df800a13a24dbc0130b4a167c1c88d00935f004c68089272201241e34882fa90773cb42bd88a88ef707f446942fb85fa1dec17d429f8a7a4cba147cca9051e412c14f47dd8afa048238ac57b0e2916ce69185b31f611dee2d98ca886031b3c07c814b0c3247ec91383010ec301542bb86c900264c14990920b258a08543bd802b1e1a04848b2876086031b2407c8577075647ec91380550c32004c0a08301264211ac26c8d1f25e24b1492681c905cd0c0698180f885cf05043648d2705ce0c023a4c32d065e26ba295ccb101ba0f82237c45f23d50b1629489e8854f187c149858a850b148c2928bf6832f138c6a3852b1ad904f622f853d0fba3d1c083812b02b903e6237813d0d5a0a9c07c861f149e2984558902d10a620cc68883371012134454e899d1f162a4209ec6ad054e03e430f846f0b72294453183270dfe3c4435289b713ae1cd207cc0f9027a19c4149916308de256c1538285058a1b2c0a084dd032e293c4ce8a6118e62ff2162c28513ba2a74527890714c10a1636786a50b721d245288a6313ae20ea09ed163027a11bc4ad80f9087a0a9c00986ad13b6468c54e86cb028213740cb82851a3e0b14632858a832f14dc29d8197154d276e36786a50b721d244eb8a5114c60cac623413da2c604f2142c28513b527764ee853d1539277629e89aa93b7276c23a8af293b72bcc4ecc4d1152111d62dc835589a22a4a142c9b708e904f607c846f12b61134009813d050a05ec30d8355060a113c7d6812318d21e14135904d05ee) (ReplayFast.packedGroup 6 0x2682347c6a50d1e28f48208a108fab1f5406f8017002611d430c830f100523f67a88f3d220111d623a89d88fab005c3ea830f0c32004c401c947040a07f44018a048fab278c06f87090d5a005c47e86f70a6a213496089dd0c3e19b418784dd08e6004c21e844f089a322495287d51e92162c29b82a51392320c9bf48fd81be278c58186ad0da245a441782e71e222134960932b0a6e277443b86fb938e1bea43bc4732362143a3eac7d50382084e6be82d081bf024c10980df1f1614cc43b84c3024e382c44b80dd016623f40af489792064124705487781be084c2998017024e49a435688970da220e43dc882f1e221bfc43b861f0dde0d241498b08940f049c47982d1124f0e341c292d08dd314cc906811d209206ba06fc6e9244e005c8fd83870426037c0098bf912fe3cb2374c6e9120e005a374c0df0dd2281c4938d11109a20e43dc88770ab60d2a493c3a7002d21de8d18a5c824b0b3c16b812525a117066d882d4835b36c496882d081bf225c00b80df06a21b3c56a86ef14860ca443b40df8126084c44b80170b822b148fd892706ee2a8404989fb244e004c8fd838703fa36c4493861901be06b42278d4f0ce106b61d286190aee004c062863b0359037e56380df00be2d5a563c2af209218ec02f8b5495431ab436888310ca21a9439e8aa115c9170644b8213002e004c0598ac523f617049134ac5960618143598e1505b71bbc16d8a42912f084c00b8093002620745038619074a47ec91388970b830e1c82481fd1e5a36c495642e785ce0ca42e04a078126084c0868016903b02d405980b706822072086c70924820c3c593810d06ae13742eb49fb93f60cb41938ac493f72c4c1948ac689df1a9439a8f110d5a13bc8f086fe8c0b1a9407c82e70b8221ac19486850c09084e19982128ab31ba42ac43338a4a149c4ca421393f61f5c10989fb0126249c00b934315a6084c4fd8a070126249c00b83a523f60e1c1fc8377268618645aa85550dea32ec28987850665281e0498927002e4d0c7fe8a0715a7187c3c292c0940f18642bb81ad835a19c24fdc213002e489c8fd838f070e0c3c56943338d4a45a41998d1115ca118422f8831185e281c4fd4ad383fa354224ac49515a502b678788390f7202b43b649b38ada2c7224acb4f01d22e7a109c4950d4a084c4d98acd13222b844f6916895c30cb44c54213842612545ac801715d6048c5818ae11613138c2c58671079a1272575cb59002e2c0c56ac90722d12356091934e8427125404983390fae3ff400b88d50246138c6a382131ffe333a46ac293002e1ab430283a70f0a45a468888390f720d2446a8ad495c3187c56dc6a50d5a381a302c0930d9e03e41738605196638524d9d1f7136512560028017092a241c56d8959131d2b6e24a8acd15a32c0c6f84acd8126263224ac005092a0cc41958a12892b2c0c24a49f58d6627d224ac4950d6627d400b4a2b823e4b424face15120f0e9c3c24495800a12522e0c09314551256581801701f20b9c295833103ba024c3528495134e07b41128b16892b0cc435287430f2a07d418784948adb13448b4452b812628c224ac09305ae041c24383a714690c6604992a7220d0b9e0498a108427454429541dd812628ca07cc0931479005e07c82e701f21b3c18c80f9002e264c24a8a17066229ac2968a7715b607745af8495142e1a9437587ad14b2444c52241dd802e29dc07c849504261a9450b8619061e251c0fa81dd120d005e07c8495002e1b3c18c44958026256c10081fb279e3ddc34f857b1a82014c087802a802f170407c8017133e14b45424017802e170407c8093092a0014162ca23150a28ec53186112019005e2e080f90ada005c16289f4957318443018b088e2b303c38a8b348adb170407c92231446267c5428ab90c2215b255cca230662267a401c027270d1c565758b9510062d92347cab91476288c528880314c512561e283bf092918e635286d1140e20c227fc13b0e290c660a5895a85f71cfc147c68f04d1084e07c895a82a7148c70a40f981261b3c10980f925ce04ca07cc21305f6024c36780130c7204cc5ad8ae101f214cc0938adf169a4bfc2618ac905923cb45af815309fe1acc1478acd1c2903e61098b79042618e457086a516b60c645af873520fe296407c8ad11e122d725bec1fd1e192d3600992b724552b7e299812725fe36b498084968c730bec0498b4d0c324c84570863895b72df456d860315bd2df6302861117912de64c9852d14d52d361098a03812603c636780f093db1cd47888f9f0abe202a269c4d313da147c50144d38a5a1484601421384264b9c26a84d30b922bb40498a3f1512289c52a852516f1134e26992e704272b842d385c706b2316467784d504252cb607091c289a7134c57082fb0c324c840498639924e0eb431c8fc1085619c2269c4d50b8e134c1ac4ad595aa2ecc5d28b51215e43440744b2586622b52570c00505f5134e7878f7f16490bee17d92e709a629b42698b4d0b922a5a269c4d301262b8451786b314ee285c52284d10a460ca49f54ae181262d342698b2d0d662b845ad84d10a4637fc5ae4b7789a237ea269c5c9169a289c52a832909a614a454444d3969a024c2e482fb147e1acc5bb84d31c292de63598dfe96ef17f4785910896b72d6c5f5860515c12d7e0498a2e96b7))) (q (q (ReplayFast.packedGroup 6 0x54e6848153152d04f608d830f248234fc1b183a7008e013498f40d382da1acc0038017002604f415583190ec2034c1d38c1c8633001c14242ab89c62b7a142c28506aa38520ddc11b061e490469f8daf05820b0c1028a050de61bdc1ab835b035e0a0c73d416d8d66001c00b86a5055605b418c88d509a6452439e88310da20e9c0dd416d82da0aae23382ab0d4a04f400382fb0a4e1cf441886b306aa1b4224cc3a7275d11fe0938cf3277e08145be40d3827a3854003801701260e9c0694467800e005c1c58aff03fa08140098f0d198e024c22784d701a6130c09e8e14889f0e2c24c8d1d0af6048209ec007027a4b9c57643ff88ce150c47643e182ca02b44be42ab802e0e9c155436380261c32155c00705561e149738aed13c60d463528717012620cc8878f0f14690cde10283fe8557278c04983190b862acc5488a3909a20aaa18cc9e3000e07743598d091c2a001c8a442fb934616f44cf42c98592265428f899a859314b42908a8085571acc9f542a38bfe4d9a10cc32b1c4907760498a3e8397133454e41bb899a2a8a0b6c007275904de35886b31679034e35886b3167d02b60b380f302c9001e00b8013015a034c003810d8a66049c6d2838d070a06ec95a400781a6001400b80ad000e0864347810d053e0c9c0ee406987163dda003c017015a034c0b6806903f207fc0098c4f015a05b4009801701a6001c03481ff03f23c3416481370de216aa034c013035a0e8403492d0800f186c0498013000e19c433682a30dea05f403281ad037707e47868136835b048c16a4069871a138c03483e082db034c0568017002605b42998127079a36920b6c0ad002e113c069861b012605b415186670cd60e9c003817d0c7e02540dd858116aa1a4c9c2417d8d421a5485e8c9c82db113c30d828f050e11fc31f809504de07e498b85810d8e162c0b686910b0105b61e985b527424a1209bc4e3092e138c47b812081bf11d406f40d3815a125400b80d3136202b410c84750d1e0a7c19380df021b275c54186031565034e00b83a5002e05b405680d30a0205f430d810d05464334483811b00be0d8c336410d81a6005c17d867081a702b4973816d002e024c0868017015a05b40c78243076e024c19c817d01a60a8c1d390cd07aa1e141e98df70fce364a069c0ad002e090c09b8907089e004c062863b01260ce41e983a701a63af209bc16d02fa024c19c80ad03f207fc0b68017002604dc1d081ac826f02b40fc81ff002e05b4166896f11c61d6c09b417d815a005c0099249058226b41d0809125a104de0be8137039505b600b816d089e02b415580b7016a19c432482fb920e0d8a0b6c0ad002e05b410cc01305f505b600b8219074a11d4056801704320e9422685010d1e1ab436888390f7205b414990d7053d05b6226861b0d5a1b444178f110cee19c437a861f086a0cdc3b6816d19860c6210cc219015a12543c28093015a090c00b833906a24b0430f80d38526192c33883d327420f547748edf0cb2034c6c94351a3460d44277ca5d1396126e197898e892b0c3c87d43518f0a213435686d110721ee41a4853d14b9086605680170026086417dc20304021934162c10f05a9086600b80ad058a0e9c23a8d1110721ee4347829f0fe62ff419382190ba62b32162c61b05524d241d382fa83bb1a9434789db188e26720b6c9ab1539047622788c8822b0af481d40f989a2306206fc0931c2a1a0c35986af167214ac8f58b44815b005c07c811d015a18640098533269a0e2c0b6869d022a3402056c11d01f2186406f86ad002e004c08d89b10c9a44a492082d503fa2814013897f015a0d443c2847702760774268849a83bb07743c284c30d4a1cf4833879d10a214dc24a88fd09de18e2056c0f9023a005c009864d0126037c92089b10d5a1b444178f110f3602b44fd82c5092b1bfc31585a92696294a056c09301be1ab407c8013002e047432686d1105e3c44894861902360b540fe8a05004e25fc92089b1015a45a421e84950b1a1bfc3158aaa8c9b1a7c16082c30c0b3bac88041dd812632aa08ec0f903ba18142618533002e04742b181a9112e02cc98d460581f2077406f860501260ce400b8f8b09c6244c2a689dd1dcd181607c81dd0126005c009881d0dd11566093926885cf1184630429f949e16e452841dd81be03e400b8093021a11d434786ef03ba156456841dd83ba148c30241d98e922c944e740f9853e037c00b82e709860764002868f0c9a0014347812316060ccc26180170d4a004c38b88e513da1f1c2358d3112220ddc1c280f903ea4ad2347ca610b6716e453140f9812603e480a8a3883b3004c30c934d26421f740ec42e7853e005c173934d07161a749c242e7853e037c2d986ad0da220bc78882e72582213499586fb0a6e277429788768b670ccc35685b28c73200c9e58baa8b6745a42d98639150e184451245b3932a180c4d0449595721c5214fc7d50fae024c352829f0b66278c1a886eb09de1eb44d984d1092916ce049829f0faa037c23a878509861f5c35686a513c60d4439e906910a214dc37f91b10b661a3a401c4d110c11a3e3678cb315e618ac59445b388e64fdc66088fc853f1f543eb829f13c602b606f809322d20bdc056868e853f1f5406f843d13c61f5c35686d122d216cc41782f71e22074c14f902d0c56) (ReplayFast.packedGroup 6 0x244ef811b061e0bc49bc82d705a20fc4161835312fa0582178c009091e1c1c178448f93be0fbc00442fd85fa0e4c9fe89bd024e367c709849687df0c3c43e43bb87de0eec1e18d9a87c32fbc2238bca85fb14cc1c942f182360bc2004c00500110bd63198af71c3e38a2179c4510eed0a0e00388c4843f1ddc0994009843e0024384830f05f9002610f8009061e22bc141830f008e0f6c05880fd161607f41b29386843f0bd400482f3213e087c8aa86950e4e18e2179c2f505e6043c08f830f0012184c87d83e10c6a18cc1d943e18b0201f489e82231ed90bd617a800907c2455407e43e185ea087a1b4c6a904b1000e00185f485170a2c11c42f5861e1cb424780090dc6059c056816505961c3c1ad83e106a61bcc17a80fd27e236bc1b482a08e1f123c004901b0e1e03f2396c48f09d11c3e2bc86151aa62dba2c0c5f50ba201fc111448f80120c446f78e2b06161a4438383110fee16043ba87f12036185c24746458c161c3a2c0c3110e0e0d6a1f7cef10792366210fc31124b637ba004c21f061e0024457830f0e1241f2004c30f043e00249ba82cf0d2a44b487d84e9112d002610f800905e71c24178c30f05e20d5a004c2cb021e0144187821f0e1243ec9d583570c8a201c0b2889700122f3417a880707de18e40fe89ae80130bd417980090b6a1a5c2c0879280130fec90485af001232b2322c4e9043e1c241878e2b0616200c1ab42fda0fa22ba150c0511eb61a8c4a5857b040d092e7428ddb04963a2210fc21f05061fcc3ee84e9061e22bc14183f107b6001c05a80b701ca316c322805a85070c3c43b421f8fe60c3c3e382a1061e0a0c44b87f30e5a087c0038c5b10422fb210fd379021e1fcc39682bf07d20a0c3ee83ef0d92087c0fe879285430a0c3f98f2505fa087c84f82c10d2a1a6c18782a121c50a0e3f9830f05061f1e84f86951bde1de60038ac08e5b1fcc39643ff86560ffa159c30f0eed0a0e17e84e9061e1c1c7158def0d2a3e5458a835b05060aca17ec7f30402087c100830f0fe638ac6f786951f2a041c3e787c70ef10b6e1879379057e4e640a682fc85431874150804f19a24fb465380b505b50f861878d0709d20f823f9c0070fe5225e1f0889706a523168a18bee8477096c11d48af991e0d0616b804501c701b405a80b301c60d046834793995a3d7c3c9489782ca1c448be48778e0e41f443b42f185a20bc40ae488780a6015416b4877915e055c16b47778eee0f241dd8d8c90c32a2c1f38aae904316fc55e47f3861e1fcc5e684e9104221845ee86230a7a3b6c76c932908761552430c82109d22f343118edb1596112476a482189d22f345f78c390a7a3b644118f4b1daa20762218c168fe70c3c7a7870710420c3c7158707061e1fcc34a82d1162a200e3f883b28fe71c1c18786da8fe3030c83d44698d7e11a23eec7dd17b613145e947dda2f6306a396c72d09ca3142396cf850e0e0c3c7158f4f1bde1a541688107162a0d6c14187790e5a36bc159c2b30fab02dc1d947cf97b63d1c5e947c78b8a16fc626472d861e38ac39647af88be3d644864779986a3d1c61347779b1e0f0c769477586b623141ab46ef88da1bbc1b385148ec3369c0d4475b80fa01e41364749a16e3612109ccbf0425082e100820a8e8f237c0bd93d9018904d609181348e2b13345f846fb8402422c87182cf070e0e3c968420d83f2112a09ac20d2116080409a8d4125fe0e4496846ef88da2ebc89d46e984020e2c09a46b380a244f231fc1250c7d1abe11093c08cd74b4416742ff8aee0bfa092c8f3209e0e24092465984da467c137464987124b4231fd2b1024e35bc47942db8f5e09a2105d08b0c3a167c34f912925a9080e845820b040504d683082db026a1a7c032463992b635fa2ebc0c91285072e0e5847fa09e11fa2e9d04f140d160e8278ade832f1e9c0cb45818b061dda2acc02712fd0bb603982ec8a871a9461242f185e2175a295c7470be9141e02b8fd089a7015c69b41f78a5a07da24cc47311a1119e30187f0873311cc3bc4033836e00ca18bc51f062d0d667f093a286a30afc9b642ab85564b3218ccd0313510bee29489a6841b422c10642dba1161dd2092cac902490aae26a8adc8397413c95b41bb87620fe40608d7d1375054e1b580d380a60e62003c1cb02a6001c00bc30f1b5d001e00b81cb02a6034c00381bb054725644c783311425054e0e580d3000e005c151861d00264b9c10087cf0b4a0cbc1c7815305f50a8e16d80d280b7141c02d41cb800e1b3c9d780170126072c151813d0396034c0038a67064e2952151c0d3000e268c1958a548397170c06980170126072c09e8a61064e293a0e5c5c3133a0cac527416d82da27041978b5082db0c9c19589ce81a7024c06985bd02da28ec049816d002e072c06982a3074e28cc51888871469072e0e58285002d072e0b680d30b860d620b6c16d0d66034c2e180072292072c1558e14839705b418c80d30b86072a18cc007002e1b3c24c43098a661562155c525150505b6155801702da4d0437b8937071648ac06982a300260cdc23f81fd1e1a113c261833306a10aae4d8801702da034c15189f482db005c0b682858612138c09186f71a5d05b6069800705461acc142415383f6082c775877481a7001c0ee80d302da001c8a486b302a63e2c551931d1511)) (q (ReplayFast.packedGroup 6 0xce43eb86ad0c5a0b3c1fa815901a6088c3ee40158d4a1f5c00a87170fbe1ab470a86a5183a121c2e1900314c1054e9ab8d250472030c86040838106274a094c6cd06d60b5409481bb0d1a0b54366836b025206ec08f847d08f2054a128c16f0fae11ba0a9c2cf0d9a1b940a9815902aa20fc31c42238f9e09420ddd09f0d9a0dac16a833922aa001c27d9311023e2312094c6e502521e2c11181ba89f70ac43208ce911ba3b0223ec6e31b6d0dae1b582d50d9a06b49d7811f09f61b8c111847c86d70b54366812306d613ee00384fa86d71b8c1b5447d8d4611f46ea90bb0549232605992448a5708d4295436b8c2a15e41b548c59a02344a457c61703810dd637a8374915703041fc489789b234c2443c9a51516020c514487d865e311a43bc10f023e00aa243ca1d090e286a346c00725ea1f3c3468a56909714c40c0809e8d1b29045458ab7154a2a6456082bd06fe1a3241dca4f14422a0c54e83292639209e04b9049104d0d5e920811b061e34fc161835b06ae324c42547478c361d1a413c04d19e51fce8dd93628f471fcc3d18ab4904317445a98c471389200e30486071725126e193849a8f4718245a5470d94122d24620800502e21e8c5db4337866e1c32237c7cf08dd12a6154861b00120804254883b19a216923fbc92727091e8e0e987a28fe718345a547f195f2020c5ff47ef83fa18123eec7cf1c291afe35f8a270c222a221b4ca2906d226923e9ca0903a62eda27dc11709f628a23e7c785154a131454c446f956e2a94545846f1531181668086048a4313145ff44fb955e26942908aaf158226945528a4114ae13ec54547c787164e123c8cb0b000d1b7636e8af10c122c4235fc60b0c122862247c1af091e06a22e8c5d113a60cac5a9468d8d7e117c2b9868c86d70dac2d1472d8d4e209a1d8c72d1ede30dc5a08af922262dc20ddc1bb21760ec23afcaf517f6020c4fc472d967630a457a911316d91c4611a83408ba30cbc19389c48b0b17d42e8858507ed1b76308860b182d04861c4812086d70dac8914699a32e491c28845818b0201f4111869900550a863d38d4705420482334c43b0ebd123e027848e8727183437542cb85960e4c56c464997da18ac5f4439385960e4a2f3c007177e2c8407486230d7245b22cac3270e7a1bac3d987ad237903a60038bbf16422b640748b52890335842a885168823120420844b3a0564edc33642818b0e0a02251c3910c910a06111828100fa16021f7c3ef16d5123e0d7809701663eda240c329065a2d4a19fc0c3067d1046567832715b10fbe5cc8b3715e2444c60a43e18d2a22aa1a8c6e521c90ace159835118a50f1638c87911a961df424042818c82088c2f685e701760a021ddc5ef047d0e769f084d522e50e4e19789b486b30db41ce875e86a3181c3068c1686834fbc13442519d0e37dc76f82510822165457442ffa816235a179c44907c10b9627284970dea1b7216dc511094a1bdc8d991e707f10b2e198832d13a50ace304860718190ab63098580854b184c4dc851685430fd41d84283929e25742628966850316142c08f5f0c8d087e1f98cc281c70dfc0fb4015802a182c304860715d1005600a84a316090056306860f15dd002618780150012038c9ba814f829e0baa071c015043e011c071421f8682005600a830f0012046c10f83ee84cf0ca44e68f14802b0c3c3b5801484271b9437193148383317c247411792121f4c4e24015802a4dd4004930b0012005415f83e926f24dd493282eb021e078c3f7401580123e1408b830f0426005416889730eea0bcc94b4015802a084c08b800508a20024133805105963584087828120a2485c0e08d01111e3d0c1e28d2505050a06187800903f2432c65684b3097e0592133c30f059e25cc34f80fd0eea1682109c30f0426059c1878009043f12d40ae4213802a045c00482130aee087c02882cb03fa080482881d0843f084c002800924560ea49984213800a04cc1c9811708a20aca0e0d21712be0eba00ac11708a20c3c0e08213002a4a5a109c30f03820b4416b8005022e002410982051645084e2288393043d070608b830f01fa36bc4318117000a070408f821301fa0b2c08784510012340494b888f0789084e18782cf12e61a7c96880fd06ca16820e0c005022e11441878009021e047c0e082cb042601f40588863051e1bcc1ad4213a4e23cc409984ab0789070608f82cf058207049c3807d00f2099c43141c18752002200ac2f10029045e0048f850e120c3c004872d05520ab40e0937526f20fa415f86cb022e329c10986cb26ea4e2c39d82e505b5084e010820723f60d4208bc6cb057e11ac85881171eb60a8410380bd0c320bfc2bc845321e10706384830f06ae07040608f670e59070639682a910c60ab4152830f018a1c440e08d4d05ad07061878c890e5a0a9415682a910c6031400282130e1200240e481c106b24fdc29a887b0cc204cc1c983bb096612ac08f810f05022cac31c4359a79a0db43348f6306b11dd644392dc8cd346c47148d6084271cb4156830f0012445c3348453258610a4002853504264fda396c70919e11c9e6a082010d3e4f3a387d33105a90a0614090bc8cd319a4228463586ca3d8a1e2c9bf07770eec1e583bf078a365a247c6e30afe07468c181d100550bc6221844915110026178830f10ee) (q (ReplayFast.packedGroup 6 0x18e413e8551161512065358451088e39b213ecb0b1a4a0d9c8aa935703ca01542bc801319ee09f4962852a84fb34942188b0b06ce4d5c73986150af2162413e8481050e4312240cb0b1a4a0d9c8aa805500264d5c0f2802b07a2158a13ec5cf1e0a120479d8e5f076e39b413e85a90ca6108431885cb0f8620622b1c3cf015914ae218836700564aac9cd86c91a264302289c23304d913fe061879689eb02d46354369885e191a17fc2ff130d03567d6805103fa0354454428d95322af451492df158109e654583691531077e0ef82790519131e1c592b281ab1a7434b857b0d964b1406a802a873b1b2c1ce43bb831217b41dd92d884eb131c42b41e383c609d2277c009074e1cea24dc61707ea0a7c0dd44958c2612dc336448b89ce002223ac4c5099e29ba1e2c53d235d0ec635383c4873b0b1c99343998d4e181c35d86250a7a2d9a179c2f3103a2fba1c6c4d10e290dce11a81ba86c7185c90689130ac60e3434e852b1e190d663718da0867b1b8c1b98af6832f1b940cb4333873e21ba150c6390afe0bd214fc6690a2d04f6074813d0e120d5a09ec00901d21b3c2c4813d275d088e1bf91b5091506ee298921b037507461d0835882db05c44b14137826e2ab20a2d09f145634fa09bc1b914a903a62c480e90b4503e680d866e81d318342dc85c7026e0054367814503fe07e400380e901f215fc1118363115e468c27741458fae03a209bc015026e07e40ff80050d9e002400386e30b86004c0a28d111062194424a93af152e15fc1b180ab03a22a8a0a2c0070d9e11d43e78363115d04de1518009000a0ccc30686cf22d211d41d387ce81f31a3c197899e81d313fc2898580802b034c24d8a830126126c0698137239e03a400a86a522d21cf426180f91062214409182a11f3e351c6164137828a034c24d816c81d30cf4074412987c608842f940e9802a04a407480d3093604dc373829f07321b4426180f913fa048c2f38d470f6230b48bf43998bfa1b9c41888390f4a1ee42f385da8543210459e429fa3462cf2094c14501a6126c00a91a3174900560038015067a126c06991cf028a034c24d816d025100561ce84f501a6126c2c686e7073a00544ce85e70f623c443da879f10661ecc3d286ad07320ec468886ff0986187c66c82a10c5a0a7c812934b02e216a461d439d8dce163424d80d3133a0e742f3c1d306950e7636787b5106634441ce83a708e903a600980e8802b1b3c84a80148733126c0698b17045a0e645a145dba37a27021ccc61709b211ac2978d471ada0e6430081110e2249d22c6c14501a6126c530404b809619620cbc46d12c2065a24dc58d093605142c689910656290a2e0c2211e0d16362c685a38b72171c5428a6b074e468c53f458d8c1a16e42e381450a26034c2c084fe8a2714b428945818a261a940e98cfa8a27267c4c983a7263a266227fc68f14b20e9c98e8a5c89f71a7428844e18a5e1bba106c01b041911be30a846e89471e6427042498d6e092209ed1630279121e85393a688fb0c9c42244798aee13fa0ddc1bb1b7111be0618c4a87df1adc48b4145828a034c367830f07de43ec9d74417a796475c2c643ef801234fc84f811f06c50ec678886e70c1231745a38e51168e4cac61f4145a6ea05121d2c0e50cf906ee03d807f0a25051643186cf1a7e046c00a40d5828a0352025c04b03750dae23584d91a910c762bc86150be627849ab42e181861e82162c14102c106560ca8a0a85870d9c69242c18a5a105a152c1d31705094609d86cc848b286c3088a7c845f18f42c041bb868231a405a824082fb0c3c37d416f8d3e15ec2be85c081e3418468040e98d9e0052041d3f1000d005600a80d30106002415180f102b204a42dc816f01d20e9c51d40e98d4a1bac3d687250d5a03a4703416f874e0a7a094c6a50dd61eb439286ad149e28e44ce80e927b503c600289e28107020c28c892b13c5020e35687d70d4a127c0ac8e070dd61c943d680f1010503a624f80e881e31ab43eb86a501d228b4623898c81d30af416f82e10b52176a041ca4f053e171c1d380f0802b04a40418015022e05bc2374015800a020c0948015057647cc583927b022e03a43538b4916f62edc38687d31c8d03a6375906910421eb429b92bb1c860c7a041c01505860b0434f808300123bac2d04083825205f40b780150d3e3674041864d06721a7c0b780830c32168c658822f244e49ec08b86eb0e86381c3d6879503760fbc07483b10c9106ee15d81ba845f1aa43af8c948377045c3758e070f5a187c9ab8221063a2082041c339022e0ac467480831a763cbc11785e7178105f600a869f0d42128c2d186f71b9104a6094817d1a7e047c00a82c110ee0024069869f06c6001c9d78709054a189c1fa853482fb0054069812903761a7c0ac80070fae088c1d083a513c6001c35686a505861a7c34d86a120d2381c29b861f193a05f414380bf0bea3fec0c286f70a21088e17a80fc837705643eb89e301bd056664b8a210c222a0a094c0d3002a1a7c34a869b0d4204a409981590b8e20ea0acc3fb048904a635087f681a745540034083856233a436e8d3b1e5e379c56c8083173100561628129035a005484f8251067205bc08b922722aa0ac467486dd1a761bac3d68f2f01d100560d682d50252278c84f8007020e45549e8801515ee) (ReplayFast.packedGroup 6 0x2c468d836d07f635847b1849f095616ac09780f7001e252c0458e84832b397c0438e99030e031c21e80e71d1603846ed80e51b0a130c1268e0f0e5e1d5439480570166086c0ca81d7031e064c6be8e2e832b039c74580e51b0a397c0708ddb1a320d1414a81950a121034623424d8e5e1d54395906d0e52015c68c819b217e332c88a93c703ae175c7428243049e149414a8e891266201410d8e90830f06dc0da8e971d1a38642588938810f021c74a8187039b3a5c2568822830f397c0db80e11bb603946c2842701ce3a2c2638e8f00ae42748428cc8810f131c74780e71d1609dc0728d8500ae03846ed802f00e2397c06383c105d21ca40438e97084e06dc3e04087818e039c07280e11bb6397c2638e8f1b0a00bc1e082e9030e1cac8368e8b016a021c71781930bae021407dce8904864062043c72b20da1ca42638e8f01ce3a2c13b80e51b0a015c0708ddb005e01c472f80c7039a1f0474681b51c3203ec04384091d22142c4fb4087810e063c81841cd884a19d474841878e621c7c395906d210a3a2c13b8d8500ae3a1485f80390e8209347078409031e064c14d8e911c5e073407a909d030e109c74b44c781ce3a2c13b80e51b0a03846ed802f00e2397c06384c722ba3a5c21381b70a0d131e1e680b706ca3d8c79d80e71d1609dc30f80e51b0a03846ed802f00e2397c25d8a0f1c32131c2128e9126fa484a263c1b5018e141a25dce5f1d2a12de2af8e96895f1a9c303873489530ac41898eb4892b1c1447c448f8d7a1894877447b812604f221fc3111c550dce30b826f107a02441b9431d863a2c2a1f3c3e70cf1107e69d93d68407002410184a887fb1abc9ab43f9898e052a1adc25905260d6a026c04d1c510dd63d19168819b033455a8a9d0a7a42bc42b87bf06e90c5618a8c12819b2a748578a9d098a2a44066800514c10dd68ad8a82819b215c3df8ab5153a0dd4066899c86eb215c3df853d0a4e074c2b584471505033655a8a9d0a7a2294541915b098a132c5488a7312260d8c06642ef98be18f2172c53d234e3112082c69d0d3e041216dc04d25d10a7e14f850e858b10fc12d802c855f00b4061907684b7002419c42539e823492095c10702560582078c12301e20b92128d1551616015430a81fd1636070210bc3131bf9078e26f82c4837b1b0c26f86de836315dc360920b1f8a030c1d64183a6a242ba0bac20101a50486360912c81e71c1433740f18d423e52066ca8315662ad44078aa680d701fc30c8121231a01ac1fe83f71616455406180b7018210d418e84950ce2096c38482ae80d718648c6812101e219c421a90b507f2167c31981e3019a01ac30c918d024203c433890b5086a0fe4319807f0c32167c88080551aae1c1437a87730eb2144425d86cc819b186409080f10ce242d42cf807f231a1dea035c12101e219c430c918d216a167c035807f0ef501ae09080f11aae1bd4382806b029619c430c918d086a0fe431986e5216a167c880850d042e1b346a9867509b21f92035c12101e219c430c918d086a0fe43198d570e0a1b9485a859f2202143410b86cd093e19d488f85cf00fe0edc07980eb2436060c07d84b7018e08048ea806b09ba09440d880cd1b2a3a6c6fc81751d59033606681bc8363386c6c48ccd036106f66c18dbb037a06c2066c0cd0aba3882066c059037a04bc0d88bbd1b22361c20f80cc84a337dc75e8e231dc63aac773807104e606f443940f38c323cb42cf40f18c324634078901b0dca03cc282866126ae0fe437c870904023f02078c61900fe4ba42d28251072203c2128c1210c324ba485a866d0e1246348aa83f90afa1a7c2d280f30a1a19d43879155016e16941c78ba719a219647e040f38c3209442cf80f304a318648c6869d0af248bc1ba82da81e7048412986650c32463421a83f90fb22bf46a986e50cc2140c880805500fe11ec01287590c9a03cc43b932281e703cc16882ef0626094223dc07f1e59094e30c918d2202406c090807f0cda094c9ab86f50e12030c05b843309c214446a9847b15c60aba129c3f90af23f720ccc52117f5048609086190b020662090c61903322c2c1b384290dc615e48aa90c104a611b4090913b1ec6085e3518f5b02024dba0ccd1b324262c32090cb0b22aa0154214807f06ce15e424792ed042e04842578758824310a458590c10c3215e42c082531a8e2c2c30c85790b02094c37181990aa22c2c03f85790c3217d48c581208b030f34585448f96160664371848f0aa3198c43d448f817e45542bc86190bea080480c44718caa16a455d43bb8a66351c78e890308e2123a0b9cac1157a21848f84051889a1252026c3bb227a0134028805f02e50eee1dd855100fa079488e8b0b1dd648144258f368777079480d83bb0ce1158e8638ca10cd915460b986f50aa2052c55f913c8aa31c140b9c1e50472406c88e863702e514ae34485c10d0113963548812894f2dbc23790188903186c154826b17c22cb4898445f88be1ad429e84c5188a129c42944758d52478a17ac339005903360668cb884fb11d453d8007012609f42bf82f5090111d623a899309ca201c24044e58a4e130c26f8f5714dd11d623a8a6d09ca496434986de88eb14ac73786df0d8611d2295c5230986137c537853d0d6e117c2b487fb094f1f242534481890229e213eca7b000e))))) (q (q (q (ReplayFast.packedGroup 6 0xcc70783d500c63a3c2418085038e12f45b98a011e9a009c8678bd50126051a042c03302c100fe74a8033076e018c1df8e8e801f003c7464035a7ce43b2007c0530066059c0198e0f00a63a540078e8f09063a5c0088e91005e00d474c808918c6376c03d8409021603bc71740358066383c0078e8f007e3a5c0e4802f010e10b47f48e8900a60044748827b006a319403d80791c5e069c4498ddb10b610243fe40359d163a240088e910bb2187c0198e0f1d2a3a3c24183bf0caa0f5453c858b093a42945e9400f810e03240298e95079603440198e0f00623a5c0e4802f010e10b47f482e90e5641b40078ddb0336021401a824a801f1cac7f687290f0200cc7078031039200bc2168fe91d1200447488079259e0c6c6318243031e3a64118800f0211021e029808b1d29018e507816080a73a5c0088e9100ee00cc707802f22ba12b4747803f06be021c74980d9083a100406383b707ae36149f190ff0e521ccc2c980630f761dc474283ed00a6246c2e78e2f1d1608ec07781b30452141c26982271d11031e2568437075a0074019802f00da20b40ae4087886e031a02cc05900ae3864021c1511b0900e62f781888023004401c84ad0072397c00880331c1e010c7a083fb0cea13ac1eb8e2f18ae361201cce5f0072021c7494043876e0fea01cc0cf002300cc0088ddb006e010c0738e8f07a200e2073c0e7031e397c0198e0f1d2a03ac71780ef108e1d3408f40e78022039c6ed40eb8cea12ea073cc6f006d004672f80370066383c017819b00220f542188452819f10c401780c787a6114a01dc0331c1e06fc07d8e5e806f00cc0b34035802203240088bd70fce1cac7f680351d16015401b89310b320f341b2842b218a3cea01bc42f0cce40e201ac24300aa00cc7078037048e3a2489e81e50b361664084828b047e03ac93a8516802300cc707801101da38640778e2f010233546604011802200cc7078037006a031c01d8d8521d62f5a01dc03b002100e61b391211e8100d601c80110066383c01b8e931d2a3a4420380351b0a00ee01788f0806b0f1c01a40398022397c749915d010d004674980331c1e00dc7478c7d141a361439c874d00220ee401c40119d263a3c50687390e9a31f46c280331c1e00dc00880399d2a04240198e0f01da00e2008ca0d0e721d340678483108e004401d40c7876e00bc063818701cd031e74b83b7086200bc06384531d25061e1db802f27a63a541e392c31d25053670c814d0e9a04bc0198e0f01da066c0bc8e8f108e3a541ef81d682f3127c9d0414d8066383c0178739222a10244a98e8e825f00cc70780ed033600dc424933a823f00cc70780ef03661d740bc84eb1e81043e1488e8c81ef355c1f892e881cf3efc6c240c99f7a361201acbd7019231ea019c0350066053474a4033806a00cc0e38294806700cc01a842b1cbe157c07b8e96806b00d40738e94806b00cc1e9803481cf00cc01a83d509860592019ce930066039c74a40f7897a1552019ce93006a13740ab814d1cbe361470c83cf1d1e4f8c39487bb0ac23a5c02980331c5d014e21b829d03863a44097854e80674f8c3948013036a015c06c802f00e603dc01987c11d2e108402940f7805e09c474685611d2e10dc29c40539d32318c74640359cbe03dc0ab8d8500a63a3c01a811f0786043a08fc0531d1e00bc6348ddb081e047c749410f806a002415289d4806b03dc0ab8d85021e014c747818f03ae3a4c01a8c7d1bb500d60c3818f005e346c0d081a51c5e093403981b314f2055c06c802f1b0a015c01a93e3210e1ca41a184410f8209c414b82b71d15093638d8d5e83af00bc4f54195a10a428a08fc02f0812445c27a90231d21043e07b812309d2397c017824d095a021a07bce9501ee014c74781951b0a0f040878133024603dc74a82eb1799043e091805301ee06547478e951b0a0f044d88d19023e043c00490e317420aac7469003281229e4680910081ef014c747802f049e03dc0eb8e930b6215342758d8527c61ca43dd83eb1d2210cc965855481ef093c74a802f20aa1c147a580f6849f093c74b42959d2e157c72f424f9cbe00bc2b0824d93d63a4a0ebd2ed038e255a029c053024626fa0e6c49f09420eb421b8e96832b00bc2d84187877a055c6c2403b881e00ea0c2c5611d2504be27583ea81f7315c717408b8aca3a4a017c08b1d2a00bc07bce9301cf159472f408b811612b4411808b805e022c74940c78ac2397a056c4eb2181022e72f80878ac23a5a01cc1511c3100be07080e51bb6361450580871d3203946c28e5f01c2376c0738e8b087a031c01783b700720f2c74a824d1c1e022c24883652661022e1e18e8e807306dc0da81871d2e386474a83c126ba3a3a017c72b20da03946c28e5f01c2376c0738e8b016a00bc707819b217e332c2eb80fb1d0900be01c802f06da1cac83680871d3203946c28e5f01c2376c0738e8b0166447c74485d7031e064c71780ad030900e6395906d01ca36140708ddb01ce3a2c748808b079a3a3c2048cc521fa00e412182470b123a143598e88811700bc74a80871d3203940458e951cbe059425e84b6811740ac53785af0dbe133453d402f805e3a440ca81cc805f031c21e80e71d1603846ed8e5f01ca36140438e990986061c1268e0f07a6053470c872b0ea21ca4813802f016e) (ReplayFast.packedGroup 6 0x26c4193846913da29bc07dc4df1d99019e8b1808a80c7022c0218a4500c6497c162806680c7002452c832701b229cc535860d00c607d40848a6d0f0e14a417d86eb0e7a1cb453b87ad10a2184c29540678e0a1f8c189863e80c703ec53c80d90116010c0048a5914e60424535860d0a4a042c53b80672706186c50b832d2082018a033c0d914e629ac306810b14ee010c07d8a7900ce3f9c031410b808603ec53c808b118628bc35c800914b20424309938314e2042c72540fb8086230c517800914b2036453981090c0e03ec50b8a6b0a4a043c30b85951489043e06c8a730c0e28bc35c800914b2042453b86231c0e042e1938a4481f7002452c81092006149453540d980860c4c06c804327120b3a06cc08b01f6002452c8201142e0cb4021810514da042453585290c221bac3dc810b01b213b2085c70507c21b6a084c08b00861a9c3548a7314da0416189812481ff4f0437f82210c3e120207dc3130085022e4c9804301160c4c13e408b8012074c52c4063824229d2021c06314f6024c53d804303ea034c099404394f6280c53d8a6b0d4a05d42bc8615142e024c3c88a2f06ee03ac4c9814b0012296453d8175142e0cb430a857901a6291402184c30b06022a050c2a101f900d630c91fb01420e2401a40f983a6060a018c03122a903562bf87050c261f6406a866e81df00fc07540ed8c320fe2075c1ed025207da073c60b0e85036e309857905b60d4418e40d994f236cc52c40d5a1264732030c33100c103460fd872722aa012a067c6a91e5d032e383848b1e45032618992a0818f0c4c07840b98c3e1b62050c1b12211022e6a984a681131fc44ff40878c460b92042c5730e59020e2bc934c81030e2c3c8407b87162c2a034c28b02a5018e0038a7a80c314b4308871680bb3f0461040318c2603e49ab402f805e00c2019c6b70a7a00ca02cc275215d014e0ea929b01b60d3a021cd11258220c430f87a507f900fe1bb879080771b1491940378e0a415201ad307215500461d3803100221dac00980d480631374a0a80d3006245547bb92270c320e3c01a8a2925d222d46808f3b15162b0430188b5074643c437a80370ce205ec0a1835d1ea214dc0b940378cca1cfc134403581a65054545803100d22a6429486a925d245545609227157a15bc01a88b5066205bc4d240358c562a2c3018cfd044a295a018c0d3282a2a2c01b85a50dee24dc54c85290d5245545608ac3074e2af431080311452111c4c0803514d100dea0a80d322aa2b0456183a7157a18842ba803114522a2c0098377071e0e2c1c38a990d5200dc01d89a502c62b0a01dc47301a6455456085590a62340407f92f102d2290408a8a56806f2a2c294837715822b0c3108575155e00ec430846108ce0204443905f02d220443ef8489020e069a018d41501a6455487093cf0c3a0ddc1c7838b0aee2af4018803704160d0201dd32d15822b0c54588610c420e6c2ee403781024cb41108ac115862a2c54c81eb0a5220543c78447083100c630e81fb22aa1962008c013002200c401b838f070e05542254037802200c40aa8402806b168434f909e806300441e888b90b410046a0a8011010622d2008c011005f0e7c796401f861e007a008c3d10022011c00fc027003e00949c3401189ba04ec23b802f09820f541d18b0b004e00941d38047282a00c430c910121e21a7c37a8709126e0b3400389b11a820044926884b05960a32019c6a920d100c610083a71616190423b801f004a5054166844f000e237418782b119d23b1c7618e1109062a62017cb0b282a1a4409891010b3a1bdc30e82cd01ba06bc18781f5000e33a413c40118172070c082802a801f397c0078185006e0f4c01780311d1e0044748800f084606dc03b80331bb600d401d8d8500ae065482b403581a21d22019c037005e00c474780111d22003c21181b700ee00cc70780cb0812016401a403b806e004474890b71bb605440a64037807e3a52017c02f006e127c01d8d8507aa4eca01dc271001e010c02983b70066383c01783d308563a5415c80131c3200ec062405380623a3c1e1805d006e127c1388033001e00bc2158a01004603140ae803b80223a440df9369007500de0188e8f00a638640308d8500c600dc25a83c314dd018e00783d30abe3a52030c3d500a638640308e8b00c63a2413d88cf1d31018e0298e1900c23a2c138807d1d1a07143894061805e09cc13b8e8d1d123a6403e816a80a700cc707933b00863614097884f1bb5010e7b0872f014200c48518e8e806300cc0188fbd02b900c60188fbd1b0a0f2c74a84b5274100c601f8e9500c638bc03d8053037e010c0088e91001e00cc707802f00ae00c406880610e52086c138862e80a700cc7078e19010a361401880d100c21ca48138052810b00fc74a83d900223a440a68ddb063605e453784d909be0f740a5845080c700fc74a800f00223a440198e0f09e2315c5cd8d850eba2ef40a88e1900a705e499d403f8abe003e0088e910066383c74b80531d2a003c20e8e93007e018c6c2803105d21ca481380851d1e0f3450783651c32073499d40859d2e014c0088e91001e109474c803f1d2a00cc70780631b0a00c4174872b0ea6106c017848306be0e0420483e51bb6315c03c8e2f0386043c06240639d2e014c0088e91001e1074749803f1d2a)) (q (ReplayFast.packedGroup 6 0x1d44b58d210bc10136838807c807b00f42c48b2e807b04f401e804d026602bc09f8b1f230220ba099c007026603a209fc13d007a2974026c0e9009a001c099c13301be03a2099d04f06c502ae78487d12695013601e804d071a29fc88788310ca226c43528a47064e1cf42c790f714f901364d886a50c1a02ac026884110621cf41938a4881572a3430689b106fe292c1938b76809b1ac405584c91a2d00f62dc83a70266013401e837f152500f64d88a3b114e1ab4549860d09a234f4688876d106220bc40086510f36088c242803d0d1611942318f7105c6434c0ed84f282670c24074404d827a01341d385b9172901360748309009a26c41d38a19026616e45fb4133826616e459a413389a234444178f1101d2001c3b68f9f2656187c29b8cd902660c9c5b0853110da087c0dd8b65012216f40ff81150e8e2da2099c00709a21db430f8cd91a2220bc7888f9f0a8214dc41b87bf27224cac41c87b9106203a4097805306920a4c13b8133127e24f483541338a620dcc55f81ba809b02ec02682430b121b3c04985c70266037e09384e307750136121809301d2001c06f85c3007618cc714804d050e327492440fd857e4dd418193991f61037e09e80fd1362183c2c480de81fb0cb42d9407f80fe02ee04980e880ff288430891cf03b21a94375873d0f7220c44ce807f017615b454840bb802a048c2978d4724da130c8878a9c80ff01fc5d4822d16a101fe5fe8a4e80fb01f403f80bb017a4242027c123009d01e64f781d31731013e26c8e0d00f2013c19f842b1ced013e0888d3108d6013c03c813f137a4ff41b2839702a605ec07e413f818204fc31a84c080f3351c69881111eca01e40e3868680f3351c3a2404f824601e408888970ede26f4027836500550556088800882a71364235801d0c020dac37b9174822311ac088938482a3185c2c38235028504464958111070a11ac48886f709261d6c95a411189ae054409d811107a2057a0a8c013070a11ac4888f44829b1c243f141478ed63f0c03641438bea31fc2f9413794d2074c4d2413194d221f44d240f988ee0b1c1ce876b1069039e2628ed8810f0ca4073407b864e202a02bc32b0a4e14f435b807b0c1241a403d8447093e192c02b8ebf086e32d46ae4057865601ec3048447010e18a429e864b1ae233fc0e7842b08a20edc22b903901ca03846a18c79193e015c5eb90852139021e085864b0a4e14f435b849f188a2d9c172885510ae1a9c26587230f7e197c2b580871af635c41ca842f0c8e115c2d380e518f230f42e68730810f063c75f88231aea10ec2aa81c319ce06440c98cb718d2326a03dc07b01f2021a03dc07b0656149c29e8131029a04dc0a18f9f10a204bc18a8c0682870c5459a84e71f5104de29e86b70e020cac293885110b204bc3dc8bfd172504c61958527026e03e40984137831e04dc21f807a82632e4c5c188030d4e112405cc4cb2619021e03d8527031e127c098814317061124265808705ca02e45cb4143887e04da098c07b029a128c0988bf7246e440c5ca413180f6051c25190af10b21ee491b8bfd172101ee195810b0262050c0a68abd028e01ec5fd41478656149c29e86b7098a051c3fc88510ace1bf43278032828f19449da90f70bfa23a20a1c32b0216149c3258bcb05e6051a098c32b0216149c29e864b181a0acc3538399025e11a41ff8abd0ff22cdc602803317f6065c5e582f3028501ee1958527031e4d1409881712002188c085807b182904c609880931809053619585270c4a3ae41cc88510fda436c085845f029a3014606934517f50536312852706560e6475c885110ae1efc22f87ed21b621643dc853d246e05345c881d30ad619741a6414d8946235460041378d6e04dc0a68bc70c4a20240048b82829b04dc2938449028f132c1f7413793d216fc4ea41318a7a0b245988b6113ca3e7c195885110ae04bc3df8131028e042c09b8c04828f192c5e287570287132c2b34137893e153425184e7246e2fcc19c912e8263279c6008b3303722d8a097c6a7105500c60188d250e120ce403540f183f209ba02cc029063100d68fd83cf006900ee01d89a3025629e40988a6700b2041c0918a971512133c293830106f23e4202cc12f15860c4c0988a670076268c0e9832f0a4e04ac53c82d71f2a1a540788a970d52133c02c403b825e2b0c01d812706260b44350925880b304ac53c82f115124bcc7f78a2704021e8a01dc131007604bc5618313025629e454b84cf0672016476684df154504ae01d8a3f025e2b0c2738313282a2a8c0958a970ba6235409b89a282573d1c09593c8826304bc0658ac2807704bc561830b14ce04c4551812f1586137c097803b158504c68b189a303a60cbc1a591810f6104be09791a3154504be458812f14ce002418784ef027a2ad406981fd040a4e1c1c38790825f077416c812f0986342426a8f9d08d6010c07487c7156904be36783430e16344442688390a761ee45568c3113460d442fe847d14a904a628f82e681ab18cc06a41258b9e001a08fc30d03c5045630b85128133209c04c408b865a022a087c51d19310086010820c8217133412441098dea33c2045c60b04a9019e10287ee80c715fc140404380860c4c02180d900c629e4539800914b2019c2db8a750d8228bc30381090116046c0638829148a) (q (ReplayFast.packedGroup 6 0x10402c805d2736136c73b4059a5223582020c041000200340318071233237e2020c5f1000200e42fb800d00fa016c02c804102fe05bc02e8625114d01062f880390bee010402ec6c10b6901064538383072a121c3618625008101662f4800100721c14337842900b233aa02dc5f10002016c3828347047200a402e831880b7016c03e800d2332023c048865309be0102048c071011e15746fb408f80e237d202dc07d0be217a400080390bee003485381a30342018c04786f91b9a016c04e80910aba398473280a50daa115423840a581ba31d204ec4df173a0102048ce8118e2195c0b7817f1a1e39e202dc5e90be200e40478dcd0abe0244020805b09ce0fea048c55f0ac2137c08f83391dc501f62f885e9000200e400690a700fa068c031808f0df2373404885610abe3be436b8ed681232e740b7817f1a1e39f203ec00d00fa000401c8071012238042ae84df1c050246006807d00e2000401c8dd9007201c42af8e0309b6114406a8d6080fb01c4000803900fa328c048843d1bb2156c04e804101aa4e6a04ec53d118e26044914091807201c470085611bb101f600085f10bd200e42fb90a70346018c04786f91b9a01045ce85610abe3be436984552735010629e8964801b0004020803900020104006823d047e030c8b0400d80820004039807100ea17a42f8800d1b9e39740318e59011e3734720865702de24bc48c85311dfa4ae435b896480c717c46b1880d0e0a1754704400d808217a400085f700c6003413f91cc801b173c00680f31ac5003600680a7014a01cc0388dbf1ba2370c5c085a91179018e02085f10bd20004039807100c6372c72d808f00fa373432a8e3e811f1c14339834721cd018e02085f10bd20004047807300e21584031807d0ce60d1c8738dbc80fb05bc29e853100f9023e37a870500c605bc29e807d9dfa2592031c561088e230448f807100ea04fa020c07300ea299471d80630082024471b808f00fa157471c408f811e0102048cd630852184c2c285f50a6213ea047c07500e638f45328001011e358c1588e371c62195c01d408f8c264e0c8e48584808301cc03a8a650002010203ec07300ea1b5c719406380e601d471d843514ca01cc03a8e270ac2157c71b8e3901c2139c2294041808238dc2b08e268003018c03e800105da01c403b80751bc637cc4e8894080c701f4000807100ee030c17691971be5002e36186c1273500060008f40800701c403a830d1bb90006298807d00e601c403a80011b824c646e3400180fa01dc038807502fe00046f18d0f1be5000633a91b1000611cc361818102fe0244372853127ea01f40c7806f00e24b241fa808f0932018c08a823321524ccc4a5885f0002137c00540038006208c047c0b7030201f4037809d252a0fd430b86e50a624fd40d78119037603c411a8cd91e86023c136409d80fa14c4037807700e201d42868de3046a0274685400380de01f4372853127ea000c04ec119035d018e30b807700e201d417780631bc617b414f40638c2e0fcc5dc8f4304d5000e30b818102fe018c04e802b01e208d466c909305de000a04ec6170302018c0bf8029045e126a048c46d24b1023e360894a80fb023c30d938300fa339438287e3136205443ed8091127e24944858951064e1aa439a86030c1a25b469c896881231c14039807709f214ec3de8857012224847cf84611bd2236a048c07300ee13e43de88570fea1eb429d80751ad23e7c480890511b225ec3628fa711fd023e0b0807d0a62040404e8949011e29e42218162811f01f42988101013a24bc047809100de01cc03a89191ad21eb442c90af12ca3bf42a4886d0a6e03147cf88f5061a050419941638a62040403980751c6e393c12f825d051205ac9238372813b14c4039807700ea02740b18e551c6e393c12f825d0512343c923869901820dcc944416380e601d42248447126a24046b487ad10b242bc8bb893b074e229a080cd6311924bba04ec07300ea247c47d8ce30f9641fc8b1832511b501f604e86f30e0a04040b8817f030205e40b1807d125e05cc48c4179811e024403185170be608d440d81ba82e7068403980751ad21ea43d6878310b242bc0b98ce312ca4b2429b8f9f023e23d20b9c181011e024403781631276018c4e182330be505c604e870502c301cc03b807100ea05443e5816f12d6247c4808161127d05be039807700ea24bc48c897102c332146b4415180e601d483f8151124a35a448541518fd601cc03b84f8820346c4080809d0cea1c1437686f3034202447a0921b0a1a06ec1f9806303ce3d6c46686c50daa1b4c7bd816082030db4037809d02de19d43828d630de60244080938f02a206ec27f83f682a3023c0a88cd902fe0fcc1778f4282031bb40d18091046a08cc2f8802b232e3c5c08086a30da639da0b7c09d0e0a01dc03a81630a4a01f4497898312320c9c8b5820b12f105ae292807300ee01c403a807d125e260c48c86031ad210543c787aa80fb01cc03b807100ea25ac3e5907f00fa24546b4892c82c701cc03b8075123e25244a285e1102e1eb46b48900813b06840d18359013a099494f415fa33646747db409d99ca4b84372873706760abc120400b813a002c03880751b0237943a58de082a722dc35c92b8827f022c933911882670cac19040af819622ca03ec07700e2) (ReplayFast.packedGroup 6 0xb40a5861901b200d4508898d01d628c201ac4d50ed900b606592610e0a02a401686e100dd00b601a840a80370a3c82e801b012a03c2011c57926ae0a1c02e401d8c32167c1f883a501ed0006000906a8007010c004801d06ca45140018023005a0c14699940910ee0572016c023003a000c1b29145057e0c140a081390ed61e4c02a82d2804700740118365228a0afc00483050282420c94182e115ad000e1b29145057e0024001804913a20632011c36500460d948a2800905c234ca011c3af075a0854175401d80b60dc400e82bf004600a41b68077005a34a4013836f0efe0ecc05b8003276e0c143bb407780b60dc41b7801d004e008c01482bf00120c140a38d290efe0b841d9405b860a01dc04191451942280403e876b00b60afc2d68d05111e255a041d1451942280403e876b00b60024a0480f9057e476c25c808312960b3a041c009105101f6072800280ef45143bb8003016e0ebc1d6807700b6053c16e405b857e34d402d82f880ef02dc7e1821280eb0ac484b939300e601d416190e280eb080430e92a105ae07ec025407380e619ac0fc938680e707fc8194071867e32d2037c3b3276e40ac25980c3016e190a00fc0c7024635ca00cc019003d01962dd8aa880c7490c50f406180ca3c3202dc4b91069015e9bc8fc880831ba44f98b010f4e235c44093f112ea253417f898880731aa45dd400b82aa013a001c3db03dd0006444800b0002000c4288faf10621ecc688855f24ed000e44487a50006002a006c5ff0e79002e446800108f6228c01c803b001a002c0008077113a344466d800709aa2254041804280732234000800b0072024c36885bd114e0004003813d00de0024451825101022264264889480731ab4000400d911a0024006803900021a940378075114622440ba80d300ce220c0fa884b03da217201cc001000e00344468009000201bc45180d30af218540fe8205061e07449c3400d80822232005c88d1062002c01c800d008311ec000400d8f4a0004487800d012623ba01cc001106220cc049800102ea1fb43d2878d00021a9403980770072246445d87090c3213e4485835110ca018448040398002034c0fa8039001a22da01cc07300e201d4194832304ae0af430888e0801b01cc03a8324801720c43e2807700e225ac4484001801602bc00688db000222fc03980390ec641fc78a88fa807302bc00588b30626003446d8039000222fc198807300e201d4293819d033e041c19c88fb27821eb442c90af1f3e248c2af856109be3b8c01b85f902cd003601c80af0002002c45f8331116601cc038830d0a4e01040cf8107023e248c47d80570019010600580af1166085c49086a90ece00e4293830d000222fc47d8087001b3c04497400b8072074c01c8ce10ece1edc9c080388003002c000807300ee010443884f90fea1eb40064041815e0104195832f11f50106293800b116602bc039807700e2010449284f90fea1da40cf81072476236c0dc88fa808302bc0058ce102a21d8a005c041015e002c497800110d2247c67186090f961e0c83f88fb0a4e01cc03a832b064619fc38c400b815e000402088690016185c459870515fa248448f88fb0656016c954892880b701dc038860d06fe11d43c182c0808301cc03a8039065e149c67087630ed241fc6b4890100b2243c005807300ea00e4670876320fe35a402092a9123101663538392808301cc03a803919c21d8c83f8d690eca1e0c03b807112d6240201cc00110b9002e057807300ea00e40058915125a35a43d5876719c1002e01c80af00e601d4020800b026623ea005c52700e601d46b4800b0c062402020c03900ee01d43d487ab0f121d9c66b85e5114e02bc9738ce1125100e6000807700ea21e400687a90f12335c2f2887525ce229a006c001015e01cc03a88651ad221a2005c07700ea0cbc67087650ed21e24006400380e601d46b44001916602bc00083070002000c039807700e237ac0058e448003000c000807300ee01c403a82f5067200e402088bb065a39347548df31ab2068c02c891905323aec13f82b480b301dc03a870510f6189c4878b03120224542b985251a590106000800300720ce417a807300ee01c403a8d690f521eb47268ea91be635640f08859034639d40208f9f1dc21c0402c81030d561ad404581f1114e035447a404180e601d46b487ad10b21eac3de80770a6e010427c90af11d64b2447340418a6e01cc03a8d690f5a21643d587bd0f52078403b918f0c3e010427c90af11964b244634041857a0c9c03880750116156c375886b0bfa183c6af81f3130611bc4bc403980e601dc45f88fb11b60ca481287ab0f5a1ef442c84f91f3e42bc49285372592248a001c00100e6000c29b8041007222fc47d88db065240948688f9e8073010419c8039000619d429b800100e601dc038807500b222246b492b90f521eac34186b91b8e07843de84fd04c2022c475938311e90166039807502a622ea020c039000619d43628ce500de01cc038923b02260c1c15f88c31b8a42ec7968c088073000c33a807300ea00e419c8e34807301cc03a830d1c6500362f1867b0dd5002e0d0923a8007003400181a1001648ec189833900ea3a8a001c00b00e201d46ef80030671002e0068001214e00e40af850d001607c201cc00d2332000401c85f70be2)))) (q (q (ReplayFast.packedGroup 6 0x416540f180022dd2077c0010db903ae00092ba81d3000415940e780021042072c001022d03860008ce881bb000458340db80024cb206cc001253103560008b0e81a700048f940d1800221fa067c00112cd0326000895c818f000460f40c180022d0205dc00116e102de0008bfa815f000459b40a980022ffa053c0011731029600089a48147000459d40a1800222d204ec00115e902560008b6a810f000458c408380022db2040c00113a501fe0008a5680fb0004545407780022be203ac001154901ae0008a2880cf0004534405380022902027c00113fd00fe0008a98807b00044fc403188da0052015c17b00e9009e0fe88d30047009c033895e800f0d5c9208d670dda1bd43508695157e22b2000c007000202040184007800200f43678a83000e001403f804f010d001e018803d114a138c0374001807a26c40158007133a293c54884d10d5a1b4441c87b9106e1efc4178f11007a2284541803f0c9601ac8b4861102b2008c5308faf21ae014c29f85410dfe09dc000406b8d5a1b444178f11007a0c9c1948a610046288201fc03d15061ab436888370f7e00c4095915b0b7a14f455883a71539001e4d88175000e292450984d100d601f401f406b800e29240ba8a13005602541968a430456292c018806b025616f41d38a5080d7291c445817501a600c403380771096020c5294007805602540ba80d30062001c1938329110a286c50a822b143a2864035803b00ce01dc4258a250107489400a406b806216f41d38082800f034c0ba80311362027400385df048a019c268884b18860052003c6ad01a607f40ba86a50e7a001c428806a813b05d44d886bf22d2001c3c293f104a20d5204ac1751362265c151898b09a200fc3088994805700f40c7802b05460cac0ba8a4e805726c401e802b149e29240ba84d122d2284c03ec611148d00ae0c789b1007a027401d807d09a202543568d1122d220c441788390f4a3c443dc8bfd14c2056401580ff1471025604e803b00fa134468888390f722ff42688d11105e3c4435689b1007e00c40698175012a07f42ef860500d6006417b406ba40a01ac2fd812d0dfd01f601e86a515221864069817503ea286c0928a7d152a15e403e8b0a813b028404e803102160e9c546409d8c9626c4268837509a2192c4d8809d007f00fc6fd40a1936200f42de8ab11526020c35684d10c890276304803d150605d435f4095840a034a049c16927ee0052048cd450029023e6aa814c8117143c00a403d8176458c01e4087a3462a72041c17514450086014802080d31c240344025804a356a03ad38f04661d1a037c1271b46367c78e83bb05fa249c3f440698c360d42031c33d04c500c6001803080c30afc1f4937506061d3c8ed4049827612fc7d240318092010c2e480310075017635080608093001c36780a080471c24154861b082e0d4400ac023002a297a011c0090092505400a80490a9a008c5d1853d003e0c4c27380e714b5008e91b8048802b01a45538015009200b403192e70d9e287c1968022802b0054024810500ba1ae403192e7005a505450f8c67151e2a0435f832d09c9017602e8a3680c70d0c02e8049002a0ce418980c900d22a9c01680750402018c75a4069802a458c51b834305b2012419c806900de018c254406f9502149403486b9002a00ec44f806f153617140218c67088e3d24262810d151d01be024806900761714a0a804280d3005402480690d2a3c9a034d12d0091016e2df80428093016c5578015000e01a4037824300922a9a037c08300d201bc553408380d22abc003805b002a012457d4069955e017401e405b955e01a452f803b01061a940ba8a1f2006016c4338a8e810700ec55785c3154d01a60348aaf00ba04f203bc70901b501a603b8aa7155e01bc2bc86150f22034c0048387028601a411b901880ef001c557406f82ea2aba032c0a31e7e42ba024c579009101768b1801480b717240408042802b019400a923700b62a9c353899b00ba297c50f860f10f9017602d8aa700ba01bc01d85b7155101be00a806f062243ea037c01500de007c29a406f8c3649846af8f4105e901761648a81002a017402c87b900de30c44cd406f887e297a00ac015155d019600a8aaf0626010c03785c500761254032406f80b62a9a031c0631559016e02d861d0402034202dc015155e01bc02d92370076297c031806f094601dc02e808715ce182c041408780c601bc02e86090107128c0678a8e80ef451c5f9852d13e101be02d803b0012018c02d800300861afc5408a37088a1ae440f861f0c46094c55540238012000c557803b146e297c031848f0d7243bc8ef8aa90c3e008c555405b802a00b455740158592017404980e9002a2a9c4cd803b00b601ba00ac01503ea01dc3528093000e03a43098aa71336287c540857901dd01f61bb80ea80ef024c0ba80e9154d01be0ba8a1f01a607d43528259150101764cd832b149900ae9ba802b04020172015c0190bfa1b8c0158d0d009b0aa4084402ba6ea00ac100830b275d00ae2fe804d26ea07e41f4802b04020c2c19e80930565017618190fb22910106020800280b7195432d8ada80a3030405b8050806305d40184055871a0662024c2db063900d60fd82010e4e167c2bd88768063000c0038b0b06ee034c0fa80350c3e00c201ac6a50af2) (ReplayFast.packedGroup 6 0xbc0fe8205270d00be01d8015003a26c4006801b0056150c0358075078a0ca403f4027803a1f3c00e89b1001a006c015802f013a031c0138543078a0ca4041402f801a4de408381f5003a26c400d802b01e201dc013800101760ca41d8837f0151009e0068009003600749bc8107004e00ac064828301e2033a00ec00d0012006400e802f00224fa200ec00d0012006c07e8863003a0e7c0a2401d801a1c2400d81f5000e150c052806b06b601f200ac30f001b005401d803f003a0294033832f0d5200342e7801d01a6005401582090dd61e7442887ad0072000c069832f1e5e0284070917702020e841314039a00601fc02991770d7202aa006c07d007e01fc3bc802b003a1aa406980f7001a00e423a88510f5a1e2401e86231aee261405e87030d0a1adc1f18537063e024c52e403d803a034c3bc80f7001a21443118d77130a02f438186850d6e0f8c29b897702d2047c0858074803b458c03f806700a6007401ac07d0a5200fa00ec339002a0144015801d023600ac014820b0a8500a6193922d1c59007607082b1083d005603f802922c600a40018015011600742a1802b01a603dc39e8851006a46a40278c91074e040201ac08b003a150c00a80f70056034c02687350fd605b2014c08b003a005401480f70a8600ac0008243006a028c10c803c806b118402980d3057a086435c808101a220942b9807a80530054033802b010e046c0d4816900b10056045801d0a8600ac4d8801514b60c9c0268735010e41fc8b1811b0ec2028a00ec61b0069005603e86a9005600540898102802b022c00e8779002a34e40004015803a1de4045861b02121be429486a900560dfc033832708ea00e439e877d0f061eb4428801502022bdc71483e30442104c0148f09215e01541d380c08053504403140158ae2165c05081f5215e040c00a8074803b019c04585cf010a000429486a90c3600ac19387430f2a0bec0fa8595014e0214000837f0c36007416a82bf00a50076294810700961224014845d0039021630d8084811700ac033803f00d601f4354832d007214a43d6808b010e01fc04f80a7a2c6014a04fc32d0e7a21448c7826722264f0430f81690ef2088404f81ab0559022e01f802b00ce01ac196807d00721ee40528bfd00fd00ae015807d0c2201aa042c1fb0402082c025872680b70004306807c8057016c03e40158216005408b811500550056089808b002a047408c802a806b028401a405b8c1a180c0a18000803b02b400e40498262033200ec125245e0052005c4d90015004e04287788017029c00f8013000201f4034800b00d61a9c7ce80a501fe41e2005c01f0016004e02480130246225c2cc838907220844378801d014e007c235805b02021b1c97140498246084437b84d9014e167c23c89b6803b048c44b84d9072218649908123014e34ac37a810d015e166400e80b70d8e0eac024928b0259012605381230c324c8469586f5015e1bc42358e0d0982101402440b7824634ac37a80a70c324c842b140af8c32489c2b140ad81ea062c4558d7c814f0a141d3801f09ae3e7408880a7000a03ca053c0a703ea004c48e89270359029e26b8f9d003e000408085710222037423580a706ee4e12053c0d30e59016628d853b064e0364646868301ad014604381130dea0164306860300021de40288d3901dd0166043805901d203bc69c80da80b302540538533016e021c07381130dea014400080f900b22bdc71483e30442043c3fa87bd0f5a215c97c8f0680a3082c0a580d522aa2c2c02880ad2409021e03e81130a66021c07380af0d5200fa057c51920d203ac28c87351e2241a434180ae81cf14ec0894087822614ec37b80e70a66044c08280950106082c000805900ca02ec0c7811b22c60084043932b204221440bb87ed0e4204a415d8779076a07020a1cd390ef104161938066815f146437b8f2b1e521c0c30f93d50ef1016635381010ae201640898533015e00fc03f80670a76183435a832709c9016607b806700fa040435385890a32183402c8735275e1ee47888105205a0a9c1a640af816e0254230853b0d6a1f3415e9163015d0506086808a827f074c643413d8062043424b405b80b600ea021c3bd008504ee1e4804282730f040214137878e010a099c4cb008504c62e28042825b13ac2a9412b89d63eda00ac5110029049628a8014823f129400a411d87e6005208cc17f0029045e2a48014822b152c00a41138a620052086c52f0029042e239801482131b9400a406f8b0601ba05ec51f07cd014605e805081db413c086402d805a03b2078c5230f5d00ce291803281d71ad408040d9986613da062c0d90a7a36d452e408f80120412034c37b008501562218042809b296c43e803c8037002400d8779009a1ffa00dd3490e12186c15485cf003619dc22692a526e5006e10180010ae603142809349087a187c00d808f00d20e9c00a89b101d649ec078831700aa116a00dc7090c3604749a482a90b9e006a062c7090c3604749a4863b20e2140422680c505520cd49b840b98172010a06bc8510e0101ee15e86b9064e1cf439a906927ae01ec3ce907f0a8e151406b82df03be3c22000c001156d01060008040820b000409b4103800204c203cc00100f1022600080888203000455e40ff8002123207cc0010fe503de00085d081e7)) (q (ReplayFast.packedGroup 5 0x10c6698ec88027000409083b2801b000400280bf098600340b2803722a500460008e6b09ce3b34008801b0abe3b3a008c1bd0001003606180b5000a11646c581371d95002e0218eca8013362c09d8eca800f0ce40658000800717ac0014005800a00040de800700121a8434d86950d3e44b436d86f305ae0f6c02380b10eea16744568049007500267ca8000800f00040de804502ae01b47a687d4800b0c4c000c007000204d4002806b000e048c0058001001a14ec048837700120434018809b050a14f40548089009e015409f889a800b00340038123000a0312006c0010012001c005804124f60a14380885910ae1ee43df808f0002002400280f301a6001c142800b06961f842b44009800e000400280a10a6600b42c1863f039611fc07082b102b6166c1b0820e8003000400e80150003016c00680010d4e0014003800b0012034c07b86eb0f7246a405d8019009d002600380ed00110036004800709c6048c09e4009800a001c005800901a6003405480790d6e04cc1be400d8012034c0118005002e0004353800700161834034800d01ee1bac39a802100261cb43d68f110176185c2954009801201f4000860d0021008e03e80230002164400480118a4a001c2998001002e1a9c0018127002200a40294023800216443538005000e002c06980f7004201d2006c00100d2001407980dd0d4e0154006402180aa02e2008c007024e413c010805d1e3a130c00580bb0022025402a83ee803b0074004c0070c7e002c093904f0a6601bc67681af013202cc411808d2636009438e812b137a49d4004401d81be001a00cc00517fa019a00bc00500cd005606e80010d4e001408140118a4a0252006c0d3000e002c05c808920e900260188140800b0014003c019001a00241818015002e001c072802b007e00440198074802b003400c9379020e4dd415f83e90606005c00380e5002a00d401580012732081c2db81e909de040403086c902920be43b58bad08ba00fc3e7890c8033014c00a807f002e001c072803500320004257907f025e214400e81010d72463c9e08d770c3e08843bc857f0aae0f8c2a18001000e005c035803f014a038c03e4019803a040400680170012218c19b830f00320b3c1d08f2c803b005431286b500fe00d400b802b00d600fc19486a91c0d006e05f8f96800f003400b830f000e359c08d8357040a017c04b8c9300ae0d4a00bc00d0012005c0be8000802f00542db8101002e0284006830f075201ca00bc07d007e01d400b80650001005e00b800c802b00ec0158015003a006c16b8107007e1f3c0788074803700ec00a800d0012006c01388630046) (q (ReplayFast.packedGroup 3 0x304c002c00b04b6000424a8451000a0022005c00104b600146c5800b001e3b2409c80fa801f000412d80051b16002c79d8ecb026e03ea006c5a70022001412d8d8b001a002e94193b700163b22006c01104b600342d3821d001e005400085a70872210c32340118002497400085a70022139c000800d1e4a201c3238369067e10ec0094011800200442738001001a169c10e800f1e4a01c400ac5a91da1004600685a7043a003c00880150b523b6c2af8edc802b39cc00685a7043a16a400740139d9e2554766401189ce0002006c001001a096c91b8338801b000406180b5002200146c5800d1d9a137c00984591d96) (ReplayFast.packedGroup 1 0x83130002000c0038001000a50540008009001a001454f801f09ce3d7454940098002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33420 : (runProg 6 (evenMask 217) (s33420,get4 s33420 0) p33420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h48 h52 h63 h64 h76 h80 h84 h90 h93 h94 h99 h102 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u112 := (R u48 Z2454 48)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33420 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z908 90),Z5032,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1925,(R Z5726 u102 102),Z1925,Z1925⟩,⟨(R u62 Z2777 62),Z7030,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z247,Z4116,Z247,Z247⟩,⟨(R u71 Z1161 71),(R (R (R Z5140 u20 20) u84 84) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2145,Z6032,Z2145,Z2145⟩,⟨(R u57 Z2939 57),(R Z7479 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4379 u93 93) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,Z5298,Z1393,Z1393⟩,⟨Z2325,(R Z6340 u80 80),Z2325,Z2325⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z632,Z4704,Z632,Z632⟩,⟨Z1734,(R Z5581 u93 93),Z1734,Z1734⟩,⟨(R u121 Z2547 121),Z6719,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z5067 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z5766,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2826,(R Z7260 u31 31),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4165 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1210,(R (R Z5161 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2196,Z6092,Z2196,Z2196⟩,⟨(R u121 Z2963 121),Z7637,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4431,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5441,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u62 Z2358 62),Z6428,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3333⟩,⟨⟨Z683,(R (R Z4917 u20 20) u84 84),Z683,Z683⟩,⟨(R u99 Z1794 99),Z5615,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6886 u80 80),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1075 u93 93),(R (R Z5100 u20 20) u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u48 Z2038 48),Z5826,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2872 u127 127),Z7350,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4211 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5188 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2238,Z6184,Z2238,Z2238⟩,⟨(R u121 Z3046 121),(R Z7704 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4524 u102 102),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5479,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6516,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3385⟩,⟨⟨(R u71 Z745 71),(R Z4973 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1833,Z5650,Z1833,Z1833⟩,⟨(R u52 Z2674 52),Z6920,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3661⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4056,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1112,(R (R Z5121 u20 20) u84 84),Z1112,Z1112⟩,⟨(R u57 Z2089 57),Z5956,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2908,(R Z7418 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z364 71),(R Z4327 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5255,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2282,(R Z6260 u31 31),Z2282,Z2282⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7784 u31 31),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4600,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u1 Z1677 1),(R (R Z5534 u93 93) u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u48 Z2463 48),(R Z6588 u31 31),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3447⟩,⟨⟨(R u1 Z825 1),Z5000,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1870 u116 116),Z5684,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2743 u61 61),Z6974,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,Z5045,Z917,Z917⟩,⟨Z1931,(R Z5739 u102 102),Z1931,Z1931⟩,⟨(R u62 Z2786 62),Z7064,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z270,(R (R (R Z4135 u20 20) u84 84) u93 93),Z270,Z270⟩,⟨(R u71 Z1169 71),(R (R (R Z5145 u20 20) u84 84) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2161,(R Z6044 u80 80),Z2161,Z2161⟩,⟨(R u57 Z2946 57),(R Z7568 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4388 u93 93),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u76 Z1426 76),Z5303,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2334,Z6360,Z2334,Z2334⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z649 u93 93),Z4724,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1746,Z5590,Z1746,Z1746⟩,⟨Z2560,(R Z6830 u31 31),Z2560,Z2560⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,(R (R Z5071 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u71 Z2007 71),Z5784,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2833 63),(R (R Z7297 u28 28) u80 80),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4172 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1223,(R (R Z5167 u20 20) u84 84),Z1223,Z1223⟩,⟨Z2212,Z6108,Z2212,Z2212⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7654 u31 31),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 Z486 90),Z4447,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1509 62),Z5446,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2365 62),Z6452,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3351⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4924,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u99 Z1805 99),Z5626,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u52 Z2620 52),Z6890,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1080,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1080,Z1080⟩,⟨(R u48 Z2047 48),Z5833,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2877 u127 127),(R Z7358 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4220,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1316 90),Z5220,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2245,(R Z6200 u31 31),Z2245,Z2245⟩,⟨(R u121 Z3059 121),(R (R Z7733 u28 28) u31 31),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4543 u102 102),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5497,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2438,(R (R Z6536 u28 28) u31 31),Z2438,Z2438⟩,Z3412⟩,⟨⟨(R u71 Z751 71),Z4981,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u52 Z1837 52),(R Z5659 u102 102),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2683 52),Z6926,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3670⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4071,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1124 u94 94),(R (R Z5125 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2099 57),Z5980,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2920,(R Z7443 u80 80),Z2920,Z2920⟩⟩,⟨⟨(R Z386 u80 80),Z4336,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1372,(R Z5262 u102 102),Z1372,Z1372⟩,⟨(R Z2289 u112 112),Z6276,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R u62 Z3193 62),(R Z7793 u31 31),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z599,Z4627,Z599,Z599⟩,⟨(R u65 Z1694 65),(R (R Z5539 u93 93) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6656,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3458⟩,⟨⟨(R u65 Z847 65),(R Z5007 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,Z5700,Z1885,Z1885⟩,⟨Z2755,(R (R Z6992 u28 28) u31 31),Z2755,Z2755⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u20 20),(R (R Z5058 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1943,(R Z5744 u102 102),Z1943,Z1943⟩,⟨(R u62 Z2792 62),Z7127,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z290,(R (R (R Z4147 u20 20) u84 84) u102 102),Z290,Z290⟩,⟨(R u71 Z1175 71),(R (R Z5151 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,Z6060,Z2177,Z2177⟩,⟨(R u121 Z2955 121),(R Z7591 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4400 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u90 Z1433 90),Z5310,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2344,Z6392,Z2344,Z2344⟩,Z3319⟩,⟨⟨Z653,(R (R Z4908 u20 20) u84 84),Z653,Z653⟩,⟨Z1758,(R Z5598 u102 102),Z1758,Z1758⟩,⟨(R u52 Z2573 52),(R Z6851 u31 31),(R u52 Z2573 52),(R u52 Z2573 52)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,(R (R (R Z5091 u20 20) u84 84) u102 102),Z1049,Z1049⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5794,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2848,Z7332,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4180 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1230 u84 84),(R (R Z5178 u20 20) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2222,(R Z6133 u31 31),Z2222,Z2222⟩,⟨(R u57 Z3021 57),Z7679,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4460,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u62 Z1520 62),(R Z5456 u102 102),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2384 126),Z6476,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3357⟩,⟨⟨Z705,Z4932,Z705,Z705⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5638,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u99 Z2658 99),Z6895,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1095,Z1095⟩,⟨(R (R Z2077 u102 102) u112 112),Z5858,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z2882,(R Z7366 u31 31),Z2882,Z2882⟩⟩,⟨⟨(R u7 Z339 7),Z4236,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5235,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u48 Z2254 48),Z6232,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7740 u28 28) u31 31),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4559,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1637,(R Z5515 u93 93),Z1637,Z1637⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6556 u28 28),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3422⟩,⟨⟨Z772,Z4987,Z772,Z772⟩,⟨(R u99 Z1848 99),Z5667,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2722,Z6931,Z2722,Z2722⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4091,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R Z5130 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z5996 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2927 u116 116),(R (R Z7450 u28 28) u80 80),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4348,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,(R Z5266 u102 102),Z1379,Z1379⟩,⟨Z2310,(R Z6300 u80 80),Z2310,Z2310⟩,⟨(R u126 Z3198 126),Z7808,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z609,Z4639,Z609,Z609⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5557 u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u57 Z2509 57),Z6677,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3472⟩,⟨⟨(R u65 Z854 65),Z5013,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,(R Z5708 u102 102),Z1897,Z1897⟩,⟨Z2764,(R Z6998 u28 28),Z2764,Z2764⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5062 u20 20) u84 84) u102 102),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1950,Z5755,Z1950,Z1950⟩,⟨(R u126 Z2809 126),(R Z7217 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4155 u20 20) u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1197,(R (R Z5155 u20 20) u84 84),Z1197,Z1197⟩,⟨(R Z2186 u122 122),Z6080,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2959 121),(R Z7596 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4411 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1455,(R Z5429 u93 93),Z1455,Z1455⟩,⟨Z2348,(R Z6409 u28 28),Z2348,Z2348⟩,Z3323⟩,⟨⟨Z660,(R (R Z4912 u20 20) u84 84),Z660,Z660⟩,⟨(R Z1763 u102 102),(R Z5606 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2596,Z6859,Z2596,Z2596⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1070 u93 93),(R (R Z5096 u20 20) u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5814,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2857,Z7339,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z324 71),Z4196,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1234 u84 84),(R (R Z5183 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u99 Z2230 99),Z6160,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7694 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4516 u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5468,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u48 Z2402 48),(R Z6496 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3375⟩,⟨⟨(R u7 Z716 7),(R Z4966 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1829,Z5643,Z1829,Z1829⟩,⟨(R u52 Z2668 52),Z6900,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1102,(R (R Z5115 u20 20) u84 84),Z1102,Z1102⟩,⟨(R Z2081 u112 112),Z5866,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u52 Z2890 52),Z7389,(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4315 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,Z5245,Z1341,Z1341⟩,⟨(R u76 Z2272 76),Z6248,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7763 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z588 76),Z4576,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5523 u93 93),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u48 Z2455 48),(R Z6577 u31 31),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3441⟩,⟨⟨Z811,Z4993,Z811,Z811⟩,⟨Z1855,Z5674,Z1855,Z1855⟩,⟨Z2735,(R Z6945 u80 80),Z2735,Z2735⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4107,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5135 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6017,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2933 57),(R (R Z7457 u31 31) u80 80),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4364,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,Z5283,Z1389,Z1389⟩,⟨(R Z2319 u61 61),(R (R Z6316 u31 31) u80 80),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7845,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z621,Z4683,Z621,Z621⟩,⟨Z1723,(R Z5574 u93 93),Z1723,Z1723⟩,⟨(R u121 Z2538 121),Z6692,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3501⟩,⟨⟨(R u90 Z895 90),Z5019,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1920 u102 102),(R Z5713 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2770,(R Z7006 u31 31),Z2770,Z2770⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,Z5033,Z909,Z909⟩,⟨Z1926,(R Z5729 u102 102),Z1926,Z1926⟩,⟨(R u62 Z2780 62),Z7033,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z267,(R (R Z4123 u20 20) u84 84),Z267,Z267⟩,⟨(R u71 Z1163 71),(R (R (R Z5142 u20 20) u84 84) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z6036,Z2151,Z2151⟩,⟨(R u57 Z2940 57),(R Z7482 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4380 u93 93) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1421 90),Z5299,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2326,(R Z6348 u80 80),Z2326,Z2326⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z638,Z4711,Z638,Z638⟩,⟨Z1735,(R Z5587 u102 102),Z1735,Z1735⟩,⟨(R u121 Z2548 121),(R Z6722 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,(R (R Z5068 u20 20) u84 84),Z1027,Z1027⟩,⟨(R u7 Z1992 7),Z5776,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2827 63),(R Z7261 u31 31),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4167 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1212,(R (R Z5162 u20 20) u84 84),Z1212,Z1212⟩,⟨Z2202,Z6097,Z2202,Z2202⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7643 u28 28) u31 31),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4435,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R Z1472 u61 61),(R Z5443 u102 102),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6432,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3335⟩,⟨⟨Z687,(R (R Z4918 u20 20) u84 84),Z687,Z687⟩,⟨(R u99 Z1796 99),Z5617,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2611 u122 122),Z6887,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1076,Z1076⟩,⟨(R u48 Z2041 48),Z5828,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2873 u127 127),(R (R Z7353 u28 28) u31 31),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4212 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5190 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2242,Z6188,Z2242,Z2242⟩,⟨(R u121 Z3047 121),Z7711,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z532,(R Z4532 u102 102),Z532,Z532⟩,⟨Z1606,Z5482,Z1606,Z1606⟩,⟨(R u63 Z2413 63),Z6521,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3386⟩,⟨⟨(R u71 Z746 71),(R Z4975 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u52 Z1834 52),(R Z5653 u102 102),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2677 52),Z6921,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3663⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4064,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1114,(R (R Z5122 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u57 Z2091 57),Z5968,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2912,(R (R Z7434 u28 28) u80 80),Z2912,Z2912⟩⟩,⟨⟨(R u71 Z366 71),(R Z4328 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1365 u28 28),Z5256,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2283 76),Z6264,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7787 u31 31),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4608,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1678 1),(R (R Z5536 u93 93) u102 102),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u48 Z2467 48),(R Z6592 u31 31),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3451⟩,⟨⟨(R u65 Z840 65),(R Z5002 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5685,Z1871,Z1871⟩,⟨(R Z2744 u61 61),Z6976,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u20 20),Z5047,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1933,(R Z5740 u102 102),Z1933,Z1933⟩,⟨(R u62 Z2787 62),(R (R Z7072 u28 28) u80 80),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z271,(R (R (R Z4136 u20 20) u84 84) u93 93),Z271,Z271⟩,⟨(R u71 Z1171 71),(R (R (R Z5146 u20 20) u84 84) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2162,Z6048,Z2162,Z2162⟩,⟨(R u57 Z2947 57),(R Z7578 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4391 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1427,Z5304,Z1427,Z1427⟩,⟨Z2336,(R Z6364 u28 28),Z2336,Z2336⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨(R Z650 u93 93),(R (R Z4904 u20 20) u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1752,Z5592,Z1752,Z1752⟩,⟨(R u52 Z2561 52),(R (R Z6839 u28 28) u31 31),(R u52 Z2561 52),(R u52 Z2561 52)⟩,Z3525⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3840,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1044,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1044,Z1044⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5786,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u63 Z2836 63),(R (R Z7298 u31 31) u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4173 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1224,(R (R Z5168 u20 20) u84 84),Z1224,Z1224⟩,⟨(R u99 Z2217 99),(R Z6112 u80 80),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3018,(R Z7656 u31 31),Z3018,Z3018⟩⟩,⟨⟨Z493,Z4448,Z493,Z493⟩,⟨(R u62 Z1510 62),Z5448,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2367 62),(R Z6456 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3352⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4925,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u99 Z1808 99),Z5627,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u99 Z2651 99),(R Z6891 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R (R (R Z5106 u20 20) u84 84) u93 93),Z1082,Z1082⟩,⟨Z2053,Z5835,Z2053,Z2053⟩,⟨Z2878,(R Z7359 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z336 7),Z4223,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1322 90),(R Z5222 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u48 Z2247 48),Z6212,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u121 Z3060 121),(R (R Z7736 u28 28) u31 31),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4544 u102 102),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5504,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2440,(R Z6548 u28 28),Z2440,Z2440⟩,Z3413⟩,⟨⟨(R Z754 u80 80),Z4982,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u52 Z1838 52),(R Z5661 u102 102),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6927,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3671⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4072,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1126 u94 94),(R (R (R Z5127 u20 20) u84 84) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2112 121),Z5984,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2924,(R (R (R Z7444 u28 28) u31 31) u80 80),Z2924,Z2924⟩⟩,⟨⟨Z387,Z4339,Z387,Z387⟩,⟨Z1373,(R Z5263 u102 102),Z1373,Z1373⟩,⟨Z2295,Z6284,Z2295,Z2295⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7795 u31 31),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z603,Z4628,Z603,Z603⟩,⟨(R u65 Z1695 65),(R (R Z5540 u93 93) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u48 Z2478 48) u64 64),Z6661,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3469⟩,⟨⟨(R u65 Z849 65),(R Z5008 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,Z5702,Z1893,Z1893⟩,⟨Z2757,(R Z6995 u28 28),Z2757,Z2757⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,(R (R (R Z5059 u20 20) u84 84) u93 93),Z943,Z943⟩,⟨Z1945,(R Z5747 u102 102),Z1945,Z1945⟩,⟨(R u126 Z2800 126),(R Z7132 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z294,(R (R (R Z4148 u20 20) u84 84) u102 102),Z294,Z294⟩,⟨Z1182,(R (R Z5152 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2180,(R Z6064 u28 28),Z2180,Z2180⟩,⟨(R u121 Z2956 121),(R Z7592 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4404 u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5418 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2345,Z6400,Z2345,Z2345⟩,Z3320⟩,⟨⟨Z654,(R (R Z4909 u20 20) u84 84),Z654,Z654⟩,⟨(R Z1759 u102 102),(R Z5602 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u52 Z2576 52),(R Z6852 u31 31),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1053,(R (R Z5092 u20 20) u84 84),Z1053,Z1053⟩,⟨(R u71 Z2018 71),Z5803,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2852,(R Z7333 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4183 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1231 u84 84),(R (R Z5179 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u99 Z2223 99),(R Z6136 u31 31),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u57 Z3022 57),Z7686,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4464,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1584,(R Z5458 u102 102),Z1584,Z1584⟩,⟨(R u126 Z2393 126),Z6480,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3359⟩,⟨⟨(R u7 Z707 7),Z4933,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5639,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u99 Z2659 99),Z6896,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1098,(R (R (R Z5111 u20 20) u84 84) u93 93),Z1098,Z1098⟩,⟨(R (R Z2078 u102 102) u112 112),Z5860,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u52 Z2884 52),(R Z7367 u31 31),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4240,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5237,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2256,(R Z6236 u80 80),Z2256,Z2256⟩,⟨Z3103,(R Z7743 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u76 Z582 76),Z4560,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5519 u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6560 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3425⟩,⟨⟨(R u48 Z774 48),Z4989,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u99 Z1849 99),Z5668,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2723,(R Z6934 u80 80),Z2723,Z2723⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4092,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5132 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),Z6008,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2928,(R (R Z7452 u28 28) u80 80),Z2928,Z2928⟩⟩,⟨⟨(R u65 Z415 65),Z4356,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z5273,Z1384,Z1384⟩,⟨Z2313,(R Z6304 u80 80),Z2313,Z2313⟩,⟨(R u126 Z3201 126),Z7809,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z615,Z4640,Z615,Z615⟩,⟨(R u65 Z1703 65),(R Z5562 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z6680,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3489⟩,⟨⟨(R u65 Z856 65),Z5015,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1911,(R Z5709 u102 102),Z1911,Z1911⟩,⟨Z2766,(R Z7003 u31 31),Z2766,Z2766⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5063 u20 20) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1977,Z5757,Z1977,Z1977⟩,⟨(R u126 Z2813 126),(R Z7239 u31 31),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4156 u20 20) u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1203 u20 20),(R (R Z5157 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2187 u122 122),Z6081,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2960 121),(R Z7602 u31 31),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4412 u93 93),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1464,Z5431,Z1464,Z1464⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6412 u28 28),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3324⟩,⟨⟨Z663,(R (R Z4913 u20 20) u84 84),Z663,Z663⟩,⟨(R Z1764 u102 102),Z5608,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2605,Z6874,Z2605,Z2605⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1072,(R (R Z5097 u20 20) u84 84),Z1072,Z1072⟩,⟨(R u71 Z2023 71),Z5823,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2858,Z7340,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z325 71),(R Z4199 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,(R (R Z5184 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u99 Z2232 99),Z6172,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u57 Z3032 57),(R Z7699 u31 31),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4519 u102 102),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5471,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z6497 u31 31),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3380⟩,⟨⟨(R u7 Z720 7),(R Z4967 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u52 Z1830 52),Z5644,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2669 52),(R Z6908 u31 31),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3898,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R (R Z5117 u20 20) u84 84),Z1103,Z1103⟩,⟨(R (R Z2082 u102 102) u112 112),Z5869,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u52 Z2891 52),Z7391,(R u52 Z2891 52),(R u52 Z2891 52)⟩⟩,⟨⟨(R u7 Z344 7),Z4319,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1355,(R Z5247 u102 102),Z1355,Z1355⟩,⟨Z2276,Z6252,Z2276,Z2276⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7765 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z592 76),Z4580,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5526 u93 93),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u48 Z2458 48),(R Z6580 u31 31),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3443⟩,⟨⟨(R u1 Z814 1),Z4994,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1857,Z5676,Z1857,Z1857⟩,⟨Z2738,(R Z6961 u28 28),Z2738,Z2738⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4108,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5136 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z6020,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2935 57),(R (R Z7458 u31 31) u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4371 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,Z5286,Z1390,Z1390⟩,⟨(R Z2320 u61 61),(R Z6328 u80 80),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u63 Z3228 63),Z7847,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z625,Z4684,Z625,Z625⟩,⟨Z1724,(R Z5575 u93 93),Z1724,Z1724⟩,⟨(R u121 Z2541 121),Z6705,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3503⟩,⟨⟨Z897,Z5021,Z897,Z897⟩,⟨(R Z1921 u102 102),(R Z5715 u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2771,Z7022,Z2771,Z2771⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z910 90),Z5043,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1927,(R Z5730 u102 102),Z1927,Z1927⟩,⟨(R u62 Z2781 62),(R Z7058 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z268,(R (R Z4124 u20 20) u84 84),Z268,Z268⟩,⟨(R u71 Z1165 71),(R (R (R Z5143 u20 20) u84 84) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2157,Z6040,Z2157,Z2157⟩,⟨(R u57 Z2941 57),(R Z7491 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z436,(R Z4383 u93 93),Z436,Z436⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5300,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2330,Z6352,Z2330,Z2330⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z646 u93 93),Z4712,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1740,Z5588,Z1740,Z1740⟩,⟨(R u121 Z2550 121),(R Z6808 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R (R Z5069 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z5777,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2830 63),(R Z7264 u31 31),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4168 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1217,(R (R Z5163 u20 20) u84 84),Z1217,Z1217⟩,⟨Z2208,Z6100,Z2208,Z2208⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7646 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z483 90),Z4439,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5444,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6436,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3339⟩,⟨⟨Z696,(R (R Z4919 u20 20) u84 84),Z696,Z696⟩,⟨(R u99 Z1797 99),Z5619,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6888,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,(R (R (R Z5103 u20 20) u84 84) u93 93),Z1077,Z1077⟩,⟨Z2042,Z5829,Z2042,Z2042⟩,⟨(R Z2875 u127 127),(R Z7356 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4216,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1276 121),(R Z5208 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2243 48),Z6192,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u121 Z3048 121),Z7723,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z535,(R Z4539 u102 102),Z535,Z535⟩,⟨Z1620,Z5494,Z1620,Z1620⟩,⟨(R u63 Z2415 63),Z6524,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3388⟩,⟨⟨(R u71 Z748 71),(R Z4977 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u52 Z1835 52),(R Z5655 u102 102),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2678 52),(R Z6922 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3666⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4067 u93 93),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1121,(R (R Z5123 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u57 Z2093 57),(R Z5972 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2913,(R Z7439 u80 80),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z367 71),Z4332,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1368,(R Z5258 u102 102),Z1368,Z1368⟩,⟨(R u76 Z2284 76),Z6272,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7788 u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4611,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5537 u93 93) u102 102),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u48 Z2472 48),(R Z6600 u31 31),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3455⟩,⟨⟨(R u65 Z843 65),(R Z5004 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1873,Z5694,Z1873,Z1873⟩,⟨(R Z2745 u61 61),Z6978,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z940 u20 20),Z5051,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1934,(R Z5741 u102 102),Z1934,Z1934⟩,⟨(R u62 Z2789 62),(R (R Z7073 u31 31) u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z284,(R (R Z4139 u20 20) u84 84),Z284,Z284⟩,⟨(R u71 Z1172 71),(R (R Z5148 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z6052,Z2164,Z2164⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7588 u28 28) u31 31),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4392 u93 93),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u76 Z1430 76),Z5307,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2339,(R Z6368 u31 31),Z2339,Z2339⟩,Z3317⟩,⟨⟨(R Z651 u93 93),(R (R Z4906 u20 20) u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1753,Z5593,Z1753,Z1753⟩,⟨(R u52 Z2563 52),(R Z6840 u28 28),(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3528⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z1046,(R (R Z5089 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u71 Z2012 71),Z5790,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2837,(R Z7303 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4175 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1228,(R (R Z5169 u20 20) u84 84),Z1228,Z1228⟩,⟨(R u99 Z2220 99),Z6120,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7657 u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z514 u12 12),Z4455,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 Z1515 62),Z5451,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2368 62),(R Z6460 u31 31),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3353⟩,⟨⟨(R Z703 u94 94),Z4929,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5628,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u99 Z2655 99),(R Z6892 u31 31),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R (R (R Z5107 u20 20) u84 84) u93 93),Z1088,Z1088⟩,⟨Z2062,Z5853,Z2062,Z2062⟩,⟨(R u52 Z2879 52),(R Z7364 u31 31),(R u52 Z2879 52),(R u52 Z2879 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4224,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1328 90),(R Z5223 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u48 Z2248 48),Z6216,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3069 u127 127),(R (R Z7737 u28 28) u31 31),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4548 u102 102),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z5509 u93 93),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z6549 u28 28),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3415⟩,⟨⟨Z761,Z4983,Z761,Z761⟩,⟨(R u99 Z1845 99),Z5663,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u52 (R Z2690 u20 20) 52),Z6928,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩,Z3672⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4080 u102 102),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1127 u94 94),(R (R Z5128 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2115 121),Z5988,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2925 u116 116),(R (R Z7448 u28 28) u80 80),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4340,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,(R Z5264 u102 102),Z1375,Z1375⟩,⟨Z2304,Z6292,Z2304,Z2304⟩,⟨(R u126 Z3195 126),Z7803,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z605,Z4635,Z605,Z605⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5549 u93 93),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6664,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3470⟩,⟨⟨(R u65 Z851 65),(R Z5009 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,Z5703,Z1894,Z1894⟩,⟨Z2758,(R Z6996 u28 28),Z2758,Z2758⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3808,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R (R Z5060 u20 20) u84 84),Z958,Z958⟩,⟨Z1948,(R Z5748 u102 102),Z1948,Z1948⟩,⟨(R u126 Z2803 126),(R Z7133 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4151 u20 20) u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1184,(R (R Z5153 u20 20) u84 84),Z1184,Z1184⟩,⟨(R Z2183 u122 122),(R Z6065 u31 31),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2957 121),(R Z7593 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,(R Z4407 u93 93),Z473,Z473⟩,⟨(R u76 Z1439 76),(R Z5419 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2346,Z6404,Z2346,Z2346⟩,Z3321⟩,⟨⟨Z656,(R (R (R Z4910 u20 20) u84 84) u102 102),Z656,Z656⟩,⟨(R Z1760 u102 102),(R Z5603 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2579,(R Z6853 u31 31),Z2579,Z2579⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1056,(R (R Z5093 u20 20) u84 84),Z1056,Z1056⟩,⟨(R u71 Z2019 71),Z5811,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2854,(R Z7334 u31 31),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4184 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1232,(R (R Z5180 u20 20) u84 84),Z1232,Z1232⟩,⟨(R u99 Z2224 99),Z6148,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7688 u28 28) u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z519,(R Z4471 u102 102),Z519,Z519⟩,⟨Z1585,(R Z5459 u102 102),Z1585,Z1585⟩,⟨(R (R Z2396 u102 102) u112 112),Z6484,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3372⟩,⟨⟨(R u7 Z710 7),Z4935,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5640,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R Z2661 u116 116),Z6897,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1100,(R (R (R Z5112 u20 20) u84 84) u93 93),Z1100,Z1100⟩,⟨(R Z2079 u102 102),Z5863,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u52 Z2885 52),Z7383,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4244,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5241,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u48 Z2259 48),Z6240,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3104,(R Z7759 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u76 Z586 76),Z4568,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1654 u94 94),(R (R Z5521 u93 93) u102 102),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6568 u28 28),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3427⟩,⟨⟨(R u48 Z778 48),(R Z4991 u102 102),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u99 Z1851 99),Z5670,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2726,(R (R Z6936 u28 28) u80 80),Z2726,Z2726⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4099,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5133 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z6012,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2929 u116 116),(R (R Z7455 u31 31) u80 80),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4359,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,Z5275,Z1386,Z1386⟩,⟨(R Z2316 u61 61),(R Z6308 u80 80),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3202 126),Z7833,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z618,Z4644,Z618,Z618⟩,⟨(R u65 Z1704 65),(R Z5564 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z6685,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3498⟩,⟨⟨Z864,Z5016,Z864,Z864⟩,⟨Z1914,(R Z5711 u102 102),Z1914,Z1914⟩,⟨Z2767,(R Z7004 u31 31),Z2767,Z2767⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5064 u20 20) u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1981 7),Z5758,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2816 126),(R (R Z7248 u28 28) u31 31),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4159 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1205 u20 20),(R (R Z5159 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2188 u122 122),Z6084,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2961 121),(R Z7633 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4416 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5433,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u62 Z2354 62),(R Z6416 u31 31),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3325⟩,⟨⟨Z676,(R (R Z4915 u20 20) u84 84),Z676,Z676⟩,⟨(R u99 Z1792 99),Z5612,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6884,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1073 u93 93),(R (R Z5098 u20 20) u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2030,Z5824,Z2030,Z2030⟩,⟨Z2863,Z7342,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z326 71),(R Z4200 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R (R Z5185 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u99 Z2233 99),(R Z6176 u80 80),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u57 Z3033 57),(R Z7701 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4521 u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5475,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6500 u31 31),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3382⟩,⟨⟨(R u7 Z723 7),(R (R Z4968 u93 93) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,Z5647,Z1831,Z1831⟩,⟨(R u52 Z2671 52),(R Z6917 u80 80),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3633⟩⟩,⟨⟨⟨Z141,(R (R Z4051 u20 20) u84 84),Z141,Z141⟩,⟨Z1105,(R (R Z5118 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2083,Z5886,Z2083,Z2083⟩,⟨(R u52 Z2897 52),Z7396,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u71 Z361 71),Z4320,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1361,Z5248,Z1361,Z1361⟩,⟨(R u76 Z2277 76),(R Z6256 u28 28),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3120 u122 122),(R Z7767 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4584,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1659,(R Z5529 u93 93),Z1659,Z1659⟩,⟨(R u48 Z2459 48),(R Z6581 u31 31),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3445⟩,⟨⟨(R u1 Z817 1),Z4996,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1859,Z5678,Z1859,Z1859⟩,⟨(R Z2740 u61 61),(R Z6972 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4112,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5138 u20 20) u84 84) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2131,Z6028,Z2131,Z2131⟩,⟨(R u57 Z2936 57),(R (R Z7460 u31 31) u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4372 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,Z5288,Z1391,Z1391⟩,⟨(R Z2321 u61 61),(R Z6332 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z626,Z4688,Z626,Z626⟩,⟨Z1726,(R Z5577 u93 93),Z1726,Z1726⟩,⟨(R u121 Z2542 121),Z6708,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3505⟩,⟨⟨(R u90 Z899 90),Z5023,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1922 u102 102),(R Z5717 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2772,Z7024,Z2772,Z2772⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3795,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),Z5044,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1928,(R Z5738 u102 102),Z1928,Z1928⟩,⟨(R u62 Z2783 62),(R Z7059 u31 31),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z269,(R (R Z4132 u20 20) u84 84),Z269,Z269⟩,⟨(R u71 Z1167 71),(R (R (R Z5144 u20 20) u84 84) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2159,(R Z6041 u80 80),Z2159,Z2159⟩,⟨(R u57 Z2945 57),(R Z7535 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,(R Z4384 u93 93),Z440,Z440⟩,⟨(R u90 Z1424 90),Z5301,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2332,Z6356,Z2332,Z2332⟩,(R u126 Z3303 126)⟩,⟨⟨Z647,Z4716,Z647,Z647⟩,⟨Z1741,Z5589,Z1741,Z1741⟩,⟨(R u121 Z2551 121),(R Z6820 u31 31),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1034,(R (R Z5070 u20 20) u84 84),Z1034,Z1034⟩,⟨(R u7 Z1997 7),Z5783,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2831,(R Z7295 u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4171 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1222,(R (R Z5166 u20 20) u84 84),Z1222,Z1222⟩,⟨(R Z2210 u35 35),Z6104,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7647 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 Z485 90),Z4440,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1504 62),Z5445,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6440,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3341⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4923 u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u99 Z1799 99),Z5623,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2613,Z6889,Z2613,Z2613⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R (R (R (R Z5104 u20 20) u84 84) u93 93) u102 102),Z1079,Z1079⟩,⟨(R u48 Z2044 48),Z5832,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2876 u127 127),(R Z7357 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z334,Z4219,Z334,Z334⟩,⟨(R u121 Z1277 121),Z5209,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2244,(R Z6196 u28 28),Z2244,Z2244⟩,⟨(R u121 Z3058 121),Z7729,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4540 u102 102),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1627 u28 28) u31 31),Z5496,(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨(R u63 Z2417 63),Z6532,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3390⟩,⟨⟨(R u71 Z749 71),Z4979,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1836,(R Z5658 u102 102),Z1836,Z1836⟩,⟨(R u52 Z2680 52),(R Z6923 u31 31),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4068 u93 93),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1123 u94 94),(R (R Z5124 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),Z5976,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2914,(R Z7440 u80 80),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z370 71),Z4335,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1369,(R Z5260 u102 102),Z1369,Z1369⟩,⟨(R u76 Z2288 76),Z6273,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u62 Z3192 62),(R Z7791 u31 31),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4616,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u65 Z1692 65),(R (R Z5538 u93 93) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u48 Z2475 48) u64 64),Z6628,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3456⟩,⟨⟨(R u65 Z845 65),(R Z5006 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z5696,Z1879,Z1879⟩,⟨Z2746,(R Z6983 u31 31),Z2746,Z2746⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z941 u20 20),Z5052,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1937,(R Z5743 u102 102),Z1937,Z1937⟩,⟨(R u62 Z2790 62),(R Z7097 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z287,(R (R Z4140 u20 20) u84 84),Z287,Z287⟩,⟨(R u71 Z1174 71),(R (R Z5149 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2173,Z6056,Z2173,Z2173⟩,⟨(R u121 Z2954 121),(R Z7589 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4399 u93 93),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5308,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2342,Z6380,Z2342,Z2342⟩,Z3318⟩,⟨⟨Z652,(R (R (R Z4907 u20 20) u84 84) u93 93),Z652,Z652⟩,⟨Z1754,Z5596,Z1754,Z1754⟩,⟨(R u52 Z2572 52),(R Z6843 u28 28),(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1047,(R (R Z5090 u20 20) u84 84),Z1047,Z1047⟩,⟨(R u71 Z2013 71),Z5792,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2839 63),(R Z7322 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4176 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),(R (R Z5170 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2221,Z6124,Z2221,Z2221⟩,⟨(R u57 Z3020 57),Z7675,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4459,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 Z1516 62),Z5452,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2380 126),Z6472,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3355⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4931,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5630,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u99 Z2656 99),Z6893,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1090,(R (R (R Z5109 u20 20) u84 84) u93 93),Z1090,Z1090⟩,⟨Z2075,Z5857,Z2075,Z2075⟩,⟨Z2881,(R Z7365 u31 31),Z2881,Z2881⟩⟩,⟨⟨(R u7 Z338 7),Z4232,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5233 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u48 Z2253 48),Z6224,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3071,(R (R Z7738 u28 28) u31 31),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z580 76),Z4556,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5511 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2449 u112 112),(R Z6552 u28 28),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3417⟩,⟨⟨(R u48 Z762 48),Z4985,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u99 Z1846 99),Z5666,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2719,Z6929,Z2719,Z2719⟩,Z3675⟩⟩,⟨⟨⟨Z194,Z4084,Z194,Z194⟩,⟨(R Z1128 u94 94),(R (R Z5129 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2117 121),(R Z5992 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2926 u116 116),(R (R Z7449 u28 28) u80 80),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4347,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1377,(R Z5265 u102 102),Z1377,Z1377⟩,⟨Z2308,(R Z6296 u80 80),Z2308,Z2308⟩,⟨(R u126 Z3197 126),Z7805,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z606,Z4636,Z606,Z606⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5551 u93 93),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2507,Z6672,Z2507,Z2507⟩,Z3471⟩,⟨⟨(R u65 Z853 65),(R Z5010 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1895,Z5705,Z1895,Z1895⟩,⟨Z2761,(R Z6997 u28 28),Z2761,Z2761⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3809,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5061 u20 20) u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1949,(R Z5750 u102 102),Z1949,Z1949⟩,⟨(R u126 Z2807 126),Z7158,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4152 u20 20) u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1191,(R (R Z5154 u20 20) u84 84),Z1191,Z1191⟩,⟨(R Z2185 u122 122),(R Z6068 u31 31),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2958 121),(R Z7594 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4408 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1452,(R Z5425 u93 93),Z1452,Z1452⟩,⟨Z2347,Z6408,Z2347,Z2347⟩,Z3322⟩,⟨⟨Z657,(R (R Z4911 u20 20) u84 84),Z657,Z657⟩,⟨(R Z1761 u102 102),(R Z5604 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2585,Z6858,Z2585,Z2585⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1062,(R (R Z5094 u20 20) u84 84),Z1062,Z1062⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5812,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2855,Z7338,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z322 71),Z4195,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1233 u84 84),(R (R Z5181 u20 20) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u99 Z2226 99),Z6149,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7692 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z520 76),Z4508,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1600 u93 93),(R Z5462 u102 102),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2401,Z6492,Z2401,Z2401⟩,Z3373⟩,⟨⟨(R u7 Z714 7),Z4954,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1818,Z5641,Z1818,Z1818⟩,⟨(R u52 Z2667 52),Z6898,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1101,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1101,Z1101⟩,⟨(R (R Z2080 u102 102) u112 112),Z5864,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2888,Z7385,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z342 7),Z4248,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5243,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2270,Z6244,Z2270,Z2270⟩,⟨Z3116,(R Z7762 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u76 Z587 76),Z4572,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5522 u93 93),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2453 u127 127),(R Z6572 u31 31),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3428⟩,⟨⟨(R Z779 u12 12),Z4992,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u99 Z1853 99),Z5672,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2731,(R (R Z6937 u31 31) u80 80),Z2731,Z2731⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4100,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5134 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),Z6016,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2930 u116 116),(R (R Z7456 u31 31) u80 80),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4360,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,Z5277,Z1388,Z1388⟩,⟨(R Z2318 u61 61),(R (R Z6312 u28 28) u80 80),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3207 126),Z7834,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z620,Z4680,Z620,Z620⟩,⟨Z1712,(R Z5572 u93 93),Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z6688,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3500⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5017,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1919 u102 102),(R Z5712 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2769,(R Z7005 u31 31),Z2769,Z2769⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u67 67),(R (R Z5065 u20 20) u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1986 7),Z5759,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,(R Z7252 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4160 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1207 u20 20),(R (R Z5160 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2189,Z6089,Z2189,Z2189⟩,⟨(R u121 Z2962 121),(R Z7634 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4427 u102 102),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5434,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u62 Z2356 62),Z6420,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3326⟩,⟨⟨Z677,(R (R Z4916 u20 20) u84 84),Z677,Z677⟩,⟨(R u99 Z1793 99),Z5613,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6885,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u93 93),(R (R Z5099 u20 20) u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2036,Z5825,Z2036,Z2036⟩,⟨Z2864,Z7348,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z330 71),Z4203,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5187 u20 20) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u99 Z2235 99),Z6180,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u57 Z3034 57),(R Z7702 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4523 u102 102),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1604 u127 127),Z5478,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6512,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3384⟩,⟨⟨(R u71 Z742 71),(R Z4971 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u52 Z1832 52),Z5648,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2672 52),Z6919,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4052 u20 20) u84 84),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1108,(R (R Z5119 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u57 Z2086 57),(R Z5918 u31 31),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2902 u64 64),(R (R Z7413 u28 28) u80 80),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4324,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5254,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u76 Z2278 76),(R Z6257 u31 31),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7772 u31 31),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4592,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u1 Z1666 1),(R Z5530 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u48 Z2461 48),(R Z6584 u31 31),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3446⟩,⟨⟨(R u1 Z823 1),Z4997,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1862,Z5681,Z1862,Z1862⟩,⟨(R Z2741 u61 61),(R Z6973 u31 31),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4113,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5139 u20 20) u84 84) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z6029,Z2136,Z2136⟩,⟨(R u57 Z2937 57),(R Z7474 u80 80),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4375 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,Z5290,Z1392,Z1392⟩,⟨Z2323,(R Z6337 u80 80),Z2323,Z2323⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z629,Z4696,Z629,Z629⟩,⟨Z1729,(R Z5578 u93 93),Z1729,Z1729⟩,⟨(R u121 Z2544 121),Z6713,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3506⟩,⟨⟨(R u90 Z907 90),Z5027,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1923,(R Z5723 u102 102),Z1923,Z1923⟩,⟨(R u62 Z2774 62),Z7028,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33420 ok33420)
