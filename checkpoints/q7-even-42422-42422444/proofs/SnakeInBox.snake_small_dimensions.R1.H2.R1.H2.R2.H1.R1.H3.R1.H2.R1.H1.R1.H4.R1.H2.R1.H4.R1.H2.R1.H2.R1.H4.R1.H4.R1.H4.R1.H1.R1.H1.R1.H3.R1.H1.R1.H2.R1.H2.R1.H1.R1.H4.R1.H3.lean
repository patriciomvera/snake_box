import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s14546 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6493929530858903093260) (lf 155653) (lf 155653)) (lf 12282290339) (lf 52232909840411) (lf 702645112806801432)) (node (node (lf 7527046286980775231620) (lf 7010483408616565243930) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 12953460909) (lf 958547) (lf 12080578612)) (node (lf 7822122132367603810436) (lf 1532061) (lf 3375389) (lf 139646433280072)) (node (lf 2214846487) (lf 58829979639883) (lf 3219847) (lf 6493884492663606050824))) (node (node (node (lf 7158066364012550996100) (lf 7453250294686092181516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 58827831894059) (lf 140202833862815) (lf 1053925883742339096)) (node (node (lf 1695919) (lf 8781442900588476366880) (lf 1695919) (lf 1695919)) (lf 1482805) (lf 8523817079) (lf 100063612026934)) (node (lf 13745439023113) (lf 106115691372703) (lf 3178801) (lf 14227996756)) (node (lf 14966579351) (lf 112713499443340) (lf 702645113813434392) (lf 6051207670890045292552))) (node (node (node (lf 73735) (lf 6272586620770541846548) (lf 73735) (lf 73735)) (lf 1417261) (lf 1859749) (lf 85769960865820)) (node (node (lf 1812111379) (lf 7305793449980110340134) (lf 1812111379) (lf 1812111379)) (lf 105015642841239) (lf 140204243271870) (lf 981886981401952314)) (node (lf 828750302635278484) (lf 12953575609) (lf 3375425) (lf 15033303136)) (node (lf 123705863938201) (lf 15034073232) (lf 94567329103916) (lf 6272631650169745866760))) (node (node (node (lf 1269899) (lf 7305604289999667413014) (lf 1269899) (lf 1269899)) (lf 11879702699) (lf 62129856929895) (lf 954857687056285740)) (node (node (lf 29139004465157) (lf 8781541996272953114686) (lf 29139004465157) (lf 29139004465157)) (lf 12953526425) (lf 3178765) (lf 981890279936835648)) (node (lf 18143888236565) (lf 46734412161093) (lf 3457387) (lf 792708309060026376)) (node (lf 1351717) (lf 14295908548) (lf 112159515148364) (lf 7453277314084833198088)))) (node (node (node (node (lf 1106053) (lf 828747003226963980) (lf 1106053) (lf 1106053)) (lf 1450151) (lf 122610245066955) (lf 837753101628162072)) (node (node (lf 1187975) (lf 7305676349792728727578) (lf 1187975) (lf 1187975)) (lf 1466419) (lf 679987) (lf 837769591081353270)) (node (lf 84022336846697872777953286) (lf 1482925) (lf 3178785) (lf 8053981256)) (node (lf 4228112411) (lf 129207314800843) (lf 3441021) (lf 7453115184498247565320))) (node (node (node (lf 1409392645) (lf 1071957875780075532) (lf 1409392645) (lf 1409392645)) (lf 90068884532267569981440010) (lf 1144036915530023070) (lf 7822239228152575868956)) (node (node (lf 3288473613) (lf 7305793446681575456800) (lf 3288473613) (lf 3288473613)) (lf 1387172460461588500) (lf 8523800631) (lf 864793387868880954)) (node (lf 1677910025) (lf 140200551866527) (lf 3391797) (lf 1053958868151615572)) (node (lf 53328528777241) (lf 7449862223) (lf 83572212826136) (lf 7305586267904576503816))) (node (node (node (lf 1237127) (lf 6493974571253223391252) (lf 1237127) (lf 1237127)) (lf 26941055082509) (lf 1925227) (lf 810742498980167724)) (node (node (lf 12013707411) (lf 7305793452179133595690) (lf 12013707411) (lf 12013707411)) (lf 7010591510958326464662) (lf 3162371) (lf 1144016568390189114)) (node (lf 1269787) (lf 12953526449) (lf 3522881) (lf 17046683750)) (node (lf 123708011454609) (lf 6107586627) (lf 12214951990) (lf 7453223270889304653832))) (node (node (node (lf 42333143965709) (lf 6272631657866327261206) (lf 42333143965709) (lf 42333143965709)) (lf 12819226795) (lf 69826438324327) (lf 1008900882047959084)) (node (lf 99516071190675) (lf 1414164371814629418) (lf 3211535) (lf 1144019866925072448)) (node (lf 1279039888305635348) (lf 14295867589) (lf 3408241) (lf 792716005641420822)) (node (lf 12148056227) (lf 14295793812) (lf 15033491552) (lf 1071957875511640072)))) (node (node (node (node (lf 1204359) (lf 828750301761896460) (lf 1204359) (lf 1204359)) (lf 1450149) (lf 122060489179290) (lf 116558433779736)) (node (node (lf 1302667) (lf 7305793443383040573466) (lf 1302667) (lf 1302667)) (lf 12282405043) (lf 2023603) (lf 864791192066850870)) (node (lf 100615582834835) (lf 1564735) (lf 3227941) (lf 981896877006602316)) (node (lf 10805829787) (lf 8634058123378647646346) (lf 3359103) (lf 6124985639985762959368))) (node (node (node (lf 13221568645) (lf 7453376395475658784780) (lf 13221568645) (lf 13221568645)) (lf 129204227498147) (lf 1859683) (lf 918820093944234012)) (node (node (lf 10805715085) (lf 7305703376888051138596) (lf 10805715085) (lf 10805715085)) (lf 12416622741) (lf 206716307161204) (lf 102262635036730)) (node (lf 2214797321) (lf 9371810785588751548590) (lf 3522869) (lf 1053958869091172436)) (node (lf 87046201075363972919787536) (lf 14966972619) (lf 85771236081692) (lf 828747002958528520))) (node (node (node (lf 10268778629) (lf 828752501322055700) (lf 10268778629) (lf 10268778629)) (lf 11879686309) (lf 1630363545428901930) (lf 7822284272944942678060)) (node (node (lf 14161207443) (lf 8781505959779352690736) (lf 14161207443) (lf 14161207443)) (lf 9076653869361651826838) (lf 3416479) (lf 918839885153534016)) (node (lf 120409073901723) (lf 5033730115) (lf 3424597) (lf 17046683768)) (node (lf 8265006124671490523280) (lf 14295916691) (lf 1053944576715079738) (lf 7231871349203642138632))) (node (node (node (lf 81000833945388945089052676) (lf 7305703369191469744150) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 16040583343) (lf 139654017663150) (lf 1144008871808794668)) (node (lf 86321931657349) (lf 12819325083) (lf 3227925) (lf 835656)) (node (lf 88521223397517) (lf 954875284410613892) (lf 3391859) (lf 1071950177655177258)) (node (lf 1417381) (lf 8120868937) (lf 1106040) (lf 7305793433487435923464)))) (node (node (node (node (lf 1597579) (lf 6272640659568023879692) (lf 1597579) (lf 1597579)) (lf 1515657) (lf 123710025195727) (lf 10201464856)) (node (node (lf 1433735) (lf 6494019613846566944800) (lf 1433735) (lf 1433735)) (lf 12282388643) (lf 135255098540210) (lf 8043735279319965663286)) (node (lf 819742003801809030) (lf 69823350956087) (lf 3162411) (lf 1144026463994839116)) (node (lf 10671579287) (lf 13758980293) (lf 3539327) (lf 7305577260705321746440))) (node (node (node (lf 11074183301) (lf 6493929535256949604372) (lf 11074183301) (lf 11074183301)) (lf 8633859947400709554314) (lf 1859747) (lf 10469818396)) (node (node (lf 11879587985) (lf 8781505953182282924068) (lf 11879587985) (lf 11879587985)) (lf 34638307581975) (lf 1720444884563509310) (lf 954865383637680186)) (node (lf 88520954912905) (lf 175926223028272) (lf 3473723) (lf 14630568026)) (node (lf 123705863954585) (lf 15101173905) (lf 954857688062918700) (lf 6493974564656153624584))) (node (node (node (lf 221195) (lf 7305703368091958116372) (lf 221195) (lf 221195)) (lf 3288719403) (lf 130857656139946) (lf 94566053642284)) (node (node (lf 1220629) (lf 891820490707484740) (lf 1220629) (lf 1220629)) (lf 12953526455) (lf 3178761) (lf 954868681635692608)) (node (lf 8043618172539944263818) (lf 14161633475) (lf 3490139) (lf 139646433427558)) (node (lf 11476983971) (lf 1744981) (lf 105562445381696) (lf 828759097586614280))) (node (node (node (lf 6346382602072256233604) (lf 8191246163922941165590) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 62126769446929) (lf 24696987758) (lf 918833288083767348)) (node (lf 117110136316053) (lf 855786745484361882) (lf 3277079) (lf 17046683720)) (node (lf 10805813389) (lf 4899528713) (lf 3449251) (lf 5534653800828964536328)) (node (lf 11611185285) (lf 6510157849) (lf 119856096542810) (lf 7010429357724455305228))))) (node (node (node (node (node (lf 286725) (lf 7305586270103599759372) (lf 286725) (lf 286725)) (lf 12282355879) (lf 1558297154224275482) (lf 774702706844860440)) (node (node (lf 253969) (lf 7305631313796454940698) (lf 253969) (lf 253969)) (lf 11879686289) (lf 974931) (lf 1053941276905127988)) (node (lf 7822230220957885309074) (lf 1581237) (lf 3440925) (lf 128650377510984)) (node (lf 4228128799) (lf 120410282221763) (lf 3375485) (lf 828739306377019400))) (node (node (node (lf 872488965) (lf 7305703363693911605260) (lf 872488965) (lf 872488965)) (lf 58827831861283) (lf 140202699612319) (lf 83570937692184)) (node (node (lf 7600842271574581133446) (lf 855785095008075808) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1387172460461703204) (lf 8121147495) (lf 1144014369366786102)) (node (lf 1677910037) (lf 140200686117047) (lf 3211569) (lf 14228062292)) (node (lf 14966841503) (lf 5302214727) (lf 774702707851493400) (lf 6493929528659879837704))) (node (node (node (lf 188423) (lf 828747003763834900) (lf 188423) (lf 188423)) (lf 26941055131685) (lf 1613989) (lf 1053928082765594652)) (node (node (lf 1812127763) (lf 7305703380186586021930) (lf 1812127763) (lf 1812127763)) (lf 105015642742935) (lf 140204243140798) (lf 102262635282490)) (node (lf 828746454143238280) (lf 12953575601) (lf 3408193) (lf 15033368672)) (node (lf 123705863938193) (lf 15034056848) (lf 12080701492) (lf 6493992579054663139336))) (node (node (node (lf 1400971) (lf 6493974572352735019030) (lf 1400971) (lf 1400971)) (lf 12819243183) (lf 69826572574827) (lf 9371900847131911159852)) (node (node (lf 46732801187861) (lf 8191246189211708604484) (lf 46732801187861) (lf 46732801187861)) (lf 864792845495992472) (lf 3195149) (lf 1008911877701107776)) (node (lf 18143888236557) (lf 117111747289283) (lf 3539307) (lf 720652914045222924)) (node (lf 29140078338053) (lf 14295908500) (lf 14228185172) (lf 882806691161735176)))) (node (node (node (node (lf 1204357) (lf 7010456379322219577356) (lf 1204357) (lf 1204357)) (lf 1515687) (lf 122610245066907) (lf 864774699392434200)) (node (node (lf 1302673) (lf 7305703371390492999706) (lf 1302673) (lf 1302673)) (lf 3691421747) (lf 13651122103079349665842) (lf 7822257256844736544822)) (node (lf 10256524826167014998022) (lf 1482909) (lf 3211553) (lf 139646433361992)) (node (lf 6375596059) (lf 129207314768067) (lf 3473789) (lf 5534689829625983565832))) (node (node (node (lf 2483134469) (lf 7305766414088694906892) (lf 2483134469) (lf 2483134469)) (lf 96218878664867) (lf 1843297) (lf 819740902141902876)) (node (node (lf 2214731785) (lf 7453376406470775062560) (lf 2214731785) (lf 2214731785)) (lf 12416622771) (lf 7986798647) (lf 7822284280641524072506)) (node (lf 18143619751945) (lf 140200551833775) (lf 3424565) (lf 116555749572692)) (node (lf 53330676293661) (lf 1695947) (lf 10470088732) (lf 7453160220494521352200))) (node (node (node (lf 1368199) (lf 828750302298767380) (lf 1368199) (lf 1368199)) (lf 1351106279510458380) (lf 61030076604459) (lf 819749698234925100)) (node (node (lf 14161191059) (lf 891813893100847152) (lf 14161191059) (lf 14161191059)) (lf 9076653869361651925158) (lf 3195139) (lf 12885491776)) (node (lf 50031738724379) (lf 12953526433) (lf 3547567) (lf 15704457322)) (node (lf 7084274890716363292816) (lf 6107586579) (lf 100064887242806) (lf 6272640657369000624136))) (node (node (node (lf 42333143932933) (lf 6493992586751244533782) (lf 42333143932933) (lf 42333143932933)) (lf 16040452267) (lf 140203773485263) (lf 1008900882584829996)) (node (lf 117108257235091) (lf 1414164371814629402) (lf 3244303) (lf 112157702848584)) (node (lf 1279038238836817932) (lf 117111747289221) (lf 3457393) (lf 765696606900404250)) (node (lf 1351843) (lf 6510256201) (lf 835595) (lf 7231979435594699227144)))) (node (node (node (node (lf 1335431) (lf 7010483400919983849484) (lf 1335431) (lf 1335431)) (lf 1515685) (lf 120410617757850) (lf 8265096191712208519192)) (node (node (lf 1433739) (lf 7453376403172240179226) (lf 1433739) (lf 1433739)) (lf 12148170915) (lf 1859795) (lf 100063611781174)) (node (lf 100615985504407) (lf 35738356244535) (lf 3162407) (lf 1008918474234003532)) (node (lf 10805829783) (lf 8634058124478159274122) (lf 3383707) (lf 6493920521460625080328))) (node (node (node (lf 10000375941) (lf 8191246158425383026700) (lf 10000375941) (lf 10000375941)) (lf 129204361715875) (lf 7181492323) (lf 116558702215196)) (node (node (lf 1187981) (lf 891813892295540772) (lf 1187981) (lf 1187981)) (lf 828761849185206420) (lf 3113076) (lf 1144016568389795898)) (node (lf 84122774184073) (lf 9371810785588751548574) (lf 3359035) (lf 9371999948313946046548)) (node (lf 88521357631641) (lf 16040714443) (lf 810742499986800684) (lf 7231817306008113594376))) (node (node (node (lf 10268844169) (lf 7305658332095684329492) (lf 10268844169) (lf 10268844169)) (lf 11879686285) (lf 1630361895557480490) (lf 864785694508711980)) (node (node (lf 12013756563) (lf 7305793455477668479024) (lf 12013756563) (lf 12013756563)) (lf 9076653868811560468630) (lf 3449251) (lf 116561118134336)) (node (lf 120409073868947) (lf 13624713411) (lf 3490133) (lf 119854821408858)) (node (lf 2617548835) (lf 14698569923) (lf 102263910498362) (lf 7305658325498614562824))) (node (node (node (lf 81000834017446539126980612) (lf 891813891356016662) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1450033) (lf 131407344681134) (lf 819754096281436212)) (node (lf 117108525703317) (lf 12550758555) (lf 3162391) (lf 15704342600)) (node (lf 10805813403) (lf 113263053914246) (lf 3252619) (lf 855780694075883568)) (node (lf 12148056197) (lf 5704851481) (lf 983051) (lf 8781541966586139164680)))) (node (node (node (node (lf 1335443) (lf 828753600296828940) (lf 1335443) (lf 1335443)) (lf 828759099600830600) (lf 140202833862875) (lf 10201530392)) (node (node (lf 1695879) (lf 7305676353091263610912) (lf 1695879) (lf 1695879)) (lf 12282388627) (lf 991349) (lf 954863184614424630)) (node (lf 819742003734659206) (lf 69823216705591) (lf 3195179) (lf 123159530176596)) (node (lf 12819095707) (lf 13758980237) (lf 94567060045835) (lf 8191020976244990836744))) (node (node (node (lf 13221666949) (lf 828744804740546580) (lf 13221666949) (lf 13221666949)) (lf 8633913991695816810634) (lf 15772442819) (lf 10469900316)) (node (node (lf 1319057) (lf 7305703377987562766374) (lf 1319057) (lf 1319057)) (lf 65424633159703) (lf 140204310388959) (lf 12483084346)) (node (lf 101715631349909) (lf 175926223028256) (lf 3506491) (lf 14630649946)) (node (lf 123708011454623) (lf 15034073292) (lf 11543830572) (lf 828750301493461000))) (node (node (node (lf 352267) (lf 891813891221798932) (lf 352267) (lf 352267)) (lf 3288719399) (lf 130857655943338) (lf 918828890037256236)) (node (node (lf 29139004497941) (lf 999907981276201030) (lf 29139004497941) (lf 29139004497941)) (lf 106115288719513) (lf 3211529) (lf 954868682172563520)) (node (lf 8043618171440365453450) (lf 15235375299) (lf 3318163) (lf 128650914431082)) (node (lf 12013887651) (lf 5704818709) (lf 1105992) (lf 7010555456314998652936))) (node (node (node (lf 7526974222789667537028) (lf 6125039693076896153626) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 11215908654132681342992) (lf 202317723713584) (lf 954862085102796852)) (node (lf 117108525670533) (lf 1581243) (lf 3293463) (lf 128649974825032)) (node (lf 10537312397) (lf 4899512329) (lf 3473785) (lf 5903588682303826657288)) (node (lf 12148056197) (lf 8120967193) (lf 9329115238) (lf 5682272791614206427148))))) (node (node (node (node (node (lf 286739) (lf 6125012663782550487052) (lf 286739) (lf 286739)) (lf 819750800901554310) (lf 1558297154224209946) (lf 810731503863889944)) (node (node (lf 81605370723245044590002182) (lf 7305649328194964455450) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12953460881) (lf 974899) (lf 98964100481076)) (node (lf 7822230220957683957892) (lf 1581229) (lf 3490077) (lf 128650914381896)) (node (lf 6375612447) (lf 129206375243971) (lf 3391869) (lf 7231754255613330292744))) (node (node (node (lf 1409359877) (lf 855785093665898508) (lf 1409359877) (lf 1409359877)) (lf 90067113590792198824411146) (lf 1008928926708908190) (lf 774704905868115996)) (node (node (lf 1140957193) (lf 891813892027105312) (lf 1140957193) (lf 1140957193)) (lf 1387172460461703188) (lf 8121147447) (lf 100063612108854)) (node (lf 18143619768329) (lf 140200551866551) (lf 3309873) (lf 139652204838996)) (node (lf 1318945) (lf 6375989323) (lf 10201653272) (lf 828744803935240200))) (node (node (node (lf 319495) (lf 7010456383720266088468) (lf 319495) (lf 319495)) (lf 26941055131661) (lf 15168209060) (lf 85769960947740)) (node (node (lf 10134659219) (lf 891813892698193962) (lf 10134659219) (lf 10134659219)) (lf 135802505322663) (lf 140203706269886) (lf 1053944575440011322)) (node (lf 828750302635278472) (lf 106115691389089) (lf 3440961) (lf 15704342630)) (node (lf 106113677861009) (lf 1728595) (lf 98965375615028) (lf 7231862342004387381256))) (node (node (node (lf 1663115) (lf 828750302432985110) (lf 1663115) (lf 1663115)) (lf 16040468655) (lf 69826572574823) (lf 11543707692)) (node (lf 83417800140907063963435012) (lf 1531963) (lf 3244301) (lf 105561170165824)) (node (lf 15944730714125) (lf 13758931139) (lf 3285391) (lf 792710508083281932)) (node (lf 10773132750418740527108) (lf 117112082825364) (lf 116557561659476) (lf 891813890416492552)))) (node (node (node (node (lf 1335429) (lf 7305604284502109274124) (lf 1335429) (lf 1335429)) (lf 1368201) (lf 122060489244874) (lf 10201137176)) (node (node (lf 1433745) (lf 855785094605422618) (lf 1433745) (lf 1433745)) (lf 3959857203) (lf 2023651) (lf 837769594302578742)) (node (lf 10256632915856673923078) (lf 1417373) (lf 3244321) (lf 13691043916)) (node (lf 4228112407) (lf 8043708269824413548682) (lf 3506557) (lf 5903624711100845686792))) (node (node (node (lf 4630814725) (lf 8781505939988143390732) (lf 4630814725) (lf 4630814725)) (lf 129204361732267) (lf 15101321377) (lf 837755300651417628)) (node (node (lf 3288473609) (lf 7305658340891777351716) (lf 3288473609) (lf 3288473609)) (lf 12148170917) (lf 17114783927) (lf 864793391090106426)) (node (lf 2214797333) (lf 140200551833759) (lf 3473717) (lf 1144030862041202772)) (node (lf 53330676293657) (lf 1827023) (lf 85771235934236) (lf 8191029983444245594120))) (node (node (node (lf 1630343) (lf 7010483405318030360596) (lf 1630343) (lf 1630343)) (lf 11879686315) (lf 1630363545429098570) (lf 7822257251347178405932)) (node (node (lf 10403111059) (lf 1071957878195994672) (lf 10403111059) (lf 10403111059)) (lf 9076653869361651925142) (lf 3252619) (lf 105561169920064)) (node (lf 85231410240267290920763402) (lf 12953460897) (lf 3457357) (lf 983152)) (node (lf 8265006124671624773784) (lf 14698586323) (lf 12483354682) (lf 6494001586253917896712))) (node (node (node (lf 42334217805837) (lf 7305649325995941199894) (lf 42334217805837) (lf 42334217805837)) (lf 12819226791) (lf 140203773485231) (lf 94566053888044)) (node (lf 117108525670547) (lf 1414162721943142426) (lf 3178773) (lf 14227767368)) (node (lf 1279039888305586188) (lf 13758931077) (lf 3482023) (lf 792721503199559712)) (node (lf 11611185315) (lf 8120967253) (lf 1138790) (lf 7305766411889671651336)))) (node (node (node (node (lf 1597575) (lf 7305631306099873546252) (lf 1597575) (lf 1597575)) (lf 1515697) (lf 1826911) (lf 954846691940007960)) (node (node (lf 1695883) (lf 7305649331493499338784) (lf 1695883) (lf 1695883)) (lf 12148170899) (lf 1859763) (lf 1144014369366540342)) (node (lf 711652314142883974) (lf 35738356244527) (lf 3260711) (lf 112158239932492)) (node (lf 12819112095) (lf 1679437) (lf 3408255) (lf 828743704423596040))) (node (node (node (lf 11074117765) (lf 5682272796012252938260) (lf 11074117765) (lf 11074117765)) (lf 129205167022243) (lf 1925347) (lf 954848890963263516)) (node (node (lf 10805715081) (lf 1071957877390688292) (lf 10805715081) (lf 10805715081)) (lf 1499191) (lf 2089087) (lf 918836586618650682)) (node (lf 88520954929289) (lf 9371810785588751483038) (lf 3391803) (lf 116556286525524)) (node (lf 123705863954589) (lf 16040845519) (lf 819749699241558060) (lf 7305604282303086018568))) (node (node (node (lf 684626317392527492) (lf 828755799856988180) (lf 684626317392527492) (lf 684626317392527492)) (lf 11611185293) (lf 131407411962059) (lf 11543314476)) (node (node (lf 14161240211) (lf 891817192172601406) (lf 14161240211) (lf 14161240211)) (lf 12416639157) (lf 3482023) (lf 954868680964603968)) (node (lf 6862900449933387776138) (lf 14161584323) (lf 3359067) (lf 128650914381926)) (node (lf 2885984291) (lf 14698569875) (lf 12886007872) (lf 6494019600652427411464))) (node (node (node (lf 81000834017453136196747268) (lf 7305766419586253045782) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 62126769446959) (lf 139654017433774) (lf 837768494790950964)) (node (lf 99516071190661) (lf 105015911276699) (lf 3211543) (lf 917576)) (node (lf 10537361557) (lf 13356253318) (lf 3375481) (lf 1071961172771455038)) (node (lf 1482917) (lf 8120868889) (lf 1138808) (lf 6272559594774731063308)))) (node (node (node (node (lf 1597587) (lf 7305658327697637818380) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 123710025195679) (lf 1008889887468552216)) (node (node (lf 1433759) (lf 7305703374689027883040) (lf 1433759) (lf 1433759)) (lf 12550824099) (lf 958549) (lf 12214648886)) (node (lf 1253401) (lf 96114251522628260181950494) (lf 3244331) (lf 14227914836)) (node (lf 14966579355) (lf 112713566560397) (lf 112159246352395) (lf 5682272789415183171592))) (node (node (node (lf 7231862348606289805445) (lf 7305586274501646270484) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8633913990596238000266) (lf 15772442787) (lf 10469965852)) (node (node (lf 1450129) (lf 891813892429758502) (lf 1450129) (lf 1450129)) (lf 105015777091735) (lf 140203773386943) (lf 12483231802)) (node (lf 6789122479188201341064) (lf 1441187619047604256) (lf 3522875) (lf 14630715482)) (node (lf 88521223381137) (lf 123159128408208) (lf 94566053412871) (lf 7231844327605877866504))) (node (node (node (lf 614411) (lf 8191246162823429537812) (lf 614411) (lf 614411)) (lf 3154468903) (lf 129207784521898) (lf 116559775957036)) (node (node (lf 46731190542357) (lf 7305793463174249873470) (lf 46731190542357) (lf 46731190542357)) (lf 12416639129) (lf 3227913) (lf 123158187999296)) (node (lf 8043618172539877081226) (lf 1613893) (lf 3514795) (lf 1144042956669255786)) (node (lf 15235113123) (lf 12544308434414017740820) (lf 1138760) (lf 7231916385199915925512))) (node (node (node (lf 7527046280383705464964) (lf 6272613645666841002010) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 11879702701) (lf 24696987696) (lf 123157382692916)) (node (lf 117110136283269) (lf 1532085) (lf 3195163) (lf 7517028424)) (node (lf 720662262378037388) (lf 1663051) (lf 3539321) (lf 6051162634893771505672)) (node (lf 10846928735012479320070) (lf 8120770585) (lf 128652189565034) (lf 6051207673089068548108))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6272586616372495335436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1368229) (lf 1558295504352788506) (lf 819738703118647320)) (node (node (lf 1187979) (lf 7305658335394219212826) (lf 1187979) (lf 1187979)) (lf 864788446912544912) (lf 811091) (lf 1144013269855305780)) (node (lf 7822230220957885309060) (lf 1581213) (lf 3522845) (lf 1144042956669141064)) (node (lf 2080595991) (lf 129207314784459) (lf 3416479) (lf 7305541231908302716936))) (node (node (node (lf 2483101701) (lf 891813890684928012) (lf 2483101701) (lf 2483101701)) (lf 90068884478223274941366282) (lf 1144037465621381278) (lf 810733702887145500)) (node (node (lf 2214731789) (lf 7305766425083811184672) (lf 2214731789) (lf 2214731789)) (lf 11363716796102272647188) (lf 8523800679) (lf 1144014369366933558)) (node (lf 2214797335) (lf 140200551866543) (lf 3375413) (lf 1008922872817385556)) (node (lf 35736342732825) (lf 6375989319) (lf 10201686040) (lf 7231799291609604079624))) (node (node (node (lf 1122439) (lf 6272613642368306118676) (lf 1122439) (lf 1122439)) (lf 24741897609229) (lf 61029808136231) (lf 1144000075715772444)) (node (node (lf 10403094675) (lf 1071957877793341482) (lf 10403094675) (lf 10403094675)) (lf 135802505322647) (lf 1148553160883421374) (lf 102262635364410)) (node (lf 828750302635262088) (lf 106115691323553) (lf 3473729) (lf 983142)) (node (lf 123708011454617) (lf 6107603027) (lf 12214919222) (lf 7305649318299359805448))) (node (node (node (lf 1155085) (lf 7305631311597431685142) (lf 1155085) (lf 1155085)) (lf 11745452199) (lf 62129856897071) (lf 981879284820557868)) (node (lf 83418980732527781374738436) (lf 34638576050203) (lf 3162383) (lf 105561170247744)) (node (lf 18143888187405) (lf 14295802051) (lf 3375473) (lf 792714906129793044)) (node (lf 1315075282931302404) (lf 117112082825364) (lf 14630838362) (lf 999900281473581064)))) (node (node (node (node (lf 1597573) (lf 6272613637970259607564) (lf 1597573) (lf 1597573)) (lf 12416589989) (lf 122060489244826) (lf 918817894920978456)) (node (node (lf 1695889) (lf 891813891624452122) (lf 1695889) (lf 1695889)) (lf 3959873587) (lf 2023635) (lf 864791188845625398)) (node (lf 10256632915856606773254) (lf 864793395117523100) (lf 3195173) (lf 13691191372)) (node (lf 6375596055) (lf 8634004080183119200394) (lf 3539325) (lf 6051198663690790535176))) (node (node (node (lf 10000343173) (lf 7305793435686459179020) (lf 10000343173) (lf 10000343173)) (lf 102815948431523) (lf 15101313184) (lf 864776898415689756)) (node (node (lf 3288604689) (lf 7305676355290286866468) (lf 3288604689) (lf 3288604689)) (lf 12148170901) (lf 17047675062) (lf 12482838586)) (node (lf 1677893641) (lf 7084410014100092207262) (lf 3506485) (lf 1053958868554301524)) (node (lf 87046200935750735069642768) (lf 1958095) (lf 1053928084040663068) (lf 6493947543058389352456))) (node (node (node (lf 9739988966106397196292) (lf 7305631310497920057364) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11611234445) (lf 1630363545429098538) (lf 837764096744439852)) (node (node (lf 12013723795) (lf 7305766433879904206896) (lf 12013723795) (lf 12013723795)) (lf 9076626847213796245654) (lf 3318163) (lf 1144019866924679232)) (node (lf 120407060603027) (lf 869299194036617376) (lf 3490125) (lf 17046683760)) (node (lf 8265006124671624773776) (lf 14295916739) (lf 12483387450) (lf 828753600028393480))) (node (node (node (lf 80999653353768227677749252) (lf 6494019608349008805910) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 16040452263) (lf 139654017663182) (lf 94566053969964)) (node (lf 117110136283283) (lf 12819325099) (lf 3195157) (lf 15033172040)) (node (lf 88521223397525) (lf 14295801989) (lf 3359091) (lf 891800695001890848)) (node (lf 12148056227) (lf 6510256153) (lf 1106032) (lf 8781505937789120135176)))) (node (node (node (node (lf 1204363) (lf 7305649320498383061004) (lf 1204363) (lf 1204363)) (lf 1450121) (lf 69825498701915) (lf 123155503644696)) (node (node (lf 1302663) (lf 7305658338692754096160) (lf 1302663) (lf 1302663)) (lf 12550856883) (lf 1728691) (lf 918834387595395126)) (node (lf 819738705199775878) (lf 69823350956091) (lf 3309863) (lf 112158240014412)) (node (lf 14966595743) (lf 182524098199620) (lf 3473791) (lf 7231790284410349322248))) (node (node (node (lf 13221601413) (lf 5903633724897170210836) (lf 13221601413) (lf 13221601413)) (lf 6862972516324592599178) (lf 1859779) (lf 119857237147676)) (node (node (lf 1187977) (lf 7305766427282834440228) (lf 1187977) (lf 1187977)) (lf 30239992635415) (lf 1720444884563640382) (lf 116560715481146)) (node (lf 101715631349911) (lf 1581121) (lf 3440955) (lf 1144030862041284692)) (node (lf 106113677910169) (lf 15101190349) (lf 837764097751072812) (lf 6051252706886319079432))) (node (node (node (lf 106507) (lf 828759098391920660) (lf 106507) (lf 106507)) (lf 792728653582860428) (lf 130857656139978) (lf 94565516771372)) (node (node (lf 7748434236364146507923) (lf 1071961177267748926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107974297) (lf 3383707) (lf 8634031095177303195712)) (node (lf 8043492070650799079562) (lf 15235326147) (lf 3473755) (lf 8053981286)) (node (lf 2886000675) (lf 981901281160872082) (lf 105562445234240) (lf 7305676339897124077576))) (node (node (node (lf 112711552868493) (lf 7305793441184017317910) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446957) (lf 1144045712696787118) (lf 12080185396)) (node (lf 117108257235077) (lf 105015911211163) (lf 3227927) (lf 983112)) (node (lf 10805813397) (lf 4899528773) (lf 3408249) (lf 5460866824533992112136)) (node (lf 1351813) (lf 8120967241) (lf 17046757502) (lf 828743704692031500)))) (node (node (node (node (lf 1597603) (lf 7305676342096147333132) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 140202833862863) (lf 83570937610264)) (node (node (lf 1695903) (lf 7453277327278972731424) (lf 1695903) (lf 1695903)) (lf 12550824083) (lf 958517) (lf 981884782378696758)) (node (lf 18143619768341) (lf 106115691372719) (lf 3457325) (lf 128657088397396)) (node (lf 12819095703) (lf 13758931085) (lf 1105931) (lf 5903633718300100444168))) (node (node (node (lf 1105927) (lf 6125012668180596998164) (lf 1105927) (lf 1105927)) (lf 8633913991695749628042) (lf 1859781) (lf 1008892086491807772)) (node (node (lf 1543675923) (lf 8781505954281794551846) (lf 1543675923) (lf 1543675923)) (lf 105015642841255) (lf 140204243271902) (lf 139650460008506)) (node (lf 720660063086346376) (lf 175926222913568) (lf 3309887) (lf 15033221216)) (node (lf 106113677893785) (lf 13826097296) (lf 94567060668460) (lf 7305631303900850290696))) (node (node (node (lf 1155211) (lf 5903651740395191353366) (lf 1155211) (lf 1155211)) (lf 4228243495) (lf 1957999) (lf 954857685848326188)) (node (node (lf 46732801155093) (lf 8781532989073698357310) (lf 46732801155093) (lf 46732801155093)) (lf 12416622745) (lf 3293449) (lf 12885884992)) (node (lf 1286173) (lf 46734143692867) (lf 3359083) (lf 139646433427568)) (node (lf 8338730055520019054755) (lf 117112149942421) (lf 112158239719431) (lf 7305703361494888349704))) (node (node (node (lf 7527046286980976582794) (lf 828750302701420570) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 12953460911) (lf 958563) (lf 12080431156)) (node (lf 6641530511650192507012) (lf 1532077) (lf 3244315) (lf 8053899336)) (node (lf 2214846491) (lf 58829979623499) (lf 3187075) (lf 6272523563778688778248)) (node (lf 88859811120685952352403462) (lf 1794139) (lf 9329115248) (lf 6272568601973985820684))))))
set_option maxRecDepth 524288 in
private def p14546 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x53605f8165030e053427f810a844b09140eb82248a4b0664066811a821b0604292810c92eb066c17b8269065d25ce17b83c28a8b243c2a24107818e0552081c1070016040a4b8c49f0b0525be1e683e089a7134c1ee496d893e132a4b5c4cb09aa11f203ec0b300f90e7601b839d06a60dc24b4c4950889259e1e683e292cb0f341f3496383ea0aca4b0c4cb0ac2114a4afc291056525761b484448a6f14dc487893292b712844acc49b0aa1255e21a845692ab0e1c206495384d20cd24a8c439086e00824a7c3cd081906d60e181b50145253607983e2929709dc1254501925a1402283c5070965252624f8583051a24b41764947851a0bb24a2c3b308e5147605d851c91a70de41bd88d292870ebc2394941833203340aa46dd80de1b740d7493f85ba046a084c18d0572042249ec0c7032205bc0aa493b82aa056406a840c89f310f449e41fd895a12fa0c4c2b9031213e40fe4565857202fc2b284f9021124ae1ab83708a27074c28b851303f9248605280230081147621681ce844f0754113851d03cd23de062811a8dbb138c28544bd876a12f22c9c43508b9160647b81ae897b12f42c0458f851a0ba22c6c92d0b05162e08584f309d9160613884748aff05ec03c4573865e09c425f44dd89ba01022b6c54906750d5e1ab83550931030e020892101851476288851c8a9f153c2c344e1818a0452168c17900f10b26164849105a1015e02b84e08abb029c495410f84be043a2a5c6dd0dbd139e0c0893a800b0604002404f80ae139a020c041009d053602c814c83fb01140fe407380ae01ca03ac05700e9089e02d822680df015c03741ff808a07fa085c04302150436021810c8213010c084407180ae01c2153c49f054d0a9624f82a48553127c15443dd893a0f72114c05b045112c624d84b08a2315cc28844f18ae613c2042c57f010913262bf84c88a93152c2a4453d8a9614f2298c54b0a61141e2a585068ab315742ac45538aba154a2a7c55d0a9d14162ae85048ac315b42b0454d8ada15322afc5930abd001e2c080068a1f160428744b38b1e12ca2c3c58d0965132e2c584b2800f132c00344c98992001a2b2c0450b0d030e06180430ac903060bf80c09267127c499423980c608e21e1c06307850e36032838c8103017c040407d80be01f21c7c065071d0e460328390840b012c102423f80c608fa11bc063046d08ee031823a91e7018c479423d80c608f208dc04902350156023805480f7017c03d407980be01e203fc05f00fd0456024811482af01840ab415580c205520adc06102b50dd6026837491cb012c47240c180b203040b0814c927b10ec0104935818a045e02481168a3f15b428f44eb815a13aa08cc049023106260c48045057224d2481c42d1205156e05d83be8a7f156c29f493b817e047c08448f580c623d247ec03111f9249e05e83ad014513862708072924709fc051491985ba0b2a2c3c25d12310e4e0328392821f062402c810e8ae30eb4214410f81860ae408744e7804601ca042c4e70109122e2c385710915145e0208027009d001609280ab04b6000e02089270ab6145c0fe80050006248a493c04109be13ec49344ff89ee13fa274c007010a13a426549398092068408a44e189c2021249bc4dd09c924d606181088b0b098c19a422580b6089229ac5870a69154625884b30aee161c2c245338aa214ca499c28d054915062a0853292630a34151c49f054524be1d780a28a3315fc28c48f78a1a13762b984dc89d7011447b410f80860214275810e925b164c299490b805e242a47bc025009d138e2c084e28adf122c25988f70add12e624d84b88a37160428d492b82fe058c042807109c3139c2bf84e0857b067c02482bd023124a605180170229249e02780010211249613d84e30b02148a48fc0650b230eac051452589d6021227bc57309ed13ae27b857309d5133e267852489e715fc279451580861452289c91f0a2515960c3810889fb160427e44e98b0213a2284c0850b2214220acc06102b1145606184cd810a13ac26684f7021513e627c85650a29248e084804f124313cc48fc57f09b113be2c084ee9237018c48d491d899e145a26bc4d70abd246e134823a9233075c0fe452184f6021429085918afe139a2b5c47b09ab13542b543338b2212da0aec06102b90cc6199809d0661245e02981448973164425c4169829605a225cc4a1097123e62bb84d189a2161447c45298aee161c29445918b22135e26b85838b0612ca2a0c4d70a81154626b85410675134e2a884d30b1316242594907854a14ae25989070a55245619d89138a8624462688585096515e62bc85508aab164c2aa45038a06243e2bc852a847307741358238878709a411b43bb8776023c1e1490d801600741b844258116023c2124373809a0dca485c047016a04e402a4909812a026c01049078af21622337c66f05fe1b1a0c9c0b5032604d40e5490581960f5a481c3ad1203065c21241d18112025c0e741cd83a2022c0e648ff869a02e414348fb80ca0d4c47d48fd808e02dc02a48fb87320eac1c641fb89660ce42c285870a8507be0fd81ef004123e624d84b291ef164c2c148f584d608ea479c1d9046d23c61bf845091df0dfc20348ed8b261642475c3cf07a20082474c27708f9239e147831305d123960ec826704091b7636583f70db9) (q (ReplayFast.packedGroup 6 0xd3447f81cb049a0bfc1288253023a24f41bc8873117a22cc4628827111e009c0e9825d014a030c0c482b504c500b610a8415013602640448047002200241e0842f02ee23fc2d5830905fe04142e7893d0b9a179c0a587b0800b00b41bc8004815f0c0c07f40058bd21574287842d0092011c002814511021692002c02d06f617a42ae850f085a013408788a9000a08544694005809a012443b804b1182001415a82b911ba0d0404c8097065e0134008800905620c0417f82ef01fe02bc28a88c9048a20ba087c08901360efc1ca85e90aba00b4287842d04260e7c0b1810f13361574158801100120da40824349815a013402588ad103a009c12484ff009d05d610e88e6821f0ac40088009021d058e1588097009a012c02480110012058c17d830706820d240ba80ff119e22ec438889d1046222c08e82b90156008c0614163809a012410a8871113a208c45881290156008c28b84db09c6013c0388241048e057c0b188c3061e0bcc445450f809a236c284c42f0276004400482b102ee03fa016c55d0bd21f9c0248047085a00b43d283a38f7605144c8402d805a04320d8c8830f6905ee2878522821b022404d83be815f0224004857e805b26342ae85e90fce0434109842d009a012402381b10f521efc3e387f1024e00b4023804d042a1f7c057804b0fa6096c02487a903021f1c0e982b1074614240af817b06021e1c2d986dc8a13011c02682150fbe0224008800901fe01e43c382490a290e8e158804b009a011c3e980490f52026404b801100120c1417f830d02ea03fc3da82dd03120cbc3f641b1885a026404b804b0092011c008800906ee1f443d387bd0f8a074c09382150fba096c15881b1060a0bfc186817501fe1ecc16e8189065e1faa0d8c089008e00242dd82490afe1e12087c30705c203fa086c39f07320e542f4855d0fce10b44c68097009a012c02480470426043417d81b106820d240ba87db0fbe1f343dc87a30fc21e043d783a3014e043a0d8c337060a16cc023897d01320134024803f002608dc2cd85210b6a16dc3e387a10f6e1f240c081b1074614222dbc02b124a01ca0d8c127030206c22dac04b008e096c12c87ca8a43011c4be804d0096012401f87870ef61e243bc881903020e8c29045b38132011c0098241046e26643be82430efd04362ae839f073217a43f3842d0022002410a82b10b6e0c0417f80ff023a265c08645158b660b742df85b5094a228c402410d809a012c0248047007e1f7c3e687b90f461f843c0818100ba0e8c053810d0fb60bc417787af0faa097428a45b78aba0ac404c82150026084c1cf8047002200241b48105061a08dc2db8997132916de2dc85b70b6612744c2499b861a265a4ccc24504921f024cbc5ef0baa09dc2dd49958f021f0c12387d48fcf011c3f3842f027616941fe85f090bb1214152455d808e01342ae879910ba012441e85e9085a04fc09485a493270e7c1d245e9931a17a22aec3790ab91e6e18081568abb011c3cd855d130e011c024878b085a1e344c8c1270b491576023879b131a15743c6842d0bd115760238049034a04fa02cc0590ab9220e17f8154901b20344418165102920360b381611019213e026804910ce0484427498f870e115a086c2b904be04324c6c3f70be1262e04b801102ae0c040ae49898bd20fac2ed49878b4a17a41fc85da9253049c3d2488d8a921662440c04d0092011c43987e5024a229243ec00f002a006400f83e591d60f9243dc3530719217e25684c08817102c0ae484d86b61262425c0d10235211e1b78039088905d60ba81068a770ecc22a835b071d100e201853a8aaf15842ab48418abe149a41fc049008e071c09f4813809224a2201c5590805179625683230985173e1e6842d081e24f44b345c9832a13322a7c54f072d15be2308433089912ae01b80808863127c42042ed8b9e1724409828f0862019403182ed0b2617f2176c5c1043e20d42fc82ed029620fa218c5c910260a3c2f2849d108e10c42fe85fb095610cc2b7443180ca018c22e84310ade12ac2fd484780ca01841e283c7082617e2409c5cb0b93204c2e44843838e0502409c4a512b11fde03280630b251fd64bf85768ed7212c42181630fed0b9e3fa881305ce1daa405c5770961201614582a48ff71fec40282b910151dae02f80610ed6204a420c52b1261203e0328061083610423fac06310821fd40b18165108d1fd6420805f00c61fd40b0880e906b01940308834907f0c1c2d84835879a104a3b5c76b057220d442f81670ff51dae02f806110f620fc0b388048b1b132c26a847885db018c03082ed0ed61632422c21f05da113c29cc5610a71210602f806300c2201c43e81671081135e26b844e8ad715ac2654825904a2232409c05f00c21fe642287f9109a05944094845908a2202451c5311145261614689069307005c048811a9303135426548a38afa12c2422c84502ce202a3fcc16102c61fe2412c82502c6228a4bfc49f1221132610f8583125a0ba20edc1db03ba12621d2c07d061a01ea022c04503a61322042c05d074a02124bec0a9015e1dea4bdc19b05ee05524bcc4a7096d23560ca80a2919702e41a3c1970145098e45288cb11aa06541318347065d07ee13b81fa9033096412d881892ef098c19744ff89ba1392266c06304d2028a021c0430999) (ReplayFast.packedGroup 6 0x1043d685f10092011c04b801107e20ff410785a50bce04fc20081c102ae1e72020c049008e0364216813f0f3e084c09681670f421684124830d0b4500fe272851103cd00a61eb8498804b000409180d90096012401281a50b4a17a4216883f0baa17c41f885e307c6123c24b802906760c4416984c30b8e0c642fb40298936244a012c12301b201240238082802b123c24b82d2802700040098123000e012402383790f49004e023800101b20124009400780520004024804d000e21cc090804701b2004e0a185a4800f00a4000809b011208540228007025e0efc02680791046029401283950026136c0204013814a01340248871009622ec012801109c601c4039821302be0594458888b048e01bc461851312f60ae44674007808a001c000802900f2004a004c01500120e6447d896706e1004e053809b01120efc1cc8395017e04840568025009a026404b804109b2136c27984e304260d2412d8109002620ac40b803f068a144c28e82b500ad004e026801300e201cc0b280af0482091403a888512e622ba01fc04d007e20cc418818f0109029e0568025009a0124097804109b6138c03c8803021a0e540398249042621b203cc0890012264a03ac04d009221b445b80bf021101160148001008a001a02ec277067d01161a58215009a234c0568025009a026c044804b009204bc1bd8877118202fc27584d909b613cc2718045077a07441ca815f00e205e44174045809a012443b804b1182042446e842d0312238c448818b0215001e0268007114a011410a889c808b00040268049000e219c05f804b112e229406c8029109e025c00884eb04b6136428c84f30212229c022815f00ba2054406897b02aa226c172822480bb00040148007009a2294022815f0092219c05f80d9109e012c44b84eb09b213cc08484df099e096c0568089001201e4120827b06761524026876f09650116026804910ce02fc06c884f0096225c27584d909b613bc27180ad004a039c1ec807511520d841af8071102a084c44a804500ba16741cd88aa80eb013400a800906e20e541cf8071102901be026801104b6097c12e88cf12f6230a02dc1810156030a003c09b0132025c044804d0092001c0c0817f03060614439886110ea21e44c5834105e20cd420d83c0800f026c04483c10052000409580ab004a001c26e850c800f10ac0148001025602ac04b804d0096012400881af02be059c003881d101a200c0aa82f105e620ac2b2881e800f057c044800900f60e7c1cd808902be002403c8161025602ac0128097009a012c024803f0022093c12a82ff02aa224c44288891122221c43083510a2e02fc00384da8053011c026800100521f92003c05b03ae001a014c047009a01243d4812300de0f641ed87f1014e00a4023804d00921ea409180d9010500a6023804d00921ea405f804b0fa6026c04c809700220d2c0c6810b09ea13ec28d853f123a00a43da815503120b9417987ed0fae097c15c831d03ae08a40ff84b508d2112423b87f28053011c02680490f5202fc08584f509de138c00a800906e20e54014839f0f0d00a605f8029029a059403a80e505ca0904150830e814f01bc1ec804d008e0f6c3f883eb00921ea4091816302e2011c02687870f7e029c06041718b4a07044c44163802a00241cf837080df011c02680490f52048c06c80970022083c037878702c61ed40ab81710105058e023804d00921ea409180d9041e01bc3c380890012058c03c85ab0bce052c17f85cc82c7011c02680490f52048c037878701b205e4041c13f0b4901be023804d00921ea405f806f0f6a061c2c581b080df00a4023804d00921ea405f804b0fa6025c008815702ba057c07384ed09e213cc272810902161fb404182f700de058c3eb420f92ce178a0d8c02902ca039a0c4c097002206220c6c047009a01243d48097002206340c387ed0f6a06260b982f102a90306023804d00921ea40c080bf00961f4c04c8097007e06240d7850d0a1613dc27e84e702120ad43f68341065e0b9417880c10f690626026804702ce1e1c04b8089009a011c008800902be05840d8807882ef124c1f34163848a091c3ef820f0f8d030e0928581008102be124807280af0c04197404382e6072a016c21f11cd0016232831912f1000e00187e506f62362001c37906ee1f8a000c00106f20014021810f082a013402580030a12214a001c0050086043c20a804d0092000c284883c800700140168043021e105402680030a122162001c0010252096c00080ad000a063c021800305760adc2d282df0be2170c25885290549010e000802d009a012c023837b06f22364221821a800300b4002809b011201340258049008e030c0b187d90fca1f3c3d283a706ee096c0c787e3021e0efc2f7839f0f060e8c1ca8097011200440048177000202bc0e540018b3e00fc08e81c70baa09dc13c80570002010a0b1c10f0186001420a8508818700b4002841501360224026804b0092011c01f87930f321e543c58791074e063c12d83770f2e030c2ea83bf0bde0e541cf827904ee1ddc02b821300561e3a087c09b01120f02061c049008e030c4c3834b027d030e1a5842e805b011c01680c3042a1e52061c02d06f2013410a885a805b001413984150136026404b8089009a012c024802d042a0f0421781a502ee))) (q (q (ReplayFast.packedGroup 6 0x167e1cc83be8b3b0b741a7459b886a111211fc0bd047d166625d849888df12fc2468456847f099449741db83b608fa067c0cf08dd14de08982cc84b70e6412d44ff8a6e13fa2c8c3e3129a041a2c5c03f0ed510063dd812910c906f60de8400826304a40978131106d090e2c58247048620022c5c7fd048a21aa082c03b020916060dc842e8aff034c0aa44f5816e13d223bc31908ed15b61818307020515ae0f782b28acf051c49f813e8acb087c032805f00c601840368821100e0dfc0a585d08abb0da41d042a5851a0a922a9c5530aba1df412187808abb091412387c285db024c04882ed065d155e032806308b9154e3bf87c104921f520bbc36902ee25722a8c01d07a606662098199081903061b780c0872710e40f6895c84f707c44ae4259862e0e4c19d404f926e013a0a0c13f043205020f2c63f01c61c9a06fc63501be189a0dfc1bf05750756196811482f70b2c167819f08e20452012c413004a1032065c033010102b61b483e0804f02b412c81d5004e090c13d817b03c9026618d828f05d100fe2a8803f0131031e06380cb081d15460b3809887d7123c1f54165801211cc1da84c282c302ec217409990220584404403f82ca21fa015c02b049200fc04c4545826224a229fc01b01fd14ae21a848b124d14a60ed823685ef066c17b893a8a470ec443d452183420f8c1e881148a3b02f41df451b8116027c1df425b8756096a175c28f05d506660ce81548257068408c411f8256047c3c940cd819a066228cc35305a1145e20d840e883310641d5840c86b7124c207841306b60b4228ac3b10719144e47583e0836f06dc288c321069d143e1c5840c83c7078c498450d8322018405d85908a1706440aa450980c6099c05141dd847608dc0ee8456825704ac09288388a0f10d422c450386fa115a000c0010bb513fe14682ea89fb038c11c44fb8f9e111c3f240a982ee111204cc0a9013113de01d890d020113d6017805489e700ec1b844f182d2140c49942a5854a0cea1d0c05f00ca0e82277c48f0922035a276c1130289047e095811f0f4513ae24a848d0599139e21c81eb09cb08040ef44e387fa177226fc1a3066913761e683d102b9100620086e889b703cc0e0842f02fa011c1f144d98da60fc436544cf9082113a264c0f312cd12de1b3887c890b0194242426184c208ea245c26104ca1162244c261046d06660cc8114890b0d4c0104391872210dc1a9844488ff09a411f445388a619221acc35907190dee045837a817f127c05f44018d920c4c353433b862e0cea0a7c3d5029e1004168841288031034207838f029e24220dec1bd080111de18b8688853b0a342644279853a09e2238c2cf08df034424c44538cea087c341440b85260a5401042998532102a213c1a1028905c624d817088170a6c01044018d5a0c6c34843f391d6008407683e287d7125c16543db91ce1ae21ecc6c111ce1a7a1e0c3f10d5d0ef62578498837b0c6418b868c81930324065849882f306f40bc43b7862e02c21d3c3d3071d0e96391861b07e61bda1d1c3f107fa18421cdc65d07e219520afc15f0e3d0e4e44684b686f7023c2144379878e1c8a1b0c3b9076e028a1afc55711dd0d46219844e86930ca41f1434586c60f9a1a0c3f50c2d0ce620b873a8653036411c42f384ee23a41798338854b1514152431d86fe0e5a14fc29f08250bce26a854685df09dc2b542e588c2094a168c3b1071d0aee17081468573003400f837081070dfc04142b784ee25aa0fcc087012a0f02084c1f90137026c084872283f31c6c0fc8742856b128425284a30d450aa608a82c8854710e40f58444854310cc230844e853f0ec4213429d87f60fdc30642798c2e0ff43774263853a0a7c010425f8872077a12ec5830aaa23ba12dc353071d094e13b847a84a303cc1f44239893e241a114c4a30e9108962518550841f0f1c39e41ff8a62121415140b3893a02ca0a8c1510652103c0fec48f098507e61f886ee83cf02740e541d781c612740a641d1806a02020d9c1c7085d06c61ac884c835f0ecc05140b38b0e14ac152855309120f7203dc0b300f5063e0f082a282a70f540a9840e831b0eac1c7418b8ada16620c4c39907560f841e783cd0725061e16c82c8830b24f4217418183360cd20bfc55f0acd05e60d980a282e310cc251848b101505b60718163893e2612041c08308fe12042298557080d020e2c189610aaa020a0afc3f10de5055e1f886f4829b24442c48577121e217425841438a0e05b2087c72f08ca1ca2086c46308d21bf2085c46308d21caa084c3f70dd9039e18b84b681cb01bc0a240d588c21cb2024c0490e05030e1b680c183f2111205fc49b093a19ea058c46512f102be0c880a2815707c422240a78a6a239a052c52b0551026e1f583ed0ded01ce24a8072813300ac057409781660e92044c1970a39013e052804e808f0674023408584ce23ca041c487080d01e61da826b014501d6191885e80e70be417f823880e302c4168406f823223dc0a34057816601fa01cc03902090136024870108c21c1a024c46508c61bea023c0d50815011601780c502660402020c3cd081d00960ce810680270cd40fe832e802310ec1c28456801311bc0508470800f00c402a40018002001c009802506f2012402380d906ee1e9c0048079042a1eac3bc87a3021e) (ReplayFast.packedGroup 6 0x154207bc4ad0ba903ae2ae817712ba03ac07b86108d2b07d44b48392882f105c4ac43458aba03e41a2439385be258a1b5c55d07260dac05646518aba0da405682a306d50d161b4852b068a1b741f345918aba142405683690dda0fa207dc367081503b607d80ed0c2115fe32886d90daa113c355452b92ba157434a817685eb124417a435586aa15fa0a7c01d029d0d161e7834489bb13742c843b18fee14aa083c689071e027c08383b085eb125c17a85168de712641ab83df09e50cd604983348ddf1be41f88724894b008405181b909490ad615a89588ddb03bc1e781ee8d3b00741c742bb838e0aea252c147018a05120cfc493092a123406b81a1033e130a20bc4a309490a3e39c84170e7d01ee147807a894b129434e46dd87a207ba367c68912cd0bd620d82f5098514de19685368d97141c2c9846b07191b06251870c8d67032408046af895a0b4c10186188d530f4435146a781d21842351c1f703d6008233dc5f70cf51a7e18f82c88d2b10dc21c8654827b06e409e42a1895a0cb4150468f860200da1d8c04107621a220eec1dd08b51a261e680248d0b17dc24c4683879a126212ec14b04b90f5601783e687a70f4c1ea838f0a16104232ac0fd0ca90dae1e785f708e20dac1f4467b88e20f8a078c17901e204f2039c0cd00e519760d180a2876b17941da80748cab03bc01045d183920b64142834e837f03cc0df42d7822200820f9c1f305ad14e60e385d0894303e44b3447788ee1a3c23b85390d5111de250831308ee1a520d5c1ab028701b40a146358842160230cc165098106161e689670a2e106c0c24617819e0b2230ac27d0506028a306c51b0a81136e262819500250e7e047809f03950a8621084c282ff087c23082a102fe094a05dc8f51236131a023c0bb097d00de26d894d01e607041f4842f006e0e7c023809687cb0a14306400180020f9203cc00100f102be00080ae8b7700042dd40bb800202ea238c00108e1098e000826285d30004174434780020d1a309c001123d08fe000823e8b4700042d1461180022542306c001124514ae000852a8a270004289450d800214320bcc00102f11216000848487e700041f9440b8002102a1b0c00106c10a6600082988b9300042e446058002232a266c001099906d600081b483df00040f740a38002028a010c001004117de00088ea8be3106c4aa43a78836145c1d3841080f7087c03d45ef927610422f4c41b0bb6140424784188bcf12b42ed4071806e01c22f1c4610b1917761b7884707cd00d604084ab006a166a17bc3870b560bdc208450f800216ec287802088ab106c249848d081a11542ea44f9800213e22edc0010836203c05d85d5883612fa2a3c54700b91746170834e8b9b106c21745478a8e1354129436386c60f82067c0cf022904a62a9812900cd171e23984be87ff0ffc1c6417d892e0f9a04bc09702f9170e24b83e28a53115c22e826b0a5116fe0a58948815f018405743ed88120ec41ac433581220bf419a434187da0d022ddc3d507a600822cfc6a50dce0c4c3634429898210a22bfc3df120902ee26180bb085d11a601c810508890ff604f838c815710d405543ef87fa1862152c62307de1b1c3738685054a1d7a21ec43d0462116217cc79b05f10fd6042891b059501e6031807885eb066c17a857e831711a41fa40b1831602c21fcc2790c361bdc1fc874286bf052c1af4573861a18f2194c28d06520fa22a8c4ad0836130a299c23103bd1426056849312b909ee21a827a873b0324082435b82960c4c299835a84ab093c12a8445073a11720a6c49b0299089624d8224894311dc3594127824e1e2a23dc05f04ad100e17f83050b0a11ea175c14b078e100c17540df82c2072c21740dd8942037c06e80db0cf5128630a860101c6181223dc95304ad0fbe1f7862286b70c4c17542a5834e0a92137c4450b360d6a102c8e5040a09bc2834263813e028404a826305320cba238c0eb01ee008205dc0bb0ae5071617081c488cf0eac2cf4423870615420a7c01b029d09b6161826c8097012c28441b785b606da14dc29b08e1053e005814e8453128411443a584860e920a8c42302a1040e07f8103007625ba13ac27508ce11ea2dcc84b11ee0f8a2dbc20308e516d64b7825b129d15ce1d785a28a0305841df4245918e20a412288cc88d314043ab84690eb5140623184650ea90fd63ac875f08c21d720eac4ad0596075416743a388ba115c135847484870e8c30683f50dd9019e03382430ffd0a9e14682a682d3052c0d3831302d21404175435f86fe0d7c226456b88ca16321a8c46906a109260be830109b9019e033824310d2092443741e7811a079a2a0c573098509b60cf826d065d14e6189831b0d9d113e10f82a0838b071448b42e985be03e41f18497079e0f442b5407b889e14e41744033806601ea19ec31311ce150419e4011803e08dc11e826b00210b5e14882d701ea0aca2a2c4a30e710fee00e800f01fd0fb61f683f507f61c6a0d7c065009609bc0d7434780ca0ec41a343ef8c8a036c34243ed8e860fbc39143418682186a097c3ed107604bc3d243ed8252048c3ca434187da0d0430943ed87da18420a1c763028510062a284008b67117c28345ab870e1172225c1a704ee227c450844b1131169624a848d0595168e13888d48b43002423a83b308b9)) (q (ReplayFast.packedGroup 6 0x8dc1c6845c81030ac4040896705aa0b7c18580a783520d02040c12505fa0b540028303010212fc26081a3065e0284134845908b610ec1c6408185aa001409282df01020af4095408185aa0014235846d08be0bf418581250336020415882ab0432082c10a821305be00ec18180a700ce0cbc090849906b21172090c19f09f1019e36f80670241066e0ac819b033a130a053c2fd05aa0014236823700360c2c0ad821d08be0ac410c820b042a0b7c01d8303014e12f43064253878609a4197801f07f9049624782b107c6165a033c05b0aa6019c3a6812505e6090e30483130c0d029e09081a50266029c329805b80b6180a053c0a7023d04ce322859f0ff1047e08f86d0814f09dc129810f0ad21824053860682430484329864f0c9618941ad86668243048438b85470da1048608f85470e99047e31786910d5a1b8403685f080770c2401d410f823e21243dc812110c500ee01d81f5026614ac087830309b2057c377815708c6126c177839a807707d4099852b082e0b544af803b088a0a8c1d08437048607cc0748020807707d420b82d512be043c09982fd052212b41fa835701d20d9401d852b061610fc256849907ae0b940fc84e500410d5e0fa82d512be12b4295830b087e1aca099c41703ea0b544af8133088a0a8c21b83b703e603a41ab8020876f07d420b82d5076e04ce08781f5082e0b54099895f077a03e424d815f0dde055c231858c877b07d420b82d512be0c2c27b81f5082e0b544af810f05fa04cc185830306ce041c13c837b8aae0dec36e413383ea105c16a895f026611141518437077a07cc07483570c210ef60fa841705aa04cc1dbc95f05461114121843701fa03bc32a83579212021c1df4133882e12b40fa82d512be0a4401d8357026603e41b84133882e0a44256835703ea0b544af803b06e200ec07783df0932138c308410f83ea105c16a895f05220c2c17e83030fee0e1421a803b008214ac08784ad074a03a4008820103be0edc09982c912a6068c2c08108821f00ec06480110402134c205404183ea0b544af838500760c2c17e804101f203a415c83bd0db1010614881f505aa257c1c284350de612b401d87f706160c0c27b804106ce1954026808f00aa043a2f8c14b0ff5165e16f83a480530d5c014457f8a46155e280809f01bd148e25d851508ad12261c685230e010cd6242823708da255a0c0c335002101064af80ef01fa13e4148830b05fa0c0c1e686f90caa08040ef823303020aa416481a112820102008c4f9002200821dec085078612241de82c88303060426f840e8a6b02dc10d433581220cd42ab811509d5144e07780fd040b00841ab8204894f20d44b386fd0ca9055e0ab872088ef1c0c13085850b4a077a05ec0bd08150b2e256832b04060b2a22ac22912b1109e25685db0681102e16783bd808a086a1dbc2010d410cee25684f9093205ec10085f6863315fc36b42f781aa094c326865f076e198a172c5510542106c07b832b128a17ba0d4c005035217a400242b585ea17342ed82b304b3123c49e8516835b1a6434586290296101a0d4c41b08aa17c417b81fc834f06b40d3863e82cf182c0d4862e800b01ec16f830302ce105c00286230dce1a943af84a905fa1b1c0c582e504b1059e181807b05be0bf400282b50eae188c37386a50ebe1b1c253816705cb069c185864482eb10d40ef86d882cf0cec12c854308be14d40ba8506800b0c0c17e82b5037a001437482f3061219c2002c30300f60bf415a821505be0c2c36f81bd06620c2400282770ee607ea002c66d0c4a119400240b193020b92002c0050c0e059c3254005863200140588597034e1354129860282cf069c2a3402d8e62198435c869b005a1b6a02dc1a70c49008e011816700b50dde2458286840b03f4289407b877a0c0c17e837708ee0c240fa8205082e1c1402486ff0cb21a4c358843300f50ef618182fd06ee11dc198830903ea166c20b800900921b3432c87090eea0bba1bbc1f506ed039621380e486ef0c0c17e833106ee081434b40fb86de03ea102c30905fa10d41de82b3092e1244149829504090ef621a83bd12ae0ebc1d143bd80760ef41a9839906e10ef621a855706de0d9c20582b307be0ef21bbc30305fa0cc41c284170012062c0de88df088a10dc1bb837511c1170e2e182b28d5703e427a417d82fa0aca350c21b09a7122c05e42058b36081435a86fb0062122c10d4051840a1ad4028821a821f028404786d5050e076410d410b8e621aac35c40d581aa042c087438583ea166a008c01107090236046808f08e9014e029814681ab1cdc06a8732817b02f4143433d8d861b9419e86a0841f083c26946e3841e0f721c5c38b0b76066235ac59b090a14a20d4c1a9034e1b8a34bc009082e06f40c588d68c6318c435a86970e2205a436846f9803a1be2381c09d01160a1a380c46b09891bf61c586888df708dc36a46f9871606621c2c38508b90a7e14f840e8ddb087c31646dd875a0efa026c87b0745012602680488db3166c24285928dab168422c46b380761aca0afc15f0e95040600e800f020104360508428809b0134086433986721d02095c12b09850436086870a8d57087c330433986721d3a2d3c26508e50126024870689c7138c2d34155854212b4355841b0baa17bc1d9838f074e00740aa46ab864a) (ReplayFast.packedGroup 6 0xf1c31b400d8b9a09642ed400585fa0012005c46109ad001618581f5001a0014020802d007600440c5800906120a4416a800b0606016c21183a501d203d4012823d004202042e085d905de17fa012c201087211dc0ef821b1236009202dc00d000a010401680d9007600441848303074a03a402d848d088a0d740a185890b06132c2bc88ed0abe1354371831905ee1cd2020c59100150046006802d0082002c0028291061207d41c284350fee0db41d2807f01d205d4008823302120d8404f804587320e8a020c00b000a0b54184830301f203bc07e818103d214aa016c00d00820012011c4ad0a6d0036184800d005a008c14882cb095a002c01d807b0846011407485f503de03e4074800b084607cc14883030042080405e407b801a011407c802d095a03a402dc03b03e60a4418181f5028600a421a86110bfa17042fd85d9016217fa014c02908890116016804185220e4c006402d801a008c00581f5068a00b415a8108805b00340058345060607d401d804101ea03a4016844507421842016c0d906ba050c0228589096615e429e86e3005901161ae874d0cca050c06c86df0b12161c25982ef0af2156429e845f12ae141c1be821d07b20de41ee83db0359010600581f507261a5424b8491092a0a4c14a836506da1ad408b400d801607d400640238426002c16f800d8a560e92005c30b05fa003402d800b00f601040418022804b0114164402383e60a440fa839301d20094011892a8107128402d4041874a024c07e80ef00b6002c006807b061207d4020810706ce0092040c49d02161dc202dc1f50016003403d803b0196016c184808101260364041835d088a0e940f986a68107020c39140cb801a024c18180f906f60fe2049c00b001a01ec0fa895e810f1bec050804c80b7002c006805a80ff080410186fa80b701ec1848040801b0c24006402584de111403086108047123c2468445004a0ae4242400d807601fc006802301f2016c3a64083893a083a02dc30300761b7c0af805b08c21d1a03fc30900fe003401180f90bd2042203fc00d004603e407480f5070a040415c8334804700340118291072501460a5808280470034011805103ea0e4c24b8491092a0a54222819906a60e3c28c8067876612fa028c0510612008c181800d00760e4c14a81090dbe1d3431a811b028206940af805b08c2059c361866d043e0cf202dc723093a0bbc332405180460c24006803b01020ba2011c3090082008c0058309001a0c0c0fa8435070a0e4c15c890d092e124402883770e06085c05c8566804700341c287f701f60e4a006c0230682016c006807f079a041c07780fd0d12007c24283e080b7003402d8023801a01fc181811e801b008c1a0803b00fe0034184808100ce12b4005829101de03f40ea8201040902062fe85b10ba617042f085650bf100360338023060600ec06c861b06121b7c06581330019019e01183410046002c1848303039a00ec36f86650c3618f40d3870f00da170c0e8881080470e9418481f500fe002c01d830300ce0a444af84ad054203bc1fa839103aa080428980870396008a033c07f0016024c49a83030076032c0fa86ab0aae107c04084010a3a019a040c41f01b2020406581e70c0a043c033409383ea002c2e1407f812601fc08c82f506810466184807f052612440458101870a029e36583530b25024e03f8293094e01fc157807f05261254248849700160c2404582ad0a5211640be846b10f501fe03f8093084e01fc053809280ff024c184803b0606040406c80cb030a073403f8665023218f4094870e8203024c00582b308862592049c093024a0404095412581260c2406580d9060600ec21a8125070a010400686f30a46155c0e6807f02660462049c00b12c5008e0438093050e008a0a1c49d0e4504ce31881cd0c7a04a60d38142823f173420d839f07a60e9c206869d0a15043e20f81e70c0a242c08741198c06183c30081ab0c3901fe0e6807e822f008404982ed0c31002e158800a821f0e7c06580d9127a043c1d3800c821f079c11d812880cf188c301860b0c1e180413b806d0eca25aa005c3090616002a011c093012a16c42d485d90b8217f42ff84730895002e17e800b05aa001416f803b06060aac01183f880b7259c1a040238432082c10a8213074a008c20d8965129e0d9c0c64023885602a421f84b706de008c02d806707a2035a033c51b0231016e28d8158804712ac08b815b0046077c01082ed0bf617f42ff846100cd008e0ad8117095608ec48d81e70266008c08f8652804712ac0b3810f0046090c02d40238ece1da43b6876500461d820b3c2770cc9002e184800a80ff01fc329405b83f6016c48a412b89e60e12092c3670709022e11b83c3013a02842368429098d02062d885a90ba6172c2ec81690bf101fe31786d102ce050a006c6530c9e180c325862502d2199a005c20b05be0b5401d830305fa0c2c158800b010e02444c182ed0b62174c2e581cb05cd002e092808105aa0bf4002800d001613041e1850680170494040800b05aa0bf418180050616084c10c82b102560034155846d046e066c249845d08121504045807f08ce00f20cdc4990a760662095c00f001a04ac0cd84bf098214541e1845a833710d4090412b801e1234291812108de116412984c48243003c006846d08d6)))) (q (q (ReplayFast.packedGroup 6 0xb24066858a80fb03c424f8626804f0834013856d00fa00dc07d407d860e01f401340858012062c46388b51052091c332407d85b20fe418282fb010a01341018209040e020c076805700fa0dbc21f80e50b4203e203ec59b00e3002407c4027874a009c103803d82ee008a013c307060a08041048027057e0b14103817700ae00f421f836f0d0900f601e8000804f0b641fc830505f602140268203066e0d3c03e8207015a02a4004818b00e21fa446688b5048a231c04b802680fb0b643ca885705b20fe40268751060a0bec0428855066e081c428807d004d03ee103802281f3062c12286648127123c049405580aa001c1ea40f7893e0a7207ac3e106ce11c2060c493018217da069c4350186034a079c67b0bee0d9c1f040f18c8219142b5864681cb03fc270801b01c903b617d804d06d203b407882a30316002424f823d08a61dc203ec04d093e03c43a6849f0996135403e818b08f101f621a849f099613542a684b30a6215ac30f86410d861c5403e80db054e0d7407440f1809a03b40c5858d0e9903b61b482a305f6013421a86fb01ca027427083e881d307842cd40e580fe1a7c37d40ad886a1b5201bc0370a121aa405640d58c86038c39840cb8cc2038c31240a789d6117204bc62501b6180a049c493092e05ea045c11303720512026c323076a0a842e8804d0145021e19183b505420f9429c408383761442040c113027901ce0898141032a0b22033c06308f5016e1a3806680a70c4429c404d864612b403a82d908da080c0438616808f0b840e381b3075a039401fc0b7077d00de1e78362806b10d412a403187821ada011c035061a00dc01a804d004609441fc4023806e09e401180350602105c22a84ad009a00c41b3836f129a020424b809301aa0fca018c36706de20d414c814f0c221a0a011c41708aa12b43fb859b086a008c026836f06ce0a6424c80f50bed008e01a803708aa166c21a8417060200c43fb84ad009a0dbc1b382990d06126437980a7011602141198279095a0b7448c802301da004c235803b02f2014a01bc03508aa105c01b804d0d1e138c04184ad008e107c01f82a10d1e01cc1b7836707e60a6400d84390de6016c0ae81c3012d020e0658444809b00d41868031093613641cd82b702ad00fe07b85510656250a01bc035082e1fdc2cd8435006e115425682a106020c34026803f06de0d9c10580cf05320b4c24c80ed008d01362f48082806f166c3fb80350062105c02682a106020c3401b80830572243407b8551083611b4235803b0a1e02dc11f82dd01e209b410d404d806a166c02680e880fb11e41cb845f0a0501360e0843506de1324079894d009a0c3404f807d049100fe256859b086a0dbc1b3829906760f4424c4035806a2564251873f07ee1bc201ac03508aa105c1508155007e01cc07c403f806a105c22a8155054200fc07cc0f90d82256207cc49b11f212c424184a30a8a18e435d825d0e8903564ac80bb894617b2039c4ad052e0c9442f86af00e6033a01fc4ad052e0c9442f86af0c32044413582f8806b105c22a84ad01aa00c4002849b0fee166c21a836f06ce0a6424c868307a217dc0538235046207640ad8035017609e42a5891905ba0c4448a80f912b20694251803f0c7103e60a680fa81eb080429940d5800a2564251867f0c72075c38e404981aa0fc402440ed897a0fb422b40cb892603b41f34031860e105c22a8075095a0c8c01880cb082e00c422a8323076a03d408485e504f20b6c17d834f01de240207ac4170062115403a845f095a0c8c065849b00da163407c40ef8d9e259c4b78353020d032e1328164817b08242d240938402097a047c1b30d9e15c2043c2d9091a125419182cb0c3101b60e3859c8063024c10b8087006209e40df8031082e10d4043859b06ce0dbc3fb829904f2024c10b80ef05b6023c245827309361b54140821d1222132c2b4851f08fa02f4065824b00da18ea077c2db01de0d3427640938062105c21a80870b360d9c1b787f7053209e40db80ef05b6023c00280fb0936013405086d5043a0c1417d807f043603d41888583125a163c35f822909360ccc04984b881eb0b6c1a78135030d03be1e6868305f612b426e829e811f0c8c25680750bca1b2c1668425034201e2043c109006310d420b8031060a0bec16c8087079a179c20c807f0a0210741d88535077d021e16c859b06ce0bec182843501de01fc0268087011e027c00d834305520ec40d940ef85b20c8c07a408f85b201fc026821b011e001c1d681b280630c1418384350b361fdc20b82fb00620c8c2a8808280630ae416c807f010e1bec077827f0062086a080c275044d03f60e3814081f719f41fb867681f30fbc37a40f58912255c23580f5069e0a141df40f58376072402040d3870e263c2d58231004216ec209895501a61662027c04f124103be48682b907160dc2074c95b0ddd032e37583f70e2502f633483f70cad02ee21a87f70bd202ec18740838b3610d415c890d010611b409082370db100ae0e9802a81630df405840bb8d9608d42fb867b0afe1262058c45f12ad024e14784650671020e2838957046e028443d408191ea08ec48d80bb013a043203dc4ad013a0cb430c405b895a033c051832b0d5d01063fb803b88da11ac051402d86fa164a008c0110c650096219835e8023) (q (ReplayFast.packedGroup 6 0x4ec2868327098a007401d81af0b6a00e410d401b8bce006a00ec0b90836130c262848f04ca10341d980288037008420d801b082210340c8848f09860bc42a0401b8042106c01385d5098a123c28b89750a0e00ac00d82f109b5006e0e0800501420c9c285801d00360e3a015c41b004e008426285d5091e145c0ca802b016a010a015c0210836009c26281950baa123c28b800505c625d428384170e8e149428680df025e0c9c18686030c161824310817f0c45009e1d980270052106c0b04029901e106c05785a303fa145a013c3b3002211b42478517004e0c3417f850b003a000c1c7402787660044247851708da12342ad80050042203c20d838302e60c3c0a9825b0d461112010c5cd05f6071c2e783a48037000c187401781c602ca00ac06d0ce5004e0da80118836175413884c2801300bc09c800501fd000e17f81f1001203ac0018005002d00260f885090749000e0f885090022000c11484b10af6135423c81568007002421b8375087e10e421a848d092a07c41828003082e004c30c820312320e92009c07b064a0cac00a894300250046004843706ea10fc21c8435091a07c422f8011098212fc0018417002b019c192832b08fe095c03b80648007085c10a800300ad00460048435009100260f880c312ba11141b2801100ce0c1417f8029001200d412780770036105c14c84e7004200540248026802b01ec25680a30932080c19580d10029009e11484b10aea23b437784d901ce00c200dc1f112ba001417f80178ae6002e35e872302da1a02004c0290022005c00d8041043200140f88445060a0b8c1dc825711ca0bfc033836501860c341ca8009037204ec09b85c9014608b411580210016056427789030055002e0dc8399085a17ba004c3b9023a07c412b844505fe0c14033895d061a00141ca8241085e0e6400580270836105c0048331037a062c416804f0fdd002e20a821d05fe0c1405f8241008a12bc25d8957082e1d1c2b9804b0016057a025c66f0b3e1cd43a982eb0d49011602581a1073a04fa020c1f10022095c00d88e5088a086c47e81f10022095c00d801700520bfc1828067072a0104022805f045a16041b0405f91ca00ac13485c7066100ae20b84c3001200aa022c1f104ae239417f830500ce11141ca8045004e106c20b8009066200ae0de818b11722344416802b117d01161dc80450097133403c8428808b02740cb8421034201141aa8140808b0bfc02281da8083005c1dc81f10022095c00d88e5043600a422282ff060a019c1b2895d01860c34002848f092212bc020804b121606e40c980a3045609ac01084c501ae106c0ac404b84ae087417f830500ce02fc31a80a3045a09ac20b84c50e8e15cc20d8159082e20940af859f001710cc0054041895e18d4266401b802e07c400882570052111417f830500ce0d944ae80c3061a00141d282dd0772010408280c50192006c256804b0436099c252404b85ba083409c82c9085e09a426f404185ba019c020820d00e6133405182c904560b5a020c2dd04360204025401783e2005a014c1f10022019c4ae8109013e02841b0401183e209f40088095013e0d8400bc95d0211004600880410506082410a81f1088a085c13e828104e60d94002895d017e0c341ca824106e600a430a801708d2017c4b585fe80bf017c00b841701760b2425888130afa04742b3854900fe069419f85d6805307c44ae8109042a07c410b828112ba0c340148089034205141d2402983e225742c083a4802307c44ae8011032a068c2178108802301bc042804112ae085413e828103e2257418680050c2a018400b805f08d20bfc20181f912ee004c256880f011200a42c582890b6216bc00881710b5901be1048215050207c422283650186027c131806f011a0b3c25682ff0b09023604f827d05020bfc197406f813e025402082830412085410b827d05020c340468361039e01ba046c0c303e211141b2828104c6027c04a828304fa2574002830d058e0a6c234890909ce08bc1b08013039e051c49c404184fa010412685a0808307c4141827d12ba023402085a7012a0d84084408d810a09f404f8473049a164a042c1f10732111203fc07f0fd2013c414407f89f6013c4138447103500b610e802d080d01b631580e30d3501961d6865c80c7001403187f70001018e3fb830500c60c8418f832305f601940ee83af011a028a032c06d00c60b1c190806505b20b040d8811105860c1c002831f07560d8401f838d043610d43418039057501b60318321063e071430940658686018e16c82fb0ba20c14042806d04fe018c043807f022608fc30981dc80c7018c03280bd08b9021616c80050002018c00b806501220454053407f85b20bec0c384eb00fd020e065864880fb078424d84b303fe2562038c21f099e24ca02bc6f1044a1bda013c0ab06ca10d42d5898f01a608b40134055893e029201ec131007a048c096879e807b04c4093878c804f0ebc23a4001874a0b6400080270126015c01e84f500a9015e22183e080ab0b6410d802312ba0d0c2d24001874a0b640138093000202dc02a400185b2009c1fc830505f6013418380ed00ae01f404281eb03ee0844220844301060004072823d00e1021616c830700ae024c17d821b04fe025c0548261010902a621a86fb0bba14fa04bc343069a) (ReplayFast.packedGroup 5 0x71c0514015860e009c00a80e3009900560028007060e028c01082fb004e0274027807b00520054217801f0012105420f82eb07ca014a010c00501160c1c002802700760bec18380e300c2001c0028305017e132c2b0803d00f200841a8801c807b0c1c0028007017e12cc29e8063002a0c6c04c84a9043a16cc199403b80ce038c02f4027800e024a00fc4210365001e00381b3014a0c1c002801e800f03640588075004e029401d81c903760fa41f18007091e124c067812e8077036403a803d004f0f8c01d802680eb0c1c20f84210162036403a80af0b72210a03ac0b101b201d419180630b6e0fac1f140b186960364170803d814a0fa421788fd0a4200f2057c005003e0292056c06701b6017a055c04b07c500c620780308153104c0184041871200c200cc41d0061003e020800f003101ae002808a80930a34145806a8043008402440a780420792017c021005d007e010801e804700840114039804200e200ac02100290296010861a8017008400540138042004a051c02101b902860108572813f00840c5409d8042171204bc0210b79025601085f481270084391409180421d32047c0210d79023601087428117008434040898042196a043c0210cf10216010870e8107008436840818042177a03fc0210c7d01f6010862480f7008433a407980421d2a03bc0210cd501ce010871880df0084364406d80421b1a035c0210d1901a601085d280cf00843434065804218ba030c0210c59017e010864680b70084332405780421922027c0210c4d0136010863c80970f34018401181160042024c0830216114c07186ed01a9011624f858c8087008436f4009801200c200fc68101b618f200cc01f003203ca020c3fb096d00ee0d981a101f900c6018873c805f1b2436384630d89000600280008047127c2658561005d0076011801d0e8d00a6043804c803b1fd400e402191f2007625884a3000a19fc25884a3003a008438e400d80520032016c92d0aaa052c0168946807319943a6803784ee127c4b54035818203d41f140318a8a2562017c44f0e8d00ae146849f0b12243c0c7859b06ba153c058858c805317cc01485770962128c2f5402989a217ca013c3cd0ae1008e002867e80230c1c0d9857100220624077402187e2015a00ec07d0a12008a00dc55d006d004e152864480230c1c047400d86fe052c27884ff1266060c29685270a5e15842aa892d0a0a23bc202894702d6121c1e483cb0442088c0358069089a0ea427440098b9a203c20d801b0012070c0b785170822123c008805b0025002600d800d0036001420d80c70012203c0a885db091e103428b810302c2))) (q (q (ReplayFast.packedGroup 4 0x1c1948014801b0054042828d047203644b6854d0122001c1ae80ab063a00ac03c40078136001a004c005061a0082003c091000e00a40068085061a01e400e800906fe001400a84610ade15844b684cb009e1204012400d800a19f40148079093e178c00e4007805201e400a8005000e003433e802300ed003602d806b001201e400a821f093e25b44bf894901ee12cc28f85610a8614c401b88f108a202040418381062a252c02e81e300b1001e00e800d0052001c03c801500ee001433e828d08c210cc038884501b2052418380a7009612dc018400d8052001c03c801500ee001433e821f001a158c29e8947029600e201bc4610039003603c80370029001e00a800500f20024006821f000e021c1838051009d001e00a8007126614b42b08037889e0072006c0070012005400280570112025c006830700f900a604680050116007401b80090052005405082410892010c0b1843112da16fc07084d5020100de01b80298052023201cc30700fd00a63fb8029007100de0028020802b024401e805b00d6005401b8042807b0bfc047403181520b44018403b85c2000201cc0470001009e1d983fe8043010c00fc0390115000617d8005003e000400280070116012411c401f800e027417d816300d1005617d808e800f0c1c0028007002a) (ReplayFast.packedGroup 3 0x1bc00d80ad02c50046004849f002225c41e2804b04ba00b403c401b861a005200bc00700e50056002801f0002010a008c009051a0d22000c001001b0eec00d800880030034004803b000206cc1d68015008e00fc00382fb00210036004801b0019005600486510001003600683bb00c6011a006c00107f10026035800905f6023c006828d012613f4026400d860e0022005c01d013e25e2004c091002a01ac00480650da60034005401580120054035849f122215a400b88e900f9005e0508015801601ac049800d81c6005c1ae80e900a9002e004804d000a02fc03c804300160bfc01b82ef00b5001e002808b001a)) (q (ReplayFast.packedGroup 2 0x95a000c001000612d400a82ff002600740018465008a022a005c009002a09ec003c0010086005400184b50116127c17f89110ad2001c036802f08f1001e00184b50116127c4888595062e002a001c015000a004400180068023006c00a800905fe017c037808b003e02941b58011002d007e00a808b05fe) (ReplayFast.packedGroup 1 0x1400a830d0016002400a8007086a003404a800f000200d40f6843d0462117401380410156140401980190762)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14546 : (runProg 6 (evenMask 217) (s14546,get4 s14546 0) p14546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 23] [57] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  intro h28 h30 h43 h44 h46 h54 h61 h64 h84 h94 h104 h107 h108 h114 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u114 (R u84 Z2696 84) 114) 116)
  have u120 := (R u116 (R u114 (R u84 Z2705 84) 114) 116)
  have u124 := (R u116 (R u114 (R u84 Z2707 84) 114) 116)
  have u100 := (R u116 (R u114 (R u84 Z2708 84) 114) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s14546 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6906,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z945 84),Z2310,(R Z4749 u124 124)⟩,⟨⟨Z298,Z7298,Z298,Z298⟩,(R u84 Z1219 84),(R u57 Z2936 57),(R (R (R Z5388 u43 43) u107 107) u124 124)⟩,⟨Z488,(R u126 (R u94 Z1536 94) 126),Z3451,(R (R Z5701 u100 100) u115 115)⟩,⟨(R u7 Z710 7),Z1885,Z3868,Z6720⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6976,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1038,Z2437,(R Z4899 u124 124)⟩,⟨⟨(R u71 Z332 71),Z7443,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1288,(R u57 Z3019 57),(R (R Z5501 u115 115) u124 124)⟩,⟨Z548,Z1585,Z3545,(R (R (R Z5758 u43 43) u107 107) u120 120)⟩,⟨(R u71 Z749 71),(R (R Z1975 u110 110) u118 118),Z3974,Z6750⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7056,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1076,(R u116 (R u114 Z2590 114) 116),(R (R Z5049 u115 115) u124 124)⟩,⟨⟨(R u1 Z392 1),Z7605,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1379,(R (R Z3259 u125 125) u128 128),(R Z5564 u124 124)⟩,⟨(R Z595 u108 108),(R u94 Z1633 94),Z3614,(R (R (R Z5799 u43 43) u107 107) u120 120)⟩,⟨Z797,(R (R u104 (R Z2081 u100 100) 104) u120 120),(R Z4248 u124 124),Z6794⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7181,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u71 Z1158 71),Z2826,(R Z5275 u124 124)⟩,⟨⟨Z457,Z7781,Z457,Z457⟩,(R u84 Z1437 84),Z3372,(R Z5630 u124 124)⟩,⟨Z653,Z1723,Z3806,Z5985⟩,⟨Z864,(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z4548 u124 124),Z6833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6922 u28 28),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u116 (R u84 Z1003 84) 116),Z2332,(R Z4824 u124 124)⟩,⟨⟨(R u71 Z319 71),Z7336,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1235,(R u57 Z2947 57),(R Z5419 u100 100)⟩,⟨Z514,(R u126 (R u94 Z1544 94) 126),Z3469,(R (R (R Z5705 u100 100) u120 120) u124 124)⟩,⟨(R u7 Z719 7),Z1911,Z3876,Z6725⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7000 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1049,(R Z2453 u107 107),Z4956⟩,⟨⟨(R u7 Z337 7),Z7461,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1314 u28 28) u30 30),(R u57 Z3031 57),(R Z5509 u100 100)⟩,⟨(R u44 Z555 44),Z1595,Z3564,(R Z5779 u115 115)⟩,⟨Z771,(R u7 Z1997 7),(R Z4044 u124 124),Z6757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7071,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1088,Z2719,(R Z5206 u124 124)⟩,⟨⟨(R u65 Z421 65),Z7660,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1388,Z3317,(R Z5586 u124 124)⟩,⟨Z599,(R u94 Z1643 94),Z3619,(R (R (R Z5810 u43 43) u107 107) u115 115)⟩,⟨Z804,(R u57 Z2100 57),(R (R Z4336 u43 43) u107 107),Z6800⟩⟩,⟨⟨⟨Z262,Z7203,Z262,Z262⟩,(R u71 Z1169 71),Z2836,(R Z5295 u120 120)⟩,⟨Z469,(R (R Z1469 u30 30) u61 61),Z3384,(R Z5652 u124 124)⟩,⟨(R (R Z675 u30 30) u46 46),(R u114 Z1755 114),Z3827,Z6189⟩,⟨(R u84 Z892 84),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z4594 u43 43) u107 107),(R Z6847 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6936 u28 28),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u116 (R u84 Z1009 84) 116),(R (R Z2345 u110 110) u125 125),(R (R Z4859 u43 43) u107 107)⟩,⟨⟨(R u71 Z324 71),Z7370,(R u71 Z324 71),(R u71 Z324 71)⟩,(R u121 Z1265 121),(R u121 Z2957 121),(R Z5441 u124 124)⟩,⟨Z522,Z1553,Z3491,(R Z5730 u124 124)⟩,⟨(R u71 Z733 71),Z1922,Z3880,Z6735⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7016,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1056,Z2507,(R Z5010 u124 124)⟩,⟨⟨(R u71 Z362 71),Z7515,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u94 Z1326 94),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5530 u100 100) u124 124)⟩,⟨(R u44 Z564 44),Z1601,Z3570,(R Z5784 u124 124)⟩,⟨Z783,(R u71 Z2018 71),(R Z4116 u124 124),(R Z6769 u28 28)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z7085 u28 28),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u94 Z1113 94),(R (R Z2743 u54 54) u61 61),Z5237⟩,⟨⟨(R u65 Z428 65),Z7704,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1392,Z3331,(R Z5606 u124 124)⟩,⟨Z641,(R u1 Z1666 1),Z3710,(R (R (R Z5816 u43 43) u107 107) u124 124)⟩,⟨Z810,(R u121 Z2119 121),Z4408,Z6810⟩⟩,⟨⟨⟨Z269,Z7241,Z269,Z269⟩,(R u71 Z1175 71),(R (R Z2873 u115 115) u120 120),(R Z5312 u124 124)⟩,⟨Z477,(R u94 Z1476 94),Z3415,(R (R (R (R Z5675 u43 43) u100 100) u107 107) u115 115)⟩,⟨Z680,(R Z1760 u100 100),Z3835,Z6489⟩,⟨(R u114 (R u84 Z903 84) 114),(R u44 Z2256 44),(R (R (R Z4614 u43 43) u107 107) u124 124),Z6856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6959,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u116 (R u84 Z1016 84) 116),Z2429,(R (R (R Z4873 u43 43) u107 107) u120 120)⟩,⟨⟨(R u71 Z328 71),Z7423,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1276 121),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5465⟩,⟨(R Z544 u107 107),Z1560,Z3517,(R Z5752 u124 124)⟩,⟨(R u71 Z742 71),(R u104 Z1951 104),Z3886,Z6741⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7042,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1072,(R u121 (R u114 Z2542 114) 121),(R (R (R Z5024 u43 43) u107 107) u115 115)⟩,⟨⟨(R u71 Z368 71),Z7538,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1358,(R (R Z3234 u61 61) u64 64),(R Z5549 u124 124)⟩,⟨Z583,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3594,(R (R (R Z5791 u43 43) u107 107) u115 115)⟩,⟨Z791,(R u104 Z2071 104),Z4214,Z6782⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7121,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u7 Z1132 7),(R (R Z2767 u118 118) u125 125),(R (R Z5256 u100 100) u124 124)⟩,⟨⟨Z440,(R Z7741 u28 28),Z440,Z440⟩,(R u84 Z1425 84),Z3351,(R Z5614 u120 120)⟩,⟨Z649,(R u65 Z1703 65),Z3739,(R (R Z5868 u115 115) u124 124)⟩,⟨(R u65 Z849 65),Z2136,(R Z4464 u124 124),(R Z6829 u28 28)⟩⟩,⟨⟨⟨Z294,Z7275,Z294,Z294⟩,Z1202,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z5371 u124 124)⟩,⟨Z482,(R Z1499 u125 125),Z3427,(R (R (R Z5679 u43 43) u100 100) u107 107)⟩,⟨(R u94 Z692 94),(R u44 Z1827 44),Z3861,Z6714⟩,⟨(R u114 Z909 114),(R u44 Z2260 44),(R Z4644 u124 124),Z6892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6910,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z948 84),(R (R Z2318 u46 46) u61 61),(R Z4782 u124 124)⟩,⟨⟨(R u7 Z304 7),Z7300,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z1220 84),(R u57 Z2940 57),(R Z5413 u124 124)⟩,⟨Z489,(R u126 (R u94 Z1539 94) 126),Z3454,(R (R Z5702 u100 100) u120 120)⟩,⟨(R u7 Z713 7),Z1902,Z3873,(R Z6721 u28 28)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6985,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1041,Z2443,(R (R Z4901 u120 120) u124 124)⟩,⟨⟨(R u71 Z333 71),(R Z7444 u28 28),(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R Z1310 u28 28) u30 30),(R u57 Z3020 57),(R Z5502 u115 115)⟩,⟨(R u44 Z550 44),Z1586,Z3546,(R (R (R Z5759 u43 43) u107 107) u124 124)⟩,⟨(R u71 Z751 71),(R u7 Z1990 7),Z3982,Z6753⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7058 u28 28),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1077,(R u116 (R u114 Z2602 114) 116),(R Z5052 u124 124)⟩,⟨⟨(R u1 Z398 1),Z7636,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1384,(R (R Z3260 u125 125) u128 128),(R (R Z5579 u115 115) u124 124)⟩,⟨(R Z596 u108 108),(R u94 Z1634 94),Z3615,(R (R (R Z5800 u43 43) u107 107) u124 124)⟩,⟨Z799,(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R Z4278 u43 43) u107 107),Z6795⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z7191,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u71 Z1163 71),Z2827,Z5276⟩,⟨⟨Z459,Z7800,Z459,Z459⟩,(R Z1443 u124 124),Z3373,(R Z5636 u124 124)⟩,⟨Z654,Z1743,Z3809,Z6041⟩,⟨Z881,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z4554 u43 43) u107 107),(R Z6840 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6923,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u116 (R u84 Z1005 84) 116),Z2334,(R Z4836 u124 124)⟩,⟨⟨(R u71 Z320 71),Z7346,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1239 57),(R (R u57 Z2948 57) u61 61),Z5421⟩,⟨(R Z515 u43 43),(R u126 (R u94 Z1545 94) 126),Z3470,(R (R Z5706 u100 100) u120 120)⟩,⟨(R u7 Z720 7),Z1914,Z3877,Z6731⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7002,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1050,Z2454,(R Z4964 u124 124)⟩,⟨⟨(R u7 Z339 7),Z7468,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u94 Z1315 94),(R u57 Z3033 57),Z5511⟩,⟨Z557,Z1597,Z3566,(R (R Z5780 u115 115) u120 120)⟩,⟨Z774,(R u104 (R u71 Z2007 71) 104),(R (R Z4086 u43 43) u107 107),Z6758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7072 u28 28),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1100 u30 30) u54 54),Z2735,(R Z5220 u124 124)⟩,⟨⟨(R u65 Z422 65),(R Z7690 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1389,Z3319,(R (R (R Z5589 u43 43) u100 100) u107 107)⟩,⟨Z609,(R u94 Z1644 94),Z3620,(R (R (R Z5812 u43 43) u107 107) u124 124)⟩,⟨Z805,(R u57 Z2102 57),(R Z4364 u124 124),Z6806⟩⟩,⟨⟨⟨Z265,Z7204,Z265,Z265⟩,(R u71 Z1171 71),Z2865,(R Z5296 u124 124)⟩,⟨Z470,(R (R Z1470 u30 30) u61 61),Z3385,(R (R Z5660 u100 100) u120 120)⟩,⟨(R (R Z677 u30 30) u46 46),Z1756,Z3829,Z6245⟩,⟨(R u114 (R u84 Z894 84) 114),(R u44 Z2253 44),(R (R (R Z4603 u43 43) u107 107) u115 115),Z6848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6937,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u116 (R u84 Z1011 84) 116),(R (R Z2346 u110 110) u125 125),Z4861⟩,⟨⟨(R u71 Z325 71),Z7377,(R u71 Z325 71),(R u71 Z325 71)⟩,(R u121 Z1270 121),(R u121 Z2961 121),(R (R Z5452 u100 100) u124 124)⟩,⟨Z525,Z1554,Z3498,(R Z5735 u120 120)⟩,⟨(R u71 Z736 71),Z1923,Z3881,Z6737⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7019,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1062,(R u57 Z2518 57),(R (R Z5012 u43 43) u107 107)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z7524 u28 28),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,(R Z1338 u122 122),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z5531 u100 100)⟩,⟨Z574,Z1602,Z3589,Z5785⟩,⟨Z785,(R u71 Z2019 71),Z4190,Z6771⟩⟩,⟨⟨⟨(R u84 Z184 84),Z7100,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u94 Z1116 94),(R (R Z2744 u54 54) u61 61),(R Z5245 u124 124)⟩,⟨⟨(R u65 Z430 65),Z7705,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1393,Z3333,(R (R Z5608 u43 43) u107 107)⟩,⟨Z644,(R u65 Z1692 65),Z3713,(R (R Z5835 u120 120) u124 124)⟩,⟨(R u1 Z814 1),(R u121 Z2126 121),(R Z4416 u124 124),Z6811⟩⟩,⟨⟨⟨Z270,(R Z7250 u28 28),Z270,Z270⟩,Z1182,(R (R Z2874 u115 115) u120 120),(R Z5325 u124 124)⟩,⟨Z479,(R u94 Z1481 94),Z3422,(R (R (R Z5676 u43 43) u100 100) u107 107)⟩,⟨(R u94 Z681 94),(R (R Z1813 u100 100) u107 107),Z3854,Z6497⟩,⟨(R u84 Z904 84),(R u44 Z2257 44),(R (R (R Z4615 u43 43) u107 107) u124 124),Z6868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6961 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1017 84),Z2430,(R (R (R Z4874 u43 43) u107 107) u124 124)⟩,⟨⟨(R u71 Z329 71),Z7427,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u121 Z1277 121),(R u62 (R u57 Z2966 57) 62),(R Z5471 u124 124)⟩,⟨(R Z545 u107 107),Z1566,Z3519,(R (R Z5754 u43 43) u107 107)⟩,⟨(R u71 Z745 71),(R u104 Z1954 104),Z3907,Z6745⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7043 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1073,(R u121 Z2550 121),(R (R (R Z5026 u43 43) u107 107) u120 120)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z7581,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,Z1361,Z3254,(R (R (R Z5554 u43 43) u107 107) u115 115)⟩,⟨Z584,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3595,(R (R (R Z5793 u43 43) u107 107) u120 120)⟩,⟨Z794,(R (R u104 (R Z2077 u100 100) 104) u120 120),(R (R Z4218 u43 43) u107 107),(R Z6783 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7130 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u7 Z1135 7),(R (R Z2769 u118 118) u125 125),(R Z5266 u124 124)⟩,⟨⟨Z452,(R Z7751 u28 28),Z452,Z452⟩,Z1426,Z3352,(R Z5615 u124 124)⟩,⟨Z650,(R u65 Z1704 65),Z3756,(R (R Z5869 u120 120) u124 124)⟩,⟨(R u65 Z854 65),(R u44 Z2151 44),(R (R (R Z4478 u43 43) u100 100) u107 107),Z6830⟩⟩,⟨⟨⟨Z295,Z7294,Z295,Z295⟩,(R Z1203 u20 20),(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5380 u124 124)⟩,⟨Z484,(R u126 (R u94 Z1530 94) 126),Z3428,(R (R Z5698 u100 100) u115 115)⟩,⟨(R u94 Z695 94),(R u44 Z1833 44),Z3862,Z6716⟩,⟨(R u114 Z910 114),(R u44 Z2261 44),(R (R Z4704 u115 115) u124 124),Z6901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6919,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z969 u115 115),(R (R Z2319 u46 46) u61 61),(R Z4797 u124 124)⟩,⟨⟨(R u7 Z317 7),Z7313,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u84 Z1225 84),(R u57 Z2941 57),(R (R Z5415 u120 120) u124 124)⟩,⟨Z491,(R u126 (R u94 Z1541 94) 126),Z3456,(R (R Z5703 u100 100) u124 124)⟩,⟨(R u7 Z714 7),Z1903,Z3874,Z6723⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6992 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1044,(R Z2449 u107 107),(R Z4935 u124 124)⟩,⟨⟨(R u7 Z335 7),(R Z7446 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1311 u28 28) u30 30),(R u57 Z3022 57),(R (R Z5506 u120 120) u124 124)⟩,⟨Z551,Z1592,Z3550,(R (R Z5760 u43 43) u107 107)⟩,⟨Z758,(R u7 Z1992 7),(R (R Z4014 u43 43) u107 107),(R Z6754 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7059,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1079,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R Z5054 u120 120) u124 124)⟩,⟨⟨(R u65 Z415 65),(R Z7645 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1385,(R (R Z3261 u125 125) u128 128),(R Z5582 u124 124)⟩,⟨(R Z597 u108 108),Z1638,Z3616,(R (R (R Z5807 u43 43) u107 107) u115 115)⟩,⟨Z801,Z2083,(R Z4308 u124 124),Z6798⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7192 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u71 Z1165 71),Z2830,(R (R (R Z5283 u43 43) u107 107) u124 124)⟩,⟨Z461,Z1447,Z3375,(R (R Z5645 u115 115) u124 124)⟩,⟨Z657,(R u114 Z1744 114),Z3823,Z6057⟩,⟨(R Z885 u20 20),(R (R Z2186 u108 108) u122 122),(R Z4584 u124 124),(R Z6841 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6925,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u116 (R u84 Z1006 84) 116),(R (R Z2342 u110 110) u125 125),(R (R (R Z4840 u43 43) u100 100) u107 107)⟩,⟨⟨(R u71 Z321 71),(R Z7353 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1242 57),(R u121 Z2955 121),(R Z5429 u124 124)⟩,⟨(R Z518 u43 43),(R u126 (R u94 Z1546 94) 126),Z3471,(R (R (R Z5720 u43 43) u107 107) u115 115)⟩,⟨(R u7 Z722 7),Z1919,Z3878,Z6733⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7008,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1053,(R u104 Z2489 104),(R Z4977 u124 124)⟩,⟨⟨(R u7 Z340 7),Z7494,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u94 Z1319 94),(R u121 Z3057 121),(R Z5519 u124 124)⟩,⟨(R u44 Z559 44),Z1598,Z3568,(R Z5782 u115 115)⟩,⟨Z777,(R u104 (R u71 Z2012 71) 104),(R Z4104 u115 115),Z6761⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7073,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u94 Z1104 94),(R (R Z2740 u54 54) u61 61),Z5225⟩,⟨⟨(R u65 Z424 65),(R Z7696 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1390,Z3322,(R (R Z5596 u100 100) u124 124)⟩,⟨Z620,(R u94 Z1646 94),Z3675,(R (R (R (R Z5814 u43 43) u107 107) u120 120) u124 124)⟩,⟨Z807,(R u121 Z2115 121),(R (R Z4386 u43 43) u107 107),Z6807⟩⟩,⟨⟨⟨Z267,Z7208,Z267,Z267⟩,(R u71 Z1172 71),Z2866,(R (R Z5305 u115 115) u124 124)⟩,⟨Z473,(R (R Z1472 u30 30) u61 61),Z3412,(R (R (R Z5663 u43 43) u100 100) u107 107)⟩,⟨(R (R Z678 u30 30) u46 46),(R u114 Z1757 114),Z3830,Z6305⟩,⟨(R u114 Z897 114),(R u44 Z2254 44),(R (R (R Z4604 u43 43) u107 107) u115 115),Z6849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6939,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u116 (R u84 Z1014 84) 116),Z2401,(R Z4866 u124 124)⟩,⟨⟨(R u71 Z326 71),Z7404,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u121 Z1271 121),(R u121 Z2962 121),(R Z5453 u100 100)⟩,⟨(R Z541 u107 107),Z1555,Z3503,(R (R Z5745 u115 115) u124 124)⟩,⟨(R u71 Z739 71),Z1924,Z3882,(R Z6738 u28 28)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7037,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1067,(R u121 (R u114 Z2538 114) 121),(R Z5019 u124 124)⟩,⟨⟨(R u71 Z365 71),(R Z7530 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1341,Z3211,(R Z5540 u124 124)⟩,⟨Z577,Z1603,Z3591,(R (R Z5786 u120 120) u124 124)⟩,⟨Z788,(R u71 Z2023 71),Z4194,Z6772⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z7108 u28 28),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u94 Z1119 94),Z2757,(R (R (R Z5249 u43 43) u100 100) u107 107)⟩,⟨⟨(R u65 Z431 65),(R Z7734 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u84 Z1422 84),Z3335,(R Z5612 u115 115)⟩,⟨Z646,(R u65 Z1694 65),Z3733,(R (R Z5864 u115 115) u124 124)⟩,⟨(R u1 Z817 1),(R u121 Z2128 121),(R (R Z4434 u43 43) u107 107),Z6818⟩⟩,⟨⟨⟨Z272,Z7258,Z272,Z272⟩,Z1191,(R (R Z2876 u115 115) u120 120),(R Z5338 u124 124)⟩,⟨Z480,Z1485,Z3424,(R (R (R (R Z5677 u43 43) u100 100) u107 107) u120 120)⟩,⟨(R u94 Z684 94),(R (R (R Z1815 u100 100) u107 107) u115 115),Z3858,Z6597⟩,⟨(R u114 (R u84 Z905 84) 114),(R u44 Z2258 44),(R (R (R Z4616 u43 43) u107 107) u124 124),Z6889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6964,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,Z2431,(R Z4887 u124 124)⟩,⟨⟨(R u71 Z330 71),Z7437,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1279 121),(R u62 (R u57 Z2971 57) 62),(R (R (R Z5476 u43 43) u107 107) u115 115)⟩,⟨Z546,Z1579,Z3521,(R (R (R Z5756 u43 43) u107 107) u115 115)⟩,⟨(R u71 Z746 71),Z1957,Z3931,Z6748⟩⟩,⟨⟨⟨Z87,Z7046,Z87,Z87⟩,Z1074,(R u121 Z2551 121),(R (R (R Z5027 u43 43) u107 107) u124 124)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z7590 u28 28),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,Z1373,Z3257,(R (R (R Z5557 u43 43) u107 107) u124 124)⟩,⟨Z593,(R (R Z1630 u30 30) u64 64),Z3596,(R (R (R Z5794 u43 43) u107 107) u124 124)⟩,⟨Z795,(R u104 (R Z2078 u100 100) 104),(R Z4245 u124 124),Z6785⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7155,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u7 Z1141 7),(R (R Z2770 u118 118) u125 125),(R (R Z5268 u43 43) u107 107)⟩,⟨⟨Z453,Z7769,Z453,Z453⟩,(R u84 Z1428 84),Z3353,(R (R Z5618 u43 43) u107 107)⟩,⟨Z651,Z1712,Z3763,(R Z5871 u124 124)⟩,⟨(R u65 Z856 65),(R Z2161 u46 46),(R (R (R Z4480 u43 43) u100 100) u107 107),Z6831⟩⟩,⟨⟨⟨Z296,Z7295,Z296,Z296⟩,(R u84 Z1209 84),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R Z5383 u43 43) u107 107)⟩,⟨Z486,(R u126 (R u94 Z1533 94) 126),Z3443,(R (R (R Z5699 u100 100) u115 115) u120 120)⟩,⟨(R Z700 u110 110),Z1871,Z3864,Z6717⟩,⟨(R Z938 u20 20),(R u44 Z2262 44),(R Z4716 u124 124),Z6903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6920,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u116 (R u84 Z1000 84) 116),(R (R Z2320 u46 46) u61 61),(R Z4811 u124 124)⟩,⟨⟨(R u71 Z318 71),Z7325,(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1232 u120 120),(R u57 Z2945 57),(R Z5417 u124 124)⟩,⟨Z492,(R u126 (R u94 Z1542 94) 126),Z3458,(R Z5704 u100 100)⟩,⟨(R u7 Z716 7),Z1905,Z3875,Z6724⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6994 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1046,(R Z2452 u107 107),(R Z4950 u124 124)⟩,⟨⟨(R u7 Z336 7),Z7454,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1312 u28 28),(R u57 Z3029 57),(R Z5508 u124 124)⟩,⟨(R u44 Z553 44),Z1594,Z3563,(R Z5772 u124 124)⟩,⟨Z770,(R u7 Z1995 7),(R (R Z4016 u43 43) u107 107),Z6756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7070,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1082,Z2632,(R Z5056 u124 124)⟩,⟨⟨(R u65 Z418 65),(R Z7651 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1386,(R Z3263 u125 125),(R (R Z5584 u120 120) u124 124)⟩,⟨(R Z598 u108 108),Z1640,Z3617,(R (R (R (R Z5809 u43 43) u107 107) u115 115) u124 124)⟩,⟨Z803,(R u57 Z2089 57),(R (R Z4334 u43 43) u107 107),Z6799⟩⟩,⟨⟨⟨Z247,Z7195,Z247,Z247⟩,(R u71 Z1167 71),Z2832,(R Z5290 u124 124)⟩,⟨Z462,Z1461,Z3382,(R (R Z5650 u120 120) u124 124)⟩,⟨Z663,(R u114 Z1746 114),Z3826,Z6125⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z2187 u110 110) u122 122),(R (R Z4590 u43 43) u107 107),(R Z6845 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6934,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z1007 84),(R (R Z2344 u110 110) u125 125),(R Z4857 u124 124)⟩,⟨⟨(R u71 Z322 71),(R Z7355 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1248 57),(R u121 Z2956 121),(R Z5431 u100 100)⟩,⟨(R Z519 u43 43),(R u94 Z1547 94),Z3489,(R (R (R Z5723 u43 43) u107 107) u124 124)⟩,⟨(R u7 Z723 7),Z1920,Z3879,Z6734⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7009,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1054,(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z4989 u124 124)⟩,⟨⟨(R u7 Z342 7),Z7505,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u94 Z1320 94),(R (R (R Z3069 u107 107) u115 115) u124 124),(R (R (R Z5523 u43 43) u100 100) u107 107)⟩,⟨(R u44 Z561 44),Z1600,Z3569,(R Z5783 u120 120)⟩,⟨Z780,(R u104 (R u71 Z2013 71) 104),Z4108,Z6768⟩⟩,⟨⟨⟨(R Z162 u20 20),Z7075,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u94 Z1110 94),(R (R Z2741 u54 54) u61 61),(R Z5233 u124 124)⟩,⟨⟨(R u65 Z427 65),Z7698,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1391,Z3326,(R Z5597 u100 100)⟩,⟨Z632,(R Z1657 u128 128),Z3677,(R (R (R Z5815 u43 43) u107 107) u120 120)⟩,⟨Z808,(R u121 Z2117 121),(R (R Z4388 u43 43) u107 107),(R Z6808 u28 28)⟩⟩,⟨⟨⟨Z268,Z7227,Z268,Z268⟩,(R u71 Z1174 71),(R (R Z2872 u115 115) u120 120),(R (R Z5310 u120 120) u124 124)⟩,⟨Z476,(R u94 Z1475 94),Z3413,(R (R (R Z5673 u43 43) u100 100) u107 107)⟩,⟨Z679,(R u114 Z1758 114),Z3833,Z6321⟩,⟨(R u114 Z899 114),(R u44 Z2255 44),(R (R (R Z4610 u43 43) u107 107) u120 120),Z6855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6952,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u116 (R u84 Z1015 84) 116),Z2404,(R (R Z4869 u43 43) u107 107)⟩,⟨⟨(R u71 Z327 71),Z7416,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1274 121),(R u121 Z2963 121),(R Z5462 u124 124)⟩,⟨(R Z543 u107 107),Z1557,Z3505,(R (R Z5750 u120 120) u124 124)⟩,⟨(R u71 Z740 71),(R (R (R Z1945 u40 40) u46 46) u54 54),Z3884,Z6740⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7038,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1070,(R u121 (R u114 Z2541 114) 121),(R (R Z5021 u43 43) u107 107)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z7532,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,Z1355,(R (R Z3233 u61 61) u64 64),(R (R Z5542 u43 43) u107 107)⟩,⟨Z578,Z1606,Z3593,(R Z5787 u120 120)⟩,⟨Z790,(R u104 Z2058 104),Z4198,Z6779⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7118 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1125 u118 118),(R (R Z2766 u118 118) u125 125),(R (R Z5255 u100 100) u120 120)⟩,⟨⟨Z436,(R Z7740 u28 28),Z436,Z436⟩,Z1423,Z3341,Z5613⟩,⟨Z647,(R u65 Z1695 65),Z3738,(R (R (R Z5866 u115 115) u120 120) u124 124)⟩,⟨(R u1 Z823 1),(R Z2131 u107 107),(R Z4452 u115 115),Z6822⟩⟩,⟨⟨⟨Z289,Z7265,Z289,Z289⟩,Z1197,(R Z2877 u115 115),(R (R (R Z5354 u43 43) u100 100) u107 107)⟩,⟨Z481,Z1487,Z3425,(R (R (R (R Z5678 u43 43) u100 100) u107 107) u124 124)⟩,⟨(R u94 Z690 94),(R u44 Z1820 44),Z3859,Z6713⟩,⟨(R u114 (R u84 Z906 84) 114),(R u44 Z2259 44),(R (R Z4618 u43 43) u107 107),(R Z6891 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6975,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,Z2435,(R (R Z4896 u115 115) u124 124)⟩,⟨⟨(R u71 Z331 71),Z7438,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1280 121),(R u62 (R u57 Z2972 57) 62),(R Z5486 u124 124)⟩,⟨Z547,Z1584,Z3531,(R (R Z5757 u43 43) u107 107)⟩,⟨(R u71 Z748 71),(R u104 Z1963 104),(R (R Z3939 u43 43) u107 107),Z6749⟩⟩,⟨⟨⟨Z88,Z7055,Z88,Z88⟩,Z1075,(R u116 (R u114 Z2589 114) 116),(R Z5040 u124 124)⟩,⟨⟨(R u1 Z389 1),Z7604,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1378,(R (R Z3258 u125 125) u128 128),(R (R Z5558 u43 43) u107 107)⟩,⟨(R Z594 u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3611,(R (R (R Z5797 u43 43) u107 107) u115 115)⟩,⟨Z796,(R (R u104 (R Z2079 u100 100) 104) u120 120),(R Z4246 u124 124),Z6786⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7173,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u7 Z1146 7),Z2825,(R Z5272 u115 115)⟩,⟨⟨Z456,Z7775,Z456,Z456⟩,(R u84 Z1434 84),Z3357,(R (R (R Z5623 u43 43) u107 107) u124 124)⟩,⟨Z652,Z1714,Z3801,(R (R Z5872 u120 120) u124 124)⟩,⟨Z859,Z2171,(R Z4545 u124 124),Z6832⟩⟩,⟨⟨⟨Z297,(R Z7297 u28 28),Z297,Z297⟩,(R u84 Z1213 84),(R u57 Z2935 57),(R (R (R Z5385 u43 43) u107 107) u115 115)⟩,⟨Z487,(R u126 (R u94 Z1535 94) 126),Z3445,(R (R (R Z5700 u100 100) u115 115) u124 124)⟩,⟨(R u7 Z707 7),Z1879,Z3866,Z6719⟩,⟨Z943,Z2295,(R (R Z4724 u120 120) u124 124),Z6905⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14546 ok14546)
