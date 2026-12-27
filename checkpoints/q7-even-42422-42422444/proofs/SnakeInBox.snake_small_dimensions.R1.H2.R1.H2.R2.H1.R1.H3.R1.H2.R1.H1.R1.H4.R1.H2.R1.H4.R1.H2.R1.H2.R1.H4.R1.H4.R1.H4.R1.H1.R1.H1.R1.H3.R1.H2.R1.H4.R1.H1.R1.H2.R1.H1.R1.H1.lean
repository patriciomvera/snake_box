import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s41250 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557292929048) (lf 7674593213570546450452) (lf 90117)) (node (lf 15235113123) (lf 7084360458003596869660) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 8456454202) (lf 15235342531) (lf 15235342531)) (node (lf 69826438324271) (lf 1130511269615927332) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9740205143286557491204) (lf 100064618414134) (lf 7305793441184017317910) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 810742497637990444) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448781) (lf 123152416637000) (lf 5436448781) (lf 5436448781)) (node (lf 1720444884563640382) (lf 1130517868833275972) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14026940553) (lf 9329000538) (lf 936849888703545382) (lf 14026940553)) (node (lf 3959857203) (lf 98964100038708) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 8456700004) (lf 14295916691) (lf 14295916691)) (node (lf 3227943) (lf 855771899257929736) (lf 3227943) (lf 3227943))) (node (node (lf 50029725442067) (lf 116553870163992) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559213) (lf 100064014434358) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451359) (lf 1103489670777962516) (lf 69825364451359) (lf 69825364451359)) (node (lf 3539285) (lf 6493929530858903093260) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597573) (lf 819740903416971292) (lf 999900282278887444) (lf 1597573)) (node (lf 10846928735012479320070) (lf 1008892084880883740) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 116561454579844) (lf 105560230395968) (lf 116561454579844) (lf 116561454579844)) (node (lf 811091) (lf 1103496269055787046) (lf 811091) (lf 811091))) (node (node (lf 81000834017446539126980612) (lf 123154362794042) (lf 6272640667264605274138) (lf 81000834017446539126980612)) (node (lf 846771849111306380) (lf 94566053527596) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695823) (lf 112158642487372) (lf 1695823) (lf 1695823)) (node (lf 3449251) (lf 1130525566220091472) (lf 3449251) (lf 3449251))) (node (node (lf 12013723795) (lf 9329115236) (lf 8781505956480817807402) (lf 12013723795)) (node (lf 169328347742228) (lf 7896125296833490157620) (lf 169328347742228) (lf 169328347742228)) (node (lf 1761367) (lf 1103475376321282056) (lf 1761367) (lf 1761367)) (node (lf 3424565) (lf 7674593206973476683784) (lf 3424565) (lf 3424565))) (node (node (lf 156132597514252) (lf 6040387608) (lf 156132597514252) (lf 156132597514252)) (node (lf 34638576148511) (lf 100062404050998) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321437) (lf 138001058545686) (lf 15101321437) (lf 15101321437)) (node (lf 3391845) (lf 6494019602851450667020) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630585349) (lf 918828891312324652) (lf 7305604289999667413014) (lf 4630585349)) (node (lf 1368201) (lf 85768618442780) (lf 1368201) (lf 1368201)) (node (lf 117661570228358) (lf 105559962107968) (lf 117661570228358) (lf 117661570228358)) (node (lf 1728691) (lf 1103489672657010736) (lf 1728691) (lf 1728691))) (node (node (lf 253969) (lf 1008911878707740736) (lf 891806195445710890) (lf 253969)) (node (lf 16040468655) (lf 954857685714108460) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 116556286476372) (lf 14966972619) (lf 14966972619)) (node (lf 3162383) (lf 5682263782215928414216) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670547) (lf 864776894657298456) (lf 909835988728627270) (lf 117108525670547)) (node (lf 11437512780695877238806) (lf 98964100300852) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631495) (lf 1103503963624030216) (lf 122609976631495) (lf 122609976631495)) (node (lf 3408193) (lf 936849886690279432) (lf 3408193) (lf 3408193))) (node (node (lf 8117288054694580748428) (lf 116555346771992) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 175926223028272) (lf 105561169854522) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913024067) (lf 1130507970409906202) (lf 6913024067) (lf 6913024067)) (node (lf 3473785) (lf 6272568606372032331796) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221798021) (lf 819754097556504628) (lf 7305658333195195957270) (lf 13221798021)) (node (lf 58827831877675) (lf 85768618590236) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291179273090748661770) (lf 116554273030216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 25233924214) (lf 138002669437008) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695879) (lf 1008922873824018516) (lf 828753601907441700) (lf 1695879)) (node (lf 11879702701) (lf 94566456541228) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 7114358874) (lf 14027448525) (lf 14027448525)) (node (lf 3424537) (lf 828744803935240200) (lf 3424537) (lf 3424537))) (node (node (lf 84022336846697872777953286) (lf 94565113888792) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925142) (lf 100062403706934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 1130511268005314572) (lf 15101305037) (lf 15101305037)) (node (lf 3490121) (lf 720657313635139596) (lf 3490121) (lf 3490121))) (node (node (lf 123156108116112) (lf 7114358808) (lf 123156108116112) (lf 123156108116112)) (node (lf 9445602264933595545760) (lf 112158642372666) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181459499) (lf 134703329050692) (lf 7181459499) (lf 7181459499)) (node (lf 117656804573195) (lf 891800697082265620) (lf 117656804573195) (lf 117656804573195))))) (node (node (node (node (lf 286727) (lf 9060433944) (lf 7010528441314304147476) (lf 286727)) (node (lf 55528894341157) (lf 810733701544968220) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 123153758814266) (lf 1613893) (lf 1613893)) (node (lf 13503584176538181550126) (lf 1130517866685792292) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 106507) (lf 100064618692662) (lf 7674737329858134196246) (lf 106507)) (node (lf 3020201997) (lf 819749694074175532) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849541) (lf 8053932104) (lf 121509793849541) (lf 121509793849541)) (node (lf 17248821441) (lf 1130514570432561222) (lf 17248821441) (lf 17248821441))) (node (node (lf 7674638256168252833928) (lf 9060728922) (lf 7305793449980110340134) (lf 7674638256168252833928)) (node (lf 3959840803) (lf 864790091213045812) (lf 3959840803) (lf 3959840803)) (node (lf 46734814781461) (lf 1130480481410842632) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162411) (lf 936836692550746120) (lf 3162411) (lf 3162411))) (node (node (lf 50031738707987) (lf 6845579288) (lf 50031738707987) (lf 50031738707987)) (node (lf 12684992669) (lf 918834386655871030) (lf 12684992669) (lf 12684992669)) (node (lf 105785658223678075989245982) (lf 1103496267847827476) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391835) (lf 720660612170072076) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597575) (lf 85770967482396) (lf 7305793440084505690132) (lf 1597575)) (node (lf 12282290339) (lf 85769960505372) (lf 12282290339) (lf 12282290339)) (node (lf 56629748359235) (lf 918839883811356736) (lf 56629748359235) (lf 56629748359235)) (node (lf 2023669) (lf 1130500274902138922) (lf 2023669) (lf 2023669))) (node (node (lf 95118293082253) (lf 7114014727) (lf 891813891624452122) (lf 95118293082253)) (node (lf 3288719399) (lf 864785693569187884) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 112158239916108) (lf 7449747535) (lf 7449747535)) (node (lf 3178761) (lf 5534653800828964536328) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 9060679782) (lf 999900284157935664) (lf 1220629)) (node (lf 9002857885867424759972) (lf 918833287144243252) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672278) (lf 134702523547656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3408183) (lf 7305676339897124077576) (lf 3408183) (lf 3408183))) (node (node (lf 103914654638235) (lf 8456306712) (lf 103914654638235) (lf 103914654638235)) (node (lf 96114251527134608856825886) (lf 100062672502838) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025113761) (lf 1130512368188047382) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244399) (lf 828759097855049740) (lf 3244399) (lf 3244399)))) (node (node (node (lf 2483200005) (lf 963864887586111532) (lf 792721505414152214) (lf 2483200005)) (node (lf 12416491657) (lf 918820091930968092) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453641) (lf 1008911876358930496) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023543) (lf 1103492971191943216) (lf 2023543) (lf 2023543))) (node (node (lf 385035) (lf 112159246352456) (lf 107764488863812) (lf 385035)) (node (lf 12819226791) (lf 963864886311043116) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 117656200626262) (lf 16040845519) (lf 16040845519)) (node (lf 3293455) (lf 6493920521460625080328) (lf 3293455) (lf 3293455))) (node (node (lf 117110136348821) (lf 85768618082328) (lf 936859785516154954) (lf 117110136348821)) (node (lf 105015777091735) (lf 98963160858676) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034138836) (lf 1103463281961631756) (lf 15034138836) (lf 15034138836)) (node (lf 3547567) (lf 8191210127429340741640) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615890572) (lf 1008923970718318616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691389105) (lf 6040387642) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778806309) (lf 1130517866014703642) (lf 6778806309) (lf 6778806309)) (node (lf 3219847) (lf 7674521155976508391444) (lf 3219847) (lf 3219847)))) (node (node (node (lf 319495) (lf 918833289358835764) (lf 7305676347593705472022) (lf 319495)) (node (lf 90068884478223274941366282) (lf 1008892085283848220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 927853687049044106) (lf 117653784674376) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2105595) (lf 1130511271360757822) (lf 2105595) (lf 2105595))) (node (node (lf 1140957193) (lf 116557293273172) (lf 936849888569327652) (lf 1140957193)) (node (lf 12953460909) (lf 819754093060210740) (lf 12953460909) (lf 12953460909)) (node (lf 14027432081) (lf 8456552538) (lf 14027432081) (lf 14027432081)) (node (lf 3195163) (lf 7674521149379438624776) (lf 3195163) (lf 3195163))) (node (node (lf 118209782145171) (lf 98960878764056) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 7527136373262611120182) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832738461) (lf 1130525561656688652) (lf 14832738461) (lf 14832738461)) (node (lf 3260747) (lf 6493920523659648335884) (lf 3260747) (lf 3260747))) (node (node (lf 1335331) (lf 8053932056) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 116556286296122) (lf 1597507) (lf 1597507)) (node (lf 58830516477995) (lf 134704134357072) (lf 58830516477995) (lf 58830516477995)) (node (lf 85771235328024) (lf 1071944682177413140) (lf 85771235328024) (lf 85771235328024))))) (node (node (node (node (lf 286739) (lf 9060532248) (lf 7231916391796985692180) (lf 286739)) (node (lf 11611185315) (lf 810733703289798684) (lf 11611185315) (lf 11611185315)) (node (lf 55531042054213) (lf 8456536122) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958065) (lf 1130500274633703462) (lf 1958065) (lf 1958065))) (node (node (lf 1155211) (lf 100064887242806) (lf 747685509408800794) (lf 1155211)) (node (lf 103915460059277) (lf 819749697295401004) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724033677) (lf 954875277900152908) (lf 114912724033677) (lf 114912724033677)) (node (lf 3219847) (lf 1130525565549002822) (lf 3219847) (lf 3219847))) (node (node (lf 1812127763) (lf 123154362990688) (lf 8191246172719034187814) (lf 1812127763)) (node (lf 12148170899) (lf 864790092957876276) (lf 12148170899) (lf 12148170899)) (node (lf 186922681532436) (lf 1130485978969063432) (lf 186922681532436) (lf 186922681532436)) (node (lf 3309867) (lf 6493992579054663139336) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897410068490) (lf 954868679756480536) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244527) (lf 963870381855916086) (lf 35738356244527) (lf 35738356244527)) (node (lf 15034212558) (lf 1130488178931875862) (lf 15034212558) (lf 15034212558)) (node (lf 3293535) (lf 765699906978791436) (lf 3293535) (lf 3293535)))) (node (node (node (lf 1335443) (lf 85771236081692) (lf 7453376399873705295892) (lf 1335443)) (node (lf 12416508069) (lf 864776896402423836) (lf 12416508069) (lf 12416508069)) (node (lf 98530627489893313900199942) (lf 954868680830386240) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056439) (lf 1130512369530224682) (lf 2056439) (lf 2056439))) (node (node (lf 112710479093893) (lf 8053538823) (lf 7305793443383040573466) (lf 112710479093893)) (node (lf 4228243499) (lf 94564711465004) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 112158642618444) (lf 6375989319) (lf 6375989319)) (node (lf 3293449) (lf 6124949611188743929864) (lf 3293449) (lf 3293449))) (node (node (lf 46731190542357) (lf 8053932043) (lf 8191246178216592326704) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 954862083894837300) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134471) (lf 1103489669972656136) (lf 14430134471) (lf 14430134471)) (node (lf 3391803) (lf 828759097586614280) (lf 3391803) (lf 3391803))) (node (node (lf 88521223348365) (lf 1008918473160097816) (lf 88521223348365) (lf 88521223348365)) (node (lf 105565935550638) (lf 100064014827574) (lf 105565935550638) (lf 105565935550638)) (node (lf 17248821457) (lf 1130525562327777302) (lf 17248821457) (lf 17248821457)) (node (lf 3359091) (lf 882806691430170636) (lf 3359091) (lf 3359091)))) (node (node (node (lf 10000343173) (lf 94567060504620) (lf 936836693490270230) (lf 10000343173)) (node (lf 1515697) (lf 918820094346887196) (lf 1515697) (lf 1515697)) (node (lf 1477224663142137864) (lf 105561572802624) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8121147447) (lf 1130525564072607792) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 123154362794056) (lf 891820489096872004) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 94566053789740) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 117654858530902) (lf 53331750412361) (lf 53331750412361)) (node (lf 3162391) (lf 7453151213295266594824) (lf 3162391) (lf 3162391))) (node (node (lf 954862087519248530) (lf 85770362912792) (lf 8191246189211708604484) (lf 954862087519248530)) (node (lf 105015642841239) (lf 98964100431924) (lf 105015642841239) (lf 105015642841239)) (node (lf 1835220) (lf 137999447851020) (lf 1835220) (lf 1835220)) (node (lf 3162439) (lf 7674737322161552801800) (lf 3162439) (lf 3162439))) (node (node (lf 4228112407) (lf 6711623704) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744801) (lf 8456306746) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029808136231) (lf 137999716450340) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408255) (lf 828747003763834900) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1368199) (lf 98962757812235) (lf 855785094336987158) (lf 1368199)) (node (lf 783720904639398026) (lf 85769960849436) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 113263322349706) (lf 117655797940296) (lf 113263322349706) (lf 113263322349706)) (node (lf 2105565) (lf 1103496270666399806) (lf 2105565) (lf 2105565))) (node (node (lf 5435957257) (lf 117656804704342) (lf 6494019617145101828134) (lf 5435957257)) (node (lf 12953460909) (lf 819754095073476660) (lf 12953460909) (lf 12953460909)) (node (lf 5839167571) (lf 123153356193888) (lf 5839167571) (lf 5839167571)) (node (lf 3391773) (lf 7231817306008113594376) (lf 3391773) (lf 3391773))) (node (node (lf 117659959222406) (lf 98963160465432) (lf 117659959222406) (lf 117659959222406)) (node (lf 105565532897460) (lf 864791192066850870) (lf 105565532897460) (lf 105565532897460)) (node (lf 69825498701915) (lf 134700913033236) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211601) (lf 7305577262904345001996) (lf 3211601) (lf 3211601))) (node (node (lf 11208532131) (lf 774704902646890524) (lf 11208532131) (lf 11208532131)) (node (lf 5570617411) (lf 117654455763002) (lf 5570617411) (lf 5570617411)) (node (lf 827469) (lf 134706147623022) (lf 827469) (lf 827469)) (node (lf 98965375057944) (lf 7674584206371291693076) (lf 98965375057944) (lf 98965375057944))))) (node (node (node (node (lf 1106053) (lf 9060728856) (lf 882806691967041556) (lf 1106053)) (node (lf 12148056197) (lf 85766739279900) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289221) (lf 8456585274) (lf 117111747289221) (lf 117111747289221)) (node (lf 1712305) (lf 1103489671985922086) (lf 1712305) (lf 1712305))) (node (node (lf 1155085) (lf 116553870163979) (lf 882793498230161434) (lf 1155085)) (node (lf 103915460010125) (lf 94564040261676) (lf 103915460010125) (lf 103915460010125)) (node (lf 936861435992506508) (lf 963882477154910284) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3285391) (lf 1103503968053215306) (lf 3285391) (lf 3285391))) (node (node (lf 5570256915) (lf 9328967780) (lf 891813892698193962) (lf 5570256915)) (node (lf 1482805) (lf 98962757976116) (lf 1482805) (lf 1482805)) (node (lf 14832804037) (lf 1103472077786349576) (lf 14832804037) (lf 14832804037)) (node (lf 3244337) (lf 6494001586253917896712) (lf 3244337) (lf 3244337))) (node (node (lf 10403070090) (lf 105560230330392) (lf 10403070090) (lf 10403070090)) (node (lf 69823350956087) (lf 100062269751350) (lf 69823350956087) (lf 69823350956087)) (node (lf 193520556818512) (lf 1130494776001740822) (lf 193520556818512) (lf 193520556818512)) (node (lf 3408225) (lf 828752500785184780) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 94561892663303) (lf 8191291198819703324692) (lf 1089541)) (node (lf 11879637129) (lf 918820090991411228) (lf 11879637129) (lf 11879637129)) (node (lf 98531217821735768159698950) (lf 963875880085143616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056419) (lf 1130534359763107882) (lf 2056419) (lf 2056419))) (node (node (lf 7526974222789667537028) (lf 9060728890) (lf 101166211137574) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 918828888695078956) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 1008922871877861460) (lf 14027448519) (lf 14027448519)) (node (lf 3244301) (lf 7231754255613330292744) (lf 3244301) (lf 3244301))) (node (node (lf 83417800140907063963435012) (lf 9329164394) (lf 891820490707484740) (lf 83417800140907063963435012)) (node (lf 34638307581975) (lf 963869283015376948) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038103) (lf 1103492968507588616) (lf 14967038103) (lf 14967038103)) (node (lf 3277119) (lf 855785093397463048) (lf 3277119) (lf 3277119))) (node (node (lf 121506840682637) (lf 112158642372632) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819284142) (lf 1008911876090232890) (lf 12819284142) (lf 12819284142)) (node (lf 9445746397716005126304) (lf 1130494776270176282) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375481) (lf 7674728317161321299980) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074117765) (lf 94567060668460) (lf 7305649325995941199894) (lf 11074117765)) (node (lf 1400875) (lf 954848890963263516) (lf 1400875) (lf 1400875)) (node (lf 50033081278531) (lf 105561572966464) (lf 50033081278531) (lf 50033081278531)) (node (lf 7986798679) (lf 134703463465030) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695889) (lf 9060728904) (lf 909835987118014534) (lf 1695889)) (node (lf 1369129474381430828) (lf 94565114347564) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12396576851988690042896) (lf 117655798104150) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3293463) (lf 720658412878348296) (lf 3293463) (lf 3293463))) (node (node (lf 30238247673875) (lf 918828887084204056) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802505322647) (lf 918834384642457654) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275530) (lf 1130500272888872972) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293511) (lf 8191291192222633558024) (lf 3293511) (lf 3293511))) (node (node (lf 123705863938193) (lf 123152013983768) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197695649) (lf 112156897542202) (lf 141300197695649) (lf 141300197695649)) (node (lf 13208400238163494748198) (lf 138000521756720) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 94567060045835) (lf 765699907515662356) (lf 94567060045835) (lf 94567060045835)))) (node (node (node (lf 40133852274697) (lf 98965107179572) (lf 936849887629803542) (lf 40133852274697)) (node (lf 1417261) (lf 85770363551772) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 7114276936) (lf 44535388921869) (lf 44535388921869)) (node (lf 1810621) (lf 1103490773510832196) (lf 1810621) (lf 1810621))) (node (node (lf 11879456909) (lf 9060532314) (lf 855785095410728998) (lf 11879456909)) (node (lf 1450129) (lf 1008905279020417076) (lf 1450129) (lf 1450129)) (node (lf 6107586627) (lf 7114375268) (lf 6107586627) (lf 6107586627)) (node (lf 3195173) (lf 747685508200841224) (lf 3195173) (lf 3195173))) (node (node (lf 153933305774088) (lf 100062269456408) (lf 153933305774088) (lf 153933305774088)) (node (lf 1414164371814629402) (lf 1008906378532159542) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701855) (lf 1130500273425743892) (lf 69825498701855) (lf 69825498701855)) (node (lf 3375445) (lf 8781316788803793485836) (lf 3375445) (lf 3375445))) (node (node (lf 11476983971) (lf 774704904660156444) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 6711623738) (lf 14161584323) (lf 14161584323)) (node (lf 69826438324327) (lf 1130500274499485732) (lf 69826438324327) (lf 69826438324327)) (node (lf 9328607256) (lf 7010510426915794632724) (lf 9328607256) (lf 9328607256)))))) (node (node (node (node (node (lf 155653) (lf 116557561364504) (lf 8781397857995132813332) (lf 155653)) (node (lf 8338730055520019054755) (lf 7527082315773431414812) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 123152013983802) (lf 14161633475) (lf 14161633475)) (node (lf 69826438291535) (lf 1130512369127571492) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9740205143287027277830) (lf 918834388870463542) (lf 7674728322658879438870) (lf 9740205143287027277830)) (node (lf 3020251173) (lf 810742498040643628) (lf 3020251173) (lf 3020251173)) (node (lf 114912724082885) (lf 7114358856) (lf 114912724082885) (lf 114912724082885)) (node (lf 1720444884563509310) (lf 1103503967650562116) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11879587985) (lf 9060679770) (lf 999900283486847014) (lf 11879587985)) (node (lf 3557187619) (lf 98964502691892) (lf 3557187619) (lf 3557187619)) (node (lf 14430134467) (lf 8456700006) (lf 14430134467) (lf 14430134467)) (node (lf 3260711) (lf 882793497022201864) (lf 3260711) (lf 3260711))) (node (node (lf 50031738724379) (lf 6040272920) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559197) (lf 7896125297933001785398) (lf 12953559197) (lf 12953559197)) (node (lf 69825364418639) (lf 1103490770289606676) (lf 69825364418639) (lf 69825364418639)) (node (lf 3359063) (lf 828744804203675660) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1138823) (lf 85771235573788) (lf 1071957876316946452) (lf 1138823)) (node (lf 10847144907794593103878) (lf 85768618328092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 116561924366468) (lf 105561169920064) (lf 116561924366468) (lf 116561924366468)) (node (lf 811059) (lf 1130517866820010022) (lf 811059) (lf 811059))) (node (node (lf 81000834017453136398098442) (lf 6711361547) (lf 828753601236353050) (lf 81000834017453136398098442)) (node (lf 846773498580074636) (lf 94566456180780) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465227) (lf 1008918473428697164) (lf 5436465227) (lf 5436465227)) (node (lf 3514795) (lf 1130534362313244752) (lf 3514795) (lf 3514795))) (node (node (lf 14161207443) (lf 9329164388) (lf 882806693846089776) (lf 14161207443)) (node (lf 101716973740181) (lf 918833286070501428) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641470487) (lf 1130496974085505032) (lf 52232641470487) (lf 52232641470487)) (node (lf 3506485) (lf 8191102041038283653128) (lf 3506485) (lf 3506485))) (node (node (lf 156132597465100) (lf 123151745351704) (lf 156132597465100) (lf 156132597465100)) (node (lf 69823216705591) (lf 100062672486454) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321425) (lf 1130507970141470742) (lf 15101321425) (lf 15101321425)) (node (lf 3408231) (lf 828755799320117260) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1409392645) (lf 954857688062918700) (lf 738678309885607958) (lf 1409392645)) (node (lf 12416589989) (lf 85769021095964) (lf 12416589989) (lf 12416589989)) (node (lf 963883583311200390) (lf 105560230543424) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9224480056518695862450) (lf 1130511270421233712) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 385041) (lf 105562445217856) (lf 101166882226224) (lf 385041)) (node (lf 11745452199) (lf 954857686116761644) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 116556689129556) (lf 16040714443) (lf 16040714443)) (node (lf 3211535) (lf 720657313366704136) (lf 3211535) (lf 3211535))) (node (node (lf 117110136283283) (lf 85766739034136) (lf 936857586492899398) (lf 117110136283283)) (node (lf 101717107957927) (lf 98964502954036) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 1130525561388253192) (lf 122609976533143) (lf 122609976533143)) (node (lf 3440961) (lf 999900281473581064) (lf 3440961) (lf 3440961))) (node (node (lf 8117414157133615939732) (lf 116556286296088) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 21475369008) (lf 112155286896698) (lf 21475369008) (lf 21475369008)) (node (lf 7181459523) (lf 1130511268944838682) (lf 7181459523) (lf 7181459523)) (node (lf 3506553) (lf 828744804740546580) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1105927) (lf 98965106671668) (lf 7674593214670058078230) (lf 1105927)) (node (lf 58827831894059) (lf 85769021243420) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385855918090) (lf 116554944118856) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 25233924214) (lf 138003608961118) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695919) (lf 116557293076564) (lf 7305658340891777351716) (lf 1695919)) (node (lf 12953460911) (lf 94566053920812) (lf 12953460911) (lf 12953460911)) (node (lf 15101206735) (lf 8053882970) (lf 15101206735) (lf 15101206735)) (node (lf 3490073) (lf 7010438362724686807048) (lf 3490073) (lf 3490073))) (node (node (lf 84023517438318590189256710) (lf 94566053412888) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076626847213796245654) (lf 100062672142390) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304989) (lf 1130512367516958732) (lf 15101304989) (lf 15101304989)) (node (lf 3162443) (lf 6051198665889813790732) (lf 3162443) (lf 3162443))) (node (node (lf 123158188531868) (lf 8053882904) (lf 123158188531868) (lf 123158188531868)) (node (lf 9445602264933595480224) (lf 116554273030202) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7181262891) (lf 134703463268422) (lf 7181262891) (lf 7181262891)) (node (lf 85763786211335) (lf 909815095591780372) (lf 85763786211335) (lf 85763786211335))))) (node (node (node (node (lf 155659) (lf 9328869400) (lf 7231889370199221420052) (lf 155659)) (node (lf 10773132750418740527108) (lf 810733701679185948) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734143692867) (lf 6845923386) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040706222) (lf 1130525563267301412) (lf 16040706222) (lf 16040706222))) (node (node (lf 221195) (lf 100062672109579) (lf 8191246163922941165590) (lf 221195)) (node (lf 97318390292645) (lf 819749695013699628) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 8456585288) (lf 112713566560397) (lf 112713566560397)) (node (lf 3162371) (lf 1103496271203270726) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 9329164378) (lf 7674728331454972461094) (lf 1204243)) (node (lf 3959840787) (lf 864790091347263540) (lf 3959840787) (lf 3959840787)) (node (lf 186922681647172) (lf 1103463281693196296) (lf 186922681647172) (lf 186922681647172)) (node (lf 3195179) (lf 999887087334047752) (lf 3195179) (lf 3195179))) (node (node (lf 85231410240267290920763402) (lf 7114014744) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864795044384964764) (lf 918834387998048310) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123710025162959) (lf 1130517865612050452) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440987) (lf 6051225687487578062860) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204363) (lf 85770967498780) (lf 7453367392674450538516) (lf 1204363)) (node (lf 12282355879) (lf 85770363158556) (lf 12282355879) (lf 12282355879)) (node (lf 56630151028807) (lf 918839883945574464) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056437) (lf 138001058709546) (lf 2056437) (lf 2056437))) (node (node (lf 112710479126669) (lf 9060565050) (lf 909828290133966874) (lf 112710479126669)) (node (lf 4228259887) (lf 918828887084433452) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 112158642569292) (lf 5302214727) (lf 5302214727)) (node (lf 3211529) (lf 5682227753418909384712) (lf 3211529) (lf 3211529))) (node (node (lf 29138736029715) (lf 9060728934) (lf 7305766433879904206896) (lf 29138736029715)) (node (lf 9002857885867424759956) (lf 918833288083767348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419007622332438) (lf 138001058430984) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3424567) (lf 7453250292487068925960) (lf 3424567) (lf 3424567))) (node (node (lf 121506840682651) (lf 954875276826345496) (lf 121506840682651) (lf 121506840682651)) (node (lf 96114251527134608588390430) (lf 100064014680118) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101305041) (lf 1130514567211335702) (lf 15101305041) (lf 15101305041)) (node (lf 3285391) (lf 7010555458514021908492) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 94564040146951) (lf 101165808402454) (lf 4630683653)) (node (lf 1515685) (lf 918820092602056732) (lf 1515685) (lf 1515685)) (node (lf 44535120437257) (lf 105559962189888) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523817079) (lf 1130514568956166192) (lf 8523817079) (lf 8523817079))) (node (node (lf 385055) (lf 116557292929096) (lf 108864000491590) (lf 385055)) (node (lf 16040452263) (lf 94564711612460) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092566125297862) (lf 1008923970986836054) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3326223) (lf 828743704423596040) (lf 3326223) (lf 3326223))) (node (node (lf 117110136283269) (lf 85768752300056) (lf 999913478834339920) (lf 117110136283269)) (node (lf 101717107859607) (lf 98964100382772) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034138836) (lf 1130484879725854732) (lf 15034138836) (lf 15034138836)) (node (lf 3195205) (lf 7453367386077380771848) (lf 3195205) (lf 3195205))) (node (node (lf 2080595991) (lf 117654858416152) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 6711476282) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778560549) (lf 1130525562596212762) (lf 6778560549) (lf 6778560549)) (node (lf 3416479) (lf 6051225691885624573972) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 954862086377865268) (lf 828759098526138390) (lf 581639)) (node (lf 90068884532267570048622602) (lf 1008892085552283676) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 927853687049044106) (lf 117654455763016) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056413) (lf 1103490773108179006) (lf 2056413) (lf 2056413))) (node (node (lf 3288473613) (lf 117656804606038) (lf 7305766427282834440228) (lf 3288473613)) (node (lf 11879686289) (lf 7527091336166825705524) (lf 11879686289) (lf 11879686289)) (node (lf 15101206673) (lf 8053932122) (lf 15101206673) (lf 15101206673)) (node (lf 3277083) (lf 8191029983444245594120) (lf 3277083) (lf 3277083))) (node (node (lf 100065692762246) (lf 918833285130780696) (lf 100065692762246) (lf 100065692762246)) (node (lf 12416639157) (lf 864791190053584950) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 1130534357749841932) (lf 1826911) (lf 1826911)) (node (lf 3293515) (lf 828743704692031500) (lf 3293515) (lf 3293515))) (node (node (lf 2617548835) (lf 8456585240) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 116556688949306) (lf 4765294659) (lf 4765294659)) (node (lf 876645) (lf 138002669240400) (lf 876645) (lf 876645)) (node (lf 94567060045848) (lf 6272631656766815633428) (lf 94567060045848) (lf 94567060045848))))) (node (node (node (node (lf 548883) (lf 9060565016) (lf 7305703368091958116372) (lf 548883)) (node (lf 12148056227) (lf 819740900799725596) (lf 12148056227) (lf 12148056227)) (node (lf 55531042086981) (lf 7114375226) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040730801) (lf 134702523793446) (lf 16040730801) (lf 16040730801))) (node (node (lf 1269899) (lf 9060286522) (lf 765699907918315546) (lf 1269899)) (node (lf 103915728511141) (lf 819749698637578284) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301325) (lf 954875279242330188) (lf 121510062301325) (lf 121510062301325)) (node (lf 3227907) (lf 1130534361642156102) (lf 3227907) (lf 3227907))) (node (node (lf 3422740499) (lf 123154363039840) (lf 828759099868315690) (lf 3422740499)) (node (lf 12282388643) (lf 918833285130944564) (lf 12282388643) (lf 12282388643)) (node (lf 14295916741) (lf 1130488177992351752) (lf 14295916741) (lf 14295916741)) (node (lf 3326251) (lf 828752500516749320) (lf 3326251) (lf 3326251))) (node (node (lf 85772310036618) (lf 105559156588568) (lf 85772310036618) (lf 85772310036618)) (node (lf 35738356244511) (lf 963870382527004726) (lf 35738356244511) (lf 35738356244511)) (node (lf 123160269340878) (lf 134700913049622) (lf 123160269340878) (lf 123160269340878)) (node (lf 3318163) (lf 101165808320524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 810742499986800684) (lf 7674737328758622568468) (lf 1597587)) (node (lf 11208532105) (lf 864776897073512476) (lf 11208532105) (lf 11208532105)) (node (lf 98531217785703672605851654) (lf 954868681233039424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023651) (lf 1130514568553513002) (lf 2023651) (lf 2023651))) (node (node (lf 112711552835717) (lf 9060679738) (lf 7674728324857902694426) (lf 112711552835717)) (node (lf 7449468971) (lf 94565114118188) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 116556286345300) (lf 7449731143) (lf 7449731143)) (node (lf 3326217) (lf 6272523563778688778248) (lf 3326217) (lf 3326217))) (node (node (lf 29138736029701) (lf 9329115242) (lf 882809992917844030) (lf 29138736029701)) (node (lf 1499191) (lf 954862084163272756) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 1130511267736879112) (lf 14430134423) (lf 14430134423)) (node (lf 3440955) (lf 7231916385199915925512) (lf 3440955) (lf 3440955))) (node (node (lf 103914654638229) (lf 112156897542168) (lf 103914654638229) (lf 103914654638229)) (node (lf 12886466742) (lf 918839882200645690) (lf 12886466742) (lf 12886466742)) (node (lf 15101206689) (lf 1130534358420930582) (lf 15101206689) (lf 15101206689)) (node (lf 3391859) (lf 891813890684928012) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074084997) (lf 94567328956460) (lf 999887088273571862) (lf 11074084997)) (node (lf 1450121) (lf 954848889621086236) (lf 1450121) (lf 1450121)) (node (lf 1663051) (lf 105560230641728) (lf 1663051) (lf 1663051)) (node (lf 8523800679) (lf 1130534360165761072) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 9060515912) (lf 936856485370658884) (lf 1187979)) (node (lf 35737416622125) (lf 94566456442924) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395977) (lf 117655798054998) (lf 53331750395977) (lf 53331750395977)) (node (lf 3211543) (lf 7674512142180183867400) (lf 3211543) (lf 3211543))) (node (node (lf 954862087049461892) (lf 810742494416699416) (lf 8191291225207982391364) (lf 954862087049461892)) (node (lf 100617327796375) (lf 98964503085108) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909905947) (lf 1130493675819008012) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211591) (lf 8191246156226359771144) (lf 3211591) (lf 3211591))) (node (node (lf 6375596055) (lf 7114276888) (lf 6375596055) (lf 6375596055)) (node (lf 106115557171361) (lf 954875276826345530) (lf 106115557171361) (lf 106115557171361)) (node (lf 65427854647335) (lf 137999850668070) (lf 65427854647335) (lf 65427854647335)) (node (lf 3441023) (lf 7305604288900155785236) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1630343) (lf 98965375451188) (lf 882806692101259286) (lf 1630343)) (node (lf 95669055742090) (lf 85770363502620) (lf 95669055742090) (lf 95669055742090)) (node (lf 1679437) (lf 117656200593480) (lf 1679437) (lf 1679437)) (node (lf 2105533) (lf 1130517868430622782) (lf 2105533) (lf 2105533))) (node (node (lf 5436219409) (lf 117654589980683) (lf 828755801064947750) (lf 5436219409)) (node (lf 11879686289) (lf 819754095341912116) (lf 11879686289) (lf 11879686289)) (node (lf 6107603027) (lf 123153758847072) (lf 6107603027) (lf 6107603027)) (node (lf 3440925) (lf 7305604282303086018568) (lf 3440925) (lf 3440925))) (node (node (lf 13745439023113) (lf 98964099989528) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576115755) (lf 864791192469504054) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690034719) (lf 137999447916564) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244369) (lf 7453151215494289850380) (lf 3244369) (lf 3244369))) (node (node (lf 11476967587) (lf 7527046286976412385308) (lf 11476967587) (lf 11476967587)) (node (lf 6644359235) (lf 117654858416186) (lf 6644359235) (lf 6644359235)) (node (lf 827437) (lf 138004682506350) (lf 827437) (lf 827437)) (node (lf 100064618266648) (lf 6272640663966070390804) (lf 100064618266648) (lf 100064618266648))))) (node (node (node (node (lf 1138821) (lf 774704906874748956) (lf 891813891221798932) (lf 1138821)) (node (lf 810742502000967812) (lf 918820090991296540) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 116561924366530) (lf 8456699962) (lf 116561924366530) (lf 116561924366530)) (node (lf 140753461969072) (lf 1130511269750145062) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 42334217805837) (lf 116557561364538) (lf 891800697484918810) (lf 42334217805837)) (node (lf 846773498580123812) (lf 94564711350316) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989769868) (lf 112156897656908) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3293443) (lf 1130525565817438282) (lf 3293443) (lf 3293443))) (node (node (lf 10134659219) (lf 9329000548) (lf 909828291207708714) (lf 10134659219)) (node (lf 169328347856932) (lf 98964100153396) (lf 169328347856932) (lf 169328347856932)) (node (lf 14832803989) (lf 1130493675550572552) (lf 14832803989) (lf 14832803989)) (node (lf 3309873) (lf 828753600028393480) (lf 3309873) (lf 3309873))) (node (node (lf 1286173) (lf 105561169854488) (lf 1286173) (lf 1286173)) (node (lf 69823350956079) (lf 100062672404534) (lf 69823350956079) (lf 69823350956079)) (node (lf 23623114846) (lf 1130496975025029142) (lf 23623114846) (lf 23623114846)) (node (lf 3440993) (lf 6272640659568023879692) (lf 3440993) (lf 3440993)))) (node (node (node (lf 872488965) (lf 94567060160556) (lf 720660612841160726) (lf 872488965)) (node (lf 1450151) (lf 963856087936204828) (lf 1450151) (lf 1450151)) (node (lf 963883583311200390) (lf 963875880219361344) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2056403) (lf 134702523875376) (lf 2056403) (lf 2056403))) (node (node (lf 7527046280383705464964) (lf 9329164346) (lf 882796797167697958) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 918828889097732140) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 116555346903124) (lf 14966989007) (lf 14966989007)) (node (lf 3260685) (lf 7305541231908302716936) (lf 3260685) (lf 3260685))) (node (node (lf 83418980732527781374738436) (lf 9060728952) (lf 909834889216999492) (lf 83418980732527781374738436)) (node (lf 65424633159703) (lf 963869283418030132) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650887) (lf 1130514566271811592) (lf 16577650887) (lf 16577650887)) (node (lf 3309887) (lf 882806691161735176) (lf 3309887) (lf 3309887))) (node (node (lf 103914386137229) (lf 116554273030168) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 105559827677242) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 1130496975293464602) (lf 6913040483) (lf 6913040483)) (node (lf 3408249) (lf 5682272796012252938260) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221601413) (lf 94567329103916) (lf 7674584207470803320854) (lf 13221601413)) (node (lf 32438747504683) (lf 954848891365916700) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979639883) (lf 954875276826345544) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798647) (lf 138001998348358) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433739) (lf 963882479503720524) (lf 936857584882286662) (lf 1433739)) (node (lf 1369121227842879504) (lf 94566053871660) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396644407632502292496) (lf 117656200757334) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3326231) (lf 6051207670890045292552) (lf 3326231) (lf 3326231))) (node (node (lf 30238650343447) (lf 954857684640038936) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 963870381587251254) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224275482) (lf 134702523580428) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3342663) (lf 8781650052977196253192) (lf 3342663) (lf 3342663))) (node (node (lf 123708011454621) (lf 123153356161048) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197630113) (lf 112157031759930) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449960523) (lf 16443179168) (lf 7449960523) (lf 7449960523)) (node (lf 100064618266635) (lf 792721505279934484) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 9739988966106397196292) (lf 98965375615028) (lf 999900282413105174) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 85770363666460) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 8053801032) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153058959936684220) (lf 1130512371275055172) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 14026940557) (lf 6845841419) (lf 882806693175001126) (lf 14026940557)) (node (lf 12953460881) (lf 98962757861428) (lf 12953460881) (lf 12953460881)) (node (lf 6107586579) (lf 8456552548) (lf 6107586579) (lf 6107586579)) (node (lf 3227941) (lf 765699906710355976) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 100062672109592) (lf 1269787) (lf 1269787)) (node (lf 1414164371814563866) (lf 100062269603894) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232909938767) (lf 134702523645972) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391829) (lf 720658413146783756) (lf 3391829) (lf 3391829))) (node (node (lf 12013854883) (lf 774704904928591900) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 6845841466) (lf 15235326147) (lf 15235326147)) (node (lf 61030076833871) (lf 134702523777060) (lf 61030076833871) (lf 61030076833871)) (node (lf 105562176487448) (lf 7231871355800711905300) (lf 105562176487448) (lf 105562176487448)))))) (node (node (node (node (node (lf 286725) (lf 117656804573208) (lf 6494019607249497178132) (lf 286725)) (node (lf 1351717) (lf 810733700873879580) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 123152416636986) (lf 15235375299) (lf 15235375299)) (node (lf 13503516619794991923246) (lf 1130514568150859812) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9731907717) (lf 100064886997046) (lf 8781532967083465801750) (lf 9731907717)) (node (lf 26941055082509) (lf 810742498980167724) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301387) (lf 8053882952) (lf 121510062301387) (lf 121510062301387)) (node (lf 2105569) (lf 1130525565414785092) (lf 2105569) (lf 2105569))) (node (node (lf 14027071633) (lf 9329115226) (lf 1071957877524906022) (lf 14027071633)) (node (lf 3557187603) (lf 7822284277342989189172) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 8456700010) (lf 14430134419) (lf 14430134419)) (node (lf 3309863) (lf 891800696276959240) (lf 3309863) (lf 3309863))) (node (node (lf 50029859659795) (lf 123151745237016) (lf 50029859659795) (lf 50029859659795)) (node (lf 12685058221) (lf 918834385582129206) (lf 12685058221) (lf 12685058221)) (node (lf 105784551419033653416149022) (lf 1130512368053829652) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424599) (lf 7305586270103599759372) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1204359) (lf 85770967253020) (lf 7305766418486741418004) (lf 1204359)) (node (lf 10847144912193109417990) (lf 85768752545820) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1630279) (lf 105561572573248) (lf 1630279) (lf 1630279)) (node (lf 679987) (lf 1130525563401519142) (lf 679987) (lf 679987))) (node (node (lf 81000834017453136196747268) (lf 9328951354) (lf 6494019610548032061466) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 864785692495446060) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 112157031956556) (lf 5436465223) (lf 5436465223)) (node (lf 3547567) (lf 1130534363252768862) (lf 3547567) (lf 3547567))) (node (node (lf 14161240211) (lf 7114375175) (lf 891813893100847152) (lf 14161240211)) (node (lf 103916265447573) (lf 8265060178308352278580) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 1103478674856214536) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522869) (lf 6494019600652427411464) (lf 3522869) (lf 3522869))) (node (node (lf 88521223397525) (lf 6711476248) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823216705567) (lf 100063612010550) (lf 69823216705567) (lf 69823216705567)) (node (lf 17248821471) (lf 1103489670912180246) (lf 17248821471) (lf 17248821471)) (node (lf 3457383) (lf 7010528436916257636364) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483134469) (lf 954857688331354156) (lf 747685509140365334) (lf 2483134469)) (node (lf 11879620745) (lf 85769960620060) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453701) (lf 105561170067520) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007253) (lf 1103490772168654896) (lf 2007253) (lf 2007253))) (node (node (lf 647185) (lf 105560230330379) (lf 882802294725836848) (lf 647185)) (node (lf 12819226795) (lf 963864884968865836) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 117654858448982) (lf 14966972615) (lf 14966972615)) (node (lf 3244303) (lf 6051198663690790535176) (lf 3244303) (lf 3244303))) (node (node (lf 99516339626117) (lf 85767946993688) (lf 999907981276201030) (lf 99516339626117)) (node (lf 101717107957911) (lf 1008905279289163828) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 1103512759717183496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3506497) (lf 1071957875511640072) (lf 3506497) (lf 3506497))) (node (node (lf 8117414157133615939724) (lf 116556688949272) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691421881) (lf 116553870278714) (lf 106115691421881) (lf 106115691421881)) (node (lf 15235301538) (lf 1130512368456482842) (lf 15235301538) (lf 15235301538)) (node (lf 3539321) (lf 7010438369321756573716) (lf 3539321) (lf 3539321)))) (node (node (node (lf 73735) (lf 98965375107124) (lf 6494019608349008805910) (lf 73735)) (node (lf 58827831861283) (lf 85769960767516) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291233317385788735498) (lf 116555346772040) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 25233924214) (lf 134706147819630) (lf 25233924214) (lf 25233924214))) (node (node (lf 927837190414745734) (lf 116557293224020) (lf 828755800930730020) (lf 927837190414745734)) (node (lf 1450159) (lf 94566456573996) (lf 1450159) (lf 1450159)) (node (lf 15101206733) (lf 8456536154) (lf 15101206733) (lf 15101206733)) (node (lf 3522841) (lf 7231799291609604079624) (lf 3522841) (lf 3522841))) (node (node (lf 84023517546404981246148614) (lf 98959939239960) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 100063611666486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804045) (lf 1130514566540247052) (lf 14832804045) (lf 14832804045)) (node (lf 3195211) (lf 6124985642184786214924) (lf 3195211) (lf 3195211))) (node (node (lf 1008911880453062800) (lf 8456536088) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 9445602264933327044768) (lf 116554944118842) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61030076801067) (lf 138001998151750) (lf 61030076801067) (lf 61030076801067)) (node (lf 85770966892568) (lf 936836693356052500) (lf 85770966892568) (lf 85770966892568))))) (node (node (node (node (lf 286731) (lf 123154362794008) (lf 828759098391920660) (lf 286731)) (node (lf 10773348923200854310916) (lf 810733701947621404) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 7114358842) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105583) (lf 1130534359360454692) (lf 2105583) (lf 2105583))) (node (node (lf 352267) (lf 100064887128118) (lf 8191264178321450680342) (lf 352267)) (node (lf 97318390292621) (lf 819749696221659180) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 8456699976) (lf 121509793849485) (lf 121509793849485)) (node (lf 3187075) (lf 1130517868967493702) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 123154362826848) (lf 7453376409769309945894) (lf 1543675923)) (node (lf 12282405043) (lf 864790091615698996) (lf 12282405043) (lf 12282405043)) (node (lf 186922681647124) (lf 1130484879457419272) (lf 186922681647124) (lf 186922681647124)) (node (lf 3244331) (lf 6125057697579801018376) (lf 3244331) (lf 3244331))) (node (node (lf 85232590831888008332066826) (lf 8053538840) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 954863183272247350) (lf 1564735) (lf 1564735)) (node (lf 123160269340878) (lf 1130525562193559572) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211615) (lf 6272586616372495335436) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1335435) (lf 85770967531548) (lf 7674728321559367811092) (lf 1335435)) (node (lf 819750800901554310) (lf 7527136358968959959068) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 56630687899719) (lf 918839884214009920) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007251) (lf 1130507971483648042) (lf 2007251) (lf 2007251))) (node (node (lf 112711552868493) (lf 7114014731) (lf 936849887898239002) (lf 112711552868493)) (node (lf 7449485359) (lf 963864884029227052) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 112157300408396) (lf 6375989323) (lf 6375989323)) (node (lf 3227913) (lf 720652915320127496) (lf 3227913) (lf 3227913))) (node (node (lf 29139004465171) (lf 8456552459) (lf 7674728336952530599984) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 918833288486420532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248573974) (lf 1103486371437723656) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3522871) (lf 7674611221371986198536) (lf 3522871) (lf 3522871))) (node (node (lf 86322065875085) (lf 963882476215304216) (lf 86322065875085) (lf 86322065875085)) (node (lf 96114251522628260181950494) (lf 100063612059702) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101304993) (lf 1103496267982045206) (lf 15101304993) (lf 15101304993)) (node (lf 3309935) (lf 7674638245168773726220) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630814725) (lf 94567328858156) (lf 882793497961725974) (lf 4630814725)) (node (lf 1351817) (lf 918820093004709916) (lf 1351817) (lf 1351817)) (node (lf 1477224663142154308) (lf 105560230625344) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8121147495) (lf 1103496269726875696) (lf 8121147495) (lf 8121147495))) (node (node (lf 647199) (lf 117656804573256) (lf 114361558630480) (lf 647199)) (node (lf 16040583343) (lf 94564845830188) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 1008923972329013334) (lf 1712209) (lf 1712209)) (node (lf 3195157) (lf 7231790284410349322248) (lf 3195157) (lf 3195157))) (node (node (lf 810733704834072708) (lf 85769020735512) (lf 7305793463174249873470) (lf 810733704834072708)) (node (lf 135802102669479) (lf 98964503035956) (lf 135802102669479) (lf 135802102669479)) (node (lf 1753300) (lf 1130485979237498892) (lf 1753300) (lf 1753300)) (node (lf 3227973) (lf 7674728314962298044424) (lf 3227973) (lf 3227973))) (node (node (lf 4228112411) (lf 117656200593432) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744825) (lf 7114129466) (lf 141300197744825) (lf 141300197744825)) (node (lf 1603336999258325028) (lf 1130534358689366042) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359103) (lf 6272586620770541846548) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1122439) (lf 963869285364187188) (lf 7305703369191469744150) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 85768752889884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113263389532298) (lf 117654589980744) (lf 113263389532298) (lf 113263389532298)) (node (lf 2056381) (lf 1130512370872401982) (lf 2056381) (lf 2056381))) (node (node (lf 5435957261) (lf 1008923973335646294) (lf 7674728330355460833316) (lf 5435957261)) (node (lf 1450157) (lf 7896026217641687826484) (lf 1450157) (lf 1450157)) (node (lf 1008921229322190992) (lf 8456585306) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293467) (lf 720660611901636616) (lf 3293467) (lf 3293467))) (node (node (lf 117657878806662) (lf 98962757812248) (lf 117657878806662) (lf 117657878806662)) (node (lf 12953526455) (lf 864791190724673590) (lf 12953526455) (lf 12953526455)) (node (lf 53332690034775) (lf 1130485979774369812) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342667) (lf 7010429357724455305228) (lf 3342667) (lf 3342667))) (node (node (lf 2885984291) (lf 8456699928) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 117653784674362) (lf 5033730115) (lf 5033730115)) (node (lf 876621) (lf 134705073881182) (lf 876621) (lf 876621)) (node (lf 94567328481304) (lf 6493992585651732906004) (lf 94567328481304) (lf 94567328481304))))) (node (node (node (node (lf 548899) (lf 9060679704) (lf 7674638249566820237332) (lf 548899)) (node (lf 12148121765) (lf 819740901202378780) (lf 12148121765) (lf 12148121765)) (node (lf 97926090784102505085681668) (lf 8456552506) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2105553) (lf 138001058676774) (lf 2105553) (lf 2105553))) (node (node (lf 1400971) (lf 112155286781959) (lf 792721505682587674) (lf 1400971)) (node (lf 97318390243469) (lf 94562832302124) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 954875279644983372) (lf 121509793800333) (lf 121509793800333)) (node (lf 3252619) (lf 1103496271471706186) (lf 3252619) (lf 3252619))) (node (node (lf 5570224147) (lf 9060532324) (lf 7010555475006696325162) (lf 5570224147)) (node (lf 12282388627) (lf 954862082686779444) (lf 12282388627) (lf 12282388627)) (node (lf 14295916693) (lf 134700912934920) (lf 14295916693) (lf 14295916693)) (node (lf 3178801) (lf 7305649318299359805448) (lf 3178801) (lf 3178801))) (node (node (lf 10470252682) (lf 105559827677208) (lf 10470252682) (lf 10470252682)) (node (lf 69823350956091) (lf 963870382661222454) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967029966) (lf 137999447932950) (lf 14967029966) (lf 14967029966)) (node (lf 3342687) (lf 882793497290637324) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597603) (lf 810742500255236140) (lf 8191246162823429537812) (lf 1597603)) (node (lf 1368229) (lf 864776897476165660) (lf 1368229) (lf 1368229)) (node (lf 98531217821732469624815622) (lf 954868682172563520) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023635) (lf 1130517867088445482) (lf 2023635) (lf 2023635))) (node (node (lf 112711552966797) (lf 8053538827) (lf 882795697656070180) (lf 112711552966797)) (node (lf 4228243495) (lf 7822338316140471222316) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 116556688998484) (lf 7449862223) (lf 7449862223)) (node (lf 3178765) (lf 6493884492663606050824) (lf 3178765) (lf 3178765))) (node (node (lf 46732801155093) (lf 9060728938) (lf 891817192172601406) (lf 46732801155093)) (node (lf 34638307680279) (lf 954862085102796852) (lf 34638307680279) (lf 34638307680279)) (node (lf 14967038151) (lf 1103490769484300296) (lf 14967038151) (lf 14967038151)) (node (lf 3162431) (lf 7305703361494888349704) (lf 3162431) (lf 3162431))) (node (node (lf 121506840682645) (lf 112157300195352) (lf 121506840682645) (lf 121506840682645)) (node (lf 12886466734) (lf 954868679756480570) (lf 12886466734) (lf 12886466734)) (node (lf 17248821409) (lf 137999447965722) (lf 17248821409) (lf 17248821409)) (node (lf 3473779) (lf 909828289194442764) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13221568645) (lf 94567060553772) (lf 6272631657866327261206) (lf 13221568645)) (node (lf 1515657) (lf 954848889755303964) (lf 1515657) (lf 1515657)) (node (lf 50032947060803) (lf 105561170198592) (lf 50032947060803) (lf 50032947060803)) (node (lf 8523800663) (lf 138001461477438) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187975) (lf 9060532296) (lf 999906880153960516) (lf 1187975)) (node (lf 35737416605713) (lf 1008900881242652716) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750363153) (lf 117656200708182) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227927) (lf 8191020976244990836744) (lf 3227927) (lf 3227927))) (node (node (lf 954862087519248516) (lf 94561892663320) (lf 8191291226307494019142) (lf 954862087519248516)) (node (lf 105015642742935) (lf 864791188308705334) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 1130494775330652172) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227975) (lf 7674755336560062316552) (lf 3227975) (lf 3227975))) (node (node (lf 6375858207) (lf 8053800984) (lf 6375858207) (lf 6375858207)) (node (lf 106115557105825) (lf 112156226453562) (lf 106115557105825) (lf 106115557105825)) (node (lf 13208400242012121219142) (lf 138000119103530) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539327) (lf 738678309751390228) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1122313) (lf 98965107032116) (lf 891813891356016662) (lf 1122313)) (node (lf 94569476931722) (lf 85769021341724) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388921925) (lf 123151745499208) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007261) (lf 1130525565012131902) (lf 2007261) (lf 2007261))) (node (node (lf 9731940489) (lf 117656804851798) (lf 828759099599880230) (lf 9731940489)) (node (lf 12953460881) (lf 954862082686664756) (lf 12953460881) (lf 12953460881)) (node (lf 6107619411) (lf 123153356243040) (lf 6107619411) (lf 6107619411)) (node (lf 3490077) (lf 7674539163777948139528) (lf 3490077) (lf 3490077))) (node (node (lf 153933305790484) (lf 98964502642712) (lf 153933305790484) (lf 153933305790484)) (node (lf 34638576050203) (lf 954863182198407222) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701911) (lf 1130494775867523092) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293521) (lf 7674512144379207122956) (lf 3293521) (lf 3293521))) (node (node (lf 12013838499) (lf 7822194192156302082076) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 117656200593466) (lf 13356277955) (lf 13356277955)) (node (lf 630829) (lf 1130494776941264932) (lf 630829) (lf 630829)) (node (lf 100064886702104) (lf 6494001592850987663380) (lf 100064886702104) (lf 100064886702104))))) (node (node (node (node (lf 1204357) (lf 774704907143184412) (lf 909828289731313684) (lf 1204357)) (node (lf 1368103) (lf 954848888547131420) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 963875879145504832) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 974931) (lf 1130512369261789222) (lf 974931) (lf 974931))) (node (node (lf 80999653353768227677749252) (lf 9060433978) (lf 6272631660065350516762) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 94564845568044) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990904631520952460) (lf 112157300310092) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3318163) (lf 1130534361910591562) (lf 3318163) (lf 3318163))) (node (node (lf 10403094675) (lf 9060679780) (lf 936849888971980842) (lf 10403094675)) (node (lf 169328347856916) (lf 98964502806580) (lf 169328347856916) (lf 169328347856916)) (node (lf 14295802005) (lf 1103473177297993736) (lf 14295802005) (lf 14295802005)) (node (lf 3375413) (lf 7231871349203642138632) (lf 3375413) (lf 3375413))) (node (node (lf 15944730714125) (lf 105561572507672) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956063) (lf 100064014581814) (lf 69823350956063) (lf 69823350956063)) (node (lf 193520556818512) (lf 1130500273559961622) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490145) (lf 828753600296828940) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409359877) (lf 94567328596012) (lf 6272586621870053474326) (lf 1409359877)) (node (lf 12416508041) (lf 85767947354140) (lf 12416508041) (lf 12416508041)) (node (lf 113263053914246) (lf 963875880487796800) (lf 113263053914246) (lf 113263053914246)) (node (lf 2056371) (lf 138001058758704) (lf 2056371) (lf 2056371))) (node (node (lf 7527046286980976582794) (lf 105562176553024) (lf 891803996422455334) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 918828890037256236) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 116556286427220) (lf 16040730831) (lf 16040730831)) (node (lf 3293453) (lf 7674476113383164837896) (lf 3293453) (lf 3293453))) (node (node (lf 83418980840614172431630340) (lf 774704900767711256) (lf 936856486981271620) (lf 83418980840614172431630340)) (node (lf 11437512784544503578662) (lf 98962758123572) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430036119) (lf 1103496267042521096) (lf 14430036119) (lf 14430036119)) (node (lf 3350935) (lf 891813890416492552) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 116554944118808) (lf 121506572181645) (lf 121506572181645)) (node (lf 175926223028272) (lf 105559961894970) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181475939) (lf 1130500273828397082) (lf 7181475939) (lf 7181475939)) (node (lf 3424633) (lf 720658413683654676) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074183301) (lf 94567329153068) (lf 828753600967917590) (lf 11074183301)) (node (lf 58827026571307) (lf 963856088875843612) (lf 58827026571307) (lf 58827026571307)) (node (lf 58829979607107) (lf 112156897542216) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986667575) (lf 138002266783818) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695883) (lf 112159514902604) (lf 999907979665588294) (lf 1695883)) (node (lf 1369129474381430800) (lf 94566456524844) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12396644407632502259728) (lf 117656200872022) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3375385) (lf 6124994647185017716744) (lf 3375385) (lf 3375385))) (node (node (lf 47830836387863) (lf 94564040146968) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 100061598400566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558295504352788506) (lf 138001058463756) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424585) (lf 5534689831825006821388) (lf 3424585) (lf 3424585))) (node (node (lf 123708011454609) (lf 123153758814232) (lf 123708011454609) (lf 123708011454609)) (node (lf 7121298999747529801888) (lf 112157300195386) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449960491) (lf 16845832352) (lf 7449960491) (lf 7449960491)) (node (lf 9060286475) (lf 101165808386068) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 79791760533807327459983364) (lf 98965107228724) (lf 1071957876451164182) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 7527082324569524437036) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448837) (lf 8456454216) (lf 5436448837) (lf 5436448837)) (node (lf 69826438225983) (lf 1130514570298343492) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805715081) (lf 9328967770) (lf 891813892429758502) (lf 10805715081)) (node (lf 1466419) (lf 98962892079156) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 8053932132) (lf 14430150867) (lf 14430150867)) (node (lf 3162407) (lf 792721504474628104) (lf 3162407) (lf 3162407))) (node (node (lf 32437673631771) (lf 105557411708952) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414162721943142426) (lf 100062672257078) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451415) (lf 138001058529300) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424597) (lf 6051207673089068548108) (lf 3424597) (lf 3424597))) (node (node (lf 15235080355) (lf 774704905868115996) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 7114276922) (lf 13624729795) (lf 13624729795)) (node (lf 61030076833839) (lf 138001058660388) (lf 61030076833839) (lf 61030076833839)) (node (lf 9060286488) (lf 7305658332095684329492) (lf 9060286488) (lf 9060286488)))))) (node (node (node (node (node (lf 548869) (lf 6039994375) (lf 828755799856988180) (lf 548869)) (node (lf 55528894275619) (lf 8264952078723155656732) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 123153356161082) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13503584176538449985582) (lf 1103496268921569316) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 79174032212100) (lf 1008906381149601846) (lf 7453376400973216923670) (lf 79174032212100)) (node (lf 3288703013) (lf 810742499382820908) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082829) (lf 8456536136) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105537) (lf 1130534361507938372) (lf 2105537) (lf 2105537))) (node (node (lf 14027202705) (lf 8456454151) (lf 7305766428382346068006) (lf 14027202705)) (node (lf 3959873587) (lf 864790090541957172) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 1103458883646619656) (lf 1744981) (lf 1744981)) (node (lf 3326247) (lf 909815094786473992) (lf 3326247) (lf 3326247))) (node (node (lf 50031738740763) (lf 6711361560) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 918834386253217846) (lf 12685058205) (lf 12685058205)) (node (lf 105785658228184424664121374) (lf 1130514567077117972) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359067) (lf 7674521151578461880332) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335431) (lf 954848892238331932) (lf 7674701299961603538964) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 85769020981276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47833655337027) (lf 7896125303430559924288) (lf 47833655337027) (lf 47833655337027)) (node (lf 1666396739890462770) (lf 1130534359494672422) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 95117487743109) (lf 9060532282) (lf 7010528444612839030810) (lf 95117487743109)) (node (lf 3288719403) (lf 864785693166534700) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 112157300392012) (lf 6376005711) (lf 6376005711)) (node (lf 3383707) (lf 5460866824533992112136) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 7114375179) (lf 936849889374634032) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 918833286741590068) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672326) (lf 1130500272620437512) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3359031) (lf 828755799051681800) (lf 3359031) (lf 3359031))) (node (node (lf 88521223397517) (lf 7114129432) (lf 88521223397517) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 100064014663734) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321377) (lf 1130511268676403222) (lf 15101321377) (lf 15101321377)) (node (lf 3162479) (lf 7674611223571009454092) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630618117) (lf 963864887317676076) (lf 765699907649880086) (lf 4630618117)) (node (lf 1450149) (lf 85770363273244) (lf 1450149) (lf 1450149)) (node (lf 40136939708425) (lf 105561572720704) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007221) (lf 1130512369932877872) (lf 2007221) (lf 2007221))) (node (node (lf 253963) (lf 105562445267008) (lf 891809493980594224) (lf 253963)) (node (lf 16040452267) (lf 963864885371519020) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 117655797973078) (lf 16040714439) (lf 16040714439)) (node (lf 3260687) (lf 6124985639985762959368) (lf 3260687) (lf 3260687))) (node (node (lf 117108525670533) (lf 1008892084880637976) (lf 1071965575314260038) (lf 117108525670533)) (node (lf 105015777091751) (lf 1008905279691817012) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101255893) (lf 1130534357481406472) (lf 15101255893) (lf 15101255893)) (node (lf 3522881) (lf 7305766411889671651336) (lf 3522881) (lf 3522881))) (node (node (lf 8117414155484147122316) (lf 117653784674328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691421857) (lf 117653516124218) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778806341) (lf 1130514567479771162) (lf 6778806341) (lf 6778806341)) (node (lf 3187075) (lf 7305586274501646270484) (lf 3187075) (lf 3187075)))) (node (node (node (lf 188423) (lf 98965106786356) (lf 828755799991205910) (lf 188423)) (node (lf 90067113590792198824411146) (lf 1008892085149630492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113813212455107) (lf 116556688949320) (lf 113813212455107) (lf 113813212455107)) (node (lf 3080313) (lf 138004682702958) (lf 3080313) (lf 3080313))) (node (node (lf 1187857) (lf 116557561659476) (lf 828759099465662500) (lf 1187857)) (node (lf 12953460911) (lf 94566456688684) (lf 12953460911) (lf 12953460911)) (node (lf 123709085556881) (lf 7114375258) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162395) (lf 7305586267904576503816) (lf 3162395) (lf 3162395))) (node (node (lf 84023517546408279781031942) (lf 864790088797028376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 100064014319670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 1130517865075179532) (lf 14832803997) (lf 14832803997)) (node (lf 3244363) (lf 6272559594774731063308) (lf 3244363) (lf 3244363))) (node (node (lf 123158188531856) (lf 7114375192) (lf 123158188531856) (lf 123158188531856)) (node (lf 9445602263833815416992) (lf 116555346772026) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61030076604459) (lf 138002266587210) (lf 61030076604459) (lf 61030076604459)) (node (lf 85763786211339) (lf 999887088139354132) (lf 85763786211339) (lf 85763786211339))))) (node (node (node (node (lf 548875) (lf 9060515864) (lf 7010555462912068419604) (lf 548875)) (node (lf 10773348927598900822020) (lf 810733702887145500) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55530505183301) (lf 8053882938) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958097) (lf 1130496976098770982) (lf 1958097) (lf 1958097))) (node (node (lf 614411) (lf 100064618807350) (lf 738678310154043418) (lf 614411)) (node (lf 95119232770189) (lf 819749696892747820) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 8265096220299510841420) (lf 121510062301381) (lf 121510062301381)) (node (lf 3195139) (lf 1103503967784779846) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 123154362843232) (lf 7674737338654227218470) (lf 1812111379)) (node (lf 12148170915) (lf 864790092555223092) (lf 12148170915) (lf 12148170915)) (node (lf 1531270608053633044) (lf 1103464381204840456) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260715) (lf 6272631650169745866760) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897477251082) (lf 8456192024) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 954863183674900534) (lf 35738356244535) (lf 35738356244535)) (node (lf 15034212566) (lf 1130534358286712852) (lf 15034212566) (lf 15034212566)) (node (lf 3277151) (lf 6493947545257412608012) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597579) (lf 85771235967004) (lf 8781532965983954173972) (lf 1597579)) (node (lf 11879637157) (lf 7822284264148849655836) (lf 11879637157) (lf 11879637157)) (node (lf 56630687883331) (lf 918839885556187200) (lf 56630687883331) (lf 56630687883331)) (node (lf 2007219) (lf 1130511270018580522) (lf 2007219) (lf 2007219))) (node (node (lf 95118293049477) (lf 9329000506) (lf 999900282681540634) (lf 95118293049477)) (node (lf 3154468903) (lf 94564040376364) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 112158239965260) (lf 7449731147) (lf 7449731147)) (node (lf 3260681) (lf 6051162634893771505672) (lf 3260681) (lf 3260681))) (node (node (lf 29139004497941) (lf 9060679786) (lf 7674737344151785357360) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 954862083760619572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967038163) (lf 1130507969201946632) (lf 14967038163) (lf 14967038163)) (node (lf 3359035) (lf 8191120055436793167880) (lf 3359035) (lf 3359035))) (node (node (lf 103914386186389) (lf 112156226453528) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691372719) (lf 100064014712886) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709890896033) (lf 1130517865746268182) (lf 123709890896033) (lf 123709890896033)) (node (lf 3482023) (lf 855785093665898508) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 94564711235591) (lf 891800697216483350) (lf 9463472261)) (node (lf 12416589961) (lf 918820093944234012) (lf 12416589961) (lf 12416589961)) (node (lf 1477220814650114056) (lf 105561170149440) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8121147479) (lf 1130517867491098672) (lf 8121147479) (lf 8121147479))) (node (node (lf 647215) (lf 9060433992) (lf 122058140024926) (lf 647215)) (node (lf 8781505959783715651750) (lf 94565114265644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523156041) (lf 117654590095446) (lf 44535523156041) (lf 44535523156041)) (node (lf 3277077) (lf 7305577260705321746440) (lf 3277077) (lf 3277077))) (node (node (lf 954848892909928580) (lf 85769960259608) (lf 7674737355146901635140) (lf 954848892909928580)) (node (lf 105015642841255) (lf 98963160875060) (lf 105015642841255) (lf 105015642841255)) (node (lf 1835222) (lf 1130488178260787212) (lf 1835222) (lf 1835222)) (node (lf 3342661) (lf 8191237149027105013768) (lf 3342661) (lf 3342661))) (node (node (lf 6375596059) (lf 123151745499160) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 8053653562) (lf 106115691323553) (lf 106115691323553)) (node (lf 56631493189671) (lf 134701181567012) (lf 56631493189671) (lf 56631493189671)) (node (lf 3383707) (lf 6493947549655459119124) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 98965375369268) (lf 7674638250666331865110) (lf 1237127)) (node (lf 783720904639398026) (lf 85769021325340) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112163810721930) (lf 117654858416200) (lf 112163810721930) (lf 112163810721930)) (node (lf 2105589) (lf 1130514569895690302) (lf 2105589) (lf 2105589))) (node (node (lf 3288473609) (lf 117657073123414) (lf 7674737337554715590692) (lf 3288473609)) (node (lf 106114751766673) (lf 819754094939258932) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 8456699994) (lf 1728595) (lf 1728595)) (node (lf 3326235) (lf 828747002958528520) (lf 3326235) (lf 3326235))) (node (node (lf 963870385950048390) (lf 98962892029976) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526453) (lf 864791191127326774) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034767) (lf 1130488178797658132) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178833) (lf 7231790286609372577804) (lf 3178833) (lf 3178833))) (node (node (lf 2886000675) (lf 6641602571436743295004) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 1008923970718318650) (lf 5033746499) (lf 5033746499)) (node (lf 876589) (lf 138003608764510) (lf 876589) (lf 876589)) (node (lf 98965106622488) (lf 7305649324896429572116) (lf 98965106622488) (lf 98965106622488))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9329115160) (lf 855785094202769428) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 864776894657544220) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289283) (lf 8053932090) (lf 117111747289283) (lf 117111747289283)) (node (lf 2105521) (lf 1130507971215212582) (lf 2105521) (lf 2105521))) (node (node (lf 1663115) (lf 112159514787898) (lf 101165808435226) (lf 1663115)) (node (lf 103915728511117) (lf 918828887084318764) (lf 103915728511117) (lf 103915728511117)) (node (lf 990906280989769924) (lf 963882476483821644) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3260675) (lf 1130517869235929162) (lf 3260675) (lf 3260675))) (node (node (lf 3422773267) (lf 6845923339) (lf 882806693443436586) (lf 3422773267)) (node (lf 819754100241744018) (lf 963869282075738164) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 117112149942421) (lf 137999447818248) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211569) (lf 6272640657369000624136) (lf 3211569) (lf 3211569))) (node (node (lf 85772310036618) (lf 105559961894936) (lf 85772310036618) (lf 85772310036618)) (node (lf 35738356211743) (lf 963870384271835190) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 1130493676490096662) (lf 1843297) (lf 1843297)) (node (lf 3375457) (lf 891800696545394700) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7158066364012550996100) (lf 819749699509993516) (lf 7674755343157132083220) (lf 7158066364012550996100)) (node (lf 12416589991) (lf 864776898415689756) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768226848774) (lf 954868682575216704) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023603) (lf 1130525563669954602) (lf 2023603) (lf 2023603))) (node (node (lf 6346382602072256233604) (lf 9329115194) (lf 891802896910827556) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 918828888023990316) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 1008922871475208276) (lf 14027448523) (lf 14027448523)) (node (lf 3195149) (lf 828739306377019400) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 8456585227) (lf 936853188446388286) (lf 46732801187861)) (node (lf 30239992635415) (lf 954862085505450036) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577716439) (lf 1130512367248523272) (lf 16577716439) (lf 16577716439)) (node (lf 3211583) (lf 7674638242969750470664) (lf 3211583) (lf 3211583))) (node (node (lf 103914654638221) (lf 112158239719448) (lf 103914654638221) (lf 103914654638221)) (node (lf 105565935550638) (lf 105559156588602) (lf 105565935550638) (lf 105565935550638)) (node (lf 141302345375905) (lf 1130493676758532122) (lf 141302345375905) (lf 141302345375905)) (node (lf 3252619) (lf 936849886958714892) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 94567328989228) (lf 6493992586751244533782) (lf 10000375941)) (node (lf 828759099600830600) (lf 954848890023739420) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979623499) (lf 105561572851776) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523800631) (lf 134703329247300) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433745) (lf 9060679752) (lf 1071964474192019524) (lf 1433745)) (node (lf 11215908654132681342992) (lf 94564845912108) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553310987325458780586000) (lf 117656200724566) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3277079) (lf 8781316786604770230280) (lf 3277079) (lf 3277079))) (node (node (lf 1237015) (lf 94562832187416) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 100060390441014) (lf 135802505322663) (lf 135802505322663)) (node (lf 50033349713947) (lf 1130496974353940492) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260743) (lf 8191264170624869285896) (lf 3260743) (lf 3260743))) (node (node (lf 106113677893777) (lf 8456454168) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115288670369) (lf 1008918473160097850) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400242012121219110) (lf 134701986873392) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 9059893259) (lf 747685509006147604) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 40133852209157) (lf 98965375500340) (lf 909828289865531414) (lf 40133852209157)) (node (lf 95668988559498) (lf 85769960898588) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436448843) (lf 6711623752) (lf 5436448843) (lf 5436448843)) (node (lf 2007229) (lf 1130534361105285182) (lf 2007229) (lf 2007229))) (node (node (lf 10805715085) (lf 117656804900950) (lf 7305703377987562766374) (lf 10805715085)) (node (lf 1581233) (lf 98962086772788) (lf 1581233) (lf 1581233)) (node (lf 5839151171) (lf 123153759010912) (lf 5839151171) (lf 5839151171)) (node (lf 3178789) (lf 738678308946083848) (lf 3178789) (lf 3178789))) (node (node (lf 153933305790472) (lf 100060390408216) (lf 153933305790472) (lf 153933305790472)) (node (lf 1414164371814629418) (lf 100061598515254) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701903) (lf 1130496974890811412) (lf 69825498701903) (lf 69825498701903)) (node (lf 3342673) (lf 8191020978444014092300) (lf 3342673) (lf 3342673))) (node (node (lf 15235063971) (lf 774704904525938716) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 123151745499194) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 1130496975964553252) (lf 1957999) (lf 1957999)) (node (lf 9060171800) (lf 828753600833699860) (lf 9060171800) (lf 9060171800))))) (node (node (node (node (lf 1335429) (lf 810733704162213916) (lf 936849887495585812) (lf 1335429)) (node (lf 56628540137507) (lf 85767947239452) (lf 56628540137507) (lf 56628540137507)) (node (lf 112163408068740) (lf 105559827742784) (lf 112163408068740) (lf 112163408068740)) (node (lf 974899) (lf 1130514568285077542) (lf 974899) (lf 974899))) (node (node (lf 81000833945388945089052676) (lf 9328869434) (lf 6493992588950267789338) (lf 81000833945388945089052676)) (node (lf 846773498580123788) (lf 94565114003500) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989720716) (lf 112158239834188) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3350935) (lf 1103503968455868496) (lf 3350935) (lf 3350935))) (node (node (lf 10403111059) (lf 8053882891) (lf 999900283755282474) (lf 10403111059)) (node (lf 1387137825643986964) (lf 7822338320538517733428) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002017000365523092) (lf 1130494775062216712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3391797) (lf 7305658325498614562824) (lf 3391797) (lf 3391797))) (node (node (lf 156132597514260) (lf 117653516124184) (lf 156132597514260) (lf 156132597514260)) (node (lf 34638576148527) (lf 1008906378800791606) (lf 34638576148527) (lf 34638576148527)) (node (lf 23623114832) (lf 134702523662358) (lf 23623114832) (lf 23623114832)) (node (lf 3514795) (lf 7305658327697637818380) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 94567060275244) (lf 828747003898052630) (lf 2483101701)) (node (lf 1515687) (lf 1008892084880998428) (lf 1515687) (lf 1515687)) (node (lf 117661100425350) (lf 105559827890240) (lf 117661100425350) (lf 117661100425350)) (node (lf 1859763) (lf 1130507971886301232) (lf 1859763) (lf 1859763))) (node (node (lf 139275) (lf 963875882433953856) (lf 101166479573034) (lf 139275)) (node (lf 12819243183) (lf 918828890439909420) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 116556689080404) (lf 13893198023) (lf 13893198023)) (node (lf 3326221) (lf 5534689829625983565832) (lf 3326221) (lf 3326221))) (node (node (lf 99516339626131) (lf 85765799510040) (lf 1071964475802632260) (lf 99516339626131)) (node (lf 11437512784544503578646) (lf 98963160776756) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577650839) (lf 1130517864806744072) (lf 16577650839) (lf 16577650839)) (node (lf 3375425) (lf 909828288926007304) (lf 3375425) (lf 3375425))) (node (node (lf 6936696433977169445004) (lf 116555078336536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 21475369022) (lf 105560230330426) (lf 21475369022) (lf 21475369022)) (node (lf 7181492323) (lf 138001058578458) (lf 7181492323) (lf 7181492323)) (node (lf 3449251) (lf 6124994653782087483412) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 819754097288069172) (lf 7231871356900223533078) (lf 13221666949)) (node (lf 58826892337187) (lf 963856089278496796) (lf 58826892337187) (lf 58826892337187)) (node (lf 99739700883462732043010058) (lf 112157300195400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577650871) (lf 134704134553680) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433735) (lf 116557292978260) (lf 1071965573703647302) (lf 1433735)) (node (lf 1369129474381414416) (lf 94565114363948) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 123709085573325) (lf 123153356161114) (lf 123709085573325) (lf 123709085573325)) (node (lf 3408153) (lf 6493929528659879837704) (lf 3408153) (lf 3408153))) (node (node (lf 47832447000599) (lf 94564711235608) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 100062269489206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 1130507969470382092) (lf 15101305045) (lf 15101305045)) (node (lf 3457353) (lf 5682263784414951669772) (lf 3457353) (lf 3457353))) (node (node (lf 105563922071696) (lf 6845923352) (lf 105563922071696) (lf 105563922071696)) (node (lf 9445602264933595545776) (lf 112158239719482) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181459531) (lf 138001461280830) (lf 7181459531) (lf 7181459531)) (node (lf 112159246352395) (lf 882793497827508244) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 9740205138888510980100) (lf 100064886734902) (lf 7305766419586253045782) (lf 9740205138888510980100)) (node (lf 3288703019) (lf 7822230229749414133804) (lf 3288703019) (lf 3288703019)) (node (lf 44535388872717) (lf 123152013983816) (lf 44535388872717) (lf 44535388872717)) (node (lf 1720444884563640414) (lf 1103496271069052996) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 11879456905) (lf 7114276871) (lf 909828290939273254) (lf 11879456905)) (node (lf 3691421747) (lf 98963160514612) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 8456585316) (lf 14295916739) (lf 14295916739)) (node (lf 3211559) (lf 101165808287752) (lf 3211559) (lf 3211559))) (node (node (lf 50029859676187) (lf 4832313368) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953559221) (lf 100063611781174) (lf 12953559221) (lf 12953559221)) (node (lf 69825364451407) (lf 1130507970007253012) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490133) (lf 6272568601973985820684) (lf 3490133) (lf 3490133))) (node (node (lf 12013887651) (lf 810733698726395932) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 8053801018) (lf 14161600707) (lf 14161600707)) (node (lf 69826438324303) (lf 1130507971080994852) (lf 69826438324303) (lf 69826438324303)) (node (lf 112159246352408) (lf 7453232284685629177876) (lf 112159246352408) (lf 112159246352408)))))))
set_option maxRecDepth 524288 in
private def p41250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38e415382ef22d60ed40ef82c90362389c6c7921d007a1bf434686a900f6399c0b983491b6549860d39240950f37cc54383b2a4bf0924733525d85ae46bc110525b8f8e1bf292cc7c90dd148fe3539257057e0ed4353923f24af19b4928c29f05460254162925285df1a9c33680d301ae0ed41779251053e4956151925383e609da928c0f71be516de23991b70916121c7498e871d4601ac25283eb088a493475284c10b2216542cb85210b6d493e3e38750a49b129403581cf01a21b04362868d0d2a1dbc3aa84d70ada10c2925c0d124931ba4923c7c90d85491615f9243879e0ed2353c6a71ccd48be91786c8a40b19b43349204a483024c0ca523d8cda19a41d983b9057e0f9a905c63d0c6201bc038836324151a9e35392371be548e634686a900f548de1e583b48d4f1a9c1d983cb1be5486e08d816a8d4f035c06d92251c721a9c15f8e5304f6383413e8d6b00b202dc1648e2706660d246d98df3034e06c490d522b8dae1eac381521b9b9a04440e580691b1e09246a38173007a03bc909c16100f647ee36891d58f8e1aa2425c7c90d991a9e42583b323aa1a9c569884b2436489471c838d1b6647ec32a8ad10d02459c0c9484b8776489471c86a715322b3c131884b2436023491b82bf1ca6484c7518df322fa3a94907921701d603bc6b58d47244f013c8ce521985ee0f9a353c6a722d737cc543c3cb1ccd1a9e1d991d5244a38e490c83b505920ecc5728aa324361a9c31e86311b660d8c8fd836b09ea2b9c543864f03260c048b587b90f9e1ec2912c0952449486691383bb2456486c04692191d4a48f415282c9057e389c7298069247148f61dd83b906660d54713806903de0abc11086fd0d1a1c5491f8e53247a0b5a90cc08d244e0eec915921b241e48641dc833306aa389c03481ef055e088438086950d8a034491e923f879e37ca91ec0e700de394c07580ef1ad6351c919c04f010d486690780db01c60a9416482bf2432389c7298dcd00d2485c2aa921301d648cc74e523b890e11b2913d227245548ce2368ea3090e35aa915d21b1b6648ac752923b076a038c16285951c7214848fdd233021604448fd523ba4563a946d9806724360eec91b82a5057e0b147298e39011a48e690992359be645f4751519f812e467a915cdb300ce486c907857d2456023c2aa8dcd01260664912810b1c7248cc1dd9235246f0ee41b68e66a46b024c0ca921b054a0afc72992171be603ac0d38d6aa467019c1d983b506660a9416481671c4e48c636c81ef245f0884916c69d0e0948ae2be856b0d4e18ec3188e9d236e15142f58ac6a4531c14068869d0d91489e8ea83b2a44b0b14139521b9be6486c6e681cb1b66399c911c34924430f2c1d9521b9be6031c0608093032a06940cd81a71b1e35ac021809d0d6e1a4438b8df30196030490d83b507760f3c16b8e52a43f024c90c521d83de088290dc0db01c6486c75285910b4e37ca90dc1d3039e36cc6e69219823e066290bc2d701a21c5490ac7c70d81484e07982d70e2a1a3436080d109461294906521180ae02da907c4b1095a483674991b71d39482e06f83b8a413035c1dc52078a3a054a902c0d701fe480e1f383b4a3f737348b4c09303311f3632591688d4f0e3456e8adb0c961a043e686a70f7247ea8eac3491ccd1cb616683b48d4b1a9439641fda3aa1cba0fdc1fb03fa190a900c50d0efe1994351c6a30f8547fe8f591daa3fb192c8f891eba3d61f328fdd1dd15b947e6055849ea3ef193433051f58306067a8f9c77f06021a8c391831ca3e3192c34151cba3961cba8f7c31d23db1eec38fc7cb0e3d478e32391e28d431ef43508743077947ae35387b90cc947a6346876f09b1479e32c842d0a4d4796266861aa3c70c3419551e182520c728efc6250639477632586648efb1df428651db8cae1a0a39fc6a70e7e0efa393c7cf0e4d47662cc91d78ef61f2c3cc47218e420efc3508742a3ab1f3c38e51d385fe0c728e8c15f067d473e379877d8f7e1df2371c6a30dc547363bc87878f9e1e1a8e5c7cf0f711cae350872b067d1e0e3e78782a3931bcc17dc7bf0e410b9e17d82e701c9471e01880330b8914a60af8528a38b0e0c33d426f858a09ba8e1c2c304e147062cc91bf8f7a1efc3cd51bd89e2142a2a0c5430a82049a8ddc55f03c146e62b081e0a36f025c25f83fd08e146d6323836f06fe0ca28d9c11b029946c616d91af8dfa46b63e387148e6b1f1c39a51ab870219ea8d4c0d903c1469e3ab91a58f561b5a8d1c0dd01c200da8d0c1f503ee190a21dc073097e10ea8cfc4c108e146760368105010d466e07e81dea333132407251978ac2126a8cac4bb0b19464e25184daa32303f40f0518f81fa46360368086a31745f48c151898236053a8c3c561093d461606a81e48b6f10c426b87510f8e1dba2d7c5b70b5e19ea8c1cd3b0aaa350a234c09707ee11a28c0c4b922ff01cc1fa843ca2fb16a425d8590a2f701b425c843ca2f301b4080808688d3120c25b8468a2ef12e421d51758ad20e2433d51738c7618b41c191718ad219ea8b7c2c704e51e863e587a0a2db158433d516b8b7a189a8b4c6630d02459e3dc91658f9e1f320c9c64f0cc904960928192a2c71944332516189fe140401b515f8cca187c18d515d860e0e3c1bb515b83f20b0c116515989ea15628abc42d0899) (ReplayFast.packedGroup 6 0x38c42598e0f256e487c156866d0cd6495c14d809125be016422484471c6a38bc07d849125ba108c05c80e30a3a13b42d981c2a5ab0254162827325aa495a976c06f25da0254162827304ee495c00f92ef81ea021a976c853256e487c17780bf055a19b4707920302024b9c126829b1bee07ac11186fd0d1a1c549748d5725d703ac14282daa5d3024402780b6a5cf01bc043866d0cd64b960278051038d4b8e01d928300fe088c35480150d1a1d44219523b896e48ea970c4af09663a2234fc75b01a21a7c36552838dfa1c14346869d0d521d6494152df90a64b5404892b705de02fc1568e0f1c62348c25980ef240603ec96e80e3247638cc1f784330ea21d64346869d0d521c1403f800504454b7690f8dbb24f201bc1dc80e5066612ec1128e3725b71c040e792d98d2a4b5e36280d0a5ab0244162827307720a3c1a48256a5a7034436086c50d1a1a54354875525074a0c03f52d18f6e1d52967c2c51c5549fe90f83b507720eec19982dd0e2a1a3436086fd01a2089493f52cb851e09ca963c7050f261d62962d28b05b54ade034806b1c3949fe0c38db8a44707a413b485d9bde488c731469983de088a05fc85305de217493f80e70d3201bc91980bea54f17441f78438817f38449638e2903de487c6de806f01ce02fc04882b700d2349c0788dd91c9e488c8be82571ca2016495386910dfe4afc11183330ba20ee472380e3255314f422052a781224adc3858765255248ec72585e70aaa09a4231827908e602ea91dc09124751a6693f80e70182217417788531c220adc0348d9d258e38a40f792c51a4e376493092a71b7a088408887030d321b5c0b081731c7a35e41e592c98362077a962c2551c794b0633686690c7a18c41b183e707654ae61f78525087149fe42e809110a6384417792c5258e38a496480df01c64ae493f92c0a57307bc95b82b700d2487c6de92cb0446174472391b72572392c06885e70d861a443b292b31ca2155423292cd87d210f2965d21f1b7a4adc15b80690e021a5436280d1039e37648d18e50a593214c70882ef10ba4b1c71481ef01224b1495b82b700d218f431883b507720db4199920b24d20d8c11080e5243e1c046de86950d8a03440e78e51098a13047238e4b0ba2179c609818719cd4b1e04882c504e60a3c1da83b904ee0db400f802724d2021c12b52c5811602346de8e2922d20b14961c03104ed4b0695b82b700d2034436286950e024afc9538dd8a57f01a4110921d03d238a41628276a54f0ccc95383b2a4ff49fc95ed2611bb14aee0ed8590a573487c6de81cf1ca24ace2a1859490bb21741d98dd9254f0f2c71e485d90a60bbc9538e4f1c22495c9128e2903de0adc034833304421c0434a86c50dfe1a443b28d5901124adc31e863110ba03440738dd925660d8c1b692aea56f12bc25992b59c9646dc72352b3a43e36f40379257244a38a46ac808922fa041472884b501a203a469392a925620ebc072801b23394ac608292af8b66079a954c4b5096e12e47258e470bce0fbc2aa846490bb217490f8dbd039e39448be8dd8a54f384492b92251c5207bc15b80690666088438086950d8a356404480ed0952034442e921f1b7a073c7288dd9011212a437f86910eca468c26084c51c96391c2f3847907de11828d1c5a70b21217631e863106c636741b681d3076a376472880d70b4e079a429c2ef0592468c92b92a910ba0ed41dc836d06aa38f4334866d07ce0eec06082b3011a01c46ae827d10a60b5c38a87170d1a1a4438486b7240645f4082928701ca49040d284b703360274002804304d2179c6c352038cd2186a42ec2ef2552468c92b9225059201c49019237076a0ee41aa8e3d1aba0eec13e8009094212a425a885301ca04140ee85911d41214e42e88570bf2214a901c2c90cda19a49539202a55b0344360868d0e2a0b6a953c2c9254d0026046827d01d60022955d1b71d214aa68d19257244a0b2471592a7868e0ee2952c10b022245a46dd52a380f6000c0b052a181e612a490b529f813a0b5c94ec6b725371f2438b5299812e4a5e25b80e4a51f4a3c06852958f6e1b52949c6d525231edc362528f8d8e4a368d28160a34708d48d1528b8d3a1c6a944d17d0c354a1e9428dcb03a63642942c1cb039e36c2941c0070865002615682d7242e1c54004806700d61a346cd8da90e1246dc13492818bce36aa93cc08b011a36ea935c0f301de34fa8d1c2c90122499c03882ef0cda19a431e863b053649ac1da83b907760d1c1aa926907ce03949309211024e49e47158da11c7a36fc15981cb01161284048863b0c72019c90b80f301de3984695804f096e12e405d91a30922101a93dd27b24fa09ec93fcdbd0396367293ecdbb0396366a93dcd97039636da93cce3d24f237f2908c0910362484293cc27b1c5549de3e386d0a4eb01ec0689215a42a1aa2939c52502cd49c61d9926f87760b72936c7ab0dd549ae1648229077149a6336866901ee480a700ce011a36111c701526783f209da932c3c9068e0eca353c33307764972177c6a705de394c15f926385d20ed2177c2ef0d4e19b4168829b058a37cc91b8e66a4bf0aa403480d1242e1b141dd869507661c041998220a47f48741dd91d586660eca8b5d1d50df92a1e0e5816085df2a1c199923f0d4e0a54729925f1a8e03bc0328df3051e)) (q (ReplayFast.packedGroup 6 0x49f49878dd491fb01a447e530fa44a45a408e8d772482066c15692611aae010c04e9303a6061ada986d2bb25b601a417784af011e099405f82ad0cda09e492b930d0536092469180ef255a49f49308dd4a61b495c0488279260e4aec96d82ef095e023c13280bf10a60b1413b92d5006207a48b4930924be03bc985c2551a2d4c260e58db4a60f4aec96d82ef04ca02fc42993071b360b1496a8d94a60f023c15685e703de09541258d111b2e03bc13d8269260b1c2c981d29b05b54aee1328da110a6099496092d501c618c431e836307664c0c0e581d31b7e4aec731530390a6099496092d5058a036c318863d06c60ecc1dd920925b60bbc257808f017e0ab471580091aba49846df8111240645f47318555260603bc9138d2aa60707bc034925f01a209e413d86c31bfa1a4402c86e9016e066c0c6530184f6354a97fc051231d4b6e42992db1c294bf601e807aa5f7072c0e98db91c4a4aee95d9240a5b70bbc42980bf04ca4b6c70785e71b3219b46e983cb07660dac12a824b1a3e0a6c6fa827b15ca2b8c54f89611506192c0b992f9860247be8f78662a5b70b146e992d58c7a18c491b83630771099642992d504c923fe70f85d11d11099690f82ef017e0ab4429866924f24b6c47f82651c3e025c569861b247612dc2348d5508da386c13e804708e60b6c97ad29d014132b63e486b6959f214c05f8acf15a703cc0758e2324763552567c2ef10a646dc70e84b3256e02fc156866915a60b6c38a868d25ea2b3c4fc925695a709ec6fa824b1c2909961778853243e099447f92a925b649e405f8ad3236e32b496fc27b1c0a092c72e4ad385de17440f78069017e0ab474492f925be17ee17785d1017e17ec2fc92032476495c6b18ad3154603ac0c3925ea5f30bbc2e880bf0cd209f44fc8d62a5db0ccc90e52a99b72371c2e891b71b8923fe90f826510a60bbc33488ff1b7217446e2861b00de4aa247fc2ef25b6179c257921f24f2099405f82ad10a64bb447f8e25153a4adc70e83ef04fe4be416d87150d1a1d8c97a8464a5f303cc6e9917d1c4523fe257806f055a19a40e785550c3623fc70e92a989724aa247fcc7911fe0fbc21684650eca1a44361878d01a2161407380ef0b2e374c68f92f7a5ce464297ac6c10e1209a413581ed030e37d4068824d01de347a976c2ef25b6487c93c80bf04fe4bb2977ce8d153a3a82976c1ef00d2179c15692df84d21c24385868d0d221c5437f921d06660ecc1dd82d8a5b7487c93c826505de02fc15688531c1e36ec03485d11c6246dc54e92df1c6638dc25781cf0aaa034436086c30d8a1a3434886950e2a1ba43b2870125b64bb41109271866649c2976c2790ba238c48db8e33095e19a4008801503d60634232845f1bee066c2fc809b1216355c30d80fb00b202da96dc069095e23f615692ac84cb487c17780bf055a214c13291b7153a23f496a8e0f1c6e36ec71984b5011e4b7c0348a9d1c6e073c96d80d1242e1b141dd869507661c041998224a5bf01bc07380ef01d6348c9198d56a5b72a7471b8555039e023c034921f04f24b6c06880e701de03ac6918d5725bb4b9c97452db84f2023c03486c30d8a1a4434a86e90eca1c0411282230666004400a92090772063422f80db033611cc04d80bd1aad4b5604a82c504e64b5492b806f19f3013c97748fd84ca2a7490f82ef017e0ab442988fd195a179c9488db919f23892948c08d00d207bc34c927f84d21bfc8c5c7c90e1533e61778853017e099447e8cad0bce15546734cad811a2a748db921f00de371c70f8e9b039e07bc25a925f01ce03bc0758d3b24663592570d2910e0124960ed83e691fb2a7490f82ad11fa12bc2f386050f521a5438089251c4a2b360348698924b249467386990aaa36e247ec27d04f609e40468a9d236e487c1568d651b8e387c7028e9b00d21a6402c84b5039e1bfc38086910d2a1ba436287a901a21814079826111fa3a5a54ec4c5256523f604891b7243e371c07d84b9016e4acc0cd8e9b039e062c0878de72422361a132c0bf11fa09fc93f88fd011a214c95b921f05de02fc156866904ca36e40f786990dfe1a4438582690bce371c4fcd23b0c350996334861b11fa099493f8853256e0bbc05f923b0cda096414d82ad049a27e42f38c1319ce33e40c18a75016a17c465649f99c3e34ec34c80ef2361099693f88fd011a214c90f80bf05de19a45668a9d15be2b8413285e70bfe186c07d923b1c3e371c0c3818324be27e407792e72316379a93fc8fd243e02fc336866b24ae49fc0e28d5104fa2b3454e89f9030636d293fc0bf05de4b6c93f84a9096a12cc746917d1d214b6e90f80e701e603bc0758d671a124b9c2d99190a4ff495c47e808d10a64adc90f82ef017e0ab496e80d701b20ed493f81dd04fa164496d52dda4ae23f442980bf05de19a430d808d256e487c156917d25b609f497a927ea5b702346aa8d4f1ad24b6c34c527f855a2b3493f8a9c91fb214c95b921f05de02fc15692ed25aa383c6dd8e311a4612cc07792df1aae4b8c22484471c6a38bc2348e331baa04148be92f525ba38dc2aa88fca5eb487c037866d0cd616cc0f381e1075e486c0e352f18d821f1c35a52dfa5e24bb442992d51a4638c404892df0892111c71a8e2f01f61244979c05b01754bc605f92ed10a64b5469180ef05de) (q (ReplayFast.packedGroup 6 0x444132471b85a2002416683b9244a4c5c6cb82d100120b34905863d0c620ccc1b183b507761c6c991c4c70c151c6e90f92790eea4adc38d80e7018a03ac07993230c16037426184bd099249ac7118d671b923a8474b8e8d243a013c05d83ef0aaa1c1423987930ed6117a991cd571c6a0244990c4bd01c91dd615382a91c1d1c6e95b921f05ae1c643db87010e361dd490e8e148eeb4adc707822103d609346fb471b85ae1c643db87010d5a4adc93c871b243a08846918e31000a01fc30784491c691c6e16b871b0f261dd495b8db91c3a347c990860f1c454c862528449255a13740e785971c4a4a9626485909b2f0b4400482cd0e5a0eec1dc833306aa182c30784c7099208d4120926b1b2e0b7c38c87b70d261b5493982a7264149ce0338e371c624a940e99272a643019c166860b0992131c261808d26264a1c0e991691d22350c7058e9b021607b401f931f87de005a6cbd26b1b360a9c16c8daf1b521c646cb8d11089201ac3db803f0d5a01fa346c4b1095a1a3298ec34907714c6e07a92e8a63304748b45317a6224c561668690a61301bc98453138c16128490b531185a20022984c34902d54a369848d948c074a3403486c70e0603443018226a6030344923870a95a72b4c9808d56a61f38cc8db8e30a4bf0254162827304ee09e40f4925ea60f11b496d84730076027a97ec069243a08942e88e30a5f70344967cae124394b063db8700a523366c6bb8d2324f705cc0b04e0181de03ac6844ad3850a09f46fb4acf8f6e1ab247ecd3b236e34da34ec06925f91a562f38e1e8d1b387c8db8e1c84cb019c068929302cd002642982ef017e0ab413288fd0012387c6cc8ad3012e46dc0338e1d09661a345678e0f011a1a741d983331ba648dc0718471006645a46dc81cb0222034436286950daa059c6d3c5210a4a1654712469d8012214c47e8e1f05de02fc132868d0796374a346d1b71c3a12cc6cc806715a60ab431e863106c64b041d992d50776038c16292fb1c1e02342fdc0d10d82021e346871505b9002613282ef017e0ab4429863d0c6201a42fd920b06c64b041d9920925aa036c07182c51c0246dc238802100660fa41fb9169001236a46d38d9b0966174434c87050d3a1d642198447010e3442004d279236e0eec03482ad1c56396c6df81ef096617440e5822300121c046ae869524761b14730927181e60342700c5fb11fa39722fdc24b0bf535863e7872e959f0b14348d30b076917ee47e82ef017e0ab412a85fb236e381469d81eb01de1a4416d80690e2a1a3437e822106660ecc1e58de68d2309e413d92251c6517ee12a88fd05de02fc15686690bf638147018dd10966174430d8d1b1c0601a491d84691aa6380497145fb85de02fc47e8069055a214c0f585fb1a7623fc9708e8901de088c94184491d2e379c1e592b08bf707ac17780bf04ca23f456788530d2219a404b8d610ba2186c26684b725b611c40448285006617ec8b492a89ac302fc6e8809703d601a417782ad0cd6088c37e868d0d52358469b803f00f605cc6f28d85246e0f2c06b80e303be079c238846d036216cc1fb849e9ba303bc075926b247634226b0c2ef09661bf434686b5012e02fc6b09203247612dc2348d0908da34cc0448285008e37426b0c6fd0d1a1ad404b803f250611242238d611bd63a0491b83f701c611c26b0c097247612dc2348d6108da02241428dd188e60282567c069055a36ac6cb8d111b5207ac07784b30ba2088c9418449088e36bc2348da68d2323f413282ef017e0ab4429863d0c624b3c1d98363260e1a446cc8dab236e092c6d48d970ba209ec948469190a602fc13288fd259e4c1c04686310c7a0ecc1b1833305de019c98780970d22374491b80e308e200cc56791691b711a46429863105de02fc47e92cf07660ccc31e826506c64c1c033930f236e096404682ad03de487437f86910e1609a413d827d1ba209541258d531c06346c93084b301de49ec938530f811a0ab470f81ef243a1bfc348870b04d209ec1258e04a60f4c3c98893071c654c4603383b306660bbc15691b7076a0b147078e310966174411287a98e021a543d48604a61f366c983c2c507694b3e983826510a618f4318930f06c64b3c1dc530f86da0f2c1dc82c51ba94c2e1b683b8a60f23f49838e5d10a6099498392c125aa038c06d83bb05de02fc238803322d246dc12c86690c36133491d917d250e4c2c96d8e91096a0022985c259096600246ae53078796374296dc097236e11b46b184871d1937464298dd3017e095495d808d05de0ab491f827b1ba14aee0778d1691fb02fc95d930701de23f41e5930a91fb4b6c47e81ef05de179c034808f017e0ab41d98333243a1bfc348870b04fe09a2983c2ef11fa179c98392bb25b612bc04780bf055a49c40e5923f04f609f46e8824b1b6e49846a94dd18496374291fc1ef00d209a4384870b0d1a1a4438a86ff247e0b5a938c069055a034436086c50d1a1a5438a870124e24872986c31b24fb47b433148fda61a48946ea82ef017e099404784af25b64aec983930d261e23f491292a500d20ab491b83cb01ae038c1d9833303be066c93e92611aae0a141258df6a4fb023c93e8dbb01a21b0c36286910d2a1ba436a818d02ce155429085951c6d4c3e91280e701de03ac6918d5700da48ca47ed22511fa) (ReplayFast.packedGroup 6 0x23c079923f05ae36ec38c82770f6e07a4380822091531c6c92b8091266a499c6cb469184620a6a185d3350c7a18c4049921f061645a4348803106c609dc6cb8e3c86e70f246df413985ee02fc09c822fa66a0ed209cc2ed045e370409c8ae5072a0bdc55442e395ca0e8c54842d585aa0e3c1d18c5685ab2ebc1ca8b6e845f094490f81390c7a18c41b0822f05d22b9416a8a90845f18f43188361027208bc5b78c5705ab0e8c72a422f8c7a18c41b081391caa0e541c78bae82730bb454f40bf845e4d1411780bf02724d3a169c39916c504e660c863d0c62487c09c836116c60bdc1b98bbe8273487c1688c190c7a18c411b836716c604e417b8bbe8273487c1cc83bd1b46385c3a083370e3e04e2117c0bf183218f4318822f05c6487c99c82d31c7e22a416a8bbe915309e43668e29243e367471f93390cda19a41b683e316c64d2419c82311c210b4e99c82790d9a19b433482d3177e0db41b783e316c6305c57f82ff24c22b4c102934286f747b418d42d3a672487c60c863d0c620b4c16ac39906f62d8a169c2d505a609e4366921f115a22a46d18e2d266209ec13e8e171bfe357c0f78249035a09b46978d7f0e1a4cec0b987b70d5a01ea99cd21f183219b431e86310cd20f7c1b08bbf16c60dce1cc8e5485c736fc6de80bf045e37044578c1904f20dcc06b80e305c636dc13d82851b76353c13a82c7003e373405d867d1b9616443348af389ca186a171c0bf045e36f445782790462092468980ef15e636e46e08dbd055622b44548c1905c636ea1b9c2ab017e22b445788a9183209e41398dbb04f64ce46db8d13046203bc6dc82e383de09b4386870b0f6e1f243808717243a0e6416e422fa66a08bc6df92371b6908be99a8279244a4cb43488e3c817f09e431e8631045e489499a82e306e6487c185932d06c60ed49a280bf1c520a0411a8df8a68b4cd417b83b486e70b8c6df43098caa15d434142e3845e096e99a8690845f0b8c1178e3f04a20b8c72a422f86e60b8c6e0921f1b4609e43668e2d04b60c2439787cf0e3a09ec13e8d5f035a35fc086822f266f0c0418d437385c60c2439787cf0e3a09e4199830706e60c2c3668e2d0272385c72a9331846208dc6ff827b1c7d04e6199830b04f21b3471681390502357c9308ddea36b39bc2578e768d9b024c36641399caa024c13c8dff063609241218d2f1c7e04e46af827d1c5a2bce0f98274827303bc99d921f1b4606b46bf810d02e61a74992813886e70ccc1718dc106174cd41dc42e384f20dcc1718333060e0e8c1c78939126a315c1858dbb04ea00c40fc8db9067205ac6c8430b92720e3413c863d268a46d45a9830b0d9b09d4315c03122d10c2e9988df685c70dcc1c683090e5e1f3c3dc82790cda18f431886690d9a0e54185862b0126487c1b08b6f07be0b8c1398e2a8c5709e46dd9347012a18aa366c373071a09e449c86cd243e36ec9a3862b83d209d2185c30b06da315c8ee8c5486172ebc8ee8bac861318f4318830b071a0dcc1be8309060e0c049a3921f0d9a0e549a6862b04624cdc1b38b6e8c57487c049866d0c5618f4318836115e60cac08e8198a69b18f4318934d266e46d41b08af2a69b19b4315863d161a2dbc1b58328a68f09e43348dbb012a09d4139801f006a07cc0fc80d701c60a9415d82c708e236dc6dc8dbd1b9a371c14280690442023c2578d4f0e0a02ec3c984730ed611841f68dc30922186a1b9c25b06e64d1c9a6839526a236fc99c82310486344c6dc8dbd00ca03bc043d21d010e1bf29a8cdb704f636f49a7c2511b7d4d361c68baf269636dc13d8dbd04a218f4318823b06bd4d1e1b983a3071e315c9a3934b849636fa9a3c63d1b6e46d45a99331841233fa1b9c373071a4cc41d1838f18ae4d149a3866d0cd24d2412883e2a69309641eb926115a635641408df8a68f19b433483e124c235741408dfca68b19b4334933d040a0dbc6828b5326870c6c99fc7250e921f148b15331a43e0dcc1c6863d0c621b341ca9331040a4cfc118836716de4cdc5d6831b2683192c93e533fa43e19b431e86310cd24cfa998d21f0cda18f4318866926624cfe1b08b6f267b0bdc1ef53318c7a4cc41b591b516dd4cc690f86cd26622bcc5d6864b261a08245d153318c7a18c41bd46cd8c7a18c45d7836106f708fc1b3430b86f20dec18583070602096c117c259045e1b349988d131b7e4ce612782491b7a09ec6db46cd84f2370469786cd1abe03d497481a71bbd1b36140827d1bfe091471f422fa6723704049921f1b46377c0cc9261023a357c6bf80e902e64cec032807b0d521aac3e387c90dfa1b3490e8e170272357c140827d1bfe08bc71f4139812606b46bf8139033606520d6c09303594cee049803b007a357c6bf81ad823a06b40cb533984b24cd499883b51b7e4cde1b6836f15e54cc699a866d0cd6024c98c8195265a1a441da9331013207249228e3ca66b0b34999c2bf00114cc617b80bf8cda19a405f8d59059a4984997c69107cd4cb690f866d0c7a18c433482d100120b3434883b9076a0d8c1f39261046a2b4a995c30707460de2994c0f724214c9e0b98d7324c2352a992c6cd0f921aaa902cdbb0bce371a8c1c0fd24092b468c18d128b03128426184bd0992160490b80f31d423a5c2aa8dc88b03061c2c08dca95932b442be8ac8a62f)))) (q (q (ReplayFast.packedGroup 6 0x38dc33e85250b114f3633e83aca79703449e4c6c10f8e1aa403f53c78a3a15429e2c47308d94f0e224817300f94f0623984d6a77f05cc0b1403980ca00e403f53bd8c7615ac31884250a8a30045fa8555277714946d553b9817e48146e653b79aca35ac2aa93b58bce11929aec2b126b94ece06893b18d821f1c3548065275f0104223807ea75b11c471953aba4ca398a9d4cacf0ee54e9e13585f508c111761588375002600540c8845d04d94b4e03292d2a74b46dc74d53a38a4a0992970d2e11d2612ac74e53a18d8203429cfd23b1cdd4e76002807ea7374d8c1558e2ca73349e46dd939783de48a29cac44909b94e4e25684b11cde46dc7365391a7220adc15c8e16a723389c15a8e76a5574aac74d538f84f20b6a9c6ce2d1c6619f42aa8ce8a717174434c52a38ba24a8a9c2c5e727094e2633e83750bba30629c3c5e717f948a69148222a70b09a42fa8462a6af12bc2599356a6ab4d5406853838bce38b29c0c7cb0f671ecc313537f85da09ca9bec09d1117222c382537b83de0dd413c8266a6b34d64623c38f073230025b5cb6b188e0e8c5db53798c1600229b5c06526d54dde1ba83a6a6eb2b3c38c53738a6a39b29b8c5a31ce54dbe0328082a6db14842cb858ea6d700fc03d53699c7248547065367811a37529b2c06524e94d8e15882a71c7d48e60329238a6c3179c74d535f807600f46aa81ad1ae94d7615c8e38a6b708fc71552a3888e10ca909c06525461e4c38282210022001490952a380ca1ac436c92a2a41f12d49074ae195c208929accb9d072a2d729abcde7236e37921d5c67d07554d5636393538f561ce291cd2390d814d4625684b11b5646dc6d4534d9c7e0ce46ce5349857e0ee2923c01701a2491c34753478d92099c388c7930e214d0e6fc8e2924a702549295331a662373290ac1f324294ce6037853902d94cc61ba8e388e9b1edc3a653278576383a3adc73d0eb54c56048828d04e54a8697880d0a4ff1b0c068524986ea0344924818aa4d338a41ba8e3ea4cf02543de523f8fa20f0a90ac095051609d2900c18313a135be03280e91add46b60b98d7c9adf027403e8cdb959e1ae24a6c37504cd24e615f83b4926f02341334935a2d204740e448c7872a0ef2462c66d05460a84455c2bb04ed1cc63e58730832b19b404981950cd645a408e81c90132487c9938d9491531ddc39e86be91171e4c35e4889a48a36f23e8c3a10e851ef60fc82c304ed1e263c48971166604c450647898f1204bc09a8a568f13270409b894c8ef736c433e8db28e7f034490a807c8e5f007402781c9032d1b7627992008d471a8c3bf469ba37e166a348c7d10b031f2c3c443a58e7e1cba1d0c7bf0f790c2e36480d085c7370490f8da285ab3684169d21f1b7d04e63e5877a82670c0418e40bf817e04e4185813305a6377c34d82d31c7e06640ca9261006204740cd8d5f1afe02240758043013a1adc35a87c90f8e1c5c38482d504ee0a9416d42d59abe022471f8e2d054e09a40f781ed1c2e37fc1188e5485a7487c336866905a60b54171858107be0f8c930824b05450b5634d866d0c7a18c41b383610456499c118836d053622aa169c69b0cda18f431883bb11560b4c1b383610456499c348413386163704444813305a70eec16a82d3183104ce05f830b1b82222417181391b7a0aac33686690b020f7c0998dbb24f222a414d8db9049207bc689826901de1c248d682d6826719a4336813906163704444858107c60f7c1b781331b7a0aac05f825905860b1c6dc8dcd00d224d41d2893716a627ac5d7830107420ce41be92a10e5e37243e7917d0dba372c25a921701de05da1d2c2ab07460e9433e888b1b964a848be8dc8911304cc06b81391b7a0c2c6e082ab017e18f43188333045636e41af806906da0dac4448259058e36d46e68dbd0556079c49a88c718ae0e9433e8dcb22fa372446292a0926b37343348c190cfa4a246e548c7872a2d4c4f58d0506020df439787cf0e3a1ee418e8193026a336c2a38cc291572a7c5728395155122260348dbb24f207bc93f921c82670c2c09c80bf111204cc6dc48899b821a6c336866924ce22a44448a9f15ca0e54554836d07bd222633688889153370433682e311130a6c1188dbe8b030b545df42e385c62a7a099c0bf02721a6c185866d0cd2087409983bb07be0f8c1b685808d3719b404a8091053e215a2c0c069027236f41858dc1055602fc454869b11122ebc4458b9b1b2e1bf43e3871505ae039c07980e51b9216048be8dcd0cfa372a34dc8a902720c2c6e080bf0cda0e8c19c8ae5126a1a6a454c1390616370405f866d153e22ac5b183390d3736440b5803104ee092c14d41339b7201a409c8dbd0616370415580bf0cda36d44548c1917fa2a7c45788ad177e0e645b18d971b7e1c14380836b0f261edc57f898b0d361c341358dbb04ee00d40f481f3054603dc0ef81b1016a35bc2378bdd026604ac6e38455002d22a66da830b115236e409c8dbd1b8202fc46380e701de077c9738d12918f0b5419982ab118e0e5449c91b11b2f01a46cb48c780d2231c16b87190f6e1c046cbd21d0442488c6dd48a99b72370431e86311b220d9c19c82d516c50c2e09c80090e5a04e405f830b1b7a22a46dc82a900d21c6c92b809100124cd41dd9315241649a41dc80e50666130c25e8dc71b92) (q (ReplayFast.packedGroup 6 0x506e70f81ef0566022c1ba931fa63e099aa0cc065012a1ef413b8e1f004e00d40f482b7245210f447f54138aaa3a5c07880231d3a483c0e7808b00ca132c21281851c660acc06886c50f6e1c045f793d507720ccc9c48e1f068e39729c4c06524392fbe2aa870da7123a720c2c0e101ba008c2aa8e9d241e073c04580650f7a09dc70f803103d20adc06886c50f6e1c04110833302d60ee49ed83391cdd008e045806500462fbc0c28097236e130ca0184711d2238dc1fb8e850082111ca098ea1247635a407493ad054a0b041658e511c4a09f40f7826700fe2b3c38653ad812e130c9d654138116019407884a50c160a941668e75039a4f2a0c2c60f17de3a6c04580651d4203c42518185054a0b0416682c71ca239d471b81cd04fe4ab20c2c1850c15501e251806507de501aa07c065280f1124219418597de3a6c75080dd01b2131c74883ef0892506473a81851c6e501ca079284a80f0ed42248bef1d3603c4011808b00ca501c1538e510792398aa03c4a3282506161dc8333076a3a84078808b00ca1ef413b8e2503d207cc705803f00fe1aa43e3868b002e0614a03541997de131c748844901b2037425180f10046022c03281cd281638dc158941381a21b0436187c70f921dbc38584d908e6115c23a847904d63a146b492f384f24bcaa05c0650f7a09dc71281f3056a4f247054bef8c1e2fba9dec0ef01d235629d9c555039e022c03293e9261e38bc074803b0962504a926c27f04cd2fbe5f782cd054a038c06d8555249a4f547378e7308da11c423983e927f149365f782cb05820a9407180db0aaa073c011808b00ca49349de91b708da11c423983e907ee502c7278e8d1d0203bc25893b2a827111c9e5540b839e022c03280f1094e4fe40688e7b0d82112c8f45409888e4b4a9dec0651d2e392c70f80f1094e07bc06886c10d861f1c3e487150e160b6c98fc5ef04d949365f782c701be15540e7931e97df50043058023249a502c2aa81cf011619ac31886690c76128426384c31d1239bca048e97077215149ed93bd01e20ccc08885250ae209945f782a70b7250369228e4aa81715540e7860b0116037425084c31cde3a5c71983b501e21ef41398e1f24be0ba4725524da8024932a02c097275b11c4014940aa647025413b802728094936a06924d0562504c2aa81cf0046022c03293db1d2e044407884a701a21b0436187c70f921aa43b786e90e16062c3058e9701e2037406c84c71d1211249ce93ad04cd49362aa81cf011649349918097098600a423854138aaa008c336806f282612f43099405281638cc725941701ca02446b2829f04fa20f2a0bc1051bcd502e04b940b08d95016336809504e609dc07281f32809504e037802326460ac4a06860b0116155474b80f1039e019425380d10d8a1edc3aa86c30f921c2c37486c10f8e1dbc354806f01ba03642638e8908924e7413393ad0316042c00993fb88624fde290816ca73b01949ce53ad833619ac13c93ad016e02f402d8496a75b3a5c253866b0936359404d8be10ae2135a991c555039e022c9269403263f4c3c9fb93faa49b3a5c25393f52645008e0c38189249a008c06f82cd263e39d2011c0231cea37bc91b8e6280470dd498f8e37004e008c13b524d8306061c0458065275a49342669413054a0b0416682c7273e38b49c98e3f01d200ec13e92a10139505601480e4a80312f4305524da75a022c3359401012e130c236847108e60fa41fb849f0132504c15282cd273e49349ea5413a81a5002a08c27b0e3550069d685551cde0b346f392371cb94eb62aa83752802009c011802901be038413b93aca81f4c7473154079d42022c25194071c6e4bee15792faa80f3a84251808b012a09cc92f82e91ca14c7e045866d06ea38dc04a87bd058e09cca0182771c4a3a6c0f481f3056a382c01f931f1d4212f4a03531f80ca03c425180d10d86182c3e484c70d1e4c7c748540d8986182aa04ce6f059a5022917d22f01a1502e27480e4a8134c7472e54018aaa0dd4a0093d3058e500c991540781ca184ca02c0fb0545500e04a82c704ee00d42618470a6474c8c744540186ea15540c181870116019425893fb27ee133408284bd27fe38cc9f4809708da03a401d80e508e6027c15292a0a7ef12c42aa808b0cd64fd404b84c308da11c4239803507d20fdc24f93f701ee4fe407282c71c694fd60328e331d2e02543de82c701e24fd29fdd3fb1baa4ffe25e93fd858e182a9fdc5550cd6379c04b84c308da11c4239803507d20fdc24f809927ee4fe49f482c704ed4fe6045924d81e2112492653f7854a0aac072827701f238a29fac2770892387c0f982b51c0a4f26068803f27914fce30c8e4aa7e33a942928db2a7df18ec31884250a8a38b46cd8e371c72149433e8cc8a7db35a491d8ea0a7d735ac91d8ea2a73f39d47398d5f0aaa4e7a9f4ce371aae38d42aa923b1c654f966d993e51ced4f9e33e85db19d94f9608893e386ea06429f0cda31b5611749da53dfa4ca38aa9b0c67d26c11b2e36580d0a7bb0dd49d3c5e708ba4e9a9edcdb10aaa36aa9ecd3d905620acc3058e76a7b3499c716860b26b94f5e3db8692a7a34d749e853d59cda39d48db85551cdd4f4e98785551c6d4f4671682b31ced4f3e23893b107ee39a23bdd279279e30040c881110ef54f3e99883751b36) (ReplayFast.packedGroup 6 0x28c0c2818911761824159806501a21b143db87550d821f1c3b782bd18124ec48db873917eb025c0328bf4a60f112404b8065260d4ec673992651cc14cce06886c10f8e1dbc36287b70eaa025c5fac44909ba13642b6847308620fa423748bb839e022c1ba9333057a2fd499982bd04b222ec33e9203247619b414f8aa3046a08fc5698e3ca66708ec9d89202a3cb19a48f25307a81e10dc1f4856d25474f0423748bba41e0ac403280d10d821f1c35a86691ca6479404b93eb1d4622e613e84b707534f149f94189814606140118189075222e407780e901e24e7c15f88ba9173008c0c280a303120ea404b80e308e20fdc1f482a5241e073c045806501a21b143db87552666008c304806527aa385c9518e68875309641c682e5059d06260c283a9031203bc07480f1273e22ec2dbcc09248a37aa0c4c0a300460ea40c291b7031216dc907808b039e1824159806501a21b143db87012716002470b45b7801239b20c4c023241e022c0e780a307521824159806501a21b143db87010eaa1b043e3876f030a46dc60488b9031216da96cc5d11c2e49146e945b78116073c159806501a216dc3644189a36e062473ece6d076a0f2472d48b991723a322dbc5b70e711b2670b8e7d076916de36487930f5a0acc2db4c1586660ee2604c097260d22e615980651c4639cc0f785d107720ccc11347399cda49146f243a9804606148db80a3039e022c1ba82b125b219f460a93b1075203c460443a98cfa19a49d8861b241e019406886c10d8e1f1c3d5876f0e720ea41dd88b8a76312dca0248b98cfa22e404b866b276211b423880e5280a4ece1fb80f9093d4ec633e91b7182a483c06c84b7276617449d88e22a767094472d53b18ba2112426e859703ce374a96cd2d901d203c49f552d99c4e07bc15891b7012e483c03280d10d821b0c3e387c90d521c2c13392d91ca64ebc13e83f71ad6122c2375307896e041ca0a8470831301942248188a5b309447334189812e15f42b8843109ae0fa4239846e8147008c051818924ce38b44298e77a48a37520c4c023014618240c28097241e073c04581891cee038c15282c5057611c49ea8e171c7e0fdc2e880ef281239a273bc1890046028c3048185282639dc9c882ad056e0ed47088e7d8792385273bc09704ee00d4237847308e212dc1398279236e483c0e7808b00ca19a406886c10f8e1ad473e4c099c461744746460985de39da0c4c0a3030a46dc011920f039e022c0328e391c1e38b415b860928264b640c44609804638e470782b727a6061404b80e308da11c423983e907ee4fe49d941898daa0ee419992731b364c7471540a3830a025c011920f039e022c032818901c60a9423883f70146499c15e93d31c5e38a4020844701de4f2a051c185012e06240718471006a0a9406f8609057609d40518bf581de03c445dd3bd2476393a051c279004618c40c291b7012e11c41fb803308da483c0e7808b00ca18ec06886c10d8e1f1c3d586a90e724ebc33e9203099a48ec05183ad06661394604856d17ea05ac2a240a38116019406886c10f8e1ad404b846d08e6060c05193071aaa174445d53af80ca3a4c9d78e868c13061404b818901c611c41f4846d08e60a9401193d31c724fe430480e927d106260c28023241e073c04580652826062493393d326ba0344a0e8469276238baa0ec669283708ec30d54178bda1362a09c09701ce03bc07480f127d209dc01380e5096e393c98a8d668313008c1c69391030a46dc04b920f039e022c032866901a21b043e386b503121824139827704f200d4238846f096e11cc73ec61b262a39f49f9c03b014139f66b38d551ac61124386c5d125a5182633e8023241e022c0e7838d2722019406886c90f261eb49e98e0f0b6f17443044189812e022c71c827304ee09e401a81f308de383423985b7007e02846b541858aaa0614a108555031238cc011870c97df14840b84189830a0a9406b80df01b6008c2aa8e9d241e073c0458065058a1ef415d8e6f1c3e392c33e80ef01a21b0c36387c90f561ba439c8189075a0ea4199833907764f6c6f381df02d6066c085818a8313008c907808b039e061415280650aaa0aec72580ef01a21b0c3e4868f01b61ef470f8e9d058a39bc33e80e301be2fbc0c488bb11fe460473e8041088210f429083e9002e087c29e826527b522ee06886c90f261eb4304418597de008c2aa8e9d241e073c0458065030a38cc15993f3117639bca0680d10d861b143e487b70e161c04a0f941aa81b03bca068de6917738cc1ba867d117622e4a0b80e4a7e7008c2aa8e9d030a38cc1598bef241e073c04580652826034407793f2a8330f5c72e54138046155474e81851c660acc5f786c50f6e1c049578e6f07720ccc9c4941f1c3d4abe36387ab0e72036474e82b3039e0dd433e83a907764abc6f341858046155474e920f039e022ca0981852831504e07780e91c964c546b24bef80461554a09941d1c662fbca10d3351cdd5076907808b039e3a5c0788065054a034436487930f5a3a7416282bb1cde392c33e86070bde4ab2a09c5551d2e03c40118e9d241e073c04580652826506471982b301a21b0c36287c90f6e1c2c380941b00e25074737941f90a649146f3541d9d3a19a41ba867d117603946f381030c35506e1598e1f283639bc1dc83332711))) (q (ReplayFast.packedGroup 6 0x1ba436087c70ede0dd4011845d28124bd42c885a32827169c6f553959c360ac404581cd00ca034436087c70ede008ca0982bd04d63a7426494010b223a5c2cb939484d7386c158808b039a019406886c50f6e1d5436187c90e161ba436087c70ede1aa41ba802308ba4fac22492cb086211cc22b84790a4200e4457826b0b2a09e406c84c9017635aaa09c02328261ce474e54139c360ac404581cd00ca034436287b70eaa1b0c3e4870b0dd21b043e3876f06ea008c22e940925ea4fac2c882c126d950260328449259610c422b852104da16540f784c91c4d4fae97a85910c164db62d18ea2a5eb12ec2648ea2a5970194224843126da135a70dc1cd0046022c9658453012e46dc260846d08e211cc01a83f71c364eb4a01827704ea0aec13c93eb241a391c73d84a900824b6c97a9414a7d746dc25984a51d0e4fac9d7804119b602829d6c453261e129471a917d1ba9386e26085950a42025c23883f707d200a401a91b7071a01949d687bd280609dc9c882bb01a21b0436287c70f6e1aa43aa93af1c36507c70e4e1b80ca10c421c84470ba2386a9d6c4c10b22165c04b847107ee0fa4236847308a601949878e2f2826111c3a887550f8e1edc3b786c509ae034471a82a5275a4d72965c02325a64b2c70192e0a5974b2c15c81cd0046022c03280d10d821b143e387b70ede1d54a0492671c6650947018e30a84b499c03283ef282612ec71a844909ba4db4218541380ca16542c88521086211245fa5409a5960ae40e6802327da0604a048023039a022ca0994239c063872a09c2b900ca0344a0980df01c6165429a941ea8434e3c13a541f812a1b143db87010d821f1c38a82b900ca391ca0a827904ea00c40f4822106660ce40b58da8a82b0ae416d5413812a09cc13c8e030d821f1c38a82b905b6391aa04c0950572022c0e6806501a21b143db87010eaa1094a048e1f11fe088c11281e9002a0ccc19c8277087236ac06f8beea813022c03280d10d8a1edc3aa83ef030a481c07185950b2214842188449280b168c7115207812a1b0c3e4868f0d821f1c37b86a901160194139827704f2007c01881e903e637d401f8017041601fc0878319088e35d49038e1a830b0fbc04a806501a21b143db87550ba210e4290859501c609dc0f4922883030254045806501a2008c15d921508aa09cc13b827903d2060470181851d11380e2628d538a6a16520c2c6c30f921a3c36087c70d6a022c0328e031ac600fc0c241818116019406886c30f921a3c36087c70d6a354c01f8e851c3e35541f781809d0b01947424d538d861f2434786c10f8e1ad404580651c0a354c1f7803b0303060404e53ed8572022c0e6806501a21b143db87551c66383ca028e31153a13149f68d9aa80b01941f785d10872501c2908e3509761652965c02325a63a7496584a324694fe68be8df2a59738e404a87bd1c4e0e349c881cd0116019406886c10d8a1f1c3db86a90eaa4b2c7498a9d098a36cc9f6c59502220ce49f4c52104c94b2e1f792cb089248d29eec4bb278b168c2c852cb812a0194218807f0a4200ec01f85951ad6383407192caa6d31b143db87011c7202543de8e27071a4e440329369057607ac13b8221004e00c4199833902d636ca969c4c925a64f06165860aa5a713242ca8739262a4b4c29a93aaa7630ce490953aba73e3a2471884a327fe3a329cfc4ab094a38cc9ff8e96a62b0aac15a8e10a5a713240e6808b00ca034436287b70eaa4b4c98a93fd1c614c5626485950a4207340458a9d27fa383c0518d9aa5a713242ca85210b22019442e83ef0862112430582c717eb168c71a485d9c664ffc9fa473989920626160860a8147044419c82648047008c0518189236e3a4439c8bf5114e39d445c885d250922e675288b9056612cc045806503de3a162e89228914f2fd404581cd06ea229a5fac0e901e24fb2453cea5056646dc74884b3012e019406886c10f8e1ad44538e5123ca3a8491d84b7075235a2453d1b717ea3a9474884b30566019406886c50f6e1d54380823b1d4a0acc74884b300ca38940f785d1044e229c21b8333067214840b88db08e73008c0518ea5031246dc74884b3012e022c71b87bd1c4a0adc2e892d30e7239d40e68e84a5a7028c71b818901de504c15d8e509d0b2fd48db92d31d212fd68db8e91088e112474284691d410626051818901de394407886191d4122ee2e88c1288ab0aec98a418981463a6c0c484551ce922e671293ab10a5115601180a308aa002239cc065012a1ef416292251c4a09dc1dc83b504f20adc0f483330776088437e87c70e2a0b5c7288455a48a37ba0c4c02301463a94257808b00ca073415c80d10d861f24374870b0eca062493393dd1c6d062601180a31d4a12bc04581cd00ca0ae406886c30f921c2c71281891c6e179c1ba81ef04d9062605180231d4a12bc04581cd00ca0ae406881891ca2025415c92ad04f209d40f982871c15062604a86c30f921a3c36087c70d6a028c045806505764c5413982771ad209e40f4803b030b4fcc04e84550303060400b40a380460614051818911761ce407480f1273e0b242db88528e73028c0118185031222ec30482b3012e483c0e7808b00ca034436086c50f8e1edc35a876f0eaa1ce44298e3f27aa2fd473988b9273d0ea613e83a88e73008c907808b039e) (q (ReplayFast.packedGroup 6 0x12ec73b4181a3ca1c240118181282d4c5e30482cd076a19b4334917d265d47960c0937127824c5c42991e4a62f09ac0c080230b2a1c249b893c10c1212a4933852101160af48f283b9248a0ccc1aa92630a6a38c46d482b3262d4dc6011818126e2479400485950c7a18c415f83b507720f2429c8362a80b03449498162a6e306049ef91e58e12008c0c0859504d64dca384d1e50e1209ac011937100124b7a9b8d1e5004606042c8826b26e24f7e166860aa74f034436086c50f8e1edc3548755274e10c296fce7322fa377a8f2c709004606042c885970b2a148413591e525b3112425280650c160b34364843107d20fbc9058e6e8e1308ec384526382f64a346ef8bf586aa0ee25f0d26717ea1642384c26b00462f843848e7d1bce377c2dbc2bf0b6d39f68be92451ce51c26135818103121824259808b17c239f40328023182a1d543db86c501a205fc0c387510f8e1ad40bd866d0cd6114ca1d92df013200ec04f84570e12289c8be81c4982b12cc21285950a4216440328c1507d20fbc90588ff284e10da905c09708e139f615282b3056e4e441da8e0f1c460f2404a81071cef482c0724c1589661654290859100ca10e42e8940497c309ac0c081890c124b6403281810046165429085910b2e09ac0c48609089212cc21b86c98ea21f1c3b784dc830309ac01184c509920604736800901c609ac01184c51cfa06061358023099212ec0c08e730012038c13580230976060473983b5079239820c0c023099212ec334861b047609ac01181810982038c5f086c91cde0ed41e48e5c8d93008c264826b0c12038c2f38c130ba21b225f0c26b0046132430481810566130425080e3011601940c380d10d8a1edc3aa87010d9207bc2e89407044e305473741818046132425d86690302186a5edc2ad056e38420c0c26b0302499c9ef8e2c830309ac01184c90c12130425d80e301ba06045f08bdb24c6115473b8e2ca4c709ac6af92451aa12f6e335809908f2126c5ed4be19c6639bc931827297b72f745f085f917b5060613580230942038c04581870306510470d818108aa38b41da83c91c55060613580230992182426084a11aae06046aa544184d6008c2648609098212847198e1f03030adc0c04e1b80760fbc23c809f0d721adc3db87c90eaa1dc4965426b804618f4318838d04d6039c07780e901e250ac96f8375287a024470d9413287e4b6ca20917d1bce37946e98a9d03120d9c6ca8df328870ce42f38b62a883504c1c6856b0c7a18c474b92ef285a388c1b3833903122d8c2f38ea2a82712ec2628e8c9c37008c13580e901e250f404880ef28564b7c1ba80e71c361644a1f943b2476504aa1fc071057a039270dc0230982386aa1ecd6722fa3542a1dc189287645f46f38df31ba6179c45d543b9d2e3a8c2f38708a85737648be8e4ea5bf3a048be8dd508aa3542740cd6708aa38d270dc26b01e203a4077802309764bd474b8e4f1ace115471a83750bce08ec384c8bb1c4509ae0118e1b05620dd41358453236e1304a158e810e124b7ca1cc4a928674f049064709812e008c260847107ee46dc73d808b1c3a4b7c0f7804100ca112c03f86a90f8e1c2498f52358bde099a740d42b004609ac2608e1b0966129491a93c10dfb025c260847107ee0fa401980290b2211b427282b1011601947118e8103de0104223807f0d521f1c34586fd002e4874088833302d636ba91ad235004550ae011826b098216442cb85950a42025c23883f707d211b423991b71c360ac40e6808b00ca034436086c50f8e1edc35a876f0eaa50ac73d80412866508ca1a8e47286e4b6c13e80a0a86f112c26b5435812e11c41fb802908da0af460480e501f2461aa19c26b012e008c260847107ee46dc2c8846d08e60fa42ca85211c360ac404581cd00ca034436087c70ede1b143db8755285650c605185391b5150ae03292cb0862111c2d18e8084d7008c13584a10b2a2ecca15942f8a6a3a22a15c02304d62ecc25194298942505e2ca853525bf3a348be8de4976712842c884ab094a505a135ce1b05620734011808b00ca034436187c90dd21c2c3b2826b17664b7c8c9ce031d112ece1358e1b0562008c9ce85950a4250549e094231766028c7448a9d1b552ece011939d0b22165c2ca85211c360ac404581cd00ca034436287b70e021b0c3e4870b0d821f1c3b78375071a15ac3368669284607bc1368457014650aca149193285a45f427283e317c22ecc1cc921ca85b4bbc6d75429858250a2a15ce93153a36ca051c1cd0116028aa14d39d0c1650567018e92a73b13142648e9284d7386c158808b039a019406886c50f6e1d5436187c90eca1c2c3748375004609ac96f939d0b2a16442909427282a10c2a13c449282f168c74b54158e16022c00a85dd04d94e7670d82b10116073403280d10d861f24374870b0eca09ac96f86c10f8e1dbc3548375004612ec74b8449273a505c136540980ca4e9e003807ea72f23fc9cb52df86ea0ac40e6808b274d09ae01192df04d63a749cac4c9278109ae70d82b10116073403280d10d8a1edc3aa86c30f921c2c374802308ba09ac07182cb0b2a1644290843108924db296fd3951c360ac404581cd00ca034436187c90e160dd4a048e1f1c9607bc96f8266a813386c158808b039a019406886c50f6e1d5436187c90e16) (ReplayFast.packedGroup 6 0x4e4401194511cce174447c8bfb19d20dd433e944f1c6d399e36187c90e16008c045936906ea07bc91a8bfc8def073436480230116019406e80e30c224e4406886c10f8e1ad435486f71cce4dfc25c8ea11d4619f460083751c6a3a0490a827704e600ec704801f006207a413c936b0416027418c812f033605346c54e67839a022c03280d10d8e1eac3c780231cce389471392238cfa1624674842d18f9399e0e6808b00ca034436287b70e02038c06e80231cce17445fd8ce906ea0e8c33e8e372446089a733c1cd0116019406880231d4a3a8c9b484b7255e1c361ba87098bc62ff2364ce670e1a385c38492cb0b2a16440c485210b2e4dcc22486c91aa94b2e011808b098a13242608e6d0c1239bc2e883ef280e4cbc3a992a38f921d92386c70d1ccf128425284a909460624906470d8e121c342ca8189272214d47334e87812a0aec0724e678b2a14840c4808b039a019406886c50f6e1d546aa94311c39358e04b846c9aab019422492a28e1b073438480230116019426284c909824e4406886c10d861b143e387c90f6e1dbc3b287550e1a387470f8e2707de3554965470d8116073403280d10d861f243b2870b0d821f1c35a84c1098a038c06e80230e1a11249ce8e8926e2118c22f85e7000e358a386c08b039a019406886c30f921d9438586c10f8e1aa426484c509820384011870d1d124dc4a04845e8e1b022c0e6806501a21b143db87550d861f2437480230e1a0dd40c88bfb0216004c08885d108624fdc6d9470d8116073403280d10e1a4da2384c023011601943848e8727ce399c73a8e6d039e01cc8db8e6f03124e4430480d10d861f243b292cd265d4f9e25384a32555399e7438709004606249c89451236e022c0e6806501a21b0c3e487650046399c9f3944506ea3004a1e81cd0116008c36187c90dd20dd40c8810b00e64f94a24c53d02d9511636387ab0f1e1b0c3e48765039a008c045944b26d14f9e03992cc9ccf46dc36187c90eca1ba40e68023011651149f383751802063c0cd8e67287b4ed4a264e679be650f473353e7a36e1b0c3e487650046022c9b4944927cd50f6081943ca8a33a44749867d180224241ba8e31289f0aec9c2544780ca034436087c70d5201fc0029228a70b025413982f301c94dee08181e09d0f1c24011808b00ca037407184a11d0e39d473681cf236e131c73793910c12034436086c30f8e1f2435a870b0eca4cbc003801526f64e14716537b88aa09cc6af827908f20282997d3b508be38b423c84551abd3a1e25087090046022c03281cd26f64e4406886c30d8e1f243d587650f1e4dfc8db94471d0e4cbca258375276a3004a26c67d1d35512e266866b27ce19f42c384d308be3284987845509354f9e74d8e3708be115423c8d68a65f1c24032802326f6128404581cd27220344743937f0d861f2437486c70f561e3c8db93e701c20fa4009819106ea4cbc290843ea65f073425080e301c2037405185891b6238dc13b853d265d3a1e36187c90e161ba40e6808b241a4da422e8e86a7cf389470f93e71c4d511e8db86c30f921d9401194451d0e511ca24c67d18f9511e0e684a101c60374011808b288d3a1e36187c90eca1ba40e684a101b20374011808b241a4da422f837508e611d423c818f1d0e35ac0cd805b0171511ea058e9b276a38da2c4c67d0b11511636087c70d525022a1ec3d703bd4dfe07180dd00463a44749867d18020dd49bf8e30a6f7073425080e301ba022c26184c71d12387415a80d10d821b0c3e387c90d6a1ba4385876526e2117c003845d1ac738c422a82731ac609e40505371856a036406e808b08e611d423c8e7b1ac6115402d8e3126f602ea384c0230116019425284490e1206249c893711cea385c30481cf0ba2034467486c10d8a1f1c3db876f0eaa13742ba92a2a6e31c240c4939108921294011808b02f601940e680d10d861b1436387c90f6e1eac37487550f1e4a8c2909371020650f404b8471005200cc07282bb02da1deaa1ec6c50f6e1d5436187c90eca10942528023011650f4a07944511fe174422f8d55a76a11e470784551aa95116011844926d251061ba8bc8a87b0fbc2178e9b1d3a50ee33e8ce8a6e3129422481890d8a1edc3aa86c10f8e1dbc6f99371012e11b4a0bc47309b14dc62529371281e17446e9537187de379a951c425086210dc1f483ef241623fc74e470988921294011808b00ca1c2473a8e17039e184430493910ba2034467486c10d8a1f1c3db876f0eaa13742ba8436a3cb357c22a8e2c8e1311242528425099a022c03281cd0c224e4426580d10d821b0c3e387c90ede1ba49b88521282e1c2407080dd02da4794019859725451c2607080230e11505e04581cd00ca034436387ab0f1e1b0c3e486e901c60374011817b0ef64fc4a0582770a4a07a47428d98a6e31b143db87550d861f2437486c10f8e1dbc0e680d901ba1124252802301160194218843707d2004c2378191031a11cc1ba819b09ae4da42cb85d103c2374a997c03102d9479606c80e10c7a18c40b881e707ae0d7a0c0c0650d861b143e487b70dd21d540c0843090bb0384384c16d039a038c06e808b0062042c13b819104d70dd46ea4181839a008c045801307de06441ba885c8047008c135818101ce03bc07480f125be50aca1e82bf248a0ed40488deb0792))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c3a884310a4214940b68d9c9cfb038c06e83b507761174139827900ca034436287b70e02485c07183b90666037495f8e1088bb01947148e0f055217ea135c4c901c603742248023011609ac73a940b288238da135c4c301c60374224817d0116019422e826b04ee07cc42e8e171c7e37fc15493c890bb13340be80230116019498a93f501a20fbc36187c90eca11942f6845e88bb130c06c80dd089205f4045806526c6034436087c70ede137426c8e8708e639bc71f847908ea4ab46af92f31cd109ae26180d902fa008c04580651c5238b415580d10d821b0c0c087c70f92148429286a90e2a1ba46cd807f05b6217401d803d04f2355c9088d7682fb008c22e807124ce0af40be84a104d6464c305920f246a18242578e7d020e039448585ff120148d69078023285211da8c9c26b09420af421284ab096239f4604861325c139f67508e97286a1642135c4a1094a12a4251943282fb117415e817d04d6073493192451cfa4aba135c17d08ba0af49338071004609ac8c99245246a182c1778dd51bd6041c60480e5120249962f38de6a46b37ac25c8de4a32709ac0be845d057a499c03880231992182c9329193264e48d2932ce730c12041c60493a501c948d671c8e2d1c6a19f4083890b01c93326a0986010e1a22e45f08ae108ed2f8673984b91cd92b861ba867d180122e63008ea309723a4a386ce35097238c2300c4bd098e3a32135c17d08ba0af49338023011609ac1dc926506660d543868ae105de48d40888601117216545f0852105660992386c26b08ba0af41dc8355066649140be92670046022c032870d05de48d430088b90976130471a8e9705663322300c4250c6218ec2b585450c0148d6135845d057a0ee41aa817d24ce008c04580651b5e366c60482b31b563326068937325461b0a300c08b022214946628cc90c020992386c425011619ac31886690c76132425e8e610b72151471a8daf26da04442928cc504c60992135c17d08ba0af4933802301160194135860b27a2034436187c90eca48d438693e3114e1644a1a92cd284e4dcc9f5470d8116019422e9267057a05f4135860b27a2034403880230e1a4c9e1ba8c01113e19f407281071d4509ae0be845d24ce022c032826b1cc24f4406893271ce612ec73a53278d861f243b2817d1cc21174933802301164c9c45384bb09824bd49b98e969cc3132425e8ea084d705f422e82bd24ce008c045806504d64f4406886c30f921d9473092359c5a39cc3048c0926e639ba730c08b00ca034436187c90e161ba4011870d06ea2ff40c8801124691c360be845d057a499c01193691c6a19f46048ced0bb638ca135c4c3097a3a5c739870d1c6905f622e82bd00e2008c0458e6104d607340e59263248a040c9578da301ca16542a18091012e227c7368d5f1cde05f470d426b84d64e0c22e426b9cc211749e7826b2782464c73a8e031cd94e963648e6ea327499c01184770b2a1644a0a9435270e0dd45fe85e723254e1e29a8e3088ef3a4471b8ea5236e0dd49c38e9a84d7022c0328e6108ba0af49e793d901a21b0c3e4876524ce008c9d2826b08ed4f3e730845d24ce008c045806508924f3c30893d101a21b0c3e4876527c638b43048e7526e61644a1a8e6ea7c71b143db87550d861f243b286e908ba499c011808b00ca229c2ca85910a4250d421892cd00264f8a453c02301163a9471b88a726e63a6a9e7ce6108ba499c011808b00ca4e949e880d10d861f243b2826b1c5a18249b98e6f012e4f3a135ce6108ba0af49338071004605ec135810301ca227c485867d266109ae22e9267004637cc33e826b1801237623c88dca74b117415e860b1cc311747309383a48a49946ee537f898e396a9b9c3ef27694dc6218801307de059c6d548b9917238da9b6cc0117ee15d45f644779c5a39b430491b71cde179c23b8462a6c30dd45fe8c010bf22fea997c191000601fa993d2671c6e1304966c6c50f6e1d5436087c70ede499ca128e329cc33984266941d08b9398622e92670046132426184c7255e3984965ce6d1c621c3474452af839a073c73a4e618116019495780d11cc24b2c1588e54a59711749338e611c554abe73084490992117493386c10f8e1dbc26e8e63098611247158e551d0f008c0c083750aea3002730c23708b92b863098e6088bb4d1422e48f995c2034237bc2af24391b2604a938312011176364845d0c3239ca22ec6c90046117425086f70b2a062447c8535188312842c885a31d1923e6250859109664db237bc4a10dee483c75284b3095e4e94a2846f78942062222ec1cd0d92022c032845d0dee06249c880d10d8a1edc3aa88f9182a508c22e86c90dee0734045806503124e4406886c50f6e1d5447c8c150b221654290856b0146168ca1648f9a6da164237bc02301ba038c25d84c125ea504c7118e970ba2339c5fd8ce90bce0e549f68c4105e209ca22ec6c900461bdc0c4845d1c4a388c713867d020e3004484890b01ca0dd4993445d839a022c03286c90dee06249c880d10d8e1eac3c7802311f210948db845d1d0e0dd45fe936118013a1e03992af1d4238dc0838e86a55f01cc0e680231ccf1624290844088bb0734045806501a21b0c3e487650e161ba40118ea326d24834083837503de117422f889f031e099c239809b033609e405e8d6a91f3) (ReplayFast.packedGroup 6 0x1c2406f80e304d6507c9568279087a00d413a45e98bf217a45fe426b9d2609ac220490b8f46045c01c817d00460b3c71c930f1c623324229807327da11dc33e890b01ca04146ea4709812a1c240c047a380721dd40458065022e4e4406886c50f6e1c0436187c90e161ba436087c70d5206040be842524061e8c5db83751c2e4e2c3044bb78046022c5fe8c01113e06440c78bfb0022043c0cd85f904ce363c9d7827904fa017c6b5885d81f602da3d1c117272200e43ba8181011601943d18e171c5a182404a85d124521ece0f4827504f24ab23d1c02302fa00e408b92030eea022c032939101a21b1c3d5878f0d8a1edc3aa87a31c4e383c3d98c15244638923d9c0e3096e481c1f78e1e8f47008c01c81170eea022c032939101a21b143db87010d821f1c38a81810f46025495682dd04f24d6413a833303d208823d1c4251c724bf42e88bfb074633a2384c2770e1209ca3bac1cd25be4aba08bc7750c1e05f49b181810072008c336863d0c6219a47118e7303de07341ba811704f63824125835f07be4d645db47758c1e060401c8e231c6a39cc15a8095058e09dc13981cd0e1307a413c8116830305f40c08009030200e40be8e4f097a4f7a0c0c03902fa393c04580651c7e07343848e530572034436387ab0f1e060472384b900e638fc72981cd0046354c7338e50830305f471f81cd011601943848e530572034436287b70eaa1b0c3e487650072393c011818124ce38a43ba93dd114d06067298e4f030212ec60a470982fa00e472784bd278200e40be8e4f097a38fc0e680230116019498a80d10d861f2437487a3256a4ff471492690e111e8e0be8e3f039a00e4727802301164ffc714926910ba06440c784470216043c0cd8e431af2017c28e814e8073008c31e86310072128425284a909464f9c906943927be1ecc8db8a9d1cde387c3d192d28f6712a425284a3241a4f9c25080231cda3a2404b847128064eb41fb83751cf6112c5e447a386ce36ac356c37506722d7201cc4cd02fa19a401c861a8bd30e5416e426b8a4214f40518db2822f022c03280d10d8a1edc3808023242e311c11040398072045c16683b904d64f041a3937e84d705f408c93df059a0ee4199808b00ca13242638e1d1d220aa40e7925f01a24b3c71841199c8e131c9ef41178072008c08b92672782130c26392ca822f00e408b811904d607340e592af1cda4acc6d1426b8072045c08c8023011601941358e6d1c2e46dc9fe82a91cde38b406886c30f92182c374876501b6035c956827904fa09ec6af8dff00b202ec05b84730336118c130818e84d700e408b80230116019415580d10d861f24374870b04d60dd40c88011249909ae01c8117055604649fe8e310d5a01cc225843d07ea38ba08cc0230116019406e80e30992131c9578e1d1cda0ad406886c10d8a1f1c3db87150e024ab416e827926b209cc199921d1c61045e2fb817d0046022c0328e3f1c8e07348db84c727fa392c9e08e2924d24c545fe8c0101a217a45fd86c30ca61f242ea86e90f4606443e58119022e1eca01cc4cd02fa19a401c861a830338fc7088e531ca2020e33e85d119d100e601c93df00724f0404181cd255e16542c885210b2e4b62041c039089205f4045806504d64d8c06886c10d861b143e387c90f6e1aa437487550e0206041ba8e17243a01fc0418333000e182c21880df0a42057c0b88da290bb022c032817d26c6034436287b70eaa1b0c3e486e904b2008c934889d0322042c009811108624fdc6ce426b82fa09ac42e93150552385a42ec26b007211249fe86ad8116019406886c50f6e1c0436187c90dd21b043e387150d52008c7078e2d00fe000c002819104420e3c16e426b82fa38fc714940310b900e6266817d0cd200e430d41818046022c032932e807309ac07184c900724abc5fa92848073130c264826b24ce038c224842502fa008c03286310c7600e41da83b907760ccc1a383550a8a060435682a717b633141318bec8d5b11240be808b00ca034436287b70eaa1b549b88bdb1cc61ab49dd4bdb9ca214946ce4181884a38dc7198d9b07de49cc29286db0eb610c201cc4c30992036406e844902fa008c045806503024d8c06886c10d861f1c3e486a90ede1ba401c84dd09b211cc5ed8e9b1cea11e41ba8d69031e066c05c4bdb8d8a1edc3aa8449004601947438e6f07de2f6c2184181898613241359267089205f4011808b00ca38b471b8e290556034436081810f8e1dbc26e8bdb8aea31f2135c4cd02fa19a4135861a8eeb38fc5708e5288bb4e445ed82ee84d7038c0be8065099209ac06581cf255e389472883b507720eec19982df010e38da16fc0e301ba09dc13981e904f24972135c4c901c605f4045806504d60ee419982df1c4a394415480d1259e39f216fc17d05be096422e87518eea0abc708445d85be038c13583b906660ed41dd84c3089205f4045806501a21b143db87550e02117435693891c3d1ab6045806501a21b143db87550d861f243b286c10f8e1dbc224802307de119421885212626098426e859726d9117607180651c960fbc2188e3d0a4a4c746ce42df81c609ac1da83bb09860374224817d0116019422e827704e600c40f982791cfa1d441548df5007e01fc35687b70e320b7a3a8c0e301c205f40328e4b26860fbc01f807f0d52)) (q (ReplayFast.packedGroup 6 0x8c6e38e3308ef4b0c0cc43a9804602fc22b817c830307440ea8db1243e372a0bec08f08920194067c0d123d21b0201cc065011e1a7ca0340238072039c07780f10046033c9de8dd91c9e02440048117859a12f491b8e76819f4d1401140c39c2e182473685d119cd008e011803901de03c406180cf285638fc7298e510cfa31f403c89d6819f008c01c80ef01d203c406186191c9e39cc75193611d01030e01c80f101de039c01180cf097a184c0c093bd1c7e02441ba889d01ca0b2c70881171c8e030c5ae85e92699045e06784bd0c2600e407780e7277a024401180f1030238fc1ba889d01ca0b2c708923b1c960314060808b00ca0fbc0618b5d269a05c44c1816b0a4201e40858431032249643a940c3819e12f4309803901e203bc0c08e3f06ea008c07393bd0122227407282cb1c22376406080c30116019431e863106660d7c90e836d0eea1c12067c03901e203bc3088e4e807305f401c80090072045c25093de8073045c01183a9019e483c23b803906ea2ff460085ff27f23a9201cc117019e483c01c91b50c1239d48db84b31881033e36480cf05965002067c11709421bf406793931cea354c73640cf8dfa1b240be80230cda18f43188669019e45f41f1860106ce2a746f240cf8aee008c1d48375113a1bf436481171c4a3a440678b5d067236c42f4c53d02e1033e1ba80231c4a0334067808b00ca18f4318833306be48741b687050f261bb46f7818f020a066c0ef4577804605f401c811709420ea42f486c90dfa0dd42bb82590cda4b6c91d827d053e2a622bbc3a906ea008c60081170aee2fdc2c18bed095a1a3444e817d0cda19a4744877b16ba180419c83df07c6076c1b79351143e260c57b816b025e046c6c3477b8c7a18c429e83668eeb1e4c0ef86ed0336063a37ec6c90bd20ea408b84a109621bf49e28e748dfb045c25884ab007205f401183750eea1bf45d9477584b219b474d923b053e35a4384c27d15311b261d48117094200e4011863d0c6239cc9e083751c461b2474691b71d2e12b4a1692ef06720d9c5ae46c9822e12849e08039095612c474b86fd1d4117a608b84a1278205f471f80391c9e0ea408b80230cda18f431886690bd2391c95a84ad1ca245f454e83e306ce18069ac8b6a8bd3045c01c817d095612c472586fd1ca10ea608b84a10752483c23b8589096612bc955917d26ad16269e28ea488ef045c90780391d463a8425984af188246dc74b43a9822e0b7c71683a9261e114c25692d31c6d0ea6258939f275a38da16fc4a127f906067278e29058e4c8a08bc17d022e0604004426b80ca0b7a0c0c117030200e416683b904d60a9c1d494010666022c7118355278236bc3008e610222072c9d143a9830209ac1538117010f0b341dc8333076a0eec032808684d7045c16681810072183c1dc8333076a0eec0328e35012a1ef491282771c4609e40f482a924b9045e0c0803902fa008c04580650eea045c933939b01a21b0c3e486e90e161d941358589075211dc73986091cda46dc73786c90bce4ed42318013002a11cc0c68269033609e413e8d5f01f602f223bccc927361dd4045837517fa227c0c8818f2406004408781110336099c13c827d04f64b6c38493e115c2179c23b8a9d1d110ea62c4826b00721dd40458065030205f408b92672736034436187c90eca1b043e386b5004617a4739860926e639bc04b923b096e0ea46af45e98b1209ac01c8775011601940c0817d022e499c9cd80d10d8a1edc3aa86c30f921d9438586e900460dd45fe8c01113e06440c780130022043c0cd826704f209f413d92030bd21c2457085f9114e10e429085948e13363c6b58e0d00ba21722f4c02306ea227c600808b01b212ec25b88a7276e19f405b8d8f00ba38322c4c26b00721dd40458065030205f408b92672736034436387ab0f1e008c7168e2b0bd23324718858900e211022c4ce39004614849c3858908ed17a62f4811724ce00e471a8e2d04d638e43ba808b00ca06040be939b01a21b1c3d5878f0d861f243b286e900e2008c0bd866d0cd21c249ac8b6b07c645f43bd88a717de1622384d26701160ccc1a593ef1b36165408893e88bd3045c93380391c6a38b41358e390eea022c032818102fa4e6c06886c30f921d9401184bb096e229c719867d07de117c2f68cec84d700e43ba808b00ca06040be811724ce4e6c06886c30f921c2c37482cb04d617a4a008e728bd30b2c01c802301160dd444f8191031e0044087819b04ce09e413e827b2802362c6b38e092782017406c80b684d70b2c93394011c69045e01c87750302008c0458065022e4e4406886c10d861b143e387c90f6e1c54374870b0eca1c043d1826b0bd239cc7368609236e39bc9da83ed230239a22f4c0230072096466493910eea022c1ba8bfd03220044133827d25b617a434ac6951c4d17a601c87750116008c1ba8191021622746008065243a1a6419985e902d64f92135c7a300721dd40458065022e4e4406886c70f561e3c36187c90eca05f4011826b1ce639b45f08e2d00e646dc9918e6f01ae460473483ed08be11cc22084ed0a4214d42cb85851ce909ae3d180390eea022c03281172722034436387ab0f1e008c1358e271c3a508c71180730972399c712426b8f4600e43ba808b00ca045c9c880d1030205f4901890b012a) (q (ReplayFast.packedGroup 6 0x5cc34e417d87de128401c9315004613240c084bd0f46019407180dd08da06640188277243e042c08e885d011a034436287b70eaa18f431883670c76131c2a29241017e19b43348449075205f421893590c0211e45ed931307c6098493081db26da35a2236c0230992060425e87a3098e128406c80e301ba01946de8dc71b923714155808f02fa1124068847308ea11e43608dc31a9e1f1c02d80bb0ede09e426e93130b2e36d41dd81e68073008c05f80650c2200e46e082e30c12024c0cc933b006604746bf817308da023415985e71cde46dc2388e6d094212dc26087a31ce639d422481d30e7d11b601c869f057638b201cc6110cd6132c01c9267057a1bf438685dd099a025c2368471276650fa01cc4cb004600e434c8097236e11c46e2803303311a6601c86112722132c01180bf0c7a18c434c8093243e066437e83670216047415d8b6b0b2a2fec60485e7285d302690f8e331b3607444954bfb80ca36cc71c8e2703a20ce49188c4096d70aec90f8023017e0604485892b261e4aac70f8dab0cfa0ce45b3826105c22a4a495c09303320474085921f004602fc032808f095e179c7078d771b3605cc19c81610dae1eac36380d101d237549308d569217008c0c0809303320474085921f00ca38e47528c41011a483c36b87ab0d8e24ac0684699804637142ee8073289d00e630893910996008c03280390b2a14844858453012e11c401a803307d245a46e68db9255212cc21c87590f261c14455802300ca1a646dd490b899600e42ca85210b2218449c88023017e18f4318890b243e1bf41b382bb0b46169c0ca8df3125a1124a1385e71c6924b64bb89a9074625fa485c42525c2008c0328dcd1b72371c2ee85d107de485421c8db70eb207ac3c98705044500e630893910996008c03281810072114c04b847100660fa41fb91691b8637346e592a9088e12cc33e8433125a1d543db86c501a203a43d1923b1a9d00e63188611084a4e442658023017e18f431d92e10072242c90f86fd06ce151415d85ff011a2fec2f388ff1d3636ac33e8b6a97f7024c0cc810b243e008c0c08db327e2389c19c8265125703a460a490b804637246e68db91b961774083867d0ba2025415d892b01c900e6308842525c2008c0c09391099602fc032863d0c6203c401c8093243e066437e83670216047415d85ff17f6023406886c50f6e1d5436a8d5518821494940403981e2109497080231b9a36e46e385d100711bf6336866b0df9177601193b88997132c2ee80e301c21844933870d243e037448548b9811a0992386c023017e37246e68c092409177601184cb17c2060407180dd0c2202fc9c885dd1172331490f81990062042c08e82770e1a179c66491b718123a32664cc470f4612e47444cc59b9212e46e24be181c6037401180bf09764bd42608dc91d2e06642f3803104ee38d22eec6310c22109426580e3004618ec2ee8c091d4637247118ea10ba2487c33e8daf0a8a2dae2928cd68bbb008c0c086112722038c06e80bf0c7a18c42ee921f03320d9c018810b023a09dc62380e90bfe30542f38de724c235922ffce3717de2f822eec4a101c6037401180bf1b9a36e46e39205011e115413b8d4f03d203a474244cb81c6038406e86110046132c2ff8181198a499c9ae8b6b0bb9331601184cb0bfe06043089391198917fe07180dd004602fc9ce8e03098217fc2f38e88998b03c425080e301ba01942ee921f033200c4085811d04ee311c22991b7261e38746d48d85011a0ce40b9928e988f128401180bf00ca217404680d10d8a1edc36a8c410bce387c6d586031b0d31060328db31b1e180c713485d8942038c06e806500ea15dc7078d9b011e0ce406892932521177607884a101c6037401180bf00ca37146e691b7240a371c90a845504e6023c6db8d4f04f2034401f847925e20282265c6110bba487c06780e101ba066401880e310b9033e07180dd033200c413b811d0216487c01180bf0c7a18c41b380cf0982132c5d9c1d11b6636ac34ac5e71b35132e9ae80f10942008c05f806509962fbc04680d10d8a1edc36a869500ca17446d98d8f0c070ce493d44cb81e2128407180dd00ca00e474e8e1f0aee36ac6c381ef011a180a067d21f0c7a18c41b3842501c603740cc803104ee4d7408e810b0066112407884cd0942008c0328181099611bc2398bfb17664fbc04680ce982b37cc9308d6a97f7008c0c0935d00ca3a9471b8e251b62363404685d103de180e19c81730c062eaa5d9d35d01e201945d98bef011a4cca5f7ce390ba2383a5d9d35d01e201945f0808d17652f8671c8e0f1b3619f419c8baa8bbb008c05f8dcd17c2499c2ee8dba97c3008c6e682b9089203c425080bf1b7217445f092050982372c5db943a97c3008c032845525c6353a5dbc0231b9a36e42e88425057203c426684a100ca06042658dcb0cfa24b45d9c0d10d821b143e387b70ede1d549834b6ba43e242e0cc803110b9229e29293be90bb18f4318822d046e0d823dec2b51c1d1bf604992410332009408e86fd01c91e8e01180e901e237ac6b392611b911dee29293bf1b151dd601e817300f50ea601184c90302130c25080dd0752371c74d8e1f243e06646d5810b06724e8a37ec0f902060722364d24f0d511a7e0118dc11c5a024c23b45ff8046371423b8e308aef) (ReplayFast.packedGroup 6 0x8c33486031b8a066401985ff08e1180e04b80650d1a180c0cc870d0066042c08e847108de128425b84c108e61a54068808d0112355c93093668d2b019436086c50f8e1edc3b786d50d2a36bc3bd8ea08d2b112426c4603804601946de8d9124f2373407784b301a21b143db87550c06482c1f483f71b86111c21885210a4a16546e5468d8046019490f8dbd24f2373407784b301a21b143db87550c06482c01983e907ee370c22393fa8c0719a42ffc4b70c35162626193c0819f05f401180cf08db060426085950a722daa067c039262a05f48db809708a6008c06792b51b8a3874077921f0332047460440cf807205f498a8185236e025c31e86310c7611b490f819906ce00cc23880cf096e13046d78e231d463a842a283390cfa14945cb446da62a0614229802300ca37346de8db9255212cc077939908da482c1fb8dc3088e511c941800d044511b60118dcd0966114c9548db9096e13042368dc9176e23ea0c2d1b7004601942619403241600cc1fb91691b8636f46e292790082111c077807f0d521f1c36080d1094a183c6e4417d804602fc0be858924ce177490f8bb302fa162493385dd0126066408e80390e1a487c9ae818500ca17fc7448dab1b0e38cc01e8173011a48e406884a1241e354c74d45ff82fa162493385dd0126066408e80390e1a487c9ae8065011e17fc06884a125c212b42578d531d4917fe01180bf24ce132c03286c10f8e1aa42ff85e70eea35da2ffc6c10f8e1aa403287751b1d16260c2817d0072008c33493910bfe487c2c481d103024a246ca4589807205f40c293910bfe024c0cc811d0e1a487c620817d272200e40c285ff0126487c38681990062042c08e868d0d2a180c25684af0946162475146038d9a023c0498199023a042c386921f00ca034436287b70daa180c047890a8c0701946ce8d790c06384234ac09303320474085921f12562fea2ffc0231b9a17746de8dc71b8a36e404784af0bfe07440c08a9d1b2117fe07780950046019406886c10d8a1f1c3db87150e0217fc6c883390f6608822ffc0ef012a0ea40189420875301cca24418582fa00e401180bf030a499c2ee921f0e1a2ecc2ee80930332047490f935d084a4b8403283a90bfe38cc6d58d87011a00f40b980d10d821f1c354807d0892509c5f085908bff024c0cc810b243e4d7401180bf00ca023c26580d10d8a1edc36a85ff0b2a164429085a7032a058a2ffd35d00ca023c06886c10f8e1aa401180bf243e024c0cc811d2482066c25d8be10d32386c2f38c14875317740498199023a042c90f842525c2008c05f80650752023c06886c50f6e1b5426585ff0bce4fc49df8d8e8bff01946bb88a71c6d132e34a8db2875301947198dab1b0e3a6c04681730a4a50120c2c17d0072008c9c884cb243e06140c08b6b019e2f820c2c03902fa4e4426580930332047408580310c7a18c490f83670e1a1094970868d075216442d385a3032a24b422494271d46388c047818512550ea60be93910072132c049921f0e1a0664018810b023a1a3421292e100ca23cc06886c50f6e1b5442e817d00724e44265921f11e6024c0cc810b0c7a18c41b3870d084a4b841d485ff0d9a242e13c890a91e718ec31884250a8a023c74e8dab1d3623fc29288f29217019495645ff9c964d346ce8bdb011e09921d4c4cb0126487c38681990062042c08e868d084a4b8403283a90bfe242c04693968d1b038c13b8c468997109497080230cd237346e38db9099606049448db48997174404780231b7a03bc032922903d64d2c6db446d812a008c03280e304ee07a4914822303024a0c2248be082fb05f49e0817d1992487c5b5803902fa3324049921f0e1a066408e860b058e042c98a80650d1a1654290846d1c1e36646ba8e1f011a05cc0b186d10dae1f1c3d586a90d8e034431e863106ce00e401180bf0cda19a4251845b099618048be83e28d1b00e40be8cc90126487c3868199023a182c163931500ca11b4707935f1b3235d4712808d02e61a3493a446d807205f42368cc90126487c3868199004a04740199315087a30266d48c091b0933260118dc700464ff4662cdbb0bc602fa236c17d278205f4236921f16d600e438680930332047498a860b058e0ea4620ce1f1b56361c604c33902e6484a5b5c02303a206048d18d948e1b03bc95e93bc87530fbc255808f262a024c0cc811d0216487c03280d10d821b0c36287c70f921edc354868f0daa1c041d4870d10bb36646ba8da7277d1c360498199023a042c90f806503de005c01e8d6d067248721d4c0930332047490f8d771b360ea4707446d82fa008c6e393c10072008c6de846d0b22169c6da446d804636e430582c71b7607bc255808f055603bc05f80650302034436086c50f8e1edc38a876f0e02183c16d82dd0442372413083990892136422b8c0082fb00e4011806501ba038c25084bd0992131c3d1818108da487c0cc8031023a09dc39f817d1d1236a46c2808f007a05cc93a417d8072038c06e846d033200c490f80e10e1a05f239fd363273638a2386c63d0c6208b411f83608d331e8c0328d771b3638d401e93c282fb038c06e803908da06640188277023a042c90f80230992060425e87a30942019498a885d011a034436087c70d52132c0be8e1f1b560ea46c344cb8f46388c6d78d8b0753)))) (q (q (ReplayFast.packedGroup 6 0x18c41b380230cd6348c7168e331c1e366c03680ff0672061426380e501222234442849b08ae220a0c2cd9b0c6218ec39c8e310a8a38dc2928555172100e60c2803905aa4ee20c4c1891d490b5612980c884bb0b540b5418995c237ca064c0231a3e34bc69d8d4706ea179c5fe8ad1153a22ec69b4039831200e408180230192344c17b825c8193132401c810300460b8c0648d4304ba0f5c73142e38206008c69d941904bb4b9c8cd40c9898e4adc25080390206061406792790aaa03243e486c30ea61bfc3c680d104ba0b8c29085850b2e0bdc0f342e380de18f4318817105ab093c1af425d8aaa131c95b84a10c2601bc0118d1f1a5e34fc69b837507de300412e85850a424bb40b8425d8aea0972064c555098e12843098765010e03247398e6d07de117c23c8d5f04d7013c8c740c989921c2c374855506ea03242f78bfc810f1c2c0118d1f1a5e07bc1ba85e304d900e66da81890c26061406792790942132426380391bbe379c6f78375256e19a433585b90aaa021c6008bf70f9215d43a98de51bd60fbc12ec4d50861021e38586e906ea021c98f41958046345a08cce331c7212bc70780690d8a1b1c3db87ab0eaa1e3c0ca81191c6d06560118d231c6638e42578dbb1c5a19f42aa85870b2e4bda0c2c0231a46093c715411d9c7238c45f7938c82332a742ca8e310a420fbc5f78438819f033c15882af1c2d033e3de8e2c807349e40118dd505ee00e40678d13049e36fa067c4c90046033c08bc2531a5d033e19980230c022b441278e5d0197155473140398942131c95b80d10d8a1edc38080dd058200e46cb8db88073128426392b701a21b143db8701099218f4318803906be487470b8e1f1c4a155430040c9810e099a01cc4a1098e4adc06886c50f6e1c0436187c90dd21324011803906ea021c12782211a3d021e00881ef0322387c2aa8e248073008c1278d2e804700e4064802305920ee41aa808701964914946811d09821bf2065c0870046061401c40878072008c16483b9068e0ed4933866d0cd2021c06583e724c2495c08c80230072032c429808701260b240389241076a19a433683b9068e0f9c0eb80e509920d540648d9d03a63942065c0870072008c1649267248a1bf412e811d09920bba043c03900460b241dc835524ce032494393950bb9008e01c8117012e008c90f8199006611c407184c125aa0472011c117012e033c06480c1019600e40118db91b7a021c6dd82c5076a0ee413b83bb066600d41358470810f033c0118dbd1b7200e400480c90182032c0438038822f045c0678039032a0022169c7ab0d9d097601180bf24ca37520cac039243e0b3496a811d02fb13249ef411da43e03246ca81d31bdd045e06780c90182032c01c802300ca36e46de8117012a4894162827704f20ed41dc81e90d4d045e01180c90182032c01c85dd010e36ea064c0390192047408b817d030b1624429417d8072032408e81170592499c922817d0bfe1bf42618dd505660bba0bec0c9007204741b98116823b00e407882e30b6e1c3208bc0c9012e033c08b8199006611c407184a1098611740be41178192033c01c80231b7236f415481850011032601c8023017e047493380c90f465034171870d248a184c6ea85e705dd032601c811d05920ee41aa8347076a499c336866905aa0b4c04992412632066c0ca885307ce49840eb9257022e11b40648119a65a1c6a064c0c90072008c05f8d791c52356408c8e4f007a05cc12e84491add11b66ce82a71b3506561698039076a008c05f9245032a3754131825d05e22552169c039004636ec15382d285ab00e408e82c907720d1c1da807100ca19b4334846d012649040cc9319021617fc1f381d701ca128416a80d1011a023c2bb42d580720b241dc83470666019436287b70daa0b548d6816085ab00e416483b9068e008c16a45ff80724c64164926700ca491437e81951baa128404680d11ae600f491c446d807204741b9c2c907720d1c0118dbe823b00e431e8631023a0b8c90f870d12724d241e4836285c703bc01c802305a722246da411d807218f4318811d054a0ed41dc82d30126487c0cc92d506c600c41e482770ea23752169c039054a0ed40118db905520dcc6de411d819e00e4004811d09424f7c01c411d8072047499a817d812606640858031243e00e403283b925aa09dc19981951baa023406886c50f6e1b540b08d94823b033c01c838d004636f46e38db9023a12b425784a31b964c5c6e4411d8046371c047803900ca034492f86c50bba36ec3db82cd0e024bb41dc40cf8072008c31e8631057e0ed41dc83c905a60d8a01cc02300ca00e40678dc105c6024c90f81990e1a00c4019810b023a05f473791b708e211bc73680e30942130c25b84c108e61a7c13b93d11cea02340e9869501a105f601180cf05c637040498199023a35fc0b980390e1a4cec05f808f02fa385c9338e2d0e7e179c304846d26ca074c9ca8e7488db12849e0417d811e008c06782e31b82024c0cc811d1afe05cc920819b00721c3499d869d0d561f2435b817d03a639d46ef92df24c2357c23c809e82fb00e40678e3f00460b8c6e08093033204746bf81730e1a1a7435487c70da21b04154808f021601940688163094212b429085951ce9033e01c802302fa033c03892670e7e162423691b7012e) (q (ReplayFast.packedGroup 6 0x24407a80e50976186a0c4cdd300724c541b941878072021c6ea85b705c6065498a818703123892043c023010e032e69d82551cb9021e3368039010e0254163827304ee07cc151826b01ee009c98a81cd01160b7c07284bd0992131c95b82d508aa0954065847088ab0b1c04a827304f249ac95642d5804617fc693426b9bce00e4043866d012a0b1c139827703e60a8c01382670992039407a819484cf06542ee8dee813700e404d857705aa1a6422a409b8cda0a7c31e863106ce008c6918e291c1e38dc6cd8555067211c4546824915a5021e01c9315039a022c01180871a76387c719806903de0dd46f3826b1c66392c336866b053e359413e80eb1532099c551870b0f921b0c068857f1d3645f474b849b152e133c54a40878072026c304917d0d1a1a642bb922722fa00e498a808b0046347c16a8ad100d207bc23880870f921bfc39b869f25da180234fc06f06ea0734045802307764ddc199816b0216064437587ab0e1e099c13d824b1a3515de1ba8039262a0734045866d053e1a7c2bb827d01d62a6441c8a9f0aaa116c71280d103de4d1a34fc02315a21c24684469986ea45f4011866d1a4e39442aa847104920a6c6fc8a990502489c6ac468d820a45f498a81cd0046348c7148e0f1c6e01b403484ad0aaa11c491980231a4604140458d5701d6034436086c30f8e1f2435a86e90d1a1a562d981e08d1b03ac045819b031a09240018ad30139182604d85b7097a4f121b9c069039a022c336829f1baa0dd40f78dd906e6354413e80eb153e099c22d93008c071b1c06845b7807206542db82e28bff39442eec55504aa11c22dbc04f22f10b8e336829f1baa0dd46ec82e306e72a6413e8d50813700e41b9809b08da13248d14589894649c2236c26b08ab19b4335829f093611541ba857708da393c750827d0aaa2a622bbc66d053e35646b4855515322b4c12484718cda18f4318866906be0f7c300446d88f22a5c5ea827d0aaa394222ac66d053e18f43188e291aae38dc71a855508f22adc5ea8ca115a60e8c124835f1709026e01c837300da33e404d418781ea01a40e6808b1baa0dd40f784550d861f24374870b04ce09e497481870336063c0c5811127b511566f584a301a203cc6ec418781ea4b7204dc66d007219ac31e86310936071404d84c90b2a14e41b38186813719b414f8dd506ea37bc2aa8a1f17aa2a6404d8d5086e74c540e6808b0046347c69f8d231a4e01a407984a306ea07bc06886c30f921ba4385826704f209f413d8d091a36024402c8195265203dc68680b7021e066c0c542ef8046347c6888d4715a2350c19c8372831315545708188830f19ac24d8dd506ea06146ca83391ba506165b18b5d08ae2d6208ec11d1c6d00e69a78023022e022c0c28039012a0aec13b802704e609e422a9215039a0bbc23682530046061c69d446d820e12e407241878046351c2578d1f00d2061a177c039012a0aec13b8027242a11541398279030a022c0e6825325c24adc0118d3b030e020c12ec107048b12ec07240838046347c6a38d3715a2020c6a141858072025415d827708aa008c335863d0c6218ec309849b04ba132426381851b9637146e08dc71a2636e46e48d4f048a11e41b38d910a8a0ce42928b82830b00e412e84c7099219ac22a86130936025415d827704b2008c318863b030a34bc7378e7323ca39d4736824508f215546d185450a4a325a12ec095057609dc0139384830b022c0c286130072025415d827304f209dc22a921504b24adc39c93ab04ba09141778e1f1b563a2474b8d651d360ad419c811108bb1494076826485df1ce4318863d06ce4adc04584550c26025415d827703d209cc13c921505de044422e855505d2180222ecea11d22382c6b483ef008a11e407680a1002e4f5c35c42ef8cd6126c9ed8daf1a9a11e45ea8ca107462e1212ec023030e34ea122c031004e18f4318825c830f008c68f8d3f1a36342415a804508f203b4061d2a1014100e601c8185277207340e592af1cde385c71686091b462a742f38e6d018617440c38c12830b06146e087390301061639c92ae8073008c01c81852772091422e81170c7a18c41b380cf06ea0bbc70f8dab1d3a01a40f7811106722d9c5b1867d0bf23a6c11384c50b2a1c1429087930db2059a177c63d0c620bba22ec023022e18c40c28245277218f401c836706ea117470f8dab1d3a23fc19c8b6088bb09140c293b90c7a18c401c82ef86ce0dd412980231a3e3444a218d46848b06149dc863d0c6200e41b380cf0046348c7168e331c1e366c71c806902220ce4177842508ba13142ca852102ce1b5c3d58703048a37dc0f5822088bb38dc9e983738cfa2e72177ce391c622fbc2ed8ba8830b06146628dc6830b00e40c282ef00e610942638e030c260b0431e863106ce19ac16a80ff01ca024424d83731cde4f5473988dd1abd0dce1ba887f113e22bc44b93db08ae0ce470f42ef8c7a18c41b3873905aa0bbc1278e5485df18ec31887390a8a184c1ba82ef08ba4f6c1b98e1f1d123a6c19c852516b511763008b5d17da0f5c4c1815f1b410dce33593db0aaa389419c8b6308ae2d64135849a85df18ec31885450cd619a42dc82ef05c6379a177cb5d26da389419c8db085c715546f742d58c7a18c41b380231a3e34446978ad10d59061630982c10c7a) (ReplayFast.packedGroup 6 0x58222fc08f08bd118e0478462813f022404f426d811a09b2232c08f08c91c063df87848dfb1efc3ae46e18f7e1b82378c7cb0de11a4e3db86928df71edc37d46f98f8e4e82345c7c70d151bde3e387a68deb1f1c3b146eb8e921d1a374c7490e491b963a486e48dcf1e7c3ce46d78f3e1dfa36ac79f0ec11b463cf86f48d9f1ebc3d246cd8f5e1d7a34bc7cf0d2d1b1e39e87948d8b1cf43bb46c38e7a1d3a360c7930f591ade3d5878e8d1f1f2434746ad8f921d2a353c7c90df1189e3da86268d2f1ec431340178d2e005a349c693002d1a3e34780168d171a2c00b43a786ea073415883a68d3f0b1413b469d80d21bda34cc11100ce2a1a346c095238509be04a826e8c2701cc8bb40bb812202ea196c64706590cbe323832e88d7025c235446f812e11ba116c071045909de04a827684e302541384273812a09ca13ac09504e910f6039843c82e301bc0b840b9812202e205bc091016d02f604880bc82df01bc0b7416d80de05b228fc6450a3d0cae323832a8663191c19843298c8e0ca2092c0930249065e0498196887f01cc21f444180e6110208bc453022d182601188fc88770ff421d45ff80aa463a2f4c07122b517760118d428b6f008c69f4589804634ea2bfc0231a6d15ee0118d328aef008c69344cb8046348a23bc0231a3d11c60118d1a88db008c688445d8046343222dc0231a1111560118d1288870b3499043e580de486a0e0c0ef0d3905ae037816a837f070433c81be87bb0e1414d437387b219ea177d29b0e150b8e2d4919485ab1dbc26d4267849e09940b3857f0db206141d6424f8afa15ec9aa83ac847b169c0f042398b66078a0ccc5a703c5061e0398442830b1e4c39d41818ce219e41ef411d87ca19cc1ee41198e7a1db208bd345007103463e386e68073045c72e8039022e395204dc2a901d6487413e937c8073046401c9241034a4984047817b0c7a18c490f811706c202fc334809b0cda0f7c068860108b6115c08e92670e7e368403381d1030208cc5698dfd1afa357402480eb0185060604d81171c79047601c817b0c7a18c490f811706c202fc334809b0cda0f7c08c80d10126066400e92610cd604740c2919d093504666ee8117813600e490f8023022e34ec7378e4b1b5608f4124931500ce387c702833903d6088438287930d7a046493092411aca066c04480eb050a011404e41198072026c6f3811784aa008c6978d1701a3023c92081a50336498490f80231a4e34447008d091a1a0aac03381d10086045c04e86b70f921b0c2c480d11a7e12b48be8d42822f008c13c827d0d9a348a04dc023013608dc11c8d2a819f024c12e409b8072487c04980230c7a18c41b38119033200c445580cf022e024c0cc803111560074081926102f602fc90f809b0312047417b8181233a19ac24d818681370f5c127809a8303024c0cc810b004a05ec05f921f0cd60b0430980e50936128426484c7030206147198dab1d2e359474d8e89011a11720c2c1850c01047608e8da08313008c695409b8c02008c3358d1f1a763444691833908ae179c04d8d470c26126a08cc039023203fc8c680510311061e0c38e5c8313024c336866b0e5d061e30084cb08ae026c19c8e0f0bce389a0c2c4570135047619c8e148137026c5b4411982f602fc04980231a7618446a385e71a460aec23b4039804600e408c8d13047a36fa08cc0390046047401c8241030e0dd40c281190072499c011818904ce0b541188d2a85ab008c693866d1a360a6c16a42df80e20d2c0b5426780464e545684189804619a46a3928904cd061e01c926726b5061601c8239004608dc695411d9a5e08f472a4119807209040ca40cb8992182a064d30104d900e601c8dbf004609546894087812a45ba041c05522f100e601c8e55004609546974039810e00e433481872512020a04dc185072a2e2a041c0230196020c0c380870072008c08e8119013603246a182551cc503262579315039a155433e847104aa022c01180c901ee077c0f3819b0362165c6868587021e1e540c6873d0ddd032648381891c02035c06881e70d8e165c3d5878f0b0d026e01c8087030e0464041811d04ce026c71b80c908d9026e01c8087030e020c08e855515c211c404d8e0e84cf008c6918ad115c2350a08cce5104ce155408c8470823b4c540e6808b004618f43188d471c4e3a9403680fd00d2483c2aa84710c02092419983671c1a466c0f581e7033608842cb87050f261bb43c8818d0b0a042c9fb40838cd200e433683df010e0954041836d05de01cc2f44119812a008c69380fd0492046400f804f118a09d208cc023231a349a064d2270aed026e01c8087030e099c16f863d0c62026c1b3825505dd026e0c384af013603dc048808700720b3c03780e502320324913846c8233008c691811d097211b204dc0690072061c1338087262a07340458023013615dc6ab8d23023a03ac07e846d0972046406842df804619b46a38e3926623a9412485550536383416ac27b1531099e0118d271c521a6423641879bce00e40438023030e376413382d504d6345a16ad315039a022c0c480e30b2a14846e98df326ae354403480eb01a2028c3628d950f6e2a743aa92a71bc9099e01c826684d7013c07a918c844701a41114189812a19b492a8272830f19a401c8087059e061c0ca806d0312))) (q (ReplayFast.packedGroup 6 0x191433d48e78ace239c4828dc989e604d46e1c50d063a1ba43c0490b812200ac00d809312150df6048802b0036024c6e1883107060dbc1be8dc910b6374c1eb890b921606fa6e9c091012a024c6e9893304c23e3414290a49ba7024404a80931f16427413e909e86fb0dbc43d8891060e081412193370e3a35841be8dd310b609844994dd38706372e0488095053d37261c18091012a0a826e1cdc31b92066c048802b00360254049836f102e053443d812f1ebe3f2c1408fcc9b93066c048802b00360254049824306de205c0a6887b025e3d7c7e7827d1f99370e42d8091012a370c42d838101220254121829e9b870ba414e4db7870236da6e0c0950126424a6dec5ef105d36de04880951b6d24060c189009b6f0ba414f47d38ca236da395c72b0fa51a96352833e9b6f0cfc33286a58d4a1f12693c6471a4d36d62f7888c9b6700ac0b54d4f8702353a6d8c67907cd0a2638f8289064107fe0ff82010c8536be04682a70615350e6a18389017136ae2d385928d1701a40f5868a9b5312bc1f785d10871369e0888d669b47023c25686f89b430ad40ea92d69b3b03ac7564d9b83d6082a6ccc0f9051a02ea6cbc6530d01365608180e49b23407c22590189b1f131c2204d8da196449489a8d8b857e0f3c1d84d8787ae0f2c895442f8222072c033927f25ae099434792c1085e089a6c2c3bf0e821d0c38f83a122bd35fe029918c9afb339c8b14d798b7616fc5d146918d22156a6bbc10501ee3dd26bac2a9055a400a6b9c03b08f2027a6b7c6b50139062e0e58111031535b603e8d6ba75213623c7c78f0d71237666d809c917703a401d88bb0b5213b40cd88dc9ad3025416280e49acf019ca02493780c200da177c2a705ae0bbc49b4d65850a4c0c0504d5f823e05ba6aec30d070e0caa6acc2c50761355e2a3841c9aab03e405d42fb85f61d0a1f0c3e1036a19ea6a9c3a323fd35462b480b50391353e17483e69a9b08541944d478abe19ea0aac64b0db905460aa801d02a1108e05a82a28837106c01084229a8703ec05d4d3f89160fdc20e4d3b8ae2166a69bc6210a1534ce32f85449a5f0bdc08e4d2b8aea166a693c37f0cf5348e186832c8e671ccc17d81329a3f1a1433d4d1b83b60f823bec77d0f15345e34392189a271a1c33d4d0d9a1a0c72688c1470a3d343630f86649a1313342cc4cf98a16102424f84cd0b3d339e3e883be83b30764072492782920cba48bc9170bd6249a664c30106f933160f9827099430ba41ef4c97811602240d04c478e660e843324c41858a0ee260ac0690eb24b4491692d7001a088a609c08f095e1be2604c09101ee0392600c679092d189e2eb86cf0c4d2fee02d80b8875b0dd41d64bf79ac6482c1fb91869177041445d4bef995a1d4a5f6c0f101d203bc7d64be188661b2403f4bdb97b63b8c0ea8eea97b707440e98f48848b0414122472580ce149439291a702cd2f5693b86b4976f158c0e4404f809e02e25d9c11f02d52e760e8833902c12e5e1fa854310a52e46076804708fe02825c1c0eb258a1b625b5c1b503661e8a5b4c08b00d20ad40e6922e96cf0f3c0f34b5d8b5a1e8a570c1b70cf52b4e2e2864295a306e40db87a2956f159c33d4a9588020ffc3214a8d8eb610c2543c08d056249224aac3870651032604682b106ea03224a6c561092d24b624981b901710f561ed83d50cf524ae25c843c9217054c2b381c4920f07ac9b588ffa2d6088247ec30d065123ee01d844b08fe01f447cccdb013d0f261e483b08f531ea456647ab855e07bc046806925ae4b043d548f380de039246ec473013d0ace15992d6918b038c27648bb8b520792455c5650cf5229e2d98550913f0dd40e6818a84bb0afc12e489787d610c2221c06f08852226019818691071db4210485d859a4662429c4c5030d20e618083768f9f11fc04f401782c6469400b47cb83721efa3e4c0f703bd1f1e25c84ec8f7f185433d41bd81f606f424980b8879b0f3433d47bd87ea10723dbc035083d1ed629281668f6700c410d47b18a7205c2169c13b05a6005a3d7c3f5030d1eb619982648f57088419983b08f4f468410d47a5959e01fa3d1c5b50cf50b5637c82d48533016407b82990f3f06dc05b479d8d3a48ac34c4795859a0ec23b1c2a70ec51e4e1dd83b08f232b3c9b7478f959e01ea3c2c3f508411dfe96286b08ef704140f04777a3f601ea3bac56103c91db61fd83f90c851d9625484d88ec74c14134476185521d2e0758045050a1d2a3afc10509d91d7629e84408eab03ac154804503d60a1411086ff24b632b438a809d05ae066c1dd919a8ea3197c1af474f86e6079a1b2d2c104410d761ae863706c9099e0ea82668e97022494f409b8112026a061c08901851d2603492288e8f01a447c473f80a2463239ec06b25051cee046894c8e7303c4a1b472f811e4dca051c2b501451c9625692b88e1f15a48dc470d8ace46ea385c4a5281d1c2604493f28e0b008c568407f80ca01fa03dc06500f50206032808080fb019403e418b8116062a110c0690441028604480a0814b02240524269811a09a20c6c08b031906460458190886b01ac21a443380d610ca04ec089013911860478460886301ac218443980d610e221bc06b086d063e045818e844f01a4113422580d208920b3c06702cd058e033816282cb019c0b2416180ce) (q (ReplayFast.packedGroup 6 0x183407080df00e201b401480270b223c8c7ad82b70ba2482c7ab87a904ee3cba13fc44508920384036827f0b223d3a718c3ef08bd38be0e58da69c5b00948b44e2987220dda713c0290032108213fc029003209fc2104e1f81be387a13fc81b04fd3896128861a9c3f0f141db492f864a0e0c1b8481b81c201b42c885dc84ff146470f84490c8a134426a80df00da009c33d881b071209c4128824b04fe20ec14382831e4920ee42885eb10a920ce42c88790412247213fc06d1e2201b4013838901be09c4787827f0f76199c459885904c224ba13fc06d004e0e2406f82711e1e0e1c38f827f10664cdc41d482d8e3e0c6a40dc51d0a32206c322867b1c4a20a641485eb1059389606a81e50a3a01c4037806d00c600947138279032e38a4712829705223be476c8efb1dda3bf404682af03964ab2714c06d1d851fa63f486669c4f03540368025003202dc0cb8e269037191433d80d500da009400c83d307020e0c05b81971036389e7618e259d5a0674776481b903617cc4144e1f888a112432284d109a6135406a807100de01b403180250032062478d8ee11e76147428c8ecb1c3a387c34386110cf60e041c180b7032e3adc7778043033a027c0e592a09c4703540f38df69c3f01b406a81e71dfd38760368089011e1f7c75b848b1e7d386e3eb8d669c2f01b40378ee103963bbc77f81a92309184615b82a91e8a18447984e119c0a3cf25f0c015000a2f82707c44b210138360368f3a9c1701cc7058449089640a2705c07300da3b3c2228ecc9c13056c0ac92469c0b112422591389c032fbc04f4dff889245126fcc1350a2137de0378df300da3bfa6fac0250032053c1c381529be73f740b9904a90eb089c9158166905721d46de882a9bdf05cc83c4deb81aa379e0f3838303c1379606a81e703c20e0c07084ed0e1e1efa6efc06d1e1537767a1907b02e640826ecc6eb0fa935461c48d509bab1c7c18e48138bd6204a6e1c13b264a01ea6dec38722e11fde3f793370fed36d603990ca8ffb20443fe842d100936ce3578757089210c4003807c99cf0aa460a4bf585521d2239ec73d0445294e0f58933856e088a48dc4d70f4b1e943b94905898e10f2480c2c917e922de24588af87ee11aa44dc5a703c9224615680eb25ad1dae23086050d821daa0c8c555032122160ea82b9279921fe0e5811102cd21ee03381d3061521de281886f880a190a435c2af044d21960e8816690c317443d4c5e70f51216e673866683b3076441b485790ae216c4a4813514a5216e09781371379215e4b68a0902622cba426c06f02da00ac072484989fa211632f864290831a248d5483d8c3a187c6e148378ac616e241ac5710ab120c61c480b5053d208e1cc83be904344fc7a28447228d207e78d90fb088e43f240ed0f321fe179c8824803842a0a723fcc2150661036e06d87f91079036e06d885b0bde24ca3fac37f06511fb61428fa28bc30abc37c45df8ac222421bec5690935036e06d85ef0be6246a06dc0db106e0df442283070ca2025c04a86650f761fb49c088570bbe178488d47ed89e621321bec83701b636cc1be884d01261fb43fa881d030640fc0af88490a8e034c04981e1212d1fd604880930706071c094814922c620d43f4c7bb0e3e04ca1bec5651042210206dc0db06fa1fa440f8db7106e0dbc41187f50ace200a3fac8350fda0c1c42281350fe9208e1b788350fda0c1c3288823108a20be09a91ee90470dbc322880307060dcc485480386de20d43f6830710062072410c5ed10ad207e3f48db710791fc617f812f06391fa61be87e90fe221fa405c3830122024c41847f98bde22ba3f8c36f0ff2219417f87f11046200e09787f5a67e0c723f8c86505fe1fe404880930706458c3dd871f063a04a409a81c70ace226a3f4c37d1b661fa46da836f0706242c1eb83cb0fea024404a87f1100608fc40582851efe0ce47cd480ba0ca0ce487848038122025488a82851f491fc61b785ef0fe11fd6048826110060dd448087f49007098445b87f5911a1fc643b933f266d1fa61b780db1b66034c015801b029a1fa41eb83cb07a607846de87f5100637543f886450abe0dca401c02b00360534048818306ea202c7b6827d201d1fd61e583d70056006c0a680950126200c43087f5025e3f340c18884900700ac00d814d01220254049881f030624144058f67050a200a405c80b025e21ba401c80320123fac19c82311fe5207e7c6903d214a429c19c8285214208c484e47e986de0df46d9886b10421fa4130882e8fd3207c3f4933f02651fa63f480d3003602548238173231a3bea435c02b00360dbc0a68091012621ec6ec836f0056006c0a6887b04c221aa6eccf8904fa0a0484a8243211d375604880931ebe09f41408fcf04863f2a6e0c3a30f99241604880951f4206748024901850209ec7d548e78f761c7c99b48b78122024c140827b1f1d224604b809109ca126a43dc0951b8221ec0ce8fd890f7024404a8f9081b7036c04b83b9007121ae480882e9063158c0ed81c4904f13cc286480390623ef41e58fc48fe3209c43587f1026e200a435c131025e21aa413c7e9103e04d441348319f820dd47dd48178cba47421bec8b706fa205c41881831209205e44883070706025c048802b0036024c1b7881710f6242c1e583d90072239c0e381531ba7) (ReplayFast.packedGroup 6 0x1a8e351850a9d1303540da81e0800703bc15486f91ace1aa4001807a9d0f038406f8029241648dc01c4e859d16112c73c4e7d804a00641c28389029939de0f787489ceb0abc566478f81de01cc03890e31f3e00fc142878f0e1139b60128019064a06cc0a64e478ac210726c1c1971de510ae15481eb050a10aa486c0d50032391a215c0c3014210ac35c92c1044522860368e770aed168606f806d004e09e413885a11d5e09ec75945a58ca249f48e945a184fa0a14787433b805200643228420835f06bc03688a10676168c2d98f0a8b3314742cc433b914206bc19d806d0052006473685a10bba3d642228f4f0a3a10742cc85b51e15168619d81af114239b42d385a10b4a39d4222806d005200646c18189121a3cea6c1c0e101be01b401480250032009c73e851d083a37d40a98599064e482c73b847104ee00e414d8d831d0350442654e7d80da3c0a73dc0250032191c32281529cef038403680292416045e08b85889b0701b42bb8f331a4a14746c14e75835e16942d0833b1142037c038806d00c6009400c80270b6e34f47908f411cea14747a6867b064a05340cd8389125e06ec13883331d7a3cb4023825101363cda73ac06d1a7a16dc2d285a11b052276099889c9cdb22840368073035e3d4c2d38f04914306bc03988a10896111c73680730b4616cc86e4e6da2aa169c86d48a1867622840d74dbda19a11248654db5a1a21124869490d8a3a243240dc81b22a5360e6fa867a921f00a400c890d8b321072450c02900322284470c51d0841228603988a1089245442d390d0914322848a985a721a522862d1881b8b6643521f8c24b21d906be2a8833b0a3619140d789111036243c32686610f7245942ce88c112261a0c1ca88a08677238419d807300da0fc4819901b1c16360c22e80d511db154428c8fe11bd61d3a470c33b00e640d42d38fe087e301cc19d90350b460fc21f9c4911a861efa1f8c1af0676133407080d509da243448789110c9a19843e087b90d9a1e0c2268409082223842b2851f09de13f48f388ec86770cec22381af07e20fcc445806d08ba21521f9c44901aa01c40378fc9203e40047f281e707960db48138339110d0fc619d844907e2168c2d38fe487e340e42d98fe6867701b476a81af00da0cec03680711d8e2034488890f0ba619843e186e302f10cee2d38ec2866f174415b92d725a210e400983f307e2099419d83371707198434b87b8835f165c0d7459d804a0064343867b1a4e0e0c0a641af835e0dcc2ce879b0dc205e41d086d58cce20522e7c07100da4f1c78e4599804a00640a9814f0c8e36f208ac6d50f85044e154806324fe0c2c5fa868f245a174c2e78113022a088434b8e090f72198440a41af86e636d42cc8e6d1706111c01f85510a3619149e3881b00e201bc01280191ce6183c30c87bf1c860c9486b90bb218a41340a684b3056e07ac07781bb125e06bc7ca8333213202242174e7381aa01c4869910b1cba07841eb81b1225a0eec0cd87611f712e0e2a8851b0c8a206c0398b831cdf390c86d4b838aa2146c322854f0a42206c039807100de009400c860f0c321efc721832521be413c85e90c7029a0adc0dd892f035e3e5c199909b050a2e0c43f4e6d8b3236d473684470496154428d8645103601cc72190b69cdb16642a8851b0c8a4f1c40d8e6d1c8642d2736c24b1b6939a615a93b09ccf37ac0f3848f1a25390e72e88339bd6344a37ec71f064116666da83731066390c728891d0b321e6c37e85cb0899390e0398e42906736d41b9881b088e222c42a902d0aa214644198e6184963fc2419c81b1cc2399c728836f1065399e1c0867b07b23f92730cfe51cbb03540f34d7584a24052445c029003219142108d8090ab038406a84ed0c1e21540388ffb205e174415b84b308e6037c013888b20560fbc3b585e704ee402a445c0711ff6186480880ef205e0adc23980df004e121424387bf1ede35d4138900b04fa2b34445870890ab11cc30c84830922123c3df88551aea37ac72e4d7581aa09e41c4838103ca3f6c07782a905b61c5c65687091ec1215606a807100de018c0128ff51f7e3ffc7b280ef1aea12ac01d885504f20e241c080c3032e07940e5909090ab01c48018fff01be009c1388ff304fa179c42a4e5d9fd23f8c2e882b70966037c01383ef0ed6179c1388fd89b6b0dcc07080df01aa01cc03880271b6a407c80d8ff709da111c23990190906183c80e902309560fbc15b85d10ed6179c13b90069b6b0dcc6da881b00e6154428e86451bca393a6dacdb5088e154428e90c89ca72054728d1c10ccd393e8a18e4b888e44f2673cce7001e10e2723c1bb016d0dce039806d04fe0dcc79e8e051c8e4f1c80d4e4784fe01b403983731e7a01bc83a8173101d390e1258fee9c7f065c84d819d1f2d374e0148019083d0dce71b844b04fe01cc1b98dd3278e43426e9c81b01aa07846f581e7036a0f646e985509c7b453405190b086e709fc71b880f10260dcc2a8481380e601bc82781731fc10dce322881b01aa07846f58372901f204c4074e398c9619fa71bc07304fe01b40388f1f00de3b9c26884d501aa153c2908f0503c2079c1e58f4703a20ce415a80a31de6069c0d28ebb1d9e022408682649c6b02d424f4e338796079a3d4c1eb17e90dce0f3856706e509fe268844904fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c4978eb7037a121c3df8f3f121a21841488f26864f026c08a807300da0c9c79e8f3b088a3d02193c11501360c9c3a7c07300da173e7818f09088a3c12193c1af0ad601bc04d806d022a1d3c19280d503ce0f2c5ed81e10362066c1eb83bb00e2092c19384b108ba1d8419b85cf0fc3111479047619d7a111475c445d9e66111479b43378112018c15480eb0b42485a193c07300e201b478f8f351d761d8478a4325813604540d7807300da0c9c481833710a20c942bf8f050fc23b3a192c851066e01b431d83251d9a1f84781432580da2d742d9832504a23bf2192c06d00de2d742d98ed90a4a3b0c22e85b10c7612c44288337055219ec12588550b4236741924b5d888a18ec428833700da1d3c3f08f08925f022415480eb0d95240e04d811500e601b479e8f3b1dfe11142d98f4091db16c433d48559cfa2432428c025003216ac2af8563029e1d3a421c06f00da3b942228ee88e9f01b47058ed28c7715ac070807300de01b401480250c7618c4236920b22d21514292870511d50cde03680250032191c32281531a150c960368063004a0fac19b8389070a0c940cb8ec51d4e3b040f5804d011210bc7048da6866f211c2a3884308222142193c09b022a06bc039807100de01b478f8f1b1dba3b1c78e8525088a3c842d585b1064e37d473e824b0a8e243412888470b423c62193c06d00e2347423b867a813706bc2b5807300e2008c19383370896026c87e8ffd221e222c2d990bc81370cdc02083270e9e21542d585b30b62026a192c0250032053204dc02301be01cc03180250032009c7f090cb1bc619ec1928e7d029a2434128819b125e3e5c86382710666026c86048558e9e0c9c0118115035e15ac42a807311da222c7f048ed81c2035430a84ed03ce07842a8888b22e615a428f4855864e008c0398e591bca432a3a7c33708960c9c011811500e6450c8198e850e9e39bc039802321b61f8673687a28e9f009400c851b029e158c2a845998d5201ea1f8c28501410cde1938023022a06bc0399139205239e419b83f121a239b45ae44298d0a16e21f8c073229e129c078854f0a4236d40398071221201bc84080d503ce07841e581a51c790cde0398115064e44e48148023035e15ac4458115064e01cc2d990d0864f0454039844708921d3c19385991c9d0c9e3a783f100f2112422381af09620454038806f066e420c885902d03a6149419387e10496094421443378e9e139419b474f8892111c0118115035e15ac47688551cf6035444590d31cda3a243a7488b9116153a476c02300e6393c72b8de521910fc62248447035e12c408a807300e201b403183f103a614944768e4f21f6183c30c8821224617440778ce7000523b60d78115088e112419b83f10a4a074c258856b100a23b42728327205923b63eb807100c62154476910b0006094489648ed900a008c445ce7b00e601bc2a885150a3615142ce87bf0cbe0c941b848558046222c42a902c87e301bc841806f00e2417c30790850ba2204219bc3f10ffa0454223844907e2153c0378337210616cc826433780f20fc4476854f0892111c0d784b1022a01c40e985250fc223d41258251066e442c214d0ed225a07ac214433780e2018c30785b321760cdc86b48ed8892111c08a80e101aa01cc72784ed0b3316cc86443f18892111c08a83f10046222c81688550b663f7a1f8c449088e008c08a8599227a0c9c73983f0864f1124223811500e2442c89e8521004a00642a3814f02a60c9c87681eb21a606bc2248447022a01bc84181d3227a01c488584b1034a06c412890b317da44b404584299c8610a45fa45999cf6038406a84ed0b56151c6fa87be822b00a400c841f00520064470811488bb01bc03681d31db104562cc845d00da04542728ed2822b3a4c0d781150b321174476852503a612c40388251120635d4248848b2002405481b808f07de390a6bacf750b663d82481c47311da074c12889030b66092c7ed80e9007601c40318fd708563f52481c903202923b60378fc90b663ef222ec59900da117408a833b081206bc03788ed0a4a3afc42a8fc891db1664036845d035e04542588e9306761024038806f11da21547e4900103a635d47ba848b206e0fbc1289015011e390e15480ef00c6000c96b807725a2044c21c8011043e09926bac06d08ba0cec204885508e635d4481c0e9007601c4800806308563982476c06d096201bc7698ebf11da120c24881d31da23a9c03680711d8e018c30786191dae3b246d492d1112123b6044808f1d4e122c7684599822a112403681af00de3afc29280290032108428c806d08ba0cec7618e430a8e201447a81790dca1f1433341159d260cec0d780d500e601b42bf81150b3240cc481859711d9243e28c867a920701cc0368ecf121e01bc7e381d3094e03c403180290032240c36586c5083e11cc26d4e9b83d60882487c07100e63ff415482512025240e07080730112023c7b888b720611666039806d0afe00a400c851d083a166434293c6822b01cc036857f022a16c4481851d121d240e03985b31fc104560d7807301c2035427693c7090640c426684091d36240c333811508993a6e03985551c5a3f4a749c02900321084749806d03120cec28e8fdd1d2f16cc6f24e9380e601b4713851d1d233b2c80d8449203d3a3632086370a89) (ReplayFast.packedGroup 6 0xf420583f3228603c41b985a7228a074c253844d071a49dc0b083331b1a01cc03890fd00da018c01382d105520a3a1b9c115021e01cc04d803d081601bc83a817307e6450c078810d00e243f40368063004e0dcc8a281d3094e1134376912505520704354828f8df2023404491191f66095c147826e8ddb043c08a809b00de01cc83a8173021a00f420583f3228603c41b9914503a6129c22680d5079e07940cd8e270a0e370a226c06f00e641d403890fd00c60d7489a82b506721f6c9474373821e01cc08a809b007a102c037907502e60fcc8a1807121fa15ac1b98911089a1bb41c6833906ba221a376c073224a44d41e788c107821f44333444d822a026c0378073021e41d40b9803d08160fcc8a1856b06e62444078810d00e243f403682d10552070435486ab0d62095c93b884b251608147138b9d0a0e04f46c282dc87e701bc039907500da15fc07080d500c616cc10684ed0c1e3ecc2418619228e0224074914100f6449415684af0d521aac35886f9195a4a2c0e982dd228a0eec45d439781aa00a400c80b9083a066c5ae420d8676035400c892d07e5043e409833b013604542058251007a01cc036857f00de3a5c125820d02e601e4844906d20b20e5c83f86ed1f0a133c22681a7021e4102376c06f00e601c40b99061007a03540318089050a17040cd812f047a366c84586fb094e36822e0c28503d60aa43a5820f07761ae437d92c11b36088418c833306e11136037807300e24184154806d0afe0cec74b908901aa018c00c84cf034e113482086ed24da022c0e6928b0c06128c16d908704f2122c05d44cf81aa00640ef81e1016e16b4420444d80de01cc0389061055201b42bf80e101be018c013819b034e410404581cd113e41a445b8271210e09e4251921707761f7a1cbc06f00e601c4830806d0afe092c82c81eb05520cec06a83cb120e077c199819b04421bfc656820f0fbe3e12107c2850139083608a809b081609440398813007a01bc22680f100f61aa493b820f041a41b40868b9d1b0e44ac72e89070b4e0ccc89881d302c1083e039824b04a200f4038806f20c243dc086806f00e601c483080f10fae018c03d86a924ee083c88382ab03a21be426784a30ffe1e3c245910c841f01bc039807120c20f2c4838e5d0666169c0b081d3222108360788815007a0aa40e086a90d561ac493b925b0d4e4a2c12587ef0666194433087c10f8a1b3c375890715a208341df82dc841b496c15481eb04461f5c039806f00c60ce41cb85d50b8216ec345820d041e043c142812d20823e140d387e4872f0b7425483970df12b46039806f20b243ac0868b9c920f037c3f9c3cb07611fbe039806f0fe6241c110836d06d6416400887fb0fde2e746c2444d822a102c039806d0afe204c19d8e97102a10241288071221e44bc22682a901de1b343e0824b0cc243bc32889069027102c04d812901aa204c2a881e110a3153c2b3885090270454039809b0816204c56881731d0a01b42bf80d50b5a16d433d83d303be1f7c1c491870fd617d43ff4ad180e601bc707908890272f6c409861507a62b425edc645114d2b46039806d0afe038406a867b0b5e13b42b28550902716cc72e477581aa15a43ba47df81aa397456881de881701cc865840b04a2431a205c09b00e6432c08a80250816066c71f809b022a01cc865840b033604a44098071217a0704358928b055203bc06a8019271e02da205c07300de413c0868129102601c485e81c10d521aac4258cad01de00f409d850717b6436c5f690d1081a102c04f8f97049642dc345808f0fbe121c86c4bed80e600a400c841d08e6124404f8f9697b701cc0148019099a112c2108db496bb141c09d48ed8a321072193c5ab11d90456039806d01363cf408a83271e0924be2728d42921b035400c828f016d222e04681ef0d1d0c9e039806d00de3b9c0868d350afe038406a888b064e39746f583d9121a3d448b884ec921b3974036807300de3b9c1e58f4703a201c478f83d71e6a0aa419c888b01e6243413280a301123bcc0d38eba921b01b403980e1094e16447a9432780e601b42d9806f1dce169c7a981d31ea2129c2da810d1116076c2b180711e3e2434779808b064e094479a80f3014609948ea8f46864f01b40398f5100e23c7c69a857f056a3d1c1d98333064d243603680731a6a15fc0d4867a911701c4039806d1e3e01bc77380d5004a08f40ef81e11ea60f5c1e585b31e6a3d1c7a880f3094e028c6c1479d8086067409d45e1804a06f60d48196835f00a400c855f1c8d04560368073035e3d4408a806f1dce3cf469a857f037a057c0ae8f050b5a16d42d38f53094e0c9e33d807100e601b478f80df01aa018c01383d303be06dc1c48ebb04e2022407692fb1e510c962f086b4837b04540de85ad0b6a01c4039806d1e3e01bc7738f3d1a6a15fc06f80d5004e19ec1e981df070e0e240d4837104e23bcc199879d1e5106f603680731e0906be0368073022a16cc78241158a42153a04dc07300da06bc2b5811501360c9419381bd121a15fc4458ece921b18ec07080d509da15ac44589038aa221862a788558aca214627e851e837b038419280d5064e13b404d8115035e01cc038806f00da018c00c81891a523b2c79e8f1b1dc23cec25881d30a4a0fac30786190c22208479885d10872)) (q (ReplayFast.packedGroup 6 0x1f64217421f8052006420f844900da087c024827e843f01b42248ead09163c1c1f78473067606bc252810d011e01b40ca82511dfa03cc2cb868509b619ec3b8824b043d0a467138291066d0d9614c867a866f14640148019083e0264266849a864b0aa46b24297852e09fa14cc3d91cb90a5e0f582a907e210ac35c815b06c90a4601480e124150a2e2d1858c84ff092c77b421f80e201b4031868f043e09fc0f781ed1e1909fe038806d1e2e07ac787421f81be009c1488270841b0ccc6ac41c180e201b43f08f1c827b0cec09e41158cce13cc35140c7813604a40638df700da0624087806f022a3b846cf8447089241cc1068dee822b026c09480c71bee043c03681730382045429085251e86169c2a741c180da34a404d8129018e37dc0c4810f1c1a111474b8f40822b070403680c7013605cc69481291bee062408780d5041a3d0425281151e26087c71181df035e16d42d38f4303a609fc2398e1d0cf6066c038806d1e36037c0318027036e0e2475b827101da027c1928f2684ff16d40d7806d1a52062407080df005200640138d5711b619ec0db83891d6e211c138847908d60a04795421f80520064145827f083a146410f428b877601b4063809b02e606240948df71a5208347a08115021e12940388f1b035e169c0ed8f43099e074c75b83d5066e3cc213fc0c7013604a46fb80d503c215a410fc0c7013604a46fb8deb00da05cc69481891a25083607080d50b66399c276411580da031c04d8173022a3adc04481c100e23c6c0948df7021e03540318029003212940768e27083e11cc1068e2303be169c2a3819b1e8622fc47a809f03a6199c35a87c50df21bac15482b507810836713851900da031c04d81731a5204a46fb81891066006401385b51082349c10d411580da031c04d81731a5204a46fb818901aa04520e0c06d018e026c0b98d29025237dc0c480d50086012c0248eb71e763c4c08ac115053219ec2da868703cd031e087809b00de01b40638ee1021a07047a084a5043e074c292827f1e62083403680c7013601bc77081c11e82043c2228f3b043e149414586d310960a5c713806d00de3b8408680d50a0e04ec0cd81e10633151c402427f80da01bc77080711e360aa40798e1a843f0a5c063806d021e07047a0807100de3d0c2d3827f12220c64443835d071a087a18cc91100da01bc77080711e360ce410f428b852e031c036810f03823d0404d806f1dc204340388f1b173a05847a185a704fe244410fd1fd1225083602482471e25070603680c70382087c36d875b1dfe043c0368f3b07d601bc77080711e360384039860f104212cc2e8820d0871087e07080d5052e16cc276810f00da01cc0e080c7052e16cc30788210966035430c8f3100e23c6c308806f1dc2026c0868b9d1e723cec0258d290312018c239828b1d6e022410f80eb090a1efc1e38e1703ca1be40cd86b5013d0a2e249828a852f01b40638efe851716cc3df81b7078e461210fc10f00da031c79f84ab011e11cc04d81c11e76012c1f5806f1dc204340388f1b00c60a2c30886191c5a3cc477780eb039649fa0e0c09b00da01bc0638ee1021a34a40c4810f027a3adc02181c108e6120c2478f3f07de3bfc14586d3043e072c77785e10f7d0a2e044807100da3c6c06f8063004e32b4347888b03d63c9c789827104f20a2c05080eb1e61087e063806d013601bc770810f1dfe04340708163041b14842928dab1e85070607080d500520064276841d0a8e01b403780c71dc2043c40285250b463d0a09ec0e101aa006424884ed1a861a140d7867a818f031c07780e9021e1124223806d031204f489391231f520834861413d8c32031c074810f089201b40c480d500e600647278e5f1f6e36f408a86170cf60a5c3cf41158052006424a88ec818f026c01e807b0d560454063813d0136043c224806f20f204344258cad007a00a40128019043e10741cb85071f6e04ec3ce819b0381087e012847309163edc04f819b033a07060cb90ac827b026c087844900de41e4086807122021aac42586a9007a018c01480192292023c1f7868b111643a488e8e270a0e146420f813b0336243424d40c7822a07043558cad0d521bdc04d803d021e01b40c480e101be0354038806f004e0834063905d1f0616cc276860f08e6120c30c907d014241dc83584b30ba20ab430285e704f209c483340c786761aac42586a924ee026c01e810f00da062407080d5021a16cc2768483091e18643df813d02c6059406380cd0396087c2f090aa843f1aa492786ab00e2018c1f784390d1e087c71690a2827b026c086803d00e201b400c80270a421524283813b027a066c18c918507020a3e10d825683830704087844921990706037810f08920a3c406904b038215ac729428f80de168c82581c181361aa493b810f021a433c0b0c1d30a4a058a08ac10f088e01c487d8449227a1ac494586a924b6037c039806d004e183c30c88212246174415682db159a09e41389116821f026c07080d500e601c4037806d0afe045401e840b021e396487e907502e6058470291430b6613b430784730c32451c89282ad01de070435586b1195a4a2c16e83bb03ca1dd40cd87bf013e06dc7d94161813601bc039810f20ea04540b9840b007a0fcc8a180f10b32043c08a809b00de01cc83a8173021a) (q (ReplayFast.packedGroup 6 0x3b43e7463b857e3652316c0ed11f5185e158873a8c2312ac397429989460a62302c5691c6917763438d4e8ba7047c1d445c18732476a2d8c0fb1a8516ae074870888a3022c0478dc7236e37140468dbb24ce36e4a0184511b99168601380df04ee00948b4927900de01b42368455022201cc2bf802901c2482c2c484ab114201c423b82a90c7617742ca8521039600e496a92bb0f5a0ee2267c4851145124e2e883c0890b022c0468cc888bb132416380e488a3174448b444d898a14d43d7442f83b620da215c0f70f3d102e320836287a703ec05e43c197c21cf21b2c1ef10d50d4e32c864f0caa340a19dc65f087d083e01d820e866f07ac15a8220809f03d4027421f8c96087a193c3f50c250c96343861a85330fb423a845e84ff07e4346420f81d2237403d420b81ee4b220e0c4c10b2106ae0d58196835f158c1c48d1e827b025c037835b06a607ec3218405006d044e02d80b6821f01548c640c783c221040ef409b8b762e0a031c5d11265008e037806d004611b4063810f00c6026c09e8d0f1db23a5c14c8113121e154209ec06f00da11b407080d5005200642238449038204f4276811320a2107414c890e827b111c0e0844900de01b4236813d0f7e111c224813d038201bc036846d06ca414209ec0d500de15a409e81e120a104f60e0806f00da11b474b848f209904562b481c88137018c011810f00de01b46f5809b088e3b6204dc0c700c637ac037806d0046043c04d8ed91bd601bc2249051007a19dc037806d08da038406a807109da3a5c2398115027a41147bd8251049603a4824832520850456037806d08da19dc74b904c80c7008c063810f0136045403181ae838301bc19d8da480c7111c01e85a30b66018c060806f00da11b40388025209a4114829813d04a2092c0e78f7b2092410c81d819703361702031c447007a168c2d9806f00da11b40388063209a4114829813d04a212c47bd9049011203a4154927f0df232b435386a900f6092c82181eb050a083c097820a835f04542d9806f00da008c76c411580de008c036811508da043c089833b035e0354342867b038221041c481df1db107060118115021e044c19d81af00de01b423680c704a23b7c1258edb0d0a19ec014801904fe3aa414288590fd607044238547084109fe06a806f00da006405b81b71db1070632786610f861b8c0bb4115821e008c089806f018e026c01e844920a201bc0d7833b049616d482d825120de03bc037807120c601b423680d50cf60f4c0ef87df033617047c3411380de210c22384492105008e0878073022607042238449004609fc6da85a71036074c08a427f821e0704224809b02e61b543e186e7066d008e0e0802304fe2f6c74b43198c8a154213fc09b022604a407080d504fe153c276829790aa1542148c5650a3d09fe04d81c102e61f5c08784470226031c2d1827e822b165c04d81c102e6043c223810d096214940b083190db620043638815022a161213fc07100c6435485d81d309621494128800321890706089809b021a031c08780d500da0064148827f038216cc2d885ab1a2a094477e867b125e01b42d98d15052d070604d810f018e0434089827f064e01cc037874f0b4e07041cbc62d0c5215120e0c06d021e044c04d80c704fe1d3c2d383970b5a16d408683270a420a440e043979e9e11147ac41c18962074c0e080d500da19ec12883d308ba077c3ef82a9070e1d841b8808901d61eb2193c29100da1534322855f064e1d3c2d383c1088a3d3c292839711d6111407080d500da00a400c88db08d63d2c23c85550ec23bc41f9c1a701710f062d380e100da00a40128f591e9a1494475839711b611ac7aa855508f63bd43b081a7032d0e5e2da867b230e0f4c3ef432781c201b401485b30b463c2c12885251dfa23ac7168eed0aaa3c1c2358487052f3ab46ce832684ff153c09480e101aa154427e851f0ace15940f084ed0e9d044e063829106760a5c1cb81130aa20a646f5890e8227044c204809b02e6114436687c100e20cec74b806d1e42043c2d38f590a4a09fc2a388f111ea174c330427f8b6a06bc0898409013605cc22886cd0f8201c4063833b1d2e01b4790810f01aa00a400c841d04fe19ec2e983d30cc2077c4728387026a21e21cbc0c705220cec14b8e970226037c06a8027102a204432686610f761f0c3e2871f0dce1bac19b81af0b6a19ec1e981df0fbe1fec1c483870fd609c43fb83c304f60a147d34297818e044c204810f01360a5c40a87fd1022148432686610f761f0c09c86e7066e0c64400880906e713cc28543378b3e203214bc2910676043407080d500e201b403181731df23c2409e82511d5a3bf40218d9d064e13b42398296864f01b40388ef90552022414883270b46377c0e984b10a4a099419983391c3e3c02148c06d1d0e065213fc8e3026a04c4415421fa3d619fa089c10f0892031c0368291043e0cdc75682511dfa374c239848b1e0e023c1f7827f021e112403680711df203cc06384a50136043402481eb0d16044c3b781d31c6e136a19bc33b01aa00a400c8e8703c237ac14c8337121e107219bce87067645c210fc291021e1124063809b035e087c2da833b04963a1c25280d500e201b433d825107a6077c3ef8389070e06a47588eaf1d6a0dc42d08eab009207ac07982a90666) (ReplayFast.packedGroup 6 0xb9c30d441d80be1072767d1f51d9b47240994ec986023b1e09791ee9d8b0afc4604ec389e604c4760c50d239e47d275fc2c11b290bee17d8e7c9d7b15c48ed4ebb8122025c24e4eb98706076c68b4eb1a4b21aaa756c38303b62eda755c0d703cd333602f8152922733344898cde9d0b3a1462c470181aa038427644078a06101a107c20f1e710d4e1a987009be7397430d42e185420a8c17082768e3737cc77f445b8aee1c6c22d4ea9899a455a751c27b10711fb688987ed21c92a2604b8ea287330e641ca8a889d4b0e541bc4935926a071238dd2250e3609f42654659808e1962751c3f7006d3a862b591fc9d3b04340b14e978d3e0f8a749ce6d15093a069128e809d13482c01c4e8782da0d8a2a9c7312702154c1bc4e679cce2b9a742cc1b071e2ec273ec395077d211618688449b7b36f477f4b71921e358a352c64b0d4a47725b2cb6516e139ce09186429cdf035c1da4e6d960209845a84e679a0a098460d452f8a5e14dc8d0413f827e00da188c30f062200da729c3131ca5398629f85330c85397606b80d90c15394e18a80369c9f12ec2764cc78e5a00e2001c06900052dc65e083a316e1134e269859e922715d4663490982920cc247bc913121215b447b45058cbe141418a86429a3f158c68f49d7816a0df24e4c64106bd271e4e389cf0afa27224e6c9d70ada27325b2c399072a2d92723c0d903cd390e18a835e99af15a424e41fda66e0e540fe48e791ce47725fbc0a903891c063268cd688cf465c5fb8467233d197632e84f508ae15f429487010ab138fe5b7899902be30f271ec20504ad38de11483629c6b0fd421f45298afa14a2716c36f1a2d389e3448d269c3f383c194452989ea14a23b8d2a30ee121662f9885889bf139c26f80e49b8b37ac6e24abf8be22afa70ec68705ce0f9a70dc4170a3d385e343933c9c1f084c10c80369c1b17bc6264b8395b617bc67e4ae38be617ac57146918ca22e0a08ac65509ea15f43488682816302c408a4e0b85fe04d418e4ce799ce33fa704c17b0385271e2b88575138d37de20883729beb0efc17dc2fb06391b7e38f86de9bdf130c201920a9bd713046b14de5995e103426991d906e5377e02d81c698db194c63644fb898211aa27cc135104d0b4e27c84fb05a537368e086649757192c328864d1755242e06981e71215371e0498091038d37168db816b0a89370e0e181c701ee079a45dc8bb093936ee15d82709b43192c8f744ef89de18946d04db98afa38e26d9c4c7030d369e09491ee9b43478428f455d82f615723c5c3f708dd1c06380878a9b3f192c3288bae917b22f41904d9d95221fc44b04d9b8be62aa2172c2e504ad36460978720999b15f42b88ccc9b1b15940588419093d361e2df8ca69b0b077c2144b878bda2e1a6c1c0611afb017428f46a18d42198a6bac5f705a2186a6b2d1c123b9354e16883c29a8717c458f4d138ad247e2285c4110a153446030842097070bfc5c14d0b8bda326a681c1350e9d2d262f88b4899f333fc2f88cb099cf17bc56e4cbb81ee02da65cc13112e9329e21686650f821b3c2ea4bed8bd62fb2623c2ff0cb61a5a561cac3188e17cc65d4c478bde2b0e56085eb15852fd653b85ef13f92f865f085eb17e92f865f08a6e9867082446dc8db22c52fd62f989fa97db17bc5534be18bde27da5cec09903452d9e17b832496bb13942dc4ad195a22a0e54185f316912b462f585ef15012b362668abb8bee186a437c2ff0635100e201886e950f2a1c56685f30be22aea566cad90bea329a543c5ed0bd617bc55c405980b202e24a8c2d1053524ce09b874f907a1d3a390c3990e4123ee47d8cfc925f17b42f58ca8925b17ac5774405880a171248dc137107a1bf2488c46b121f12dc261861a921b2c9c2f68b488a1f477c28749078be230b247dc5f1195d23d62f68c2891bb2374478cb490be22ca2476c3fd097e11aa46ec5ed0bd62c9a468c02311a1236e17f837a91830b3430d47db87021f6a45fc18314811bf637e8664917b47b433348bba416138424f48b78b3646fc33048a38aca106468848a186da0d72448c38f1af9222e01188d6910f008c45e486b873235f2424c183017d211e071920a908705ec6644835806600840a9481b9036199a18fc2ff063d20ce32586dc905748fc33246dd826a1b72410c5eb19c51a0617682a28caf195c1cc8680903715a43dd87c302721b9c67c4813820a07123fec4e50d0a1ff20fec1fd107120461ca91dd239620e2406d34102651d3e33287bb0e3e04e43a7480586f6199a390c72123a520066c88eca8fff04dc09a89508ffb0bb430d46fd8dfa1eea3fdc4f3106a473428547f799ea15c467547978bd630c23c3c7870f2d1fbe314867a8fd7138426183248fcb46fc33347e18bf21f323efc395181d1b5e36b87c323b91f6e17482a28fb30e0468947d785e20c923e7c64b188d1eb601188668f3f494c151479d8046232a3c7c5eb18650bae17582a28eeb129c956476b996e17ac65c4761968a17ac5a3474fa3be14323a5cb4b0bd62d4239ec5eb161116762d0859c8e7703c448d472f895e1daa392c6571aa51c260e68a868193073406446fb8986482a37bc0f11b651bb604488908dab01a46d046a783a61c921d6c2b107591a8e080873e8d1b040c5b343f1808a0fc20c8c1cf03211a2e32288488cb3)))) (q (q (ReplayFast.packedGroup 6 0x130c7bb8f731b4620540e981cf0a423d746af8f5e96d33e9c7b480f3007e01fc354924f09423e347bc84c909863ddc7b9808f102a14842928f5d1e4635741aa8f5f1eda07347c4484d81fa35dc7538fa7007e3eaa0b7c16f1eb910ce1f784ab102a10cc4268f790ba209047b2484d8a423ee45b4884d1eb92da629085251b563dda426c0fd02da35740b8884d003a3d7c19982c1059a0b1c16591791ed23db47b38f651eea03cc0f78b689f7314842648f770a4a3d740b68fad803a463a7d5c0f100fd3e9e22484451d4e17fc7b74fa584f60b6a1a5c34b1ed53e8e1a38f6a9f4310ec7b84e77811a39da7cfcd591ecd3e6e7c98f9781e60adc22484929f2b120c7b74f939d4e09261248f6a9f233e447b681cd03a23d7c90f8f5c9f23352c6a483d107693e3e1188f6a9f1b3da415680f30892124c7c5cf651f0308fc7b54f7d82d6047c0b88f5f039e3d4e29c8f769e432ecc7af4e8580c63dc25b2c2551ed52afe2e883eb096610e2399c7330c512a8e2d38544952717c4596495992b2257c2fa89b293df17cc55f49598be617c44ac493d93de24f253fc4fd1e4127d61768f5293df17cc42b47df8fbe313a1ccc39915260e3c55149c596ca3a124adc95b050209ec7c0495b9efa09f482b49539972271249ec93d12a627d409a89ee92a704bc0988a7e927b256c49e813712a53bf677e8fdc9f130aac42f47a581e21e9447d4d3f80b6191469f48fb88ea23ea7c3cf59054122a645484d89e57016c7954f85802610c252ac94b14aa04d45054cb98ffe32e4508477d89e61df42ac4c6d8caa31b27c1cd27070605426e3c149070e159c6e3450d89e604c42864f7ba2c6472c8ae4f5b8122024c2b38ef49eb3006c0168f589bb31a1c69345c19bb217027acc2ed04353c4604b809109353ad6140827d1fd93ace0b9901685f70c0417d4eaf9d663c44757827b1d693c4613e82811e213d5e13087ec9e4b14840b64f0f87023282759ceb31e1e0a147924317806a00cc18b4f5581f202e27a9c385042a0a6a096c305025a0c727a8c395101239f26dbc0fd1afd036e6db80da9e9f19142a64f4d821a074c0b14f4b83363802416c7a1105a188c2e64f4981e203bc7264165821a05927a3c5cd0c460c6a7a2c0810d931b2440a4c5b8be2316a79fc2a904453cde1258d289e6b12445fd4e0181da205423c8e009e6732b404f4f2f845a095a796c1d11d393b660788ed89e5719143c24f2994b204d45074f2382d62736018822c938f271c4e689dc8bf703cc2fd4f21920a151278fc36f1c2d25461c7915d077a09644a84ab78c8a0e2455b4f1d8a6a10ea3dbc01f0f6d3afe2648ebe9dcf0194033806b1dcd0b5e16b936a9e3315c471c4f178cf20a7a78ace8907ee00e2789c3a3060e0dda77ecefd1f253c3614280eb23613c2e2b3851e91fb0dac47e4f0989ca25324e4c6351391124e25984929e0f03a403f4f05858e09da781c4b908813c06312852a9bb337644114efd833a425a77dc03102993be608881629def04440c64ef587060712779c1ff04e10b5e9ba82d69de3490422a4eb1856a1be271ec03b00f9291e00e8a4686f30c1c1bc4e23811a022c7c645fb855a17ea177c1ed04f60bba523c033083d28fe04682a704f6485a51eca47147e15c451e4d5d823e05b2570c01d2319003e0078a97802a1d22544c3f709f529ae0338069068124ee1c082e9053524be13582568eff03bc3bf807e92533b2454b48fb8946136247bc06104351b5e27886d70a1923ae0a48d5c91d319342fc867e8f1b16140c692590f19160e2c1860291930dfc46448e58bee1f5a46fca67119f17ac535436986d2478a464c36911f922ce1c082f10d0e0f8a44ec0611511223e49788fa90fb024c082929690f307840ef856107a921b60dc8ae090c703cc26c485f80ca4f2a40cc18d1d6201f240ac4ab07de10c21e8c3d1078e19ea3dac1d30f69202640a87408e570e0c3228ab68d3703bc03f45758ad6166a184c6550e560c2206fc88b01be221c43c88d10aea20242b888188aeb21e434d86490aea19943e286eb01be01c403683c305a20dc471181291c7a1bf234dc65f0d3515d643c88d10aea217c8b187c50dd60efc1c788628aeb197c2ba886c90f3192445b88d0902b1cc431440df9116234406f8649116d1f6617f8ec68c530c041bc40df91a2037c01186288aeb15d443e469b91a223dc2ba857111d518a6466857511b103861c1819681bf222c32f80df0f5a008c324888105fe18a40708da710a9038601188d911a2038406a84ed119217d441f87d70bee087c2b888ce8c5318a46e980230b42159446985f30fb220fa27cc69b23ed037e32f84f901be24a2288c1370a21037e43c88e5004a006440a8153026a223c49d80df00e601c445983b902660e8c38e8ff9204a45942e88d9689f31eb432488d10cca22743dd813911be23a427c881891bf15c434d489d8c9219943dd871f11be202409a889c9ddb43f429291028c6718fc31983629dd70c0434b4ee981720a8a772c2c71dc707fc13b46f7894a1bda1d6c1cd0759335e05a8cd69c5b0dfc716442f8d1210ba1f8c0eb07e13b7e08d816c84cf019c1334edd80ce4a3a1f0c38307c13b6e2e88da9258e089276cc44b008201f2717c08b1c5d3b5e5488ed58be62e8a6a6c3851a99156e27a81830ab53b4e1c2867a9da3) (q (ReplayFast.packedGroup 6 0x3147ae810b004a00ac0738fe101ca3dd425d84b71eee1a9c7b94199830e3dc40628f5d0116072c0858ee504ca14947bb80670616061493f9259113e0e9c0cd83bb03323d8213dc2bf058a3da47b38fd51ced097613d8f6c820f03147ae80250056041a0c3c033030e10f2040d1a50d5e0202083c25d020e3db4a1f83391ec909ee1e58794830f061c19980c51eba00c4071822d1eca0ce47b68f6b24423d820c3c0c51eba3b94085803308ca128426284bf09723ddc7b98f7503a6023c7f082650a4210fa03fc18700fd064634d8187800a088208fd22b06c9032619c8220818b3b940858033023e3d7c04580c5030e03247bc82c1059a0b1c1658f691eda3d9c7b28fd506ea01a413d8f71152e3ddc37d8f73032212b4925427b818a03247bc82cb1eca0b0c1638f6705823da41668f6d0d3a3dac199811f1ebe0dd47ea824b1ec60a7413d839905dd0b0e06280c91ef20b2c7b28069023e3d7c1608f691faa061c071808b1dca00cc9608fed25ad032616186ff018a03247b482bd1eca0aec7b381ef08863a12232c03308790b0e08f8f5f018a03247b482bf1eda0aec7b38375057a3d940f780e31dca00cc8c5826d0bce1842064c0c908863dc2064c0c91eca2d947538065023e3d7c06282c91eda0b0c7b38fd5030e035c0458ee5021612cc18587092516066c23283bb03be3d82232cfd51f9903267ea80c91eee12d423242499faa17443d4824888cb061c034811f1ebe022c77292d725a20c2c91684431ee217440318747002a0ccc21c852102e1110e06280e30eb903262a08fd5030e047c7af808b1dca0314071803301923dc42e88442830f0314071811f1ebe073c7bb85390b2903262a18186818b03247b880c51ee614f421d40c988ca3de40158025019203944e68f651dca3d840738b651aee118e7d384931d4d03160628f6d08c605a41dc446388c63dc4064888888c711947bc89cd1eca17442314465819203149ef8f6c88c700ac01280c901ca039c4e68f651dca12ac7b08b651aee3e9c1e08ea688871d1c19987b0819327347b2870b1fd23d9c2508069023e3d7c0458ee508863dc426284bf098e3ddc7b98f79039e15542f386cb02320322221c4431eea27347b2870b1fd23d9c2508069023e3d7c0458ee508c63de426484c31eee3dcc0e7855507de1b2c08c85e308c9118e0f784a1023e3d7c772801d00c617443838e770eb6073c2318f7707de13047b944438e163fa47b384a101b203147b689cd1eca047c7af8ee5005612e422184bb1ee23de47bb85d1039e39da385c0c51eda3f847ba8b651d4e03bc7b48f61079e4ac2231c0d90e16463475340c9894200cc00e846508c60fb4239841f1edd031608f8f5f021600c4062876924da032426484c31fce3dda7f6c4ab0c23482c7b940c9806603142c3811f1ebe022c77281cd139a3d94034802b004a0394308830b0e2200c413b8f6703de185c2f780c89fcf3dcc0c883751f8118467f386111eed3f9e54b8f71094a3dd47f384ab1ee53f9e27484fa952f150c6d94769818a161c08f8f5f039a27347b2806901163b9401986030c223ddc3b484a509463dc47b9854308751da6062811f1ebe07340458ee5139a3d9403485870c0600ac01284a10d6f0394309cd771ec1184625889051ee1161e012802b01ce3f8407284bd1ee9031608f8f5f039a042c012802b00623de430980e71fc203947ba84b9097612dc7b88f771ee619f42aa80c50ed218447e040c59fc23dd425d8f77096e3dcc2aa80c524da1adc0c685870336165c8d48f608c273de408f8f5f039a27347b2806901163b942a092d725a2184c290853d1ee2174454b84388c2727347b280330c26174421f8f708c27047c7af81cd139a3d94772803104ee3d9c73b85418242047c01984b5095212cc7bb8f751ee2150430949cd8696273211dc2411d4e08ec7c64fc184ee3d9a2c9c7b502ce3ddc29085930b4e3d82772cfed1dca3f047bc4ee59fda0a9408580311fe612f426384c909863dd47b88f771ee608b41998ff51dca3d7429287b5234e2052772c0311fda0a941168d4b1a92048c1ad83551eda3b947f34ff588923f4a7f9c2a5004a00ac01880e504ee3d9c1538ff185f23da27f7c5210f5e3dc27f6cf65055e3d9c1528fe9806209da1a4c1d51efa0d247b64fb9856e14942e88fb89fcf0ac47b34fe5a45a0d927f1c6c509ad3f860788fd29fbf00848c64fdb888a225a7ecc4b5095a3de47b983fd12093f5e3078f789fab03bc7e9cb651d4d3f3e2f48f669f9b0ab416e4fcb8abe147a7e4c4b3096a12bc7b88f771e3a3dca7e0c2ad1f8108de11b8f6a9f8f1ebc7b74fc581e2217a7e0c23b1ed13efe7b4887584a23daa113c1d100ce0ce443a92d704ca4b04008822690eb002c00688749f7b03cc15282c9058a3d947b38f9b1ec639d48d78fa49f770a9415e82bf1eca3db40f783391f73089c915887e9f4714d47bb4f89854e3e92739c1211ce51e4e0b58f5c85af0a9c13d879305ad05be290852502dd3c8e01882c91f4608b21e4c3c91ed509261248f629e4311242d18f749abf12f414549378eda24da219c1eb055203cc26484c31eee3dcc7b0808f094a01ac7d384330eb24b4491692d70442074c0e783331e423d725b4cfa700d63da4079803f00fe1aa4927925b16d23d9415481eb1f2e08847bc83330992) (ReplayFast.packedGroup 6 0x3efc7cb8f79084a01fc03182491eda0b34137828b1eba23cc0498f5f039e047a145c2cd00c6352c6a481cb1ebe3d8404980e50c1a17840d5867a84df3e047b281ef011a12945b28ea708923efc1548fd500ca018c37c92d7274e1aa4960852126de08840af825c84933e047b281ef011a12945b28ea708923efc1548fd500ca018c12492d7274e4b042908221067209760b68f5c849312945b28ea708923efc7c08f650552018c0e88f5d048a0884383925b0d521a6c003816d0a422a32122c1d11eba0ccc7be4243855a49bc9584227844e3daa11dc27904fd089e1a481d31eb905be020816e830f11247d5416f88961e920b3c3390f25047e99c8f76818b1a1c768407f9ee23d9403f8f63023e3de47cb8fd280ff0aa40358fe10942018c7cd8f79098613247b98f77011e0fbc7fa80c506161be496b922d0d524b44218816f066601fc7c940c580c6074c7ae8b65018a3a9c40a87590eb648b4359810700fd047e16880e308663a9c5b48f60820f0ccc0b540cf87ea2412062cf2500c700cc0c38f7100c612847f64063804a00ac08f8f77020e018c7bc84c901ca184c7b0810700c63de412e811f1eee090c124823b1eca061c7b880c51eba019c772802500562d9475f8fa71d4e3da49d380cf0eb21d6c91686b30322056c9b740cf830e3dc47d380631ef2047c7bb8b651d4e03147ae8ee500ce0924083824304ba4e9c2648033102a10c47b983eb08d63dbc2448f9080c7041c08f8f77004a018c7af81671ed2033c7ba81871ee208ec7b282431dca3d845b2846282cf061c7b8823b1eca047c7bb8107004a00ac7b08b65048a3a9c7cb8f74820f092411d8f65030e3dc40628f5d1dca041c1378f790ba2089c7b682bf058a3da47b38fbd1cea3dd4383875b1b522afc7b984691edd041e071824904763d9408f8f77030e3dc40628f5d021603047f08fd51eea3da408382c10576059c7bc8f670db217447f2426f849208ec7b280c51eba3b9408582cd058e3db47b381d1067222e2124c11f1eee14841248fe104863dd4071828a8493061c7b880c51eba148411d8f65023e3ddc012802b049207447b08f6d16ca169c1e48ea71ef209bc1228f751f2e3da46ca83cf1c8d09be0718daa84930af40628f5d0586057c19982491eda061c7b880671dca4b5c567836504763d940628f5d00ce3b940188e770e923d9c0f5826f1ab23d8c90a82790776485c7b44365885a4dbc7e942c38a42047c7bb82c31ef20f247b04249830e3dc40628f5d04763d940338ee50672092412e92d7159e4b041b2842d066e01fc7c98f6286cb3b9411d87471ec90b0e11d8f65030e3dc477285d10e8e0af608f8f770066023c8cf8f72849300cc0718249011e1842124c23b1eca03147ae80671dca4b5c96082491ef20b1c34e8f668493061c7b88ee50ba2089211dcf6116ca3a9c11d82bd05963de408f8f77030e3dc47c6917d1ee908ee08f8f77018a3d74772810b0062090c11d825d045a0ccc13281d11e463db211dc249030e3dc4161823b1ef10b0e0628f5d058605740af811f1eee090c0c38f7100ce3b94085825d0992180c8d2859285873f4c0c38f71018a3d742908249023e3ddc1218ee5021600c41b282c303a23d847b683c91ef2490c7c643c9899236aa1ccc4c10b190d960c38f710892047c7bb8033011e00047b9807d098211ac359858d08e61b14164c59709ad0b0e76e83330459092608f8f77004a00ac7ba82451ec1090e012802b01ce3f8407284bb1ee90666164822c823f3e2c1248f69030e3dc41b28f790ba2047c0628f5d0332090c161411f830e3dc40628f5d02160aec15f8f671eda0ce408f87b486cb09247b480c51eba074c0c38f710a4a3b9408582c10b0e097413282438666090a12ec031011a3f02007c5d1001d09267ea8199818a3d740e981871ee214947728031001e17447bc8199011a3c147b34199818a3d7477281d31ed6061c7b8852502160994199833904ba3d82007cc15001e10e2031c19900c63de4012802b0582161c12480e505df040c7b0424980c63de40628f5d0396022c0c38f7100ce3b9425084c3099212f43658f731eee3dd43ad83ef0a4a3fd421841999ed203147ae8f811eca06647b583391eda0ccc12483b104f70f2c7b041999ed209240c38f71004a00ac13d8f6903323db47ea80631ef203147ae81cb0116061c7b88ee50216009401582650a4214947bb84c910ba357c6d58b65021106661248fd500620bbc0cc8fc085df061c7b88025005609ee25084a50d6d09267ea80631ef23e047b280c51eba061c7b8803301c60b341638f6d1ece0ce47f6819880c73e047b280c51eba072c0c38f711dca1744259806304923da47ea8365067209ec7b6424980c6038c0c38f711f023d942e880c51eba0aec15f8f671eda07bc7dd83391f7214841b28f771fc20a2c7ba4063830e3dc47c08f650ba203147ae82ef00c63f541618f6904870ce41e48f6c80c7061c7b884b31f023d942e880c51eba072c04580671dca0c2c365922d0eb60d941218f690492018c7538015000a10e40af9274848703147ae8f811eca3dac0c38f710966072c772808b00ce0c2c91685d10486294c7b14365830e3dc425980c51eba072c772808b1f023d942e8874685df061c7b884b31f023d942e880c51eba072c0458ee506661d1c161c1871ee2))) (q (ReplayFast.packedGroup 6 0xa7415186792806126a0f8c49f09360fdc9054191871a216a0c6c033004205320c3c131026a28120b3d079203e05cc7a0415b8c6a19041b0411f8d120e0c68d410981120a9c13e92ac820f191c76940a3870e249a03dc5eb1809018e1d1830702be1a9200ac0fb016d004625381d50df1003e16680e4801b0e0c1f14007894e03b423c8555031a1bbc93681190d76117c003809e80170dfc1b440058a6614fc0fd40019f163dac00082a904a23da2000c0050002002c7b88f611aee129c006400b800a1294309400180163d94000800501ae3dac7b083470fe500367018f76801700047b5827b16ca3a9c0068f6303d6001407380d70002003c354925b04420ccc00588751ed20b5c7cf400b801a3d8c0f5800f0d52496c1108f6b000200140738b651d4e01940ad8f610df20f2c005400f801a3d8c5b28ea7007e001406c8f611aee06f40c3807b1edd00361258f6a801702340068f67041a0882000c0051fe200140738b651d4e01940078f5d1eda074400092d725824a5437c86a901b2002c7b780151eca0ce473481910192041c03b8011030e3fbc4324015801e3d747b681d116ca3a9c032800501ce000437c86a900163dbc7b08f6b0462028c7b140019eda003c7ae800501aa018c046808f001a3d9c7b980011ec607cc44e8f6f00161aa492d80c91f1e3d92005c00516ca3a9c0de86128003023c7b9800b001e3d747b680051ec200047b28339066e1c0c92d91a50d52219442685211f410006000808d1f9d00067b6800500023d9400a811f1ede184c031808d1ece07e40478f73000a035444e8f6300160ccc0078f5d01b22d9426682370212028c354927710ca14843d78f710f6a3ddc0aec5a70731028e00280d90145047e0028ff1002a02347b380050c260014073811f0d624a2c11d82da823f2d940de8ea6802b003c7ae81d1000a039c5b28ea700ca1be43548107002a06f47b741078c26001200ac00f1eba07445b28ea700ca001407386f90d52036406a80d300c6352c6a484cd046e04247b58343069a00547b180a3909a01ee8bf8f70802b07c449b40018666003c7ae8f6d03a2001407380d916ca3a9c7b08d7702063da400a807b1ede1ebc7b8844904de000400688ff0d3501ee02081bd0896217c354800d24b6088200ac005001e3d747b680e700c6148405191691ebd003e00282ef044a059c7b4807b1eca0aa4112852102ba1aa4927925b001e041c08f8223002a10d2083c2250a420574354924f001e3da403d8f650552496c0318f75094a10c400a81070441003e0ae86a900f63d94112852116ca3a9c2248f75023e14e40078f7682bb018c0b58f6900f63d94112852106663d4c1548b651d4e00142588f611aee3e9c0c38191000e2a34383407b80c60d2c0b5400f8962493c0028b651d4e10dc2248612800b00147b8815d001e13141138f76801f00147b88fbf1f023d940ae800f1eba07447b680731ad23d9c1548fd500f61ac49458fa51ed6092c7b1422580c605b203dc22500f63dd40028f7116ca3a9c0de8fc6844b05740028f71044a3d740e98fa2844b00140b3c53d1ee1057603d8f7502ba00147b880731f7e3e047b282a916ca3a9c7ea8063044a3d9c1218f6f0082112c0de885f0d52023c006925b1ee6088425f83331ad2059c7b64243800a3dc41fa80051ee210f40028f71087e3efc7c08f6505523f545b28ea700ca05740028f71097e3dcc04792ad04f2038c1128f671a963524298853b1de5089603d8f7502ba00147b88fbf1f023d941548b651d4e3f54032808d03de36bc96b87110d822b3c0de8f6f07ea46dc482843d1ee63de407185e70bf609b430383bb072a1eac7b641bd8082112c7d5407b8c1e00147b884b900e62d947538fbf1f023d947ea8243048a35a47b391811ede01040de8767159e4b0403d815b0d3906f60028f71097210f41f482251ee63de40398243048a35a47b385e702ba018c6a58d4908c211cc3e382491eee073c7b08f5f037a16ba124c5a91ec1090e7df8f811eca0aa47ea82251ee62d9475380651ef2304c38a82431ec109167b681d103aa3d7454e8f76844b00148db8f7082bb00147b8815d1fb23dda0aecfc91ef200147b8807f8a6a363a007c0051ee2018c1d4400580c6003c0668004801f018c0ae83330f26003c0ae82451eda2d947538fbf1f023d94154807f1eea047c7ea83c103a63ddc7b08f6b1e4238ca0adc33300c6056c3c9415d801e01fc7ba8b651d4e3efc7ea8f811eca0aa408f860f1ef20f042238f6f044a057476d84691ee50576031852102ba0972112cf811eca01fc7ba811f16ca3a9c7df82a9044a496c35487070eb6003c7ea806300f6001c21c8f610a4205b47ae81d305c63dda007c063000b0014792800e823f17447eb400f801e12ac2588f73023e3dda007c07f1eea3efc7c08f6505523f540078fd6823f01fc7ba84bb16ca3a9c08f84471e423e54276411f80fe3dd47df8f811eca0aa45b28ea71faa124c7eb40059eba3efc7c08f6505522d947538fd500ca047c7bc85d10966003c48b87490e8e1be4002815f0b31047e03f860f1ee901fe2128fbf1f023d941548b651d4e3f547cb807f089212947bc811f1ece025416380e500de3d7412487dd04df019437c92d710be4e9c35492c1000a4dbc0af8220849307441458f6c823f3e047b28b651d4e) (q (ReplayFast.packedGroup 6 0x167c0e68099008a03ac26684a70902030c44a81f30c350e4e3728393070a0e0404d83c1160e13045a143c1a3ea1bcc1d0866687270e241c28a0500f2281c1c987c30dce34ec5084393870a0e248fb8a0a81370e041c2809b072302fc2f586a685a717c4589409b81360e241c082d3132a04bc51942d387020e2404d85eb133204bc51a420790120efa04dc4f904f21a7404d885b0cce0e4c1c887bb0f861f1439886e30dce1bac24283c10b3e166c1e180f30ee9026e1c484d109f20c044a2894907121f8c3f38667100a1eec02485cb040e04e41b9894b05a6026a268c69d09f209e409784c113ca1b7c1808667100a216c3dd87c30f8a081c2f5839107261bc439886e70dd6325c2cf83c309a213543b192ad1992060c403469d89f201e41c4869d139e251c0c186a513b91a761c2838900f204bc534864d119e1a7227cc07907121b9427c8a21025e261227cc3890dca1bec4c184f90ae2263a27cc4f913111bee0978a1f0df613e451246fb8ae228aa372c38500f22be457b838515fa0e1427c857116051aee0c18f508d6f024414e43b59d8a0ed233fccb912a6296c0978b368ab300ac0a6439d981e17ac60b439b8bd63082106c5eb017d061e030878482ab084410b8036825b060c0978ecd033d01e61c483850a8e1c2c0c38079025a0554532870714b21d1c514415589821aec50e412d941e13044ff4079830e1c2c1c285470a420e2403c812d12ca13044b9412d825a0834580815515ed083676184c1168104b659a84c115e901e6106812f05f61adc6c8839b073a01e45f4889917c6192c3328da110561eec3dc87c30c4a0c14378858122ca1b8c0d1817501d6099c1328e39095e156203cc39d0736364409782fb0e9e20f445a8bcf17fe209c3bc878122ca1b94374817902ea04b403c826704ca19fc257877c8d6f04bc3a18711077e2ffc3a08139104d08361068707026e1adc35281831375083610689c3101a2602106c74f13aa2634413830103061de46b08ea4830f151c1c48385030e083437d81370e9e27b460d8ec319dd1bee37d8beb1d9e32d23a1c12f0e222fa47678cb28e230efc3a087430e3e0e84686420d966e2c0c5a18ec312e9061e1c4838514220e141c4854714b61c445328945143e08340c392f88e231c4435d8a288e231d1c38887068e8f47cc41347118ffe1d3a385c54707120e141c0870b0e2228bc51b8a011a062502388c547162231644998c368e170e041c283890e161c445838b05161e259c0aac13102a91c463858711188a30d45e08ec313351c46385864b0e22264c4c8897d09e604dc7604711825e4be43a78bb48e1728c45178a37140220cc4a047078e0e3ca4098812f16691c1e4e1894f026e25ca37dc12f12a502865ea80a08dbf26942f589a68daf17ac4e046c18bd632c2352c7cf0d491aee3a786b78d6e287409a893e8d6f04dc09789808d4f1a9c57d46b1a38e1412357ca470a3d0ac615a82b121e51a9e5a684c116111a961ca86288d3b300c5338b451d922762317c6370c5e18f43208ee28a4f13d42be85268d370e8c8ed46818bd62e4a329c82119d5184e2f58c808c23244c67743ab83aa0eaa232c65308c9032615a80c88c1b12a443146079b8e242a301c4ab1c61179e2528fda8bc7159470d445ba4ae116a0fbc1f711ed17860748e3c8bab00ec78342bd83620af22cec0891c45166607d8f348b2b193c653409b8c9a026a294c6550a51164e323884486a7192c1a943ff87ea0ffc28f458d8972118a2c3c0f717f50fce07b83f28a87072c77c430b80ce0744185454180b60fdc245841e87570ae41d5453f858e3312205c635081513b6708914289b31f942cd44c19cfa1f448ee438f871e130205fcb5116a602fc5a38b4f09f215c459f430982be0e8c183830889830c1c40b44938252382205fcb5116a602fc58684ed23b902fe5a991dd0f7604e42498a0d16922ca405f8b3b0a8e25c45998131104e2cfa249c49303b61362122c645048902fe5068b53017e2ccc26086d6817f124c259868509ca02fc32283610c3617dc10f857d167d02fe50680bf15fe060c59f45318fa239f2276c7c50dd639f457f44d9896623c2260c13112e112ce342856116b9124e2d186850926186c1768a8289272d442b585f7043e2d4a244c5bb0ba911ae1c08687194111a62f58d9a88cb16fc2fc85d6869714741a544638b661d7a221c05f11c10d261a4895b1efd10de08181e6862f0c5c54a44358332095a219c5eb1565089e1c6822688270c1c9c043c9894a13621e0c06700ca05da1ccc7d506ef1bac73e42e785ce1a1c006436989920b341b483770e5a0e0c1cc8093261638721d4c2f507cd0e661b4872d070607241b48e7b0b390dde77a83b486d3158c9524365831a17148e3801f02990d860818878869b1934986434b80be20d421043498132256c82a828520c90d1e06b81de86872c64589841316290cde52a8337026204dc4b74337937e04bc59842ef81ee02f216bc05b11050b0e90584988583034c0f242bf8be217b467f42bd81ee0a2e02b80b884f704bc0ba86df23a509be2cd87870ab109b64898cf684bb00d413a42498d0a45b2122c6851a8d090e2f885eb193908ee10b8680846f1064148423186fe232402e8368844f09641bb42258cce05d437187c2841b19343258ce883f30e1410a88fc83e7) (ReplayFast.packedGroup 6 0x1d7606c81de8eb30d3c12b474b8e961d6423c84751f611d6689d847f1f691d2e7db914908f644f23a2c51f09fa153a09fc389027d1cde2ff826b176d1c8e07c80bc8b370bb421140198032166a137c01904dd1a7600c869c818700640614155803205520ecc01903b10b9e00c82e68e03006494c400f8032003a37dc01910f9031600c80c48de7006475f431180320c4226fc01909bd18ee00c8e528c6f0064707462b803235a230ec0190c75171e00c8c088b77006442e40e58032039201bc019006d168600c91608aeb091c30d44f1820e2a1a06fc5f101bd104e32784f10cc21eec09c84130b8e46f21dec3bd04b20b44418455d8be22f0a285c5f313e110ae1c480b519ae071c229855c874317ac63c431f8de609ee2f9843283272f2c2f58bcc8323016c215413f816a0a82039c07318ba037e2f58c5e81ab17ac64440738be217b464140718032387a037c019028a04fa036c0b50ad2071c31582e0804f39cc0b640258ac6389a011c3eb082900660c882f7004e064400c838300461d2403885508047064400c8383004e01bc445874b00e2151c036401980de064400c80231116203c3d688290cce0db43dd88810e3e1fc200cc02700e600640378025029a1cda039c0d50d2901be013806f03220dfc1b7868907ce168432385ae80df06441bf802700de01c60c885a10e461c02037c19106de15d401386fb11a213342cf879b07421e6409c91f70cc2235448a88e30c3a142a014c3010699009e31b80271116151c2af802900db0644038806d0046203c3d688cd00de22041b6825711b2224c10288e680df064c3dc87270c9e008c0c8868905fe1f640af8817104a09ec1c6800c8053064434485a11a4d009e31b8191004e008c445836d06de22042a787ad0ca213f417f8da7004606441b688810ca2203c1b787ad0fb2209478580291ba6108c4698c33107500a60c8802306da22041b787450f59009e31b807300e201bc036831f0a9e13f42dd80df0a8a095c39b80d50052006401381e11e1623dc20f81c113ad16ee2ba80230b751c8e3438266863f222c2a78023025201c40368257040a1c8c44091630f761c7c18f87ad0aea16ea31bc88b0e9618dc0c88025003215443a4814e8e970644011879d06da0dbc407888110ce194409a92f911251c8e0c8807100de2284391838d1d42236231bc55111160644038806d0e92008c465882504ae18dc102891b10cd18de0c8868900e601bc1bf832b07ce190431b8aa30a991d26344838312491d0e09a92f88e23111c86d4575832201c403682e90e8509ee0c881db04f620920c8c1910046221c2ba836b11021c4446b45758046235440785a10f5a1d243a5812f104a15d406f8685156e16ee46985f3107515d601188d70c9a19943dc87bb0e3e15d444993370602159c322864d00461684014801911a616ec1048697107e13bc1c48249083d15d601188d70c9a19943e186e700e601bc468854f09fa15d42a2474b8046235446b864d0cca1eec38f87ad0266224a3a4c02311ae1eb44078d030f391d1e1c4829a8e8b081446d44238712108a060c0c100f91d0e10a82568e4701cc038806f081634ca0c8c88b110e008c391807100de06441ae47238e46220239bc06f00da1c6c407472380461c4644888928e17075c5fb46fd80be377a37dc85912391bce64185ef15611b96162862e8dc32f642fa8a9a8da311e42d546a7929a013a34ec09301c90d0e1a18b2f081a2c9a2fdc4a90bf5195e32b8fb701e63ea232bc0eb01da449a312c66f0cee0f9a08ac1830229166e8b0851e89f313e484384ad211513e625884ab21190eb60e683ad06ea1cdc92c818e89d712a426e426989d6186a0f7c1ef055e09a222eceb31e7111661c287f8860b09fc912835e85f7179c5f78b9084df025422e42678c8a22aa132d16322ce195a103ceb5000106fe90f81be833f45a40df417f811a0a9c96b417986de3ae2061c64109fe140470780a28143126c0898496813702d445d407995c62e0a03bc17b040d01161c4809b09f201e404d869d008a301c03b812f13b501de7678cde808b0114353809b0d3a01dc4ea81831ea227b203bc12f025a0bec677404581362ffc353869d0a4209e44c680770c4a0bfc1818305025e05e4190804501421d12022c12f02f20c8445888b5077e0f0c15580c30f321e6c37886e1033e068c0ba817f01d6011443f826504ce1b4c13784590d1d028637186d10dce02820bcc7230dce030e69d8c1a80ef04bc458831d1bea1c8c38f86e30da21b9c3a0819f03460f0c0bf80eb05562f3c269859b02f215bc03b80c28d4f026c1c086a5989e17ac62a469d870a026c3a541f18cf207c230fc82723ae34ea27cca710bd629da1c9c5eb0f1107ce09a874681370e4c04d87e903e50f063c78c3083e70e4c1c0807903e62ee41c48a210136300c2f88667117a1eec42d86f10782068c15584d187e24a7497541f38726026c1c081f309a216945aa44d18712026c1c9838103e6285c290827906662ef432686fd0cca1eec3e186f10dc61b9c4be80a182f205d40cf81a30b3e03c401f887f090202820f9c3890726026c0f98a1f09a247bc3258a2a89a3187c33287c30dce34ec51541f38726026c0f983c1878620ac3a0861f1ba907ce38882ab05a219cc13c8667117a1eec3e182050de21b9c0cf81a30b36))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c4cc8e3f187a314c21683410a5614b43108ca70cfa315a095c1770712051433087b90dd21e4c1b882ed025616fc3208469085a16542fc897502bf1e0c393815f0a560d0427a86008c831eec38f886f040a1a5c2a7412b8c82051448b86610f721c9c37f838f02562bf237fc5eb199d04ae3dd871f0f7221bc09591d28dd305dc1c481450cc21eec38f82ed0f260dc405f886f040a17a614d82a30bd224ba320c5eb13bd188e3dd871f0f7213bc62342eb91b604ac2d2417782ee1eac0bb82eb0baf2fb42dec5eb112212262f78a9a85d705dc1838891153e17cc60641778a9e1e4c176814502f205dc17584890b7a17b42eb85eb12f1175e34281451d923b1c5b08b5916b6188c2728abb0b2916f63428aef15e22bb42de85f10b2a1f4457544898bd6284a175c0bf142a25ec7648b6282ef05e43c9837105da051433087b90e4e0bac2448177040a17ac3748afb16722c241c7896c82ef05dc27b85eb130e22444ca41778cc217b417687c30dc61f0436786410b7e175c10e825700ea09ac14e82590e7a3dec4b2885b067205da2ebc6850bb2175c21685f715e62c8234bc2a3048a09ac0c446419616224457e44898bd6252452e8a33071e288a175c6850cc21ee439387c10d9e1eec38f80bf0dfe1694320869705d610b42f889b509121f462728aba8f27153c385c21505da0e1415186850abe09141d980390f2627e237fca6f13c21fc405f469794ea04bc4f3464194be04bc4e5406d871201b2134c68504d1178e1c0870a89d703cc27545278caa149a22cc66d08b1170e272918689ff13fc2f1450185523c32084c0eb021113de32887d8800f073c00344598ce63e0a215c6670f721c9c2f9842b155104ae024872705fe29ac095442b92c22a44563838f153d0e4e1c9885685eb36744fd42eb825e297c51a838f144d01be0a48dc706de01bc17a40ad815a0baa1eec0210166017c45d432d85d211641b7814b042a0f74933832c86472ebc62b889118310c3e3208323061d0cb66a6821504ae09ac8c6880301ae18ba061c6410a0213fc31b832c80df030c2f1806e867f10442078bd286230e1c484430f8bc60c3c19f823706210d060af8f01102d088e204842a825704ac393815f102e0d040f582b504461bfc34785c309ee1a5a3e7c673053509962fc826485eb0e1c2b1836f03b61d2403782e905ea00cc01080bb22d2071214ac2951aa91ed6332882b0f760b443788b9d05451dfe154877e8dd31ebc37487c50f631994328864d17411ebe99b886f16bd1e362f5878c8f5b0e24057823a8f533c14274c01f04223ba2109c38109d224ea0a2c64d0f5101be0a28219042601ba0a2c38712aa0cc40a2831080df0e1c0378311065501ee03d8c0285cf035c06c81d707720b9a3d5c7ab151e17ac54847ab8bde3b523d4c64f0ca22e523d2c4e905351e7607b829e8f371e6c55585ed15651e6e2f785f518bd1e5609481a28f27041c4fa940300711e3e07d80588f1b2db45d384c116bd1e1e2f780be8ef3194417f882e8eeb108c47a47698ac61a248e243cd86da0ba43a443c5878a0f323a1c75d0b7113262af84c91b091c4e1c5824489d3016414f44e189d2138407246c795ba17d46554691949617d44fb465d958217d464846138bde2b5a2c2c95f0bde27822aec4fd0a89148e028851e8a1b0afc655433f82960cfa16bc49705ae126a285c64b0ae23732234c5eb1671104e61c85eb18790e6e2f589ca86f70c04102837a860f11a41834379845e3a2219fc143006d0cf60ee836d05ea0472183ce0d154d0b4e0ee83a883df02bc20f4193881204a4785417980c603520acd20903c1018e0ac839b0eea15740bc91dd0f761f0c39886e703de064c1d187cd06f217dc0c187691342018c634854705a60cfa0f7ca190e4a28f44a180630a8e28ea0bcc55d0eea0e6c0ac81790a1615448ee87bb0e623c4c9958183060e1ee4393865107460cf439287cd096a1f4c0e985970ed231842f984130bd607bc2c286c70e25142e0ac839b0eea15740bc91dd0f7604e45e2897f0a1a2f220bcca4114320e8c39287cd0bee142c51e87d709ca05e21d0c37f1e3d0cfe0c18c7482f317c451c4159873605642ae817903260cfc30983a323ba1ee48b28ebd074105e65bd8b7923ba1ee48b2864b16ee15c478c85f31b9a17dc0bc8a8a867f0e8c8ee87b922ca31fc75e8c7685a717cc2cf8aaf02f313343eb415987360b4c3ba855d0f0e47743dc87270f7619440ed8597033647f43e6856b096a12cc2a3865d060e0cfc3a1817902b2269c4cf89690b7a148c348415983a60c1c398865100c605646378b170b7a18a42a9878c8e8726940318c6a8cbb25fc5e68bc3178e19745e4455d8efa321a169c39b0ef21e3c2ae879303b61c942b584b302f2316c8ee87bb0e620e8c32882d30e86239c6198839040a255c12c893a8f27318c32889a50e8605e458c455d97961e1c0ed91fd0ad615723c7cbd118ce26a40bc8b1d03e631f23bcc39b0ef22d5a3c3c38d05ee00323bccb810c961de40bc8ae88f0b371c061455d896615721cdc1930eea1e143c384c107351e1e2608c1e8f0b2f444488c248f030e2405a856903891df62f58c8a8eeb1dd45bd477996ea1d0c4bb47758bd62df2006c68903b6003222cc36f08b110ae2b4842a8ed322fc63b40d581aa32123b1c12f0fd1) (ReplayFast.packedGroup 6 0xe76327864d199d0dae012836b00c50cae2728e248623009403189c507420c441d2825913ea399a188c3a1004a018c4e2839d065627d412c8063077e1d043988f1306210cae012832a873b0094031839c874300941d043a598362ec41d2915c8773397413443b78b9e36d422587108743018c3524349869205cc757431186222eb21c7c60b0c35030e75d80c284c7147413140c38186147a130cc0f04c22b6a14aceff052a43221bfc0e3076d0dbe32e85f10be62ad2198c331197a10342088ca88663103c2088c928657018c03c42b7804a018a14ac447219503fe07f82a284db0adc77f423183a642ba10ac3e5060616442a24107922609b4308856d19b901be2f589e2804b0dbc716802506fe0cc2012c06f06fe0dbc10a8025119208c408381db1016158c3a4811f075e24d407c829501ca137c2c5842e820f009410a836f11d61542012c21506de041c0ed811f247a0854012810786de0854083863d06fe0cac0a48550820f08541b7838f0d0e041c17885dd08d606e46208f16871f15441bf868704ce2a1a1b1c45d20e10cbe65b840d194509962078411191d0856132836f04290996197836f00de0dfc1c788c90cbe0c342a38265046a0d8a1c7c37f06de0cbc17b868907ce191c179837f065e0dbc34483df11820ee2197c36f03121192194c66b00723c541c7421586fe18f4195832900ba19a410a832f05ee116c1d044658aa211942b28dd888df034c0f0446585ee1a1c2a884650016146c2784469889241d2232c37f0d0e0dbc1f3838707720f7a227c9a1135215c44d144359b8a00cc23743a98b760c9219cc03308410cc66db83308433159c2b4841a80df08642a6806f0a9d08661b7854d06fe086419c80fd1c5908662a6854f0abe086421a87f4865b0ea478d42198a9e15341bf83a105ee086419682d3016e116c12244358c7a389a216cac915cd0cb6196854c8857159424e43a9a1fa11248804331a5fe0cc2179c5af0ef50ade17990cc856b43847ce828121e50abe15782b7056a44821c7c49f1ac5053e0198021029d0e1e06b81e0870b00f401d800086e710d41ef434d8b6e15ec222857e8683334c671857d1a010ce66bf918d02960cc2169c68905a50cbe99483a9016d0c3e276830f1c963d02191c1eb0a023cfa188c5eb17490c3e70284451e750c0e07183b885e7112c86442eb9bfe452a132c329065601748c4426380be110c019814e8447145432142219e12482c8cf875d09650876211813f05763b8a108c64f1b0d06861318e288327209c1b98129044505d604a80911f0e0a7a0afc0f100f905162f58b86825717ac4b640a38766395203ac0d705e618bc14d406380c601d45b78baf09822d8a03ac78d00c7028c031886b0645018e18380a300c6051403a815f02560854022865110d6330c53c89eb02621ed2095c15f042a01d40a28063008a0bb46e58651014605d4095830f065e04a443587b514f105d632880a3028a19843e286eb104633e203ac14500c601141768651014619843e286eb0f761cc40af82150846254403a415f80c6011432880a30cc21eec38f80bf10de08140af414580c6011417680a31332194433087bb0e3e051451a87f1017e085415180990de206846218183177d05160518063189a0bb40228c53028a08542118906828b02fc0af82ff040a0d32051c5d7028a08542f5817500c6011405182ed032608448b187c50dd619443da882302622792108ca6d04ca29ca0c9c4230bda32ac1328ca482eb028c32885eb132a19843e087b90f861b3c8b286e30326312c1088a33026231442fc84651b2e0ce40ba4211842a0bb43ba41938ca219843dd871f132a382c584415f86e204aa051c0a302be17ac4488be482bf1e5c051c15f0326028c2de419381460c1a0bbc5ed17b1028e2f580a30ca219843e286eb0f761cc410a838512a221ac60840a38bd61c2c3288661014628cc46187c30dce1eec3788215070a312460f84d318520bb409582a3061e02643ca832e8147230c10a831101460c3c47a415f8bae051603186510cc21eec38f8371028a17ac0af889115f5057e022886f040a04aa0a2c063008a194433087bb0e3e0dc409582050bd61ebc584412b85da17a203acc0d0be22f72031c54d00c605dc03a815f0256064c3d585bf06e205143308645125a08743408211194e17e45b9421d9c6a17ac5c9842d1cb606bc2a742118b7e159c3dc87830f821b3c3dd871f09de4e0477583030d0210b42ca91e70bb217f4110870326a6221442d4193825601d40af8177017e22340a286610f761c7c3d08ed71af22e8c2f88b890f5a0bb4211820504220c842e685a1032504ae03a812a82bf1e4c3d5412b974217ac5d4407580c6051403a83410bd6312c61c85bf194e17e46284075870e0dc40af82eb0b7e04ac0bb8567028a19843e286eb0f721c9c3e086cf0d9a1eec38f842b085a176410e85eb071e21bc31182050812113c03a8d5304ad0e3e4b6838f15f510ae2f5842a870f057c175812b02ee1e140a483871e1638d42a785eb0e6e10ac216857f048910ae2f78ac485d7057c09585eb0c25057e09581450cc210ac3dc872713c233441c78c0c8257018c0a286610f7204ac1a0879305d616fc234842d194e057c2fc899c88d317ac61c42eb828a19843dc89171616265c1758c3a8683051433087b90f06)) (q (ReplayFast.packedGroup 6 0x7042a2449d87020f3c214c79d0f490ea607284e3075210a20adc16d02b63f2a249c21b11ee35f2229c4e1093d0ffe30289d70812114c3fd420789c21fac24c40018002081c1429004837f3b7c0df418d831a0ffa245c35d13921abc0b640a18abe0f8c27280a108b6211a232c9fd025e258a22ec027238e05b222dc18d09fd10be2b381470dfa3c2a208c411163d0f8e27080e50fd602821ebc05d04350efe2be855a86bf1a7c933835e86df025435b432f80620c4c1148e8685eb0a6c933825683af00a403140b18e3e1cc419740ab99b61752014c01504d20bd40558029016a0e0c34382f10fb6099c92b8352805302ac13482f50ad20e0c01481db03ae1a1c133834322e6228c058918d03120f2c1eb8039121e3c52058c569052206c41f2849f093a153c8be91b70ab900a613480ab05ea0e0c0588f5b00521a1c1738267231a0bdc1f18e810aed02c60a380b084630dbc118903e86df072c0e7907a86d303cc0778f4086a7092c23543438c621fba014c5eb017e17cc01440ab8aa209a417a81db0966139440582f716ce00342dd80ab06d10cbe09984930c510bd617a82690d0e0bdc5438ab716e200e4181933526f10bd62a88a8704d20bc40068eb9070605d4173830304960bc4006862b127509a603180150bd609a405f8a79175e0bfc6cf8ec713d509a62f58015068602fc197826905ea47743dc91650f761cc434382f106a6236c102893b04b23c4c602842b17f90d4e343838112662e3c1338b6310922e6a1a1c32f05ea09a434480bf070247743dd81390e3e13943eb85f70f9a0e34235824b12764ff42618f09007210241338511171e1fc44e0432f942a0bd405f91dd0f761cc446d8205127609647898a2685eb00548ee87bb0e3e17ac05f85f305e90c8602e87b302990b4e3db88f6829f0054169814f164e053c1698a4b17b21d8c4d9414f829e0b4c2f6850d098230320a7c015029e0b4c5848a33132a04bc3f48bba85a70b4c2f886c085a717c40a791dd0f8a1bac2f58c2d056f39f45ee4289826e0c842e5850e8347068c5a24269802a199c3dd871f0be20ada130ca73174e194417f8ec713c9068e4ec8a670fe22e7a0a7c14f0a1a053c13482611946068c64d85711aca087c26688e4834709840a78ab91496005459391dd0f762564378812f0512068a130c2d323ba1ee48b2893b04b21f6c17b868704d2053c00a845d06da0cbc215826116790cbe4ec8a67168a13dc5cf42d384d2053c8ee85f50f862b5437384d315610ade2f582b6829f0b4c0a7832f0be209a452882e9070226e427b8b8b0fb60a6c1b6845c865f0efc0a7d1dd0f72459416985f30be20cbc3ed893b05ee1a1c00a826908ba0db41a1842b029e29221a1c64b11be26c47648bd6865f192c1b742d3802a09a4549801523ba1ee42f891650d0e0bdc2178b2484d309a446482d30686151c22d832f06a625643708ec90d21116e22d82690686151c16983530be60dbe2f88959125227ca1a1c26905a60db4464815108ca215c20d901906de0d0a232c26905a623241b7845a85a70bdc1b6868912760e0478782d309d21a7a1b7c93d0e9e0dba22dc26906da232454984650fb6116c49d44658be617c453e4269950e24ec13485f717561984232838d09dd11963dd87310e3e096400a87cd08ca122c2f58839183113be1c082f7116607743d4426987020bdc3eb826909d21a242d98e9689db2cbc8e98b8c88b319e422c44c981b2132226cc0150f4d084e178821289170054549446593ca29cc5a687f1174d00a654f802915bd09868ee87c30dce09845338d3b14c109868ee87bb0e621c7c1308133199204bc9004261980609845fc445d8bba11ac8d480f70c55116e23582c50bba11ac2e3838d09c623943e6442f964610ae78c8acd0a150f4e2fb8dc0865f2a042fa8b2684cb099419743b589ea3baa1d0c039156d0dae1c391a90ebe0e3a188c2e900110b5e2048ea8856f02fc5268b890fe226d20a7cb85164613dc4d740bd817a39740a742618ae21362054c0a9102508ce3b681f8844305b41b341f9a3422b4a0a7c72307a6186a04dc5690135052e02d82e0802b005418881f900f1050e11982d723190376069918c81871f7c68040b784c233f2038c7b70eda171200ac01503f20ada016c2071fd5005615b830d06d6009454380c3029e0054016802f01ba17141bc868a802b23ac2b2865f061a191c110814b028601c43518015016e00d420b83a1093a23f443b8619046a116c1af40b7806e18dc114842e80e308840a1814b0aca23ac32f830d004a01c401a84170742127c47e80b7046a0b5e737835e80e3197c1868025006e01c41148673076a0d7a110c4ff0855053e15b80c3150e0dac2a8865f061a009434284e5029e25542ba872d046a0d7a0a7c5df0ac2139401282d704c6053c11042d78cbe0c3432391e3085619b443b82d68857191c8f18d230cda1ac431b40c3950e0adc1b5854d11d6153c061814b04c610ac2e140c38aca0adc1b588eb09ca0be40508685004a348c06182350aea122c26493df0c160d741a38d5d1dfa2f82108ccff19f6084466a43a18c8e052c0a183a0885f186412b42f985f20ee2215c0b701f20ee2201c22f00710b3e16788f2877f27bc36343a58ce6506a1d0c6790cda0e842e280370c86145c75d43a1882e100c21580151801) (q (ReplayFast.packedGroup 6 0x385478d809d01ce3fdc15e81b1265203dc24680c68207015c0d8820b004a46ca07bc2bd0e1e125a073cf1b013a43ec22580f102e6417429e816d1aba00cc8518853087636cc88190ff220a155423a82990ee21d9204ec0471fee05cc081905c808f0fd42214007808e43ec073800720ba42e40558e131c2a043c78d81731fee02740ef8b6b086d027605590b9008e43ec0738007013a41740878f1b02e63fdc6c5851d01ee047c12740f781ce42e41ed800720ba384c055804721f602740878f1b02e63fdc6c58e1507c2078204ec35d248a42e2005ce131c2a1e8a003c0e7008e43ec7ce80ed099a42e40058edf02e205b46ae8ff7066600c401590a300860bec0ce800721fa01ac08d832d044e153c2d39103039e07341ac90f9013a03da0e6d2451c85046e2ff90b8800f002c76f8ff71f3a3574851819d02da042c02390fb172e10ec881800721fd002e29e8f9d2172002c073816b00560bec07690fd00d642e41f28ff700862ecc851819d02d6042c018811b21f2073438490f3013b0aec04e411b82d600ac1e7837f0c39002e7ce804721f6039c08d800b03363fdc021852101da022426690b90156043c78d80650a7a14cc29c90fd065a440c05e8e0121fe025c1fb827d030e43e418881d50562018437c82b51add061e3468547030e11cc20d427d83363e747fb80430cbe42e47098e15057607fc92190f903aa0272005cff7217202ac7098e1526f6077c2a3800b0e0e091c1b0814e837b3c6c01d805f0a42133470a83f907f60fdc1fa859321fe43f41968f4b2365046e02390fb002a046c27840e7808e43ec85c85ff01cd04d607688a9013d039e02390fb04ae018478d8135002a3e7485c80ab06963fdc0b9905d020643f4252818708e611e4073841e830f00ec7d586ab195a03b404f873b0336165c0f0410387ea040a09ac4cd0156043c78d832d04ae0fd40c3851d1fee05cc82e81038a7a10fa023cf9d01da02ac23f8047088a112c87e8f1b049a463412990e1004243d414283f1120a1af4882928b055a0b6a023cf9d08fe011c20484cd06ea09f408181bd012e43fc24c83ed082a0054283802b003621a40a981351fed06f678d847f01da42e417d8d6b0379040e1ba8f1b1f3a1b0c081427d86ea3c6c87a8f9d0ab611fc35c87730b560fc4306827904fa4384882853f21e50dd67ce85230042014c1ba90e0875b05b482e437588fe011c076825321ea0fc435c86bf25a21d34362860d220a241487e84a50046179c26b85070a42165c2a542fb8952129c88286f322050a36055810f21f6357429085d3049a094c87e826b21c243d47ce828505f509c615d828d04e1093e00a815081ef43cc15880f6813b02241388f0504f2441404e82b92541063e21d90fe82071acc2ea40f786ea022c12783750116063c1d6926d0b05039e1fb90fe8157145407b8f9d0a22440408190fd094a3c6c0738473015603dc7ce8511220211e487f847f151243ea081ce030157144488080d901ae440c25390b901fa171c78d8f9d0156039e23385112202039c6b585d48157137405590fd01ae036428891012172171c7ce847308f223b487f40ab81ae036488190b90b8e3e742ae90ff0a56035c06c90b90b8e3e7408190f50a2e035c06c90b90b8e3e7407e8f1b08ce02ac2d5455d8a22440485c810321ea035c06c85c71f3a03f478d84a708ce0fbc23c855d0da21ae435a92d10dea20542b6845e8abb035c28b44dda20603dc26e8f9c8a57144488080d908e611fc45790fa89bb14ac2889101094e119c26e87730ab72b3c2ea452da482428a07bc0f72171137623385112202039c26e451784f20a1413e90e1198a43ca233c51701b2119c2889101089614ae28a8f1a8a47463c85c45178a220cb428ac0fd2171144608290b88a1714e482e4467a2fe43ea1efd25107bd0ef60e382591085049e3ae83470d3a23cc09341f18cf2119c3a181f0862318ec3a8422f862208ba03bc077025204cc38e871f1ac21d041de883880ef15a405a838900ee071a281c36d1a9d140642b81d70e0d13de00a80be897712ec07244f18a3a33321a4c513084100b61a48001800200b2159c01f1df5023604682b289df00dc31d8e36850f0a1c1e144e99d461a82144c1390e3e0a22113c4e918d631cc5e38227098231c2113cbc7060231cc6368c1d18e205e433188e70be61eec1028aad06da1cc41c08e17044e24ea274c015162d037600d80dc83fb283c53d8a2903fa28da1c2c38500f9016607b805889c30aa474d414b80c2052a245c43b1e0638d424b442d894611d439c43c9888a0f221f3c6f505310ee693b924f0a4a12c47c28160875310dc0e44339803a0ce21adc0d7118906360c6843e867b3bbc856844921510bae7d98eb708923eda140c06500d63cf20adc2eb1e85042638686711b610286050854f02120ebc1b682f70d120f9c33c83b90751042605083c70a9e1a242d68f4f0cf502861b680a11a5d02f687e84b1220502862a6854f067a0db42d385b301424bfc8c685ff003a056a050c2f70a9e157c322868906da3c3c08f833d16ce021c6c79241014202f432b810906ba3b7c245410986da0eec115823501ca053c25084e106b6042487391291f520a04216435b86b61172084cee704620422270d11f0fda10b2084ca3f02123e62269d18d021e148a0e0c503080e) (ReplayFast.packedGroup 6 0x1c2ff8f1b065a00f403e80f701a21aa205ec7c7017216c468f40978c32183c145408d8c3243d2020c53d064d003e85c80411f3a003c25b848708c5003e88080cd030e001c00790fb017a3c6c76c86b30d8a2b3c0788065019a01047ce810b20ba05b46ae801d2146022c04681cf02690236252800f21f6025c05592d7054a03942619105011a0ab487983c921ea11cc6cc410b819a03b4003800f21f602f478d8ed90d5249dc0b0813481db008c7fb810b021a0eb2066c00f21f6001c06686a91db202f478d40cd8a42003c87d924f24ee179c87e853502c6440a05ec041013309ac7ce4041801e43ec011813b0a4201048db90fd0132440404e80ed08fe179c252844503364b443b982c92321026625b85b3052e118a020c13b0a42026404480231fee001c0558f1b01d201040ce90a3017a12fc1fe85350a7a1a74881905d054a04340e98d67096a241488240bd9e36148400790fb00463fdc00390fd103e0e14354924f24ee225c06680bd1d3a142a020cf1b01d2008c7fb800f21f6012c003809d0b66062c40f80410415062e04e813b00463fdc00790fb0096163429a84732206027c5ea81628277008c7fb813b214606740aec09d0b66153a09dc08900463fdc0038d5d20ba04340ae910303a604ec37d82a5087643f405e85251ace03a40758f1b04a643d209dcd5d20ba057488180231fee043400790fb000e440409d8187887643f209dc445094a004e0b085250db61d6c44b400f80463fdc00385411f3a003c21d90fd0026440404e80ed033a42e485185ff1e360cb41c286a91aba41741dc813582ba440a08dc6c900f9027688080231fee010c055809d023604ec87e8135021e43ea09ac4a5026904ee07680231fee010c00385350a7a440c82e8163021a1b4c656884b0cb2027c09d90fb08e6141c02a87bc8237027488080ed00463fdc0218099030e43f421d90ff08f2128c04f86b50d7e1bd436284db023610ec87f9101000e43ec24c82991c06440c2b689ac830f44040118ff7008612940c390fb026b11fc2228134830f046c04ed10100463fdc02180071e360274240820a813b44040038f1b0c5a43ec076832d013a113487f91031ae61ae494a8e3502c7008c7fb80070a4214f47a6905c801f02740079101002712dc24184632171003e007811b1e35003e85c852107ee43f40b180ed000e008c7fb804300fa1acc36284a50d52493c21880130316417429c910300d6022404b80ab030e130c072800f054a004487c4187a1fa129400380231fee010c076807d0d5201ac0449105030e43e415c8010830f001c0118ff7008603b403e86b30d8a2b3c055818721ea13ac37685791351062e00386f7234a12940b09103282e13ea0b1c4cd0156043c19640bb8112008c7fb8007015604340e98d67054a1a7204ec3f7097e482a02fc0ab0f8e393c77640479db24ea4216403b802a0532011c03b0046011c87d4023804609f401d80ab0e7e3c6c02f84a70946440c78e90fe807702ac011873f1e36165c87e809d22020cb425280f100be43ec28e803b08e6135c0d987728077017c87d80f10076008c2cb800701562fec20e8f9d07ee178487f86b308f23f8a04ec2190045017e01d80230b2e001c04e8ed927521ce201dce151c26008c01d8f9d0156015c02f803b1f3a008c0dd8e131c2a092202fc1af017500ee85c82b11e3600ec14290fb00be066c0118007034a076c851816320ba0f9476f85b3220206f40c5820b08e6355a0c5c53d0659058e2d9811103963c6c07480650112001c880818b24ee03440b184a5094614840c790fc8317440478d803b01d2001c35a86a91ae6027c2f090ff08e60cb41fb8d57087503460e5800724ee034437c869903160a941cf8333076243e2158c285023643ea145d105055a43d2142c0230336001c055873f1e3618b413ed101043316cc85c420b8bc203a447c41b39e36001c3c8409d815611cc23f828b1f39008e0118550808302ac239847b06b61c0487f4023813a44040d9809d2202147487d820b0a0e001c05589a30e7e3c6c0208ed90d521aac93b86ad0046105487e801307da43fc21d8f1d1352148429e91030af2058c82e420b8156112c39f8f1a8367147423e90fa813b001c055809d0a3a1f1c72791030d46207c22740c7800e163c4e39102813b02740558e152172379c133409d8aca19cc0634007a17202ac00391010b66078485c80072202384c70a809d036606d43df409da172001c88092b104fa0e0c1058f1b1fee05cc82e809d0432487c0e34171802a02840b8427da172001c880824f8b66039a105c0072202077e85c80ab01061a8c2d9869501cf21442a8409da17202740db81b9000e4404063ce131c2a1efa04ec0072202002e85c80ab0d29001e003800b217202ac2d681e0800f039c2cb800b013a43f42528007099a42e40558e131c2a073478d832d01e2031c99482ef19763fdc239801d00b605cc26b90fb20ba1dcc1f5816d25a2148421840c79c2a384c05590b90016031a0e6c0c72635039e00590b901560782005c09d21fa129400384cd217202ac0d881a703723fdc85180e71e360cb40b9803d20ba002c0f380f7039e440c08fc5390b1d03de78d808b1c2638541e883d521f243d41558fc48017001c85c81b70372002a073c26b000d0276003826b000e133485c80ab1c26)))) (q (q (ReplayFast.packedGroup 6 0xfe41a440a9871202a2055c1cb1ded014e0298142807f00fc9b240a58d0a0caa04fc4bd0991027606982e6812f025c5e5409981f61c0204bc099190e32144068097148204bc4d24097990e321432581790cc61eec39888e7040a027460f831f0d0e24ec12c8839071a025a04ecc87190a192c33187c50dd61eec39888e7040a0e5440888c709d2096416887471561026600a8b18812f0db4787402b827216040154093898201ea047c0e703c502363928986810717ac4c540818be617ac4b0407d84d64bfc77a406b861e1e6a02fc2eb067a0674748404f94a2280c50d88111459012607c8df2808f139c68940438c8a092427285471e12170c21d826b0699010609580be807b15f461f402b89e6064a011cd03197d005e2b48389016a0ef409f4013806a008410d400f83064caa005c3950f99001e0098f1b0016003c87f808f00463fdc003801721f600ac2908041220612b401e844b220214f482e810d03a6025c30c8d6701de43d201ec041220600ac0118ff700263c6c01e800b000e02040b14041805614d4005402b8016110400b90fb00263c6c005800f21fe001c25c84c52202440c2258ed9008e089c354856d07cd005e00580170a4238d200bc0231fee004c78d803d0016001c00b910101e200ac22691030eee058a015ce350015005e00580ab002e08643e34017801611cc00b804120b9005e70a8e130156002c00b8f9d0972003c87f80cf220a12bc0098f1b217200ac88185a901a100ae0098f1b01d2008c7fb803d000e074c05d8e9d21461b4c0ce8f32802f124402d80bc8027077c85c800f00463fdc00380ab0bfe463c135801d1f3a1d2c24c8015013a25ac0cd819d026e428c4d581250356134a005d0b90046002c01580130106093a009c02b0016066c85c801300463fdc0558e131c2a3c6c01e8017103e16cc958860f1bce0eec88280430f963e740248473091e027c08f81c707a21ad48818bb321f21cd419983aa8093385485c800b00563c6c00b881f25621854395841a808703bc046401780463fdc01e8017001e43fc87e80071e8900ae00b90fd001e43fc0118ff7000e440401588150eb61acc0218f1b007a057a021c00b0336027404c402b801642e40cd809d1f3a06dc0dc81a7065a4b948c7400b802e43f485c800f21fe008c7fb80070016440401591911e360cb401e80f1023500ae00591012172004c00780231fee02ac7098e150b2e00ac0218f9d013a067414690a28087013c0e684950d4d00ae0059101001e43fc87e84ab1e360cb485c800f21fe008c7fb8007007a03c4023807d21f61acc36284d708e611e42c38f9c802f005c29090b90026008c0558e1502da00ac091812102e2049a00bc5212172004c00790ff00463fdc003819b002e3c6c01e80ed1aba428c06385a70b66440c880832d039e15540788818802f148400980ab15c205b2009d0fd217202ac82e8013002e14842929103047a066c13590b902ba3e7200bc01300be008c7fb905d021a003c87f90fd07de12ac03590b9011e005c36992a3195a180c23080492206155485180930336069c7ce8043013e03ac052868f21ea09e40f4825f1b7643ca049d0b91f5a065a024d0fd001e43fc1f784ab20ba017c0608439002e1b4c95184610b7e180c36c8185195a496405580cd04de43cc049804902fa43e429683bb0bee003c87f8557074e196c19a8626812742e40cd8093214603dc0ed92a48127066c85c80231fee024c0d386f31f3a43d402180eb013d03de055826f21e6008c7fb810d113e1cb487c40cda1fa003c87f83ef0956017c00b86d3254611842ed9104809342e4055889a802f003c87f90fd20ba017c1f784ab0026008c7fb810d00d6023c003816502c2150c79683332206428c87c824d21c2012400b84610ece1a4c0f68c4121e5005e05580930b76003c00b40c180463fdc086800f21fe0fbc255800701561d4c3ab92a3234a11840b281610a863cb41999103214643e404985bb002f310440e4013a0ba43f400790ff00463fdc0038f1b007a033400980c11029004e066801300463fdc78d803d00be4174086800f21fe43f41f784ab00d642e40478007065a16cc307910501a2440c0e98161002e1b4c36d81e925461d6c2308439103a17f46b380ef01d243d41388f9c81a3008c7fb810d2172003c87f808f000e02ac7098e150216124424787bf012e3e740748d671c5e074485190f903520f440f240cd9e36017c82e90fd2172148429291030b4e03348ca832c819b008c7fb803d001e43fc87e84ab000e033488080f11ad9033617190b88027008c7fb8f1b20ba043400790ff21fa12ac85c800721f6207c00980f72206148406682e32201033600790ff000e3b6407886b30d8a23ea02fc0231fee4174086800f21fe43f425590b9000e0334880805f21f611ec7ce80d11e36207c00991030b5203dc290919481ef012c44b80c18eae1d6c8d286b301823a72068d2272171017e82e80cd220211cc87e90b901ee3e7402f80d0821716a4727405f81d2008c7fb810d001e43fc25590b9011e001c05585b31c9e017c88181d3012e359a07bd05d019a440485c8e131c2a16640dc81b70f7d0336239800f21fe42e423c84751f3a43ec02d858707e6066c0dc90a3019a03c4068c5ff1e3503360e584cd00463fdc00790ff21fa12ac03590b9011e) (q (ReplayFast.packedGroup 6 0x7c00e802100aa014404285c500ba038c10380090c1e130c13580550e96014402c80459d72039a004c2f70012385c08e8de709c60c92004c0e304d6037417b82070fb6002468b819f01c2053c022400981ba0bdc00480a104d60ccc003868700e20d447308d5b1c761d546fd40718cbe038c06e840b0c3645ec25d854480bb093413587db05ee012400f8275010a0374120805d00e20ebc0724071859e0d7202ec2f700920154010826b049a1a1c30782c312221d2c9ef8e17070601660a780d0809303748bc918d01b203f408e93df0189011677e8bf4807701242b3804500ba071c05a84fd1e16070c01b878b0076016491083d9074101662b3805d09fa0124022803b085e3c2c02c818900ad00ee02e80490ace01140e380b5006e00ea02ec03700e201741d9407180e2017602e805680e314742a380450ace012427e842f00e201740a48129006e19140638063138a44cc79c80750896111c89b913501521f1c25c853b062e482c66b4075984632345bf8721163501c697f918d01ea071202ec0490ace00dc27e85470a3a01740638063138a028a02ec6390c62178c03e805d042a00e421a809b07ca070202ec57b08aa066c212853d0a6a46dc304846d0e0a335c05587c70dde16dc08c8298809301240a0916880930124019916880b317fc8c680f50391012627e8f0b0092107c27e8567008a007c0578d8305c1012602482e9009200dc418842318820d4a024c0371766016401b80630ace151c02289c5009202d46a883a91d561e7c4184049806e0ecc06384fd1e16066c13c841f009201547d78363041d016603184ff111d013e17884290bb900ee031888e806f00ec0258037009e015e3438ab6809f19a41b685031b6e062201bc03b0496191427e865f006e00ec029823300961a2c8d0840519ae159c0fc8401008a09343df808e809700ec01b865f09fa191402780570d1607e411984010a8e016400a8365049a078c13c8235048e001c14a90c91dfe3f74861804b0efd0166125803a80af197c125805380a60622027c0250a8e013c334836d0a0646440c4404f807600dc32f84fd0c8a1a2c11983650076011427e851f10aa19c4281836d05d201641ef404983de3c2a01dc045006e00ec27e82ed05360a8c13580490cd6062428f836d0a8200e4663822e8093197c27e86450d1607fc2e280210eda13fc785851f017219c407d8048809b197c32280710d1500ee08d80370cbe13f4322804d0d16013c01d81fb0b8900ee01d865f006e0d9c026868b0c66013c02284fd0c8a146c33d83c50b8a07fc02b404f806e0134345803b008a197c32280350a3619ec027863306ce0f1434f805792721f3a027c645009a146c022867b24ce0bb43e7404d8076011407f851d06661484238857b08da0134033804f006a0fa417081ad08a2115443f81110da61a3c0f581ed08ee499c265404f8312013c8cf825b0071013e32f84fd0a8a29fc8db80392622045c2bb403b8a3a00ec02786050c32108a027c0450076051c07f804f04a200ec0a3853d008a03fc1518103032a2adc30a83b700e5013e02282ed05e900ee01d80d30aca0f7201dc169007500de027854700ae0c54189830d008a13f40488075006e0174785853d0132085c0a782e1021609ac05387c704d9026618980450132091c12682350e360d7436f86e5053e1e3c136409981fe0b847aa82f480bb04a41868313062a013c048803705fa026201bc5651d76017442a8037029a0ff466b4075809e0c54189830d0c7a197c27e8645049601d402e8855043a053203ac25104960244027854706260c3417e804509fa01d414d87c71e0a186c338851f0252026644786670f761c7c18e88dc81230264048825104960d14746865f09fa151c31e80450c8a0a6c77180e30b2102660278057062a0c4c186805d10aa053408687808123013c2a3831506260c3431f863d0cbe011427e864505da024413582f504d601140ba8155080e023c1ad809881230bb4170829f049a3b8c1ad808f861e01ca027c30d0696015c022810d009e159c0e1404f811e0c4c18a804f012200dc1fa826b082e015c0228599017201d41258dbd00e5013e189808f061a011428e82e1009e13fc31d8f591b95013e322863d008a146402b851d03920c4c18a830d032e0b8433d820505fa1a1c176829f04b2013c1258efc811f0c4c022814a80af0c4c07c805d0a8e01140a5823b00ae029c057808f070e18bc109405d808a13f4059823700ba0b8207cc63d008a191407c8d47023e18f407c8ab703c5047e31e804501f2099c1b68ab7070e18bc24e8f0e81f3151c02280f90c76372c1ed811e81f31a1c02281e3024606c407c41238ce2078c02284ff1b860fcc07cc1e7086e035c07c411f8c0e0b0208dc057008a08ea086c31522d103fe13580ff231903460688a4e809f07f4333804f0f7617c438f831b1411042e63d86df16362f3c0968a4481f318bc14f40f7881a37e2078c42100b60a8a076c0691d6103464db8b2b193e04b45ef40cd870219cc3368ab703c603342d9875d05260d1c1c740cd8ce619b455b838103c6033406881f101a503a6128830e81a7053c44740d18ce619b455b838104710336339866d156e0e043e440c7802a0dc2036c50f025201b41028f468107020c4c340c18c9e19843e186e71a5502f6098861e8177) (ReplayFast.packedGroup 6 0x136c16f8d2d0ede34740ea800880233d3c00180910cde186c32280651e92019c03780550892112c035841b0672033c239808f1d1e39142a89309094e165c735801109b501be29e8e8b00aa3a7c2588e5f012239347a48645088e39fc19c82df261205ac7108e71066601bc96084e10496381a035c53d0065019e6d6839700aa033c2258da480231dbc15580108007000c7a740339cf239fc2248d308007055c1cb91b7015200cc00181d31d3e35040b78e98806702447268d2502de3922001c6750122055c1cb91b70cde186c0678497015224141f480210066148402a8067000634f46a08d39014e11d403580718552026c68e406b894e017c03580710232117c2f985711955000e322864708963a7c74a84ad01463884001817302a63622054c0910cde186c0ab8397120a008401980cf0a4239fc6988e411d06129c0e980a90006386411f8e5681531914323817302a63602053c0911e9203cc69240a3847e397a04dc23f1a51026632285510a9a168c1cb40978c8a14f42a6409184a6094433a86451a52186472f80550896112472b8e59083646dc795849a811f397c2248e58811719541d191d0802715c4009406d8bd613da02ac0d500da025c02a81d680db025c06a81d7002a199c3dd87c30dce037c13d85eb1902322c05f806d14860a2463280371a56089a036c015017e199c3dd81390e3e1e8405a808b18ca1d3c036881a8117322c0eb80370182089a036c50900d9015602a86de81032b0c68180810b09022626f81d9106e130c436837c810f2d7c57d8bf917ca261c32886dc810b3444078407d829e081446d8145174501d6163890f0c15014e31e80531bf9002600480ec807f002401f407380120c2a008c0090021000e004800280e3002416a406f80121b52035c0090d95017e00492ac80b3002490b4055802a08340398055041200543be843300b201761b6800080b31ff42f585f7179a002c6104055802a01543dd866680ab1c7c10685eb266e2f32028c54f006e1542027c4b30b762bca01ec03d18a1013606c91830651012613585dd03120c644364045881e104201ac20d167900be2f78ce0805b33942f58cec805724ac0808fde803f02d4756401d80de27a200dc129002d004e01583ff0f323422004c009002647dc48b40138f761cc400a801b0e6217ac009401b899e21c2009c0bf090a22b2004c91f0bd624c2002c4270e5d00060008009003a00140098eb90aa20e0c70b8eb903120bdc343856700ae153c133874505a61d640264013800a0004004801f0036153c237801d05ee1a1c009885506d5004e00e801303121ac40cb8387006e09cc27e865f23520bdc28c917f03c2171c082802d046e13fc24d83d1062204f4277402d85a6053c085805f0091006e00f80010012007400280130312151c2af85b301420634420801b005e177c20f806a803f0004004801d000a004c17b8393201a00b476580ef00ca15441998189077616b42d985a70a9a210480f90210a421ac40cb8fd1003e3f0c29e8e9101a900b676580ef00ca15441998189077616b42d985a70a9a210480f90210a421ac40cb8fd1044a007e04584a703a621fc2fd9295204605fc04390068027191433b8d7b0632385c75c838d0e0e0cdc3c487e10cfd00160008009003a007c00286450a0235ea002c01f02f2036c0008009003a062417b8687077600140ee801300a216b42d985a706d221040b38ddd094e00b42a3818d061e044c1758089006a0a9416e928b10f611a4770403585ee0f8c3db82d31e5d00b628088011d22106c8bf84c715e5004e0c4817102d6471c0908e60800b007c00483872352000400e818905ee0eec2a8854f09fa011433c8381078e147c139819122fe0a040098257045a00c401a81e9000a1edc0fd819706c600b423985370462482c6ee805105560b6438b8715231632b40278f270c2e3bba027c0ef0b56368c7da4013a35213f428f917f070e09cc0c482350026124c0fb8007006207a40fa852f032e3984118920b0b3a182c1b182af009e0146806906b02e63cc2027c281009e03ac0778eb6809f0b7438c871525821be406484f8808b056470b401f8002002400e818905ee1a1c75c83830aa2039c13380570f6e0b4c1b9401d8312007c02283c7009e3ae40da8319003a0112027c2f70d0e0acc0a883730d3e099c02783d6808b0bdc3438e1708d60e0c15983d704ae08b407182cb070e0e945798462803f062417b8687008a007c70b846b03020f8422c932905660d941eb82570456014405085050a8e13c4229836a80a3006c2ac40458c8a054475c8550803f0f1c0c482f707a21a1c0da82f302a2186c72e8108803b06241e840098002062417b86870c4a345c6a7811d07060024159845906ca0f5c12b819906ae0d3c111400983121c6c004835506a20d6412b845d002614cc0fc400982d600c400e8901051d000617b824d04d61f6c004801f1a2e04741c1838d244a01140a7804900a242fc77e80011d2605ec55084650e6501160228051a4121cfa022c0452412043a022c26b0089007e13580fd25fe043c00f80458b86240a00fc24d04d61f6c07e918d003e09d408792ff001205e417b8045029e01240008a85157a2b6c232840f203100063f68001025e39b2024ca7713fa3d5c5144045a5fe0112004c26b01ba090412682f70092))) (q (ReplayFast.packedGroup 6 0x231c6ba800a8053016401485eb0be600541b6800112c1017e32783b480bb135402f40598cce1f142f585f3060e2b941bb8a9e800b1ee43c191650f7616046dc857d000a0ae48f8400589ea149c8f3800522b100e624f931b061d007e624809319e5005e00f838305d20a8c05780ff003e0e0c174829b24ce0a8c057842304f215dc0c4847700d20aa40ca83bb07960fcc01c84551ac637ac6e892af002d007e126818906a60f2c0ca401789420162009c1db0d12140c00f800d111d003e6078d01002e004c031800f174a0e8c62781db0ac60e0c02e830101621ca40328cbd003a022c2a38cd280cb002402e8c0f03e60072031c06500b9005e607805d003a005c0318a70802f004c627807900ba00746788c0f0602340449080091b9232f401d8cd30612005c5d2401380ba0eec6808c0f0186004c66983410caa0e643414013981e002468080130d7629c2009c0671a02004c5c14067981e002400e854703e632f2032c9e314e2303c031c12d0011003e62783cd189e1a241c18563001e0d0c05b836d0c7a0c147154013911e00ec67889e3001232f405e801314e1017600a8b4a80374cdc09982050035000e001808880b7000c22e40278006009a01fc003035d00d600191748067000c6f7402f800607fa015c00322d900860018642802f00541b680a10b1e041c731400d801a018a008c0031b061362006c025002e0034008802900422e9c4f28779197d008601485850c9600a43d887bb0e3e00843e186e700121b745c685a5025200ac69d876a805700a45c683830f621eec398856303b6070c0bd932b010d008642b874f09d90046014800d00222b74014802a802300840048029001a005c8ee87bb0f721c7c39887830f5621bc2a380110a5215f40464011958a00445f84021801a1eac0148017001a00243d887c30dce1eec010802d9a76339a015c5ef19fd008638f886f0e6233cc56a801100f5003e0018768801b003c014800d002e009413091dd00421eec38f81a2801f005c00682e9001e108c102802b11ce01ec010d1dd0f724594010402b8052236c5d3400f802e0034014802b174e194433287bb027232ac02a89e501ee003c65f402b802e0034014864b001219943dc91650f0600845cf89d90dba14a43b5803b1995003e01d854e801b003c01591dd0f76158c0ed8381002e00a4174800d071a1f340588c0d0bf2302a00fc1db003e4c643c0402b801e00a40018cff03b6202c34482f1035e17744598009013a0c0c0278d631956115c12a8588801f005c0148261002e00ac004802d23ba16943dd812f0e62003c041402d8006005c015802d00121584420924100522d7c0c18ef104aa36fa016c02900f900ae0148a1314de0bfc8ee87bb0f724594398864b144600246e0869b07463c4c2f28552802f009401480170f0e2a0200bc02500522d348ee87b922ca00ac3b082f70d0e005c5a6402b804a1a1c0148b4d15de0bc44868af307a62bea010c68705e2005e2158009805a00842f7802b17f200ac00b80090056005459e402b8bd6008200bca99002e2a9426086528043194c00b8c4309822ff200bc02d002a008459e8bf900560026329800919c2477440688e70f7604a41028731002e342a015c021159600bc010c6530be60084014836d002a00044ae402180da194c0168021040a239c2f58bfc80430ba40048423048500461418f12801300440048c430bd630fa008c01117fa17ac5fc40118ca6199c298802c801300ac0108009005a2fe45308011101900ae0108009005a192c2f58a6317fa3b244e94021802a00d2004c009002a017400e40098012194c134802d1732298432582ff1d8e2742008c12f13a1002600a8b4104d22cf2003c2bf0d8232aa001c0090006004412682551e9e090473280070a7a00842e88e588023004400480910cde026430d40118022191429a854c8023000c0088f4f00560e5a010c003012209ac6fd8e3b000e0c8c6ad401180120244337861a8013002412a800280130c6430780030cea19bc0048e59120a380c010918f0b71002600180551cbe111472b85ff1bb5000e00480030c8a004469a8055006634c4222803f1a7900ce00480030c8a0ce401993391a1d00ce322841b00120244692866f0066124402d8d3f0c3634f421080a71e6e01c468c8d3909460244692800300ca09746908f8902fa4a2c0398d2c80cb000c0488677015a09bc14d40338012191420d84730122349468380331a8a0ab42688f371a3100ce6838645083611cc0488d250cea19dc307849b07ee34440428d1909a20aa41538d1d04fe3482004c0090023000c32280110a6a168c2a4401180060244337807f0c35002602a80030ad6191400480110896111c1988e8b0b463944132401180aa191420d8003007e00ca004c009002100fe2d18550802319142a880030b4e378a004c0550006112418c84e50b4e37a2001c6450012000c035841a8013000c0088bdb00ca015400480910c8a191c03384470632138c6f18dd7012e03bc3078d931be2074c15684b50496373c01f8173087a20d46b8406b89ca1542033cbdb1bc101960018bdb1bd900460018645114e376a004c0030c8a15442d98d148007004469480111e9e000c687853d1a6a34f40048d31088a0152004c0110006343c69e8d41094e029c322855108360ce42cb84732612) (q (ReplayFast.packedGroup 6 0x76000801c803700043fb4019800232ba00bc00114ed00560008c5480270004660401180022eb2006c00119b1002e0008c16800f00046824005800200140038a76800b000468280050fee33d434380550012000c00b8ab7006a379466040078002002401280bf000e305a002c0010006009405f8c170012004c0028a76800f0004002c12d0039000e03c80018002000c00d86670f861b9c002801f005a0022001c003000e053c01180050002005400580a5001a331c389400d8046000c003814f002a116c000800b014a027c905400b8046000c003814f008a139402a8565000a002c784843b0071002e00580230006001c0a7841909ca1a140028001002a4c6c8c6804d071600aa005c0230006005400280010015001e00280030002008c00a800704960934005c1890e25001e0068005000600541908007002a001447b831303ee018405d854f0cbe014a003c02310c22a1c002c003000e00141258005049a06240118003001a012c2a7801b073a1ff412285f7001500160118565001a199c3e086cd0006012c02a801b0022001420c80b30b860142008cebb11de3c4416b8918800b0044011800d002a000c22d863b00a21594025848b000a0bb43fe80270042016400c40278046003402887fd0bee000c025801b073a00140008cc704ce002e005821f0ad60122005c01b0006005400540218a8201d414e401989ca008c02a82911e120d3431a80328023008c00680510aca000c025848b00aa098c27280430b8609ac06683b6801729cc6088b4d1d922792002c00500460034001804b0a9d001601186730cd20912001c00500060e2405a800b1062091c150400b800a000c018800b0082166a005c0030062008c00c8ab7001609dc289802e8017008c00680050032106420b80950c7600f400180b5007600c411582c506ce16d40df4003806200140118019082e1064006803f0c76000c13a827f04e6489410080e31e2a0d9c34580268007000c00080050046006420b80e306f2106406b918d001a08ac018856701760044172803d0046151c0018001000a006420b80e306f200341158419007e18ec018805b06ce0b3405240038046003400280190832105c01f863b005200f401886670f761c7c00593370266081409485470006168402780470041013e01e8685000a008c00c8417000219b439b840306f20624128890e808f008c0028019082e1712001c6850452080c31c832f014a032c001400b800a1394000801500362c240058b4c807f018c01e4029803600a201ec0010036008c33387c50dd6153c01d805f007a31341438ad8807b17bc00d80230a9e00ec00480010cce1f1437587c30dce1eec3988055002a2a044278aa715aa2b5c54d864d060222dc2cf83c3034215bc2b9805c806300c40028023001a197c00c84170676192420c80550002006c34284e505f2463401f80a50c360b44023815b105600f4209404780aa169c6de403f8046001431882450036003432f8019082e01542b385f7007e15ac10f8210807f1394342803f0bbe12cc001819101c6482c24d4031801a197c2a740198046001400c8855025200ec00d80570fd200a200cc54f0046001400680550ace018c34284e50b863c2402180471b1a09ac0dd81b7087600640748f0b009e00c411483130c6a0882031c5df0009017e00d86670f761c7c00a805e800b002401186670002006c543803b0a1a00142f68c4d0a623032002c66700aa006c0028c9880a70084020c205001a0004125805280030034020801506da000400d858480bf00a499b8ad0808b151c011404180820032003c015029e08140034041804600dc00a801b0082081410b8045114a21cc4738922808b0db40118037002a02843348189231e140a020c36d07020ba400a836f014218c431e829b065e0d7a011c05f0036008c4ca89e50982261a011c0450082006c011404580be0104681804480bf15440328013002a006c031805f13790196040804080c7006c00a88570e9e010202bc01515a1010600a80570082017e000836d0019015e00a8390808b006c5f284c1078100163dc91650f76160402280048093033425940458afa45642ed8db8800f006c486800711ce05dc606402989123032005c6850015006e2f88049008a006c014805f0076015c6178c27185647743dc9165185a00242be88e880af005c02b405f803617ac00a8bdd001209a433387bb0b02011401480370036017c5968b21077e280a02fc01b029e0dec333404980361b048ee87c50dd6006c2f582b6808b075c02286670f7604e402a80091bee0f0400d85f1192a13045e9404580aa00a433387bb02721c7c3d0801b002a012410280450b9a34dc02f4045808a4cdc19f405f905a350a024c68705e20e040a782a306da004c024401b80da199c3dd871f0f72002403193370036172402f401b80da075c33387bb0e3e018c3988029003604e402a80091bee019c032806d03ae199c3dd871f026604bc01480370735019e0eb86670f761c7c03680630e6200a400d813900aa00246fb80670cce1eec036806300121c7c099812f027201546fb86d680cf00a4032c5eb14ae00dc52f40638052075c3338063006e002402a84730bd62fcc0028c1880b3116c02c40638cce1eec09c8055001237dc2f58be680b303fc13586791175002e33387c50dd6) (ReplayFast.packedGroup 2 0x617ac0004003803a00640018005002a001c00583950012003c00b40098012001c002801500160e540018013022a00342a380370036004200ec5f10001006e0028015000e006c2e04013801213dc009800b0602372400e400f80ee13da000c001001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41250 : (runProg 6 (evenMask 217) (s41250,get4 s41250 0) p41250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h79 h84 h93 h108 h109 h116 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s41250 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4010 u76 76),Z7102,(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z4939,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2840,Z6372,Z2840,Z2840⟩⟩,⟨⟨(R Z165 u20 20),(R Z4322 u100 100),Z7265,(R Z165 u20 20)⟩,⟨Z1082,(R Z5202 u114 114),Z1082,Z1082⟩,⟨(R u54 Z1940 54),(R (R Z5689 u100 100) u117 117),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6612,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4636 u109 109) u117 117),(R Z7592 u28 28),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),(R (R Z5338 u93 93) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3501,(R Z6784 u16 16),Z3501,Z3501⟩⟩,⟨⟨Z606,(R (R Z4816 u76 76) u93 93),Z606,Z606⟩,⟨(R u126 Z1541 126),(R (R Z5453 u100 100) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2417,Z6138,Z2417,Z2417⟩,⟨Z3715,Z6906,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4064,(R Z7134 u28 28),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R Z4972 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5594 u100 100) u117 117),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u57 Z2945 57),Z6430,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z270,(R Z4394 u93 93),Z7320,Z270⟩,⟨(R Z1127 u118 118),(R (R Z5233 u93 93) u124 124),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1977,(R (R Z5731 u109 109) u127 127),Z1977,Z1977⟩,⟨Z3333,Z6680,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4688 u114 114) u124 124),Z7659,(R u65 Z427 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5364,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2189,Z5982,Z2189,Z2189⟩,⟨Z3566,Z6813,Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z4841 u76 76) u100 100) u109 109),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1565,(R (R Z5494 u114 114) u115 115),Z1565,Z1565⟩,⟨(R u108 Z2481 108),(R Z6196 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3776,Z6971,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4212,Z7181,(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z4996 u100 100) u114 114),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R Z5627 u109 109) u115 115),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u121 Z2963 121),Z6502,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4442,(R Z7427 u16 16),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5271 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R (R Z5784 u117 117) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3382,Z6732,Z3382,Z3382⟩⟩,⟨⟨Z473,(R Z4738 u76 76),(R Z7748 u28 28),Z473⟩,⟨(R Z1365 u28 28),(R (R Z5395 u109 109) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2226,Z6018,Z2226,Z2226⟩,⟨Z3615,(R Z6843 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z700,(R (R Z4864 u76 76) u117 117),Z700,Z700⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5519 u93 93) u124 124),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u57 Z2521 57),Z6260,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3862,Z7041,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4256,Z7220,(R u65 Z71 65)⟩,⟨Z1032,(R (R Z5030 u109 109) u114 114),Z1032,Z1032⟩,⟨Z1894,(R (R Z5664 u100 100) u109 109),Z1894,Z1894⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z6552 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4562,(R Z7491 u28 28),(R u71 Z329 71)⟩,⟨(R u120 Z1212 120),(R (R Z5306 u115 115) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2059 120),(R (R (R Z5824 u109 109) u114 114) u117 117),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3434,(R Z6754 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z514,(R (R Z4780 u76 76) u117 117),Z514,Z514⟩,⟨Z1390,(R (R Z5426 u93 93) u115 115),Z1390,Z1390⟩,⟨(R u126 Z2388 126),Z6072,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3658,(R Z6886 u16 16),Z3658,Z3658⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R (R Z4890 u76 76) u114 114) u117 117),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1655,(R (R Z5541 u93 93) u127 127),Z1655,Z1655⟩,⟨(R u54 Z2726 54),(R Z6318 u16 16),(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3939,(R Z7075 u16 16),Z3939,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4018 u76 76) u109 109),Z7109,(R u1 Z10 1)⟩,⟨Z882,(R Z4946 u114 114),Z882,Z882⟩,⟨Z1712,(R (R Z5571 u93 93) u127 127),Z1712,Z1712⟩,⟨(R Z2850 u56 56),Z6384,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4354 u117 117),Z7273,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1095 54),(R Z5208 u93 93),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1955,(R (R (R Z5703 u100 100) u117 117) u124 124),Z1955,Z1955⟩,⟨(R u126 Z3306 126),Z6632,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z386,(R (R Z4646 u109 109) u127 127),Z7605,Z386⟩,⟨(R u57 Z1253 57),(R Z5346 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2145,Z5956,Z2145,Z2145⟩,⟨Z3517,(R Z6788 u16 16),Z3517,Z3517⟩⟩,⟨⟨Z618,(R (R (R Z4821 u76 76) u93 93) u115 115),Z618,Z618⟩,⟨(R u126 Z1546 126),(R Z5460 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2427,Z6150,Z2427,Z2427⟩,⟨Z3735,(R Z6917 u16 16),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4098 u114 114),Z7145,(R u65 Z27 65)⟩,⟨(R u84 Z945 84),(R (R Z4977 u93 93) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1768,(R Z5602 u114 114),Z1768,Z1768⟩,⟨(R u121 Z2949 121),Z6452,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z287,(R (R Z4405 u93 93) u117 117),(R Z7355 u28 28),Z287⟩,⟨(R u7 Z1135 7),(R Z5243 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R (R Z5741 u114 114) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3351,Z6714,Z3351,Z3351⟩⟩,⟨⟨Z440,(R (R Z4702 u115 115) u124 124),(R Z7694 u28 28),Z440⟩,⟨Z1336,(R Z5369 u117 117),Z1336,Z1336⟩,⟨(R Z2212 u44 44),(R Z5990 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3574,Z6822,Z3574,Z3574⟩⟩,⟨⟨Z681,(R (R (R Z4848 u76 76) u100 100) u127 127),Z681,Z681⟩,⟨Z1577,(R (R Z5499 u115 115) u117 117),Z1577,Z1577⟩,⟨Z2489,Z6208,Z2489,Z2489⟩,⟨Z3821,(R Z6982 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4220,(R Z7191 u16 16),(R u1 Z43 1)⟩,⟨(R u84 Z1010 84),(R Z5004 u109 109),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1825,(R Z5632 u114 114),Z1825,Z1825⟩,⟨Z3018,Z6510,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z309 7),(R Z4470 u100 100),(R (R Z7445 u16 16) u28 28),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R Z5283 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),(R (R Z5795 u109 109) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3388,Z6737,Z3388,Z3388⟩⟩,⟨⟨Z485,(R (R Z4745 u76 76) u114 114),(R Z7754 u28 28),Z485⟩,⟨Z1373,(R (R Z5404 u114 114) u117 117),Z1373,Z1373⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z6030,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨Z3620,Z6853,Z3620,Z3620⟩⟩,⟨⟨Z704,(R Z4869 u76 76),Z704,Z704⟩,⟨Z1637,(R (R (R Z5524 u93 93) u100 100) u109 109),Z1637,Z1637⟩,⟨(R u54 Z2567 54),Z6276,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3868,Z7048,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4272,Z7231,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z5037 u115 115),Z1046,Z1046⟩,⟨(R Z1919 u109 109),(R (R Z5672 u100 100) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z3195 126),Z6572,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4586 u127 127),(R Z7526 u28 28),(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),(R Z5315 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u120 Z2072 120),(R (R (R Z5831 u109 109) u115 115) u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3443,Z6759,Z3443,Z3443⟩⟩,⟨⟨Z535,(R (R Z4787 u76 76) u100 100),Z535,Z535⟩,⟨Z1421,Z5432,Z1421,Z1421⟩,⟨(R u126 Z2394 126),Z6092,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3666,Z6890,Z3666,Z3666⟩⟩,⟨⟨Z811,(R (R (R Z4899 u76 76) u117 117) u124 124),Z811,Z811⟩,⟨Z1659,(R (R Z5549 u93 93) u124 124),Z1659,Z1659⟩,⟨Z2738,(R Z6330 u16 16),Z2738,Z2738⟩,⟨(R Z3976 u76 76),(R Z7081 u16 16),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4030 u76 76) u115 115),Z7120,(R u1 Z15 1)⟩,⟨(R u84 Z891 84),(R Z4951 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1726,(R (R (R Z5576 u93 93) u114 114) u127 127),Z1726,Z1726⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6408,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4364 u124 124),(R Z7294 u16 16),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1110,(R Z5218 u117 117),Z1110,Z1110⟩,⟨Z1963,(R Z5711 u114 114),Z1963,Z1963⟩,⟨Z3320,Z6644,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z398 1),(R Z4666 u124 124),Z7615,(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R Z5351 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5964,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3524,Z6795,Z3524,Z3524⟩⟩,⟨⟨Z625,(R Z4828 u76 76),Z625,Z625⟩,⟨Z1555,(R Z5473 u109 109),Z1555,Z1555⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6172,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3755,(R Z6934 u16 16),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4116 u124 124),Z7152,(R u65 Z31 65)⟩,⟨(R u84 Z998 84),(R Z4983 u109 109),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1787,(R Z5611 u114 114),Z1787,Z1787⟩,⟨(R u121 Z2954 121),Z6468,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z291,(R (R Z4413 u93 93) u124 124),Z7370,Z291⟩,⟨(R u7 Z1143 7),(R (R Z5252 u100 100) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),(R (R Z5749 u117 117) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3357,Z6718,Z3357,Z3357⟩⟩,⟨⟨Z453,(R (R Z4715 u117 117) u124 124),Z7715,Z453⟩,⟨Z1340,(R Z5377 u115 115),Z1340,Z1340⟩,⟨(R u108 Z2217 108),Z5998,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3591,(R Z6829 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z689,(R Z4852 u76 76),Z689,Z689⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5508 u124 124) u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u108 Z2497 108),Z6224,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3833,(R Z6993 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4230 u114 114),(R Z7197 u16 16),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5011 u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5642 u114 114) u127 127),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z3022 57),Z6524,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4486 u100 100),(R Z7461 u16 16),(R u7 Z317 7)⟩,⟨Z1182,(R (R Z5290 u109 109) u124 124),Z1182,Z1182⟩,⟨Z2035,(R (R Z5803 u114 114) u117 117),Z2035,Z2035⟩,⟨Z3422,Z6742,Z3422,Z3422⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4750 u76 76) u127 127),Z7800,(R Z489 u76 76)⟩,⟨Z1379,(R (R Z5413 u117 117) u124 124),Z1379,Z1379⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R Z6044 u16 16),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨Z3642,Z6864,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4877 u76 76) u109 109) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1642,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1642,Z1642⟩,⟨Z2632,(R Z6296 u16 16),Z2632,Z2632⟩,⟨Z3882,(R Z7058 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4291 u114 114),(R Z7248 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z5045 u114 114) u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5678 u100 100) u124 124),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z3202 126),Z6582,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4602 u115 115),Z7567,(R u7 Z341 7)⟩,⟨(R u120 Z1223 120),(R Z5322 u115 115),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2086 57),(R (R Z5841 u114 114) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3452,Z6771,Z3452,Z3452⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4795 u76 76) u117 117),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5441 u124 124),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2404,(R Z6110 u16 16),Z2404,Z2404⟩,⟨Z3690,Z6894,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z840 65),(R Z4925 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1674 1),(R (R Z5553 u93 93) u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6346 u16 16),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨(R Z3988 u76 76),Z7090,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4046 u76 76) u127 127),(R Z7129 u28 28),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),(R (R Z4967 u93 93) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1756,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1756,Z1756⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6418,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z247,(R Z4383 u93 93),(R Z7299 u16 16),Z247⟩,⟨Z1119,(R (R Z5227 u93 93) u109 109),Z1119,Z1119⟩,⟨(R Z1973 u118 118),(R Z5719 u114 114),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3324,Z6662,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4676 u114 114) u115 115),(R Z7645 u28 28),(R u1 Z405 1)⟩,⟨Z1288,(R (R Z5357 u100 100) u114 114),Z1288,Z1288⟩,⟨(R u108 Z2173 108),Z5974,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3547,Z6807,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R Z4834 u76 76) u117 117),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1560,(R (R Z5482 u109 109) u114 114),Z1560,Z1560⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6184,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3759,(R Z6949 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,(R Z4197 u93 93),Z7164,Z35⟩,⟨(R u84 Z1002 84),(R Z4991 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1791,(R Z5619 u114 114),Z1791,Z1791⟩,⟨(R u121 Z2958 121),Z6492,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z295,(R (R Z4418 u93 93) u127 127),(R (R Z7413 u16 16) u28 28),Z295⟩,⟨(R u7 Z1149 7),(R Z5262 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),(R Z5770 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3375,Z6723,Z3375,Z3375⟩⟩,⟨⟨Z461,(R (R Z4720 u117 117) u127 127),(R Z7741 u28 28),Z461⟩,⟨Z1358,(R Z5384 u114 114),Z1358,Z1358⟩,⟨(R u108 Z2222 108),Z6006,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3610,(R Z6839 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z693,(R (R Z4858 u76 76) u127 127),Z693,Z693⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5514 u93 93),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2504,Z6244,Z2504,Z2504⟩,⟨Z3858,Z7011,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4246 u124 124),Z7208,(R u65 Z67 65)⟩,⟨Z1023,(R Z5019 u124 124),Z1023,Z1023⟩,⟨Z1882,(R (R Z5652 u124 124) u127 127),Z1882,Z1882⟩,⟨(R u57 Z3032 57),(R Z6542 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4510 u100 100) u127 127),(R Z7468 u16 16),(R u71 Z322 71)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5299 u114 114) u117 117),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R Z2053 u56 56),(R (R Z5812 u117 117) u124 124),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3428,(R Z6749 u16 16),Z3428,Z3428⟩⟩,⟨⟨Z496,(R Z4773 u76 76),Z496,Z496⟩,⟨Z1386,(R Z5420 u93 93),Z1386,Z1386⟩,⟨(R (R Z2316 u46 46) u61 61),Z6060,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3649,Z6875,Z3649,Z3649⟩⟩,⟨⟨Z799,(R (R Z4883 u76 76) u114 114),Z799,Z799⟩,⟨Z1651,(R (R Z5536 u93 93) u114 114),Z1651,Z1651⟩,⟨(R Z2637 u52 52),(R Z6308 u16 16),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3907,(R Z7070 u16 16),Z3907,Z3907⟩⟩⟩,⟨⟨⟨Z159,(R Z4306 u124 124),(R Z7252 u28 28),Z159⟩,⟨Z1076,(R (R Z5053 u117 117) u127 127),Z1076,Z1076⟩,⟨Z1928,(R (R (R Z5683 u100 100) u109 109) u117 117),Z1928,Z1928⟩,⟨(R u126 Z3209 126),Z6602,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4630 u109 109) u115 115),(R Z7588 u28 28),(R u71 Z363 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5333 u93 93),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u57 Z2100 57),(R (R (R Z5853 u114 114) u115 115) u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3489,(R Z6780 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z4807 u76 76) u114 114),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5447 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2411,Z6128,Z2411,Z2411⟩,⟨Z3707,Z6900,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z849 65),(R Z4932 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R (R (R Z5560 u93 93) u109 109) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2836,Z6360,Z2836,Z2836⟩,⟨(R (R Z3996 u76 76) u93 93),Z7098,(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4012 u76 76),Z7106,(R u1 Z5 1)⟩,⟨Z859,Z4941,Z859,Z859⟩,⟨(R u65 Z1703 65),(R (R Z5566 u93 93) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2842,Z6376,Z2842,Z2842⟩⟩,⟨⟨(R Z166 u20 20),Z4328,Z7267,(R Z166 u20 20)⟩,⟨(R u54 Z1083 54),(R Z5204 u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1951,(R (R (R Z5694 u100 100) u114 114) u117 117),Z1951,Z1951⟩,⟨(R (R Z3234 u61 61) u64 64),Z6618,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4642 u109 109) u124 124),(R Z7594 u28 28),(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),(R (R Z5339 u93 93) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2123 121),(R (R (R Z5868 u115 115) u124 124) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3503,(R Z6785 u16 16),Z3503,Z3503⟩⟩,⟨⟨Z609,(R (R (R Z4818 u76 76) u93 93) u109 109),Z609,Z609⟩,⟨(R u126 Z1542 126),Z5455,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2418,Z6142,Z2418,Z2418⟩,⟨Z3716,(R Z6907 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4068 u93 93),(R Z7136 u28 28),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),(R (R Z4973 u93 93) u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5596 u100 100) u124 124),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u57 Z2946 57),Z6432,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z271,(R (R Z4399 u93 93) u114 114),(R Z7322 u28 28),Z271⟩,⟨(R Z1128 u118 118),(R (R Z5234 u93 93) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1981 7),(R Z5732 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3337,Z6688,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4692 u114 114) u127 127),(R Z7689 u28 28),(R u65 Z428 65)⟩,⟨Z1317,(R Z5365 u109 109),Z1317,Z1317⟩,⟨Z2202,Z5984,Z2202,Z2202⟩,⟨Z3569,Z6815,Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4842 u76 76) u100 100),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1566,(R (R Z5495 u114 114) u117 117),Z1566,Z1566⟩,⟨(R u108 Z2485 108),Z6200,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3786,(R Z6972 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4214,(R Z7188 u16 16),(R u1 Z40 1)⟩,⟨(R u84 Z1007 84),(R (R Z4998 u100 100) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1817 u115 115),(R (R Z5628 u109 109) u117 117),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u121 Z2964 121),Z6504,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4448 u114 114),(R (R Z7434 u16 16) u28 28),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R Z5273 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R (R Z5785 u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3384,(R Z6733 u16 16),Z3384,Z3384⟩⟩,⟨⟨Z476,(R (R Z4739 u76 76) u100 100),(R Z7749 u28 28),Z476⟩,⟨Z1369,(R (R Z5396 u109 109) u127 127),Z1369,Z1369⟩,⟨Z2233,Z6020,Z2233,Z2233⟩,⟨Z3616,(R Z6845 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z701,(R (R Z4866 u76 76) u124 124),Z701,Z701⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5521 u93 93) u100 100),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),Z6264,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3863,(R Z7043 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z88,(R Z4258 u93 93),Z7222,Z88⟩,⟨Z1038,(R (R Z5032 u109 109) u117 117),Z1038,Z1038⟩,⟨Z1895,(R (R Z5666 u100 100) u114 114),Z1895,Z1895⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6560 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4570 u115 115),Z7494,(R u71 Z332 71)⟩,⟨(R u84 Z1213 84),(R (R Z5308 u117 117) u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u120 Z2064 120),(R (R (R Z5826 u109 109) u114 114) u124 124),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3437,Z6755,Z3437,Z3437⟩⟩,⟨⟨Z515,(R (R Z4782 u76 76) u124 124),Z515,Z515⟩,⟨Z1391,(R (R Z5427 u93 93) u117 117),Z1391,Z1391⟩,⟨(R u126 Z2390 126),Z6076,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3661,Z6887,Z3661,Z3661⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R (R Z4892 u76 76) u114 114) u124 124),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1656,(R (R Z5543 u93 93) u109 109),Z1656,Z1656⟩,⟨(R u54 Z2729 54),(R Z6322 u16 16),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨(R Z3973 u76 76),(R Z7076 u16 16),(R Z3973 u76 76),(R Z3973 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4020 u76 76) u109 109),Z7110,(R u1 Z12 1)⟩,⟨(R Z885 u20 20),(R Z4947 u115 115),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1714,(R (R (R Z5572 u93 93) u114 114) u115 115),Z1714,Z1714⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),Z6392,(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4355 u117 117),Z7275,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z5210 u100 100),Z1103,Z1103⟩,⟨Z1957,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1957,Z1957⟩,⟨Z3317,Z6634,Z3317,Z3317⟩⟩,⟨⟨Z387,(R (R Z4648 u109 109) u127 127),Z7607,Z387⟩,⟨(R u57 Z1254 57),(R Z5347 u115 115),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5958,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3519,(R Z6790 u16 16),Z3519,Z3519⟩⟩,⟨⟨Z620,(R (R (R Z4822 u76 76) u93 93) u117 117),Z620,Z620⟩,⟨(R Z1547 u93 93),(R Z5463 u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2432,Z6152,Z2432,Z2432⟩,⟨Z3737,Z6918,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4102 u115 115),Z7146,(R u65 Z28 65)⟩,⟨(R u84 Z948 84),(R (R Z4978 u93 93) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1771,(R Z5603 u115 115),Z1771,Z1771⟩,⟨(R u121 Z2950 121),(R Z6456 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z288,(R (R Z4406 u93 93) u117 117),(R Z7356 u28 28),Z288⟩,⟨(R u7 Z1137 7),(R Z5247 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R (R Z5742 u114 114) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3352,Z6715,Z3352,Z3352⟩⟩,⟨⟨Z443,(R (R Z4706 u115 115) u127 127),Z7698,Z443⟩,⟨Z1337,(R Z5371 u124 124),Z1337,Z1337⟩,⟨(R Z2213 u44 44),(R Z5992 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3575,Z6823,Z3575,Z3575⟩⟩,⟨⟨Z682,(R Z4849 u76 76),Z682,Z682⟩,⟨Z1578,(R (R Z5502 u115 115) u127 127),Z1578,Z1578⟩,⟨(R u108 Z2491 108),Z6212,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3823,Z6983,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4221 u109 109),(R (R Z7192 u16 16) u28 28),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5006 u114 114),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1831,(R (R Z5638 u114 114) u115 115),Z1831,Z1831⟩,⟨(R u57 Z3019 57),Z6512,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4474 u100 100),(R (R Z7446 u16 16) u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R (R Z5286 u109 109) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2024,(R Z5796 u114 114),Z2024,Z2024⟩,⟨Z3390,(R Z6738 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z486,(R (R Z4746 u76 76) u115 115),(R Z7760 u28 28),Z486⟩,⟨Z1375,(R (R Z5406 u114 114) u124 124),Z1375,Z1375⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6032,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3633,Z6857,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4872 u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,(R (R (R Z5526 u93 93) u100 100) u114 114),Z1638,Z1638⟩,⟨(R u54 Z2579 54),Z6284,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3875,Z7054,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4276,(R Z7238 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,(R Z5038 u117 117),Z1047,Z1047⟩,⟨(R Z1920 u117 117),(R (R Z5674 u100 100) u114 114),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3198 126),Z6574,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4590 u109 109),Z7532,(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),Z5316,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u120 Z2076 120),(R (R (R Z5833 u109 109) u117 117) u124 124),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3446,Z6761,Z3446,Z3446⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4788 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u84 Z1422 84),(R Z5435 u109 109),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2401,Z6100,Z2401,Z2401⟩,⟨Z3668,(R Z6891 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R (R Z5550 u93 93) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6332 u16 16),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R Z3982 u76 76),Z7083,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4034 u76 76) u117 117),Z7121,(R u1 Z16 1)⟩,⟨(R u84 Z892 84),(R Z4960 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1729,(R (R (R Z5577 u93 93) u115 115) u117 117),Z1729,Z1729⟩,⟨(R u120 Z2914 120),(R Z6410 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4374 u93 93) u100 100),(R Z7295 u16 16),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1113,(R Z5221 u127 127),Z1113,Z1113⟩,⟨Z1965,(R Z5715 u124 124),Z1965,Z1965⟩,⟨Z3321,Z6652,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z401 1),(R Z4670 u127 127),(R Z7633 u28 28),(R u1 Z401 1)⟩,⟨(R u121 Z1276 121),(R Z5352 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2164 108),Z5968,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3525,(R Z6796 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z4830 u76 76) u109 109),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1556,(R Z5475 u114 114),Z1556,Z1556⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6174 u16 16),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3756,(R (R Z6936 u16 16) u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4190,Z7153,(R u65 Z32 65)⟩,⟨(R u84 Z999 84),(R Z4985 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1788,(R Z5613 u117 117),Z1788,Z1788⟩,⟨(R u121 Z2955 121),Z6472,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z292,(R (R Z4414 u93 93) u124 124),Z7372,Z292⟩,⟨(R u7 Z1145 7),(R (R Z5254 u100 100) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),(R (R Z5766 u109 109) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3359,Z6719,Z3359,Z3359⟩⟩,⟨⟨Z454,(R (R Z4716 u117 117) u124 124),(R Z7733 u28 28),Z454⟩,⟨Z1341,(R Z5378 u117 117),Z1341,Z1341⟩,⟨(R u108 Z2219 108),Z6000,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3593,Z6831,Z3593,Z3593⟩⟩,⟨⟨Z690,(R (R Z4853 u76 76) u114 114),Z690,Z690⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5510 u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u108 Z2498 108),Z6232,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3835,(R Z6994 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4236 u115 115),(R Z7199 u16 16),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5015 u114 114),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1871,(R (R Z5643 u115 115) u117 117),Z1871,Z1871⟩,⟨(R u57 Z3029 57),Z6532,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4490 u100 100) u114 114),(R Z7463 u16 16),(R u71 Z318 71)⟩,⟨Z1184,(R (R Z5291 u109 109) u127 127),Z1184,Z1184⟩,⟨Z2041,(R (R Z5805 u114 114) u124 124),Z2041,Z2041⟩,⟨Z3424,Z6743,Z3424,Z3424⟩⟩,⟨⟨(R Z490 u76 76),(R Z4768 u76 76),Z7809,(R Z490 u76 76)⟩,⟨Z1381,(R (R Z5414 u117 117) u127 127),Z1381,Z1381⟩,⟨Z2308,Z6048,Z2308,Z2308⟩,⟨Z3644,Z6866,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1644,(R Z5532 u93 93),Z1644,Z1644⟩,⟨Z2633,(R Z6300 u16 16),Z2633,Z2633⟩,⟨Z3883,Z7061,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4292 u114 114),(R Z7249 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5046 u114 114) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1924,(R (R Z5679 u100 100) u127 127),Z1924,Z1924⟩,⟨(R u126 Z3203 126),Z6584,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4603 u115 115),(R Z7568 u28 28),(R u7 Z344 7)⟩,⟨(R u120 Z1224 120),(R Z5323 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2089 57),(R (R Z5842 u114 114) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3454,Z6772,Z3454,Z3454⟩⟩,⟨⟨Z548,(R (R Z4797 u76 76) u124 124),Z548,Z548⟩,⟨Z1458,(R Z5442 u127 127),Z1458,Z1458⟩,⟨Z2405,(R Z6112 u16 16),Z2405,Z2405⟩,⟨Z3691,Z6895,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z843 65),Z4926,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1675 1),(R (R Z5555 u93 93) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6348 u16 16),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R Z3990 u76 76),Z7095,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4054,(R Z7130 u28 28),(R u65 Z20 65)⟩,⟨(R Z915 u114 114),(R Z4968 u93 93),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R (R Z5586 u93 93) u124 124) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6420,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z267,(R Z4384 u93 93),(R Z7300 u16 16),Z267⟩,⟨(R Z1124 u118 118),(R (R Z5229 u93 93) u114 114),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1974 u118 118),(R (R Z5726 u109 109) u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3325,Z6664,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4680 u114 114) u117 117),(R Z7646 u28 28),(R u65 Z415 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5361 u100 100) u124 124),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2175 108),Z5976,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3550,(R Z6808 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z652,(R (R Z4836 u76 76) u124 124),Z652,Z652⟩,⟨Z1562,(R (R Z5484 u109 109) u117 117),Z1562,Z1562⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6188,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3760,Z6959,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4198 u93 93),(R Z7173 u16 16),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4993 u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1813 u100 100),(R Z5620 u115 115),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2959 121),(R Z6494 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z296,(R (R Z4420 u93 93) u127 127),(R Z7415 u16 16),Z296⟩,⟨(R u71 Z1158 71),(R Z5264 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),(R (R Z5775 u114 114) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3376,Z6724,Z3376,Z3376⟩⟩,⟨⟨Z462,(R (R Z4730 u124 124) u127 127),(R Z7742 u28 28),Z462⟩,⟨Z1361,(R Z5386 u117 117),Z1361,Z1361⟩,⟨(R u108 Z2223 108),Z6008,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3611,(R Z6840 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z695,(R (R Z4860 u76 76) u109 109),Z695,Z695⟩,⟨Z1606,(R (R Z5515 u93 93) u114 114),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z6248,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3859,Z7037,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4248 u124 124),Z7210,(R u65 Z68 65)⟩,⟨Z1025,(R Z5020 u127 127),Z1025,Z1025⟩,⟨Z1885,(R Z5653 u100 100),Z1885,Z1885⟩,⟨(R u57 Z3033 57),(R Z6544 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4518,(R Z7469 u16 16),(R u71 Z325 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5301 u114 114) u124 124),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2054 u56 56),(R (R Z5813 u117 117) u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3430,Z6750,Z3430,Z3430⟩⟩,⟨⟨Z499,(R Z4774 u76 76),Z499,Z499⟩,⟨Z1387,(R Z5422 u93 93),Z1387,Z1387⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6062 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3651,Z6882,Z3651,Z3651⟩⟩,⟨⟨Z800,(R (R Z4887 u76 76) u124 124),Z800,Z800⟩,⟨Z1652,(R (R Z5537 u93 93) u115 115),Z1652,Z1652⟩,⟨(R u54 Z2722 54),(R (R Z6310 u16 16) u28 28),(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3915,(R Z7071 u16 16),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4308 u124 124),(R Z7254 u28 28),(R Z162 u20 20)⟩,⟨Z1077,(R (R Z5056 u124 124) u127 127),Z1077,Z1077⟩,⟨Z1931,(R (R (R Z5685 u100 100) u109 109) u124 124),Z1931,Z1931⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6604,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4631 u109 109) u115 115),(R Z7589 u28 28),(R u71 Z364 71)⟩,⟨(R u120 Z1228 120),(R (R Z5334 u93 93) u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2102 57),(R (R (R Z5856 u114 114) u115 115) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3491,(R Z6781 u16 16),Z3491,Z3491⟩⟩,⟨⟨Z599,(R (R Z4809 u76 76) u117 117),Z599,Z599⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5448 u100 100) u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2412,(R Z6130 u28 28),Z2412,Z2412⟩,⟨Z3708,(R Z6902 u16 16),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z851 65),(R Z4933 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),(R (R (R Z5561 u93 93) u109 109) u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2837,(R Z6362 u28 28),Z2837,Z2837⟩,⟨(R Z3998 u76 76),Z7099,(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4014 u76 76),Z7107,(R u1 Z6 1)⟩,⟨Z864,(R Z4944 u109 109),Z864,Z864⟩,⟨(R u65 Z1704 65),(R (R Z5568 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2848 u56 56),Z6380,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4340 u109 109),Z7271,(R u84 Z179 84)⟩,⟨Z1088,(R Z5206 u124 124),Z1088,Z1088⟩,⟨Z1952,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1952,Z1952⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6620,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4644 u109 109) u124 124),(R Z7596 u28 28),(R u71 Z369 71)⟩,⟨(R u57 Z1245 57),Z5342,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2125 121),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3505,(R Z6786 u16 16),Z3505,Z3505⟩⟩,⟨⟨Z612,(R (R Z4819 u76 76) u93 93),Z612,Z612⟩,⟨(R u126 Z1544 126),(R Z5456 u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2423,Z6144,Z2423,Z2423⟩,⟨Z3719,Z6910,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4074 u100 100),Z7138,(R u65 Z25 65)⟩,⟨(R Z942 u20 20),(R (R Z4974 u93 93) u115 115),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1765,(R (R Z5597 u100 100) u127 127),Z1765,Z1765⟩,⟨(R u57 Z2947 57),Z6440,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z272,(R (R Z4400 u93 93) u114 114),Z7332,Z272⟩,⟨Z1129,(R Z5239 u109 109),Z1129,Z1129⟩,⟨(R u7 Z1984 7),(R (R Z5738 u114 114) u115 115),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3339,Z6708,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4693 u115 115) u117 117),(R Z7690 u28 28),(R u65 Z431 65)⟩,⟨Z1326,Z5366,Z1326,Z1326⟩,⟨Z2207,Z5986,Z2207,Z2207⟩,⟨Z3570,Z6818,Z3570,Z3570⟩⟩,⟨⟨Z679,(R (R (R Z4843 u76 76) u100 100) u114 114),Z679,Z679⟩,⟨Z1569,(R (R Z5497 u114 114) u124 124),Z1569,Z1569⟩,⟨(R u108 Z2486 108),Z6202,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3789,Z6973,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4216,(R Z7189 u16 16),(R u1 Z41 1)⟩,⟨(R u84 Z1008 84),(R (R Z5000 u100 100) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1819,(R (R Z5630 u109 109) u124 124),Z1819,Z1819⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6506,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4455 u117 117),(R Z7436 u16 16),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R Z5279 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),(R (R Z5792 u109 109) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3385,Z6734,Z3385,Z3385⟩⟩,⟨⟨Z483,(R (R Z4743 u76 76) u109 109),(R Z7751 u28 28),Z483⟩,⟨Z1370,(R Z5397 u114 114),Z1370,Z1370⟩,⟨Z2241,Z6026,Z2241,Z2241⟩,⟨Z3618,(R Z6847 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z702,(R (R Z4867 u76 76) u127 127),Z702,Z702⟩,⟨Z1633,(R (R Z5522 u93 93) u100 100),Z1633,Z1633⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z6268,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,⟨Z3864,Z7044,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4260 u93 93),Z7227,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,(R (R Z5034 u109 109) u124 124),Z1041,Z1041⟩,⟨Z1897,(R (R Z5668 u100 100) u117 117),Z1897,Z1897⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6566 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4582 u124 124),(R Z7502 u28 28),(R (R u71 Z333 71) u79 79)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5309 u117 117) u127 127),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u120 Z2070 120),(R (R (R Z5827 u109 109) u114 114) u127 127),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3439,Z6756,Z3439,Z3439⟩⟩,⟨⟨Z517,(R (R Z4785 u76 76) u93 93),Z517,Z517⟩,⟨Z1392,(R (R Z5429 u93 93) u124 124),Z1392,Z1392⟩,⟨(R u126 Z2391 126),Z6080,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3663,Z6888,Z3663,Z3663⟩⟩,⟨⟨(R Z808 u79 79),(R (R (R Z4893 u76 76) u114 114) u127 127),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1657,(R (R Z5545 u93 93) u114 114),Z1657,Z1657⟩,⟨Z2732,(R Z6324 u16 16),Z2732,Z2732⟩,⟨(R Z3974 u76 76),(R Z7077 u16 16),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4022 u76 76),(R Z7118 u28 28),(R u1 Z13 1)⟩,⟨(R Z887 u20 20),(R Z4948 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1723,(R (R (R Z5573 u93 93) u114 114) u117 117),Z1723,Z1723⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6400,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4356 u117 117),Z7280,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z5214 u109 109),Z1105,Z1105⟩,⟨Z1959,(R (R (R Z5707 u100 100) u124 124) u127 127),Z1959,Z1959⟩,⟨Z3318,Z6636,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),(R Z4650 u114 114),Z7612,(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R Z5348 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5960,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3521,Z6793,Z3521,Z3521⟩⟩,⟨⟨Z621,(R (R (R Z4824 u76 76) u93 93) u124 124),Z621,Z621⟩,⟨Z1553,(R Z5467 u114 114),Z1553,Z1553⟩,⟨(R (R Z2449 u79 79) u109 109),Z6160,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3752,Z6920,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4106 u117 117),Z7147,(R u65 Z29 65)⟩,⟨(R Z969 u115 115),Z4980,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1773,(R Z5604 u117 117),Z1773,Z1773⟩,⟨(R u121 Z2952 121),Z6460,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z289,(R (R Z4407 u93 93) u117 117),(R Z7357 u28 28),Z289⟩,⟨(R u7 Z1139 7),(R Z5249 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R (R Z5743 u115 115) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3353,(R Z6716 u16 16),Z3353,Z3353⟩⟩,⟨⟨Z446,(R (R Z4707 u115 115) u127 127),Z7707,Z446⟩,⟨Z1338,(R Z5372 u127 127),Z1338,Z1338⟩,⟨(R Z2214 u44 44),Z5994,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3579,Z6824,Z3579,Z3579⟩⟩,⟨⟨Z683,(R Z4850 u76 76),Z683,Z683⟩,⟨Z1579,(R (R Z5504 u117 117) u124 124),Z1579,Z1579⟩,⟨(R u108 Z2493 108),Z6214,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3824,Z6987,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4224 u109 109),(R Z7194 u16 16),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5008 u117 117),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5639 u114 114) u117 117),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z3020 57),Z6514,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4478 u100 100),(R (R Z7448 u16 16) u28 28),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R (R Z5287 u109 109) u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,(R Z5800 u124 124),Z2030,Z2030⟩,⟨Z3413,Z6740,Z3413,Z3413⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4747 u76 76) u117 117),Z7769,(R Z487 u76 76)⟩,⟨Z1376,(R (R Z5407 u114 114) u127 127),Z1376,Z1376⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z6036,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨Z3635,Z6858,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4875 u76 76) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1639,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1639,Z1639⟩,⟨(R (R Z2584 u52 52) u58 58),Z6292,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3880,Z7056,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4278,Z7241,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,(R (R Z5042 u114 114) u115 115),Z1049,Z1049⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5675 u100 100) u115 115),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z3199 126),Z6576,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4594,Z7541,(R u7 Z338 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5318,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R Z2078 u100 100),(R (R (R Z5834 u109 109) u117 117) u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3447,(R Z6764 u16 16),Z3447,Z3447⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4793 u76 76) u114 114),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u84 Z1425 84),(R Z5437 u114 114),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2402,Z6104,Z2402,Z2402⟩,⟨Z3670,Z6892,Z3670,Z3670⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4903 u76 76) u124 124) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R (R Z5551 u93 93) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6338 u16 16),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R Z3984 u76 76),Z7084,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4042 u76 76) u124 124),Z7123,(R u1 Z17 1)⟩,⟨(R u84 Z901 84),(R Z4962 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1734,(R (R (R Z5580 u93 93) u115 115) u127 127),Z1734,Z1734⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6412 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4377 u93 93),(R Z7296 u16 16),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R (R Z5223 u93 93) u100 100),Z1114,Z1114⟩,⟨Z1968,(R Z5716 u127 127),Z1968,Z1968⟩,⟨Z3322,Z6654,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4674 u114 114) u115 115),Z7634,(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),(R Z5353 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2166 108),(R Z5970 u16 16),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3545,Z6799,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R Z4832 u76 76) u114 114),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1557,(R Z5476 u115 115),Z1557,Z1557⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z6176 u16 16),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3757,(R Z6938 u16 16),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4192,Z7155,(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4987 u117 117),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1789,(R Z5615 u124 124),Z1789,Z1789⟩,⟨(R u121 Z2956 121),Z6476,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z293,(R (R Z4415 u93 93) u124 124),(R Z7403 u16 16),Z293⟩,⟨(R u7 Z1146 7),Z5258,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R (R Z5767 u109 109) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3372,Z6720,Z3372,Z3372⟩⟩,⟨⟨Z456,(R (R Z4718 u117 117) u127 127),(R Z7734 u28 28),Z456⟩,⟨Z1353,(R Z5380 u124 124),Z1353,Z1353⟩,⟨(R u108 Z2220 108),Z6002,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3606,Z6832,Z3606,Z3606⟩⟩,⟨⟨Z691,(R (R Z4855 u76 76) u117 117),Z691,Z691⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5511 u93 93),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u108 Z2499 108),(R Z6236 u16 16),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3839,(R Z6995 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4238 u117 117),Z7203,(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5016 u115 115),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1876,(R (R Z5648 u117 117) u124 124),Z1876,Z1876⟩,⟨(R u57 Z3030 57),(R Z6536 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4494 u100 100) u115 115),(R Z7465 u16 16),(R u71 Z319 71)⟩,⟨Z1196,(R Z5292 u114 114),Z1196,Z1196⟩,⟨Z2048,(R (R Z5806 u114 114) u127 127),Z2048,Z2048⟩,⟨Z3425,Z6745,Z3425,Z3425⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4770 u76 76) u93 93),Z7824,(R Z492 u76 76)⟩,⟨Z1384,(R Z5418 u93 93),Z1384,Z1384⟩,⟨Z2310,Z6052,Z2310,Z2310⟩,⟨Z3645,Z6869,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4881 u76 76) u109 109) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1646,(R (R Z5534 u93 93) u109 109),Z1646,Z1646⟩,⟨(R Z2634 u52 52),(R Z6304 u16 16),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3886,(R Z7068 u16 16),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z141,(R Z4294 u115 115),(R Z7250 u28 28),Z141⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5047 u115 115) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1925,(R (R Z5680 u100 100) u109 109),Z1925,Z1925⟩,⟨(R u126 Z3205 126),Z6592,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4614 u124 124),(R Z7578 u28 28),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),(R Z5330 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2095 57),(R (R Z5848 u117 117) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3456,Z6774,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R (R Z4798 u76 76) u127 127),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1461,(R Z5444 u100 100),Z1461,Z1461⟩,⟨Z2407,Z6120,Z2407,Z2407⟩,⟨Z3694,Z6896,Z3694,Z3694⟩⟩,⟨⟨(R u65 Z845 65),Z4927,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R (R Z5558 u93 93) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6352,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨(R Z3992 u76 76),Z7096,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R Z7131 u28 28),(R u65 Z21 65)⟩,⟨Z917,(R Z4969 u93 93),Z917,Z917⟩,⟨(R Z1760 u100 100),(R Z5589 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2940 57),Z6424,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z268,(R (R Z4390 u93 93) u109 109),Z7308,Z268⟩,⟨(R Z1125 u118 118),(R (R Z5230 u93 93) u115 115),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1975 u118 118),(R (R Z5728 u109 109) u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3326,Z6672,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4686 u114 114) u124 124),(R Z7647 u28 28),(R u65 Z418 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5362 u100 100) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2177 108),Z5978,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3563,Z6810,Z3563,Z3563⟩⟩,⟨⟨Z657,(R (R Z4837 u76 76) u127 127),Z657,Z657⟩,⟨Z1563,(R (R Z5487 u109 109) u127 127),Z1563,Z1563⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6192,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3762,(R Z6961 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4200 u93 93),Z7176,(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),(R (R Z4994 u100 100) u109 109),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5621 u117 117),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u121 Z2960 121),(R Z6496 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z297,(R Z4422 u100 100),(R Z7416 u16 16),Z297⟩,⟨(R u71 Z1161 71),(R Z5266 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),(R (R Z5777 u114 114) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3378,Z6726,Z3378,Z3378⟩⟩,⟨⟨Z464,(R Z4734 u76 76),(R Z7743 u28 28),Z464⟩,⟨(R Z1363 u28 28),(R (R Z5391 u109 109) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2224 108),Z6010,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3613,(R Z6841 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z696,(R (R Z4862 u76 76) u114 114),Z696,Z696⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5516 u93 93) u115 115),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6252,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3860,(R Z7038 u16 16),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4252 u127 127),(R Z7217 u28 28),(R u65 Z69 65)⟩,⟨Z1027,(R Z5023 u114 114),Z1027,Z1027⟩,⟨Z1888,(R (R Z5657 u100 100) u114 114),Z1888,Z1888⟩,⟨(R u57 Z3034 57),(R Z6548 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4524 u109 109),(R Z7471 u16 16),(R u71 Z326 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5302 u114 114) u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2055 u56 56),(R (R Z5816 u124 124) u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3432,Z6751,Z3432,Z3432⟩⟩,⟨⟨Z500,(R (R Z4776 u76 76) u109 109),Z500,Z500⟩,⟨Z1388,(R (R Z5423 u93 93) u109 109),Z1388,Z1388⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6064 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3654,Z6884,Z3654,Z3654⟩⟩,⟨⟨Z804,(R (R Z4888 u76 76) u127 127),Z804,Z804⟩,⟨Z1653,(R (R Z5538 u93 93) u117 117),Z1653,Z1653⟩,⟨(R u54 Z2723 54),(R (R Z6312 u16 16) u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨(R Z3927 u100 100),(R (R Z7072 u16 16) u28 28),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨Z163,(R Z4310 u127 127),(R Z7256 u28 28),Z163⟩,⟨Z1079,Z5197,Z1079,Z1079⟩,⟨(R u54 Z1936 54),(R (R (R Z5686 u100 100) u109 109) u127 127),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z3231,Z6608,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4632 u109 109) u115 115),(R Z7590 u28 28),(R u71 Z365 71)⟩,⟨Z1235,(R (R Z5335 u93 93) u115 115),Z1235,Z1235⟩,⟨(R u121 Z2112 121),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3498,(R Z6782 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z602,(R (R Z4813 u76 76) u93 93),Z602,Z602⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5450 u100 100) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2413,(R Z6132 u28 28),Z2413,Z2413⟩,⟨Z3710,Z6903,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z853 65),(R Z4935 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2838,(R Z6364 u28 28),Z2838,Z2838⟩,⟨(R (R Z4002 u76 76) u100 100),Z7100,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4017 u76 76) u109 109),(R Z7108 u28 28),(R u1 Z7 1)⟩,⟨Z873,Z4945,Z873,Z873⟩,⟨Z1706,(R (R Z5570 u93 93) u124 124),Z1706,Z1706⟩,⟨(R Z2849 u56 56),Z6382,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4342,Z7272,(R (R Z189 u76 76) u100 100)⟩,⟨(R u54 Z1089 54),(R Z5207 u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1954,(R (R (R Z5697 u100 100) u114 114) u127 127),Z1954,Z1954⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6628,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4645 u109 109) u127 127),Z7598,(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R Z5344 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z5954,Z2136,Z2136⟩,⟨Z3506,(R Z6787 u16 16),Z3506,Z3506⟩⟩,⟨⟨Z615,(R (R (R Z4820 u76 76) u93 93) u114 114),Z615,Z615⟩,⟨(R u126 Z1545 126),(R Z5458 u114 114),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2425,Z6148,Z2425,Z2425⟩,⟨Z3733,Z6912,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4084,Z7140,(R u65 Z26 65)⟩,⟨Z943,(R (R Z4975 u93 93) u117 117),Z943,Z943⟩,⟨Z1767,Z5599,Z1767,Z1767⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6448,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z285,(R (R Z4402 u93 93) u115 115),Z7334,Z285⟩,⟨(R u7 Z1132 7),(R Z5241 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),(R (R Z5739 u114 114) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3341,Z6713,Z3341,Z3341⟩⟩,⟨⟨Z436,(R (R Z4695 u115 115) u117 117),(R Z7692 u28 28),Z436⟩,⟨Z1328,(R Z5367 u114 114),Z1328,Z1328⟩,⟨(R Z2210 u44 44),Z5988,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3572,(R Z6819 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z680,(R (R (R Z4845 u76 76) u100 100) u117 117),Z680,Z680⟩,⟨Z1574,(R (R Z5498 u114 114) u127 127),Z1574,Z1574⟩,⟨(R u108 Z2487 108),Z6204,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3818,Z6977,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4218,(R Z7190 u16 16),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5001 u100 100) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1822,(R (R Z5631 u109 109) u127 127),Z1822,Z1822⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6508,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4456 u117 117),(R Z7437 u16 16),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),(R Z5281 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),(R (R Z5794 u109 109) u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3386,Z6735,Z3386,Z3386⟩⟩,⟨⟨Z484,(R Z4744 u76 76),(R Z7753 u28 28),Z484⟩,⟨Z1372,(R Z5399 u117 117),Z1372,Z1372⟩,⟨(R u108 Z2269 108),Z6028,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3619,Z6849,Z3619,Z3619⟩⟩,⟨⟨Z703,(R (R Z4868 u76 76) u109 109),Z703,Z703⟩,⟨Z1635,(R (R Z5523 u93 93) u100 100),Z1635,Z1635⟩,⟨(R u54 Z2566 54),Z6272,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3866,Z7046,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4266 u100 100),(R Z7228 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z5036 u114 114),Z1044,Z1044⟩,⟨Z1898,(R (R Z5671 u100 100) u127 127),Z1898,Z1898⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6568 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R Z4584 u124 124),(R Z7512 u28 28),Z334⟩,⟨(R u120 Z1217 120),(R (R Z5312 u124 124) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2071,(R (R (R Z5828 u109 109) u115 115) u117 117),Z2071,Z2071⟩,⟨Z3441,Z6757,Z3441,Z3441⟩⟩,⟨⟨Z519,(R Z4786 u76 76),Z519,Z519⟩,⟨Z1393,(R (R Z5430 u93 93) u127 127),Z1393,Z1393⟩,⟨(R u126 Z2393 126),Z6084,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3665,Z6889,Z3665,Z3665⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R (R Z4894 u76 76) u115 115) u117 117),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1658,(R (R Z5547 u93 93) u117 117),Z1658,Z1658⟩,⟨Z2735,(R Z6328 u16 16),Z2735,Z2735⟩,⟨(R Z3975 u76 76),(R Z7079 u16 16),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4026 u76 76) u114 114),Z7119,(R u1 Z14 1)⟩,⟨(R Z888 u20 20),(R Z4950 u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1724,(R (R (R Z5575 u93 93) u114 114) u124 124),Z1724,Z1724⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6404,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4362 u124 124),(R Z7293 u16 16),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z5216 u114 114),Z1108,Z1108⟩,⟨Z1961,Z5710,Z1961,Z1961⟩,⟨Z3319,Z6642,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),(R Z4654 u115 115),Z7613,(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R Z5350 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5962,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3522,Z6794,Z3522,Z3522⟩⟩,⟨⟨Z623,(R (R (R Z4825 u76 76) u93 93) u127 127),Z623,Z623⟩,⟨Z1554,(R Z5469 u117 117),Z1554,Z1554⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6168,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3754,Z6921,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4108 u117 117),Z7151,(R u65 Z30 65)⟩,⟨(R u84 Z997 84),Z4981,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1779,(R Z5607 u127 127),Z1779,Z1779⟩,⟨(R u121 Z2953 121),Z6464,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z290,(R (R Z4408 u93 93) u117 117),(R Z7359 u28 28),Z290⟩,⟨(R u7 Z1141 7),(R (R Z5250 u100 100) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R (R Z5748 u117 117) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3355,Z6717,Z3355,Z3355⟩⟩,⟨⟨Z452,(R (R Z4714 u117 117) u124 124),Z7713,Z452⟩,⟨Z1339,(R Z5376 u114 114),Z1339,Z1339⟩,⟨(R u108 Z2216 108),Z5996,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3589,Z6826,Z3589,Z3589⟩⟩,⟨⟨Z684,(R (R Z4851 u76 76) u109 109),Z684,Z684⟩,⟨Z1584,(R (R Z5505 u117 117) u127 127),Z1584,Z1584⟩,⟨Z2495,Z6216,Z2495,Z2495⟩,⟨Z3830,(R Z6992 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4229 u114 114),(R Z7195 u16 16),(R u65 Z62 65)⟩,⟨(R u84 Z1013 84),(R Z5010 u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5641 u114 114) u124 124),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u57 Z3021 57),Z6516,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4482 u100 100) u109 109),(R (R Z7450 u16 16) u28 28),(R u7 Z316 7)⟩,⟨Z1177,(R (R Z5288 u109 109) u117 117),Z1177,Z1177⟩,⟨Z2031,(R (R Z5802 u114 114) u115 115),Z2031,Z2031⟩,⟨Z3417,Z6741,Z3417,Z3417⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4749 u76 76) u124 124),Z7798,(R Z488 u76 76)⟩,⟨Z1378,(R (R Z5408 u115 115) u117 117),Z1378,Z1378⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),Z6040,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨Z3641,Z6860,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4876 u76 76) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,(R (R (R Z5530 u93 93) u100 100) u124 124),Z1640,Z1640⟩,⟨Z2629,(R Z6294 u16 16),Z2629,Z2629⟩,⟨Z3881,Z7057,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4284 u109 109),Z7243,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u93 93),(R (R Z5043 u114 114) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5676 u100 100) u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z3200 126),Z6580,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4600 u114 114),Z7547,(R u7 Z340 7)⟩,⟨Z1222,(R Z5321 u114 114),Z1222,Z1222⟩,⟨Z2083,(R (R (R Z5837 u109 109) u124 124) u127 127),Z2083,Z2083⟩,⟨Z3449,(R Z6769 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4794 u76 76) u115 115),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u84 Z1431 84),(R Z5439 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2403,Z6108,Z2403,Z2403⟩,⟨Z3689,Z6893,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z823 1),Z4921,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R Z5552 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6340 u16 16),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨(R Z3986 u76 76),Z7088,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4044 u76 76) u124 124),(R Z7128 u28 28),(R u1 Z18 1)⟩,⟨(R u84 Z902 84),(R Z4966 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1743,(R (R (R Z5582 u93 93) u117 117) u124 124),Z1743,Z1743⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6416,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4380 u93 93),(R (R Z7297 u16 16) u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1116,(R Z5224 u93 93),Z1116,Z1116⟩,⟨(R Z1971 u118 118),(R Z5717 u109 109),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3323,Z6656,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4675 u114 114) u115 115),(R Z7644 u28 28),(R u1 Z404 1)⟩,⟨(R Z1282 u93 93),(R Z5354 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2171,(R Z5972 u16 16),Z2171,Z2171⟩,⟨Z3546,Z6806,Z3546,Z3546⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4833 u76 76) u115 115),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1559,(R Z5480 u127 127),Z1559,Z1559⟩,⟨Z2454,Z6180,Z2454,Z2454⟩,⟨Z3758,(R Z6939 u16 16),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4196,Z7158,(R u65 Z34 65)⟩,⟨(R u84 Z1001 84),(R Z4989 u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1790,(R Z5616 u127 127),Z1790,Z1790⟩,⟨(R u121 Z2957 121),Z6484,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z294,(R (R Z4416 u93 93) u124 124),(R Z7404 u16 16),Z294⟩,⟨(R u7 Z1148 7),(R Z5260 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),(R Z5768 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3373,(R Z6721 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z459,(R (R Z4719 u117 117) u127 127),(R Z7736 u28 28),Z459⟩,⟨Z1355,(R Z5381 u127 127),Z1355,Z1355⟩,⟨(R u108 Z2221 108),Z6004,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3608,Z6834,Z3608,Z3608⟩⟩,⟨⟨Z692,(R (R Z4857 u76 76) u124 124),Z692,Z692⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5513 u93 93) u109 109),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2500,Z6240,Z2500,Z2500⟩,⟨Z3854,(R Z6996 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4240 u117 117),Z7204,(R u65 Z66 65)⟩,⟨(R u84 Z1017 84),(R Z5017 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1879,(R (R Z5649 u117 117) u127 127),Z1879,Z1879⟩,⟨(R u57 Z3031 57),(R Z6538 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4506 u100 100) u124 124),(R Z7467 u16 16),(R u71 Z321 71)⟩,⟨(R Z1203 u20 20),(R (R Z5298 u114 114) u115 115),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2052,(R (R Z5810 u115 115) u127 127),Z2052,Z2052⟩,⟨Z3427,Z6747,Z3427,Z3427⟩⟩,⟨⟨Z493,(R (R Z4772 u76 76) u100 100),Z493,Z493⟩,⟨Z1385,(R (R Z5419 u93 93) u100 100),Z1385,Z1385⟩,⟨Z2313,Z6056,Z2313,Z2313⟩,⟨Z3647,Z6871,Z3647,Z3647⟩⟩,⟨⟨Z798,(R (R (R Z4882 u76 76) u109 109) u127 127),Z798,Z798⟩,⟨Z1649,(R Z5535 u93 93),Z1649,Z1649⟩,⟨(R Z2635 u52 52),(R Z6306 u16 16),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨(R Z3895 u76 76),(R Z7069 u16 16),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨Z156,(R Z4300 u117 117),(R Z7251 u28 28),Z156⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5052 u117 117) u124 124),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u54 Z1927 54),(R (R (R Z5681 u100 100) u109 109) u114 114),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u126 Z3206 126),Z6600,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4618 u127 127),Z7581,(R u71 Z362 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z5332 u93 93) u109 109),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u57 Z2097 57),(R (R Z5852 u124 124) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3488,(R Z6779 u16 16),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R (R Z4801 u76 76) u100 100),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5446 u100 100) u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2409,Z6124,Z2409,Z2409⟩,⟨Z3696,Z6898,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z847 65),(R Z4931 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),(R (R Z5559 u93 93) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,Z6356,Z2825,Z2825⟩,⟨(R (R Z3994 u76 76) u93 93),(R Z7097 u28 28),(R (R Z3994 u76 76) u93 93),(R (R Z3994 u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4060,(R Z7132 u28 28),(R u65 Z22 65)⟩,⟨Z932,(R (R Z4971 u93 93) u109 109),Z932,Z932⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5592 u100 100) u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u57 Z2941 57),Z6428,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z269,(R (R Z4392 u93 93) u109 109),Z7309,Z269⟩,⟨(R Z1126 u118 118),(R (R Z5231 u93 93) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1976 u118 118),(R (R Z5730 u109 109) u124 124),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3328,Z6678,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4687 u114 114) u124 124),(R Z7649 u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5363,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2187,Z5980,Z2187,Z2187⟩,⟨Z3564,Z6811,Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4840 u76 76) u100 100),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1564,(R Z5488 u114 114),Z1564,Z1564⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z6194 u28 28),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3763,Z6964,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4206 u100 100),(R Z7178 u28 28),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4995 u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1815 u100 100) u115 115),(R (R Z5626 u109 109) u114 114),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u121 Z2962 121),Z6500,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4434,(R (R Z7424 u16 16) u28 28),(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),(R Z5267 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),(R (R Z5778 u114 114) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3380,Z6731,Z3380,Z3380⟩⟩,⟨⟨Z472,(R (R Z4737 u76 76) u93 93),(R Z7747 u28 28),Z472⟩,⟨(R Z1364 u28 28),(R (R Z5393 u109 109) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2225 108),Z6012,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3614,(R Z6842 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z699,(R (R Z4863 u76 76) u115 115),Z699,Z699⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5517 u93 93) u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6256 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3861,Z7040,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4254,Z7219,(R u65 Z70 65)⟩,⟨Z1030,(R Z5025 u117 117),Z1030,Z1030⟩,⟨Z1893,(R (R Z5659 u100 100) u117 117),Z1893,Z1893⟩,⟨(R u121 Z3060 121),(R Z6550 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4558 u109 109),(R Z7473 u16 16),(R u71 Z328 71)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5303 u115 115) u117 117),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2058,(R (R Z5821 u109 109) u124 124),Z2058,Z2058⟩,⟨Z3433,Z6753,Z3433,Z3433⟩⟩,⟨⟨Z503,(R (R Z4778 u76 76) u114 114),Z503,Z503⟩,⟨Z1389,(R (R Z5425 u93 93) u114 114),Z1389,Z1389⟩,⟨(R u126 Z2386 126),Z6068,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3656,Z6885,Z3656,Z3656⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R (R Z4889 u76 76) u114 114) u115 115),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1654,(R (R Z5540 u93 93) u124 124),Z1654,Z1654⟩,⟨(R u54 Z2725 54),(R Z6316 u16 16),(R u54 Z2725 54),(R u54 Z2725 54)⟩,⟨Z3931,(R Z7074 u16 16),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4316 u93 93),Z7258,(R Z164 u20 20)⟩,⟨(R u54 Z1080 54),Z5198,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1937,(R (R Z5687 u100 100) u114 114),Z1937,Z1937⟩,⟨(R (R Z3232 u61 61) u64 64),Z6610,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4633 u109 109) u117 117),(R Z7591 u28 28),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R (R Z5336 u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3500,(R (R Z6783 u16 16) u28 28),Z3500,Z3500⟩⟩,⟨⟨Z603,(R (R (R Z4814 u76 76) u93 93) u100 100),Z603,Z603⟩,⟨(R u126 Z1539 126),(R (R Z5452 u100 100) u124 124),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2415,Z6136,Z2415,Z2415⟩,⟨Z3713,Z6905,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z854 65),(R Z4938 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z5564 u93 93) u109 109) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2839,Z6368,Z2839,Z2839⟩,⟨(R Z4006 u76 76),Z7101,(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41250 ok41250)
