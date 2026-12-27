import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s38349 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 57349) (lf 57349)) (node (lf 1335331) (lf 109962706092076) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 128651317035066) (lf 4765294659) (lf 4765294659)) (node (lf 2040037) (lf 138001863278660) (lf 2040037) (lf 2040037))) (node (node (lf 9740205143287027277830) (lf 1026904287253135384) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450121) (lf 13422805064) (lf 1450121) (lf 1450121)) (node (lf 48933703852041) (lf 125359359737956) (lf 48933703852041) (lf 48933703852041)) (node (lf 202317723713584) (lf 7453232280287582666764) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1543675923) (lf 14630207495) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 7896107278036934131756) (lf 1450033) (lf 1450033)) (node (lf 981902380672499858) (lf 16442818572) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105533) (lf 96768163708966) (lf 2105533) (lf 2105533))) (node (node (lf 10330573015638421454856) (lf 136349643374616) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105015642841239) (lf 8412580088802280210486) (lf 105015642841239) (lf 105015642841239)) (node (lf 141302345441441) (lf 1130500274499485732) (lf 141302345441441) (lf 141302345441441)) (node (lf 3277089) (lf 972886377069412422) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 15033860148) (lf 29140078338083) (lf 29140078338083)) (node (lf 8338874188302428700867) (lf 1026926276613275712) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411962027) (lf 134704670687320) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1155085) (lf 12885426183) (lf 1155085) (lf 1155085)) (node (lf 1053936882281627786) (lf 15302656100) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1486246156383641610) (lf 1117018066946818148) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 2007219) (lf 91269397528596) (lf 2007219) (lf 2007219))) (node (node (lf 3556941843) (lf 1026930675263766600) (lf 3556941843) (lf 3556941843)) (node (lf 12953460909) (lf 9150620983040286703660) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151126) (lf 1130488178931875862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 108863060230186) (lf 3162371) (lf 3162371))) (node (node (lf 972865490711117960) (lf 9150404799263056248856) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1414162721943142426) (lf 963870384271835190) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772459235) (lf 1130514568285077542) (lf 15772459235) (lf 15772459235)) (lf 3309867))) (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 131953610063926) (lf 12148056197) (lf 12148056197)) (node (lf 56630151028807) (lf 123159933681736) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941677) (lf 90169080578056) (lf 1941677) (lf 1941677))) (node (node (lf 1302673) (lf 15436144742) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 136355146301546) (lf 97318390243469) (lf 97318390243469)) (node (lf 13557596300) (lf 9150639029324633423974) (lf 13557596300) (lf 13557596300)) (node (lf 8523817079) (lf 107762206408726) (lf 8523817079) (lf 8523817079))) (node (node (lf 47832447049751) (lf 15034171531) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405347) (lf 123157382381620) (lf 3691405347) (lf 3691405347)) (node (lf 5973401625) (lf 1103500666028621846) (lf 5973401625) (lf 5973401625)) (node (lf 3178761) (lf 108864402407486) (lf 3178761) (lf 3178761))) (node (node (lf 4228112411) (lf 1008916277894905880) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705567) (lf 119859652853818) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906676933) (lf 1130507971886301232) (lf 15906676933) (lf 15906676933)) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 12282290339) (lf 14631305280) (lf 12282290339) (lf 12282290339)) (node (lf 127008023109831) (lf 1080973870188331080) (lf 127008023109831) (lf 127008023109831)) (node (lf 110620845065368920025317422) (lf 7305766411889671651336) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288473613) (lf 1035922481624170540) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 8633895976193365557292) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 16845438984) (lf 16040714443) (lf 16040714443)) (node (lf 1117028512710705334) (lf 10738073632) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7896026202252887867526) (lf 1117021359777448042) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 99517816152213) (lf 8855473082258443518004) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930329) (lf 137999044821018) (lf 136904298930329) (lf 136904298930329)) (node (lf 3293455) (lf 130855440597066) (lf 3293455) (lf 3293455))) (node (node (lf 1297054836638023696) (lf 1080987066072694808) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 175926223028256) (lf 117656200593466) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143526599) (lf 2007120) (lf 131407143526599) (lf 131407143526599)) (lf 3522881)))) (node (node (node (node (lf 548869) (lf 3473749) (lf 548869) (lf 548869)) (node (lf 3422871587) (lf 125355869110316) (lf 3422871587) (lf 3422871587)) (node (lf 5570617411) (lf 8486403099391829803072) (lf 5570617411) (lf 5570617411)) (node (lf 2040009) (lf 1130514570432561222) (lf 2040009) (lf 2040009))) (node (node (lf 10268844169) (lf 1116976279532273688) (lf 10268844169) (lf 10268844169)) (node (lf 58827831877675) (lf 126458199326806) (lf 58827831877675) (lf 58827831877675)) (node (lf 110514274869385) (lf 15034171518) (lf 110514274869385) (lf 110514274869385)) (node (lf 17248952497) (lf 792710505600253964) (lf 17248952497) (lf 17248952497))) (node (node (lf 5570256915) (lf 128652189450298) (lf 5570256915) (lf 5570256915)) (node (lf 62125695672337) (lf 9150485875051465343020) (lf 62125695672337) (lf 62125695672337)) (node (lf 729157) (lf 137998105182220) (lf 729157) (lf 729157)) (node (lf 1153058959936815292) (lf 111061815083046) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 119307280507029) (lf 8486276976612030644248) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802505322647) (lf 9150449851752004452406) (lf 135802505322647) (lf 135802505322647)) (node (lf 17181712544) (lf 1130511269615927332) (lf 17181712544) (lf 17181712544)) (lf 3309861))) (node (node (node (lf 1597575) (lf 3408231) (lf 1597575) (lf 1597575)) (node (lf 55528357404677) (lf 131953475846196) (lf 55528357404677) (lf 55528357404677)) (node (lf 6778560579) (lf 8855491103254022799424) (lf 6778560579) (lf 6778560579)) (node (lf 9224444023324234301610) (lf 138004682096734) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731940485) (lf 13422878792) (lf 9731940485) (lf 9731940485)) (node (lf 26941055131661) (lf 16644833400) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772278987) (lf 126458870612070) (lf 15772278987) (lf 15772278987)) (node (lf 2023603) (lf 107762072190996) (lf 2023603) (lf 2023603))) (node (node (lf 99516071190661) (lf 1053952273296474184) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030833297) (lf 9150666019036560490540) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804250415303) (lf 1130496975025029142) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227907) (lf 8781505956480817807402) (lf 3227907) (lf 3227907))) (node (node (lf 10404224882845061103626) (lf 119856968450072) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105565801316524) (lf 1053965470321688630) (lf 105565801316524) (lf 105565801316524)) (node (lf 15504007363) (lf 1130500274902138922) (lf 15504007363) (lf 15504007363)) (lf 3178801))) (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 13422362682) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 1053965471529648200) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856929871) (lf 7969759126551875895304) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433739) (lf 16107044875) (lf 1433739) (lf 1433739)) (node (lf 130303739076749) (lf 16644030584) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 1117021358905032810) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 130851950936086) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546408279848181766) (lf 14630838398) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170899) (lf 7896071253637961613364) (lf 12148170899) (lf 12148170899)) (node (lf 8120901705) (lf 1130491477735243802) (lf 8120901705) (lf 8120901705)) (node (lf 3293449) (lf 130854635290686) (lf 3293449) (lf 3293449))) (node (node (lf 6375858207) (lf 1008923974476415000) (lf 6375858207) (lf 6375858207)) (node (lf 96114251522628260181950494) (lf 1053947873035026490) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 56631493189671) (lf 138000521101360) (lf 56631493189671) (lf 56631493189671)) (lf 3440955))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 15503646887) (lf 128655746220096) (lf 15503646887) (lf 15503646887)) (node (lf 8486466157489772093574) (lf 119861129756758) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132507192090799) (lf 7969876220142187741192) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435957257) (lf 98964502642699) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 900814488306401324) (lf 7449468967) (lf 7449468967)) (node (lf 12396716465226540187664) (lf 1130514566271811592) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 206716307161176) (lf 93469494558756) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143619768341) (lf 98966247473176) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098977826827436180) (lf 119858981716022) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117012018962432152) (lf 1130500274231050272) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3227927) (lf 14496284760) (lf 3227927) (lf 3227927))) (node (node (lf 123705863954585) (lf 8855464059666025971736) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691323553) (lf 131956025983034) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 2007134) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211591)))) (node (node (node (node (lf 286731) (lf 3162463) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 136350985551916) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 8486466149786613104704) (lf 13624713411) (lf 13624713411)) (node (lf 58830516477995) (lf 1130534361642156102) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 106507) (lf 12080021511) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 14362329174) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564270277) (lf 1053968771272491110) (lf 14564270277) (lf 14564270277)) (node (lf 811091) (lf 118756651761676) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 8456192007) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 1026943871886327852) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531272257321074708) (lf 1130496974890811412) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 1720444884563509310) (lf 130853024677926) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88520954912905) (lf 7896017195049270280216) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107989974220161174) (lf 8855337975369133785142) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7181475939) (lf 137999715909668) (lf 7181475939) (lf 7181475939)) (lf 3227943))) (node (node (node (lf 1335443) (lf 3391851) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 105565330604086) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490495683) (lf 981902379933417544) (lf 13490495683) (lf 13490495683)) (node (lf 15906726117) (lf 7969624018563054534664) (lf 15906726117) (lf 15906726117))) (node (node (lf 139271) (lf 1835015) (lf 139271) (lf 139271)) (node (lf 1351106279510458380) (lf 131956697071716) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129206509461699) (lf 136354475262072) (lf 129206509461699) (lf 129206509461699)) (node (lf 1859795) (lf 9932881940) (lf 1859795) (lf 1859795))) (node (node (lf 810731505810817156) (lf 109959619084299) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132504104607889) (lf 7379517383576880857140) (lf 132504104607889) (lf 132504104607889)) (node (lf 972895731106496662) (lf 1130507970141470742) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3318163) (lf 11811815472) (lf 3318163) (lf 3318163))) (node (node (lf 119857170497674) (lf 7379562404179991855128) (lf 119857170497674) (lf 119857170497674)) (node (lf 35738356244511) (lf 8855464076158700388406) (lf 35738356244511) (lf 35738356244511)) (node (lf 8634112179769926238370) (lf 1130511270018580522) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309873))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 56628540137507) (lf 15301640250) (lf 56628540137507) (lf 56628540137507)) (node (lf 113812943986883) (lf 8634112164368642523208) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129856897071) (lf 107761266884616) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695879) (lf 16643981323) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488486540) (lf 8486313016404165951532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449747535) (lf 1130485978969063432) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 10335420442) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615985504407) (lf 136354475212807) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482805) (lf 7896107282434980642868) (lf 1482805) (lf 1482805)) (node (lf 12691900403601495359512) (lf 1130500273828397082) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3244301) (lf 130855037943876) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 8855401009271242670104) (lf 10671579287) (lf 10671579287)) (node (lf 105565935550638) (lf 963880277192015930) (lf 105565935550638) (lf 105565935550638)) (node (lf 13208400238163494748198) (lf 1130534360165761072) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3244351))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 11208532105) (lf 117661166649416) (lf 11208532105) (lf 11208532105)) (node (lf 48933166964805) (lf 1117015867252473942) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080995317913796782) (lf 972852292611670024) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731940489) (lf 1026920779659116598) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 1053936877918699564) (lf 12819243183) (lf 12819243183)) (node (lf 712787) (lf 137997836861448) (lf 712787) (lf 712787)) (node (lf 1153058410315284696) (lf 108862657576996) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 48930482233367) (lf 109961363914776) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638307680295) (lf 1053942375476838454) (lf 34638307680295) (lf 34638307680295)) (node (lf 137453652033690) (lf 1130512368859136032) (lf 137453652033690) (lf 137453652033690)) (node (lf 3490073) (lf 7969876249829001691198) (lf 3490073) (lf 3490073))) (node (node (lf 123708011454617) (lf 1035911485635477528) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197630113) (lf 136354475212858) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892581) (lf 1130511271360757822) (lf 1892581) (lf 1892581)) (lf 3457353)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 105565196386356) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 119859653361728) (lf 14161600707) (lf 14161600707)) (node (lf 1630361895557480490) (lf 134704670638160) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155211) (lf 12214255623) (lf 1155211) (lf 1155211)) (node (lf 129204361715875) (lf 15705260138) (lf 129204361715875) (lf 129204361715875)) (node (lf 972888033719779464) (lf 128657491214442) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023669) (lf 82473304375316) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 1116998270033264704) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 9150611975841031946284) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 1130507970007253012) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248952545) (lf 972868785286086694) (lf 17248952545) (lf 17248952545))) (node (node (lf 720660063086346376) (lf 819738698957897752) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638576050203) (lf 8412679167994082541622) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024035) (lf 16443031590) (lf 6913024035) (lf 6913024035)) (lf 3162411))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 15369281699) (lf 15033876534) (lf 15369281699) (lf 15369281699)) (node (lf 15369543813) (lf 8634040106774604464200) (lf 15369543813) (lf 15369543813)) (node (lf 1974509) (lf 84671522357256) (lf 1974509) (lf 1974509))) (node (node (lf 647215) (lf 15301640199) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 131956831289446) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906463941) (lf 8855491123045232099428) (lf 15906463941) (lf 15906463941)) (node (lf 2040053) (lf 87970996813846) (lf 2040053) (lf 2040053))) (node (node (lf 30238247673875) (lf 123159664746582) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959857203) (lf 8855256909476329340980) (lf 3959857203) (lf 3959857203)) (node (lf 1108003719927611542) (lf 1130512368188047382) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3482023) (lf 8781505959779352690736) (lf 3482023) (lf 3482023))) (node (node (lf 2214846487) (lf 8855301930079440338968) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956087) (lf 1053942376819408950) (lf 69823350956087) (lf 69823350956087)) (node (lf 195719848542244) (lf 138000118562858) (lf 195719848542244) (lf 195719848542244)) (lf 3473717))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 16643981370) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127007486189767) (lf 8855491107652069310536) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076833871) (lf 118756383326216) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7600842271574581133446) (lf 1138814) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 7084369473998944649260) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1130494775062216712) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 91270202834976) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782145171) (lf 1080989262411497483) (lf 118209782145171) (lf 118209782145171)) (node (lf 1387137825643986964) (lf 963869284760207412) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441666201) (lf 1130511268944838682) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162383) (lf 13288325190) (lf 3162383) (lf 3162383))) (node (node (lf 1318945) (lf 119856969007128) (lf 1318945) (lf 1318945)) (node (lf 105015575691422) (lf 109959619084346) (lf 105015575691422) (lf 105015575691422)) (node (lf 16040911047) (lf 16443293766) (lf 16040911047) (lf 16040911047)) (lf 3375425))) (node (node (node (lf 9739988966106397196292) (lf 10201686040) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368201) (lf 126457259802696) (lf 1368201) (lf 1368201)) (node (lf 48933166964745) (lf 1035945570495938646) (lf 48933166964745) (lf 48933166964745)) (node (lf 1076488969238724782) (lf 87970325725196) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11879456905) (lf 100064014286859) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 8412580083304722071596) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 1130491476795719692) (lf 14430134467) (lf 14430134467)) (node (lf 2056429) (lf 7969849213937586257956) (lf 2056429) (lf 2056429))) (node (node (lf 48929945329673) (lf 125354526933016) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437512784544503578662) (lf 7379562420672666271798) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1576312102153994270) (lf 137999447474208) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3326235) (lf 972881979022901310) (lf 3326235) (lf 3326235))) (node (node (lf 1008911880453079192) (lf 98967589650476) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595480224) (lf 1053968763756265530) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2040039) (lf 138001460740158) (lf 2040039) (lf 2040039)) (lf 3342667))))) (node (node (node (node (node (lf 90117) (lf 3293521) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 117659287601196) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 131949851967546) (lf 5033730115) (lf 5033730115)) (node (lf 1876169) (lf 1103500669115629636) (lf 1876169) (lf 1876169))) (node (node (lf 9731907717) (lf 1035911486239457304) (lf 9731907717) (lf 9731907717)) (node (lf 96768164659336) (lf 14631485526) (lf 96768164659336) (lf 96768164659336)) (node (lf 12101460469257547055112) (lf 128657894621290) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 202317723467824) (lf 93467883945996) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1812111379) (lf 14630838330) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688749) (lf 1008916279237083180) (lf 62125695688749) (lf 62125695688749)) (node (lf 5973368901) (lf 16845471756) (lf 5973368901) (lf 5973368901)) (node (lf 2007277) (lf 104464745218086) (lf 2007277) (lf 2007277))) (node (node (lf 10330573015638421438472) (lf 10201579544) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 100617327796375) (lf 8486367065097252634678) (lf 100617327796375) (lf 100617327796375)) (node (lf 17181712600) (lf 16443015204) (lf 17181712600) (lf 17181712600)) (node (lf 3178789) (lf 111056983294026) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 125356405981236) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 8634112159970596012096) (lf 1613893) (lf 1613893)) (node (lf 131407411765419) (lf 138003205570648) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9887652990688889487364) (lf 12886007872) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1053937981793255562) (lf 15436873830) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12175328513094792527882) (lf 125359358984292) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056439) (lf 93468420816916) (lf 2056439) (lf 2056439))) (node (node (lf 3556974613) (lf 1026930675532202056) (lf 3556974613) (lf 3556974613)) (node (lf 11879686289) (lf 1035922480751755308) (lf 11879686289) (lf 11879686289)) (node (lf 103367511405016791359471638) (lf 1130491477466808342) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3187075) (lf 11409162282) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 819738703521300504) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 123159933534262) (lf 12953559221) (lf 12953559221)) (node (lf 15369789635) (lf 137999850012710) (lf 15369789635) (lf 15369789635)) (lf 3391789))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 15369412773) (lf 136351656640566) (lf 15369412773) (lf 15369412773)) (node (lf 56630687899719) (lf 1080983770759037000) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 7231862342004387381256) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 15435874315) (lf 1433745) (lf 1433745)) (node (lf 103915728511117) (lf 15704506474) (lf 103915728511117) (lf 103915728511117)) (node (lf 15839346828) (lf 9150666050922397696102) (lf 15839346828) (lf 15839346828)) (node (lf 8121147495) (lf 108861718052886) (lf 8121147495) (lf 8121147495))) (node (node (lf 84022336846697872777953286) (lf 126458468032614) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405331) (lf 1080962874132086836) (lf 3691405331) (lf 3691405331)) (node (lf 66526426882121) (lf 1130522263792844822) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 111063425695806) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 8633977029991542095896) (lf 6375596059) (lf 6375596059)) (node (lf 69823216672815) (lf 123158187737146) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369543845) (lf 1130512369932877872) (lf 15369543845) (lf 15369543845)) (lf 3522871))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515811) (lf 15033958464) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 1117002667207360584) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110621361578709332299202606) (lf 855758701360300040) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5435957261) (lf 1053936880133685292) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 8855256905078282829868) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 1130507969201946632) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 118757993938976) (lf 2039929) (lf 2039929))) (node (node (lf 7896026205551489900678) (lf 1117024658312331376) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103915996881045) (lf 1035926878798266420) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454570696) (lf 1130534358689366042) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326223) (lf 14496235600) (lf 3326223) (lf 3326223))) (node (node (lf 1297071879269629968) (lf 1117015863091724312) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 175926222913568) (lf 15034171450) (lf 175926222913568) (lf 175926222913568)) (node (lf 127008828350631) (lf 2056272) (lf 127008828350631) (lf 127008828350631)) (lf 3547567)))) (node (node (node (node (lf 286727) (lf 3490133) (lf 286727) (lf 286727)) (node (lf 3422904355) (lf 126455380754476) (lf 3422904355) (lf 3422904355)) (node (lf 6644359235) (lf 8633977051981774651456) (lf 6644359235) (lf 6644359235)) (node (lf 1117024664420122824) (lf 138001997496390) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 13490069641) (lf 83571944439832) (lf 13490069641) (lf 13490069641)) (node (lf 58827831894059) (lf 128657222615126) (lf 58827831894059) (lf 58827831894059)) (node (lf 14564270279) (lf 1053967671760863332) (lf 14564270279) (lf 14564270279)) (node (lf 1153054011731837104) (lf 104463000387596) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10134659219) (lf 131948912001031) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446929) (lf 900814491930394668) (lf 62126769446929) (lf 62126769446929)) (node (lf 729109) (lf 1130485979774369812) (lf 729109) (lf 729109)) (node (lf 69826438225983) (lf 11140726822) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88520954929289) (lf 8855211858086892765208) (lf 88520954929289) (lf 88520954929289)) (node (lf 135801968320663) (lf 7896107283534492270646) (lf 135801968320663) (lf 135801968320663)) (node (lf 140752589619360) (lf 1130512369127571492) (lf 140752589619360) (lf 140752589619360)) (lf 3326245))) (node (node (node (lf 1204363) (lf 3424615) (lf 1204363) (lf 1204363)) (node (lf 55528894275589) (lf 136351522422836) (lf 55528894275589) (lf 55528894275589)) (node (lf 6778593349) (lf 1053947874377547840) (lf 6778593349) (lf 6778593349)) (node (lf 9224435015574619766954) (lf 6051162634893771505672) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 11611021453) (lf 1785863) (lf 11611021453) (lf 11611021453)) (node (lf 24741897609229) (lf 1835134) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 1080992568462671978) (lf 14698504387) (lf 14698504387)) (node (lf 2056419) (lf 108861583835156) (lf 2056419) (lf 2056419))) (node (node (lf 810731505810817156) (lf 1080973870792310856) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953460881) (lf 1116987274044571692) (lf 12953460881) (lf 12953460881)) (node (lf 119311441649815) (lf 1130500273559961622) (lf 119311441649815) (lf 119311441649815)) (node (lf 3252619) (lf 972870984309342250) (lf 3252619) (lf 3252619))) (node (node (lf 120407194820755) (lf 1026904284635545624) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564735) (lf 123157517156406) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 16443064362) (lf 15504007331) (lf 15504007331)) (lf 3211569))) (node (node (node (lf 4630683653) (lf 3424627) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 14362001466) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 1117015866312949832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929839) (lf 96766150443016) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1695883) (lf 16107266160) (lf 1695883) (lf 1695883)) (node (lf 6936768500368374268044) (lf 6715425585324827770924) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465227) (lf 1117024657439916144) (lf 5436465227) (lf 5436465227)) (node (lf 8523800663) (lf 891795195900248086) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279781031942) (lf 14630871166) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 981890283963154484) (lf 12282388643) (lf 12282388643)) (node (lf 5973286937) (lf 1130493676758532122) (lf 5973286937) (lf 5973286937)) (node (lf 3326217) (lf 108864805060676) (lf 3326217) (lf 3326217))) (node (node (lf 10805829787) (lf 8412679151501408124952) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372719) (lf 1080969471201902650) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029808136231) (lf 1103500667773452336) (lf 61029808136231) (lf 61029808136231)) (lf 3473723))) (node (node (node (lf 319495) (lf 3408255) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 131954281152576) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489704943750) (lf 1026943874704900182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411994831) (lf 7969885227341442498568) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288604689) (lf 864791188308672523) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 963864884029112364) (lf 7449600047) (lf 7449600047)) (node (lf 1513271052884099088) (lf 137997836746760) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 25233924184) (lf 96768029491236) (lf 25233924184) (lf 25233924184))) (node (node (lf 13745439023113) (lf 100065759117336) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857884217955877012) (lf 123157516599350) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9150593986187843141784) (lf 16442982432) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3277079) (lf 130856380121176) (lf 3277079) (lf 3277079))) (node (node (lf 123708011454623) (lf 9150611964845915668504) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744817) (lf 14630764602) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175128805) (lf 2056286) (lf 16175128805) (lf 16175128805)) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3211615) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 11543756844) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 8855401031261475225664) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098570) (lf 138002265931850) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 221195) (lf 12080701492) (lf 221195) (lf 221195)) (node (lf 96218878664867) (lf 1835226) (lf 96218878664867) (lf 96218878664867)) (node (lf 119310502109321) (lf 1080990369036763238) (lf 119310502109321) (lf 119310502109321)) (node (lf 811059) (lf 130851279847436) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 8456192011) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491191824) (lf 1080987067414872108) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1761367) (lf 1130500273425743892) (lf 1761367) (lf 1761367)) (node (lf 17249018097) (lf 8781505954281794551846) (lf 17249018097) (lf 17249018097))) (node (node (lf 119307817394325) (lf 8486313005409049673752) (lf 119307817394325) (lf 119307817394325)) (node (lf 1107986125593821334) (lf 9150485880549023481910) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6778806339) (lf 1130534359360454692) (lf 6778806339) (lf 6778806339)) (lf 3260711))) (node (node (node (lf 1597587) (lf 3441003) (lf 1597587) (lf 1597587)) (node (lf 10773348927598900822020) (lf 109963377180726) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15369543875) (lf 1008923977697640520) (lf 15369543875) (lf 15369543875)) (node (lf 1941739) (lf 81372987424776) (lf 1941739) (lf 1941739))) (node (node (lf 253969) (lf 1835143) (lf 253969) (lf 253969)) (node (lf 1351104630041640972) (lf 136354743648356) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129207314800843) (lf 8855473108646722584676) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859763) (lf 130851816718356) (lf 1859763) (lf 1859763))) (node (node (lf 98966046916740) (lf 119861129830486) (lf 98966046916740) (lf 98966046916740)) (node (lf 8855301943827497320592) (lf 7896026217641687826484) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108004270019068054) (lf 1103489670912180246) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326211) (lf 118759067680816) (lf 3326211) (lf 3326211))) (node (node (lf 981871590588432522) (lf 7896071238244798824472) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823350956091) (lf 1026920779055136822) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 1130512369530224682) (lf 1876069) (lf 1876069)) (lf 3375413))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 15435874362) (lf 56628540203047) (lf 56628540203047)) (node (lf 118210990497987) (lf 8855473093253559795784) (lf 118210990497987) (lf 118210990497987)) (node (lf 69826572574799) (lf 108860778528776) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1433759) (lf 16644137080) (lf 1433759) (lf 1433759)) (node (lf 8707709974640019669132) (lf 8855247897879028072492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214727) (lf 1130488177992351752) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 118757591285786) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171548823) (lf 136354475335800) (lf 118208171548823) (lf 118208171548823)) (node (lf 29140480991253) (lf 8486403092794760036404) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622509769) (lf 16442933274) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260685) (lf 111063962566726) (lf 3260685) (lf 3260685))) (node (node (lf 12819095707) (lf 9150548914451132366872) (lf 12819095707) (lf 12819095707)) (node (lf 105565935550622) (lf 1035937872303685690) (lf 105565935550622) (lf 105565935550622)) (node (lf 13208400242012120989734) (lf 16443228222) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3277119))) (node (node (node (lf 1368199) (lf 100064618266635) (lf 1368199) (lf 1368199)) (node (lf 1368229) (lf 14631370824) (lf 1368229) (lf 1368229)) (node (lf 40136939708425) (lf 123159664640086) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855513644349823500462) (lf 8781623031379431981064) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805715085) (lf 1035927978913873974) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 1080958476085575724) (lf 16040468655) (lf 16040468655)) (node (lf 5839151171) (lf 1130534357481406472) (lf 5839151171) (lf 5839151171)) (node (lf 2056427) (lf 11006509092) (lf 2056427) (lf 2056427))) (node (node (lf 48929945346057) (lf 117657945423896) (lf 48929945346057) (lf 48929945346057)) (node (lf 30239992635415) (lf 1080963973643714614) (lf 30239992635415) (lf 30239992635415)) (node (lf 137453651968154) (lf 1130514567882424352) (lf 137453651968154) (lf 137453651968154)) (node (lf 3195163) (lf 8781532989073698357310) (lf 3195163) (lf 3195163))) (node (node (lf 123708011454609) (lf 9150638986443679940632) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194305052832) (lf 15033417786) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16712081639) (lf 1130512370872401982) (lf 16712081639) (lf 16712081639)) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 109963242962996) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 1053965470992777280) (lf 15235342531) (lf 15235342531)) (node (lf 131407546245347) (lf 138003205521488) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1269899) (lf 12214919222) (lf 1269899) (lf 1269899)) (node (lf 783720904639398026) (lf 16107913328) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1663051) (lf 1117024663613931632) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 84672327663636) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 105561572507659) (lf 14161240211) (lf 14161240211)) (node (lf 12953460911) (lf 1026915281496997932) (lf 12953460911) (lf 12953460911)) (node (lf 52232641470535) (lf 137998642053140) (lf 52232641470535) (lf 52232641470535)) (node (lf 17248952513) (lf 96768432144426) (lf 17248952513) (lf 17248952513))) (node (node (lf 972865490711134356) (lf 7084369463003828371480) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1414164371814629418) (lf 8486466144289054965814) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181459523) (lf 16845684774) (lf 7181459523) (lf 7181459523)) (lf 3195179))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 125906229436579) (lf 125356540198966) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026930679425286276) (lf 8855401035659521736776) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175177901) (lf 7969687068957837836296) (lf 16175177901) (lf 16175177901))) (node (node (lf 81605370723245044590002182) (lf 15301927012) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 136354877866086) (lf 95119232770189) (lf 95119232770189)) (node (lf 13624713357) (lf 1053967665586847844) (lf 13624713357) (lf 13624713357)) (node (lf 2007269) (lf 91269531746326) (lf 2007269) (lf 2007269))) (node (node (lf 47830433718291) (lf 1080981567373705302) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187619) (lf 819754096684089396) (lf 3557187619) (lf 3557187619)) (node (lf 1777753) (lf 1130514567211335702) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 972874282441506864) (lf 3514795) (lf 3514795))) (node (node (lf 4228128799) (lf 9150449835259330035736) (lf 4228128799) (lf 4228128799)) (node (lf 34638576148511) (lf 1080963974583681078) (lf 34638576148511) (lf 34638576148511)) (node (lf 1603336999258325028) (lf 1130534359763107882) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506485))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 1032250) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023060679) (lf 9150639012831959007304) (lf 127008023060679) (lf 127008023060679)) (node (lf 61030076833839) (lf 9127575560) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187857) (lf 900814492802809900) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 7379517379178834346028) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 1130496974085505032) (lf 7449731143) (lf 7449731143)) (node (lf 16577781975) (lf 96767761055776) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782210711) (lf 125353386295396) (lf 118209782210711) (lf 118209782210711)) (node (lf 169328347742228) (lf 123159933517876) (lf 169328347742228) (lf 169328347742228)) (node (lf 136903762043033) (lf 1130512368456482842) (lf 136903762043033) (lf 136903762043033)) (node (lf 3211535) (lf 130855172161606) (lf 3211535) (lf 3211535))) (node (node (lf 35736342749209) (lf 1026943870544150552) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 119861129429050) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 16845946950) (lf 16040911015) (lf 16040911015)) (lf 3408193))) (node (node (node (lf 79791760533807327459983364) (lf 810731504870522904) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879620745) (lf 128656283091016) (lf 11879620745) (lf 11879620745)) (node (lf 48933703852101) (lf 9150639020528540401750) (lf 48933703852101) (lf 48933703852101)) (node (lf 1974385) (lf 90169349013516) (lf 1974385) (lf 1974385))) (node (node (lf 11879587985) (lf 105557411708939) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 8486367059599694495788) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 1130494775330652172) (lf 14430134419) (lf 14430134419)) (node (lf 2056381) (lf 8781505953182282924068) (lf 2056381) (lf 2056381))) (node (node (lf 48930482233353) (lf 126454038577176) (lf 48930482233353) (lf 48930482233353)) (node (lf 11437512784544503578646) (lf 7896071254737473241142) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1576329145188204574) (lf 1130534359092019232) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3178785) (lf 8781623061066245931070) (lf 3178785) (lf 3178785))) (node (node (lf 1008911880453079184) (lf 100067101294636) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1153027620231053472) (lf 1080990361923141690) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1892553) (lf 1130534361105285182) (lf 1892553) (lf 1892553)) (lf 3178833))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 14631141420) (lf 2885984291) (lf 2885984291)) (node (lf 5570601027) (lf 136347898544186) (lf 5570601027) (lf 5570601027)) (node (lf 2040049) (lf 138001863393348) (lf 2040049) (lf 2040049))) (node (node (lf 10268778629) (lf 1053925885017407512) (lf 10268778629) (lf 10268778629)) (node (lf 1400875) (lf 15034138710) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 131956429504624) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194289) (lf 96766418878476) (lf 16175194289) (lf 16175194289))) (node (node (lf 1812127763) (lf 14630871098) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 8486403088396713525292) (lf 62126769446959) (lf 62126769446959)) (node (lf 680005) (lf 1130507969470382092) (lf 680005) (lf 680005)) (node (lf 2007229) (lf 107763280150566) (lf 2007229) (lf 2007229))) (node (node (lf 88520954929301) (lf 7895981166252251250712) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642742935) (lf 8633941017687197483062) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101264032) (lf 16845668388) (lf 15101264032) (lf 15101264032)) (node (lf 3195173) (lf 118753564754000) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204359) (lf 3539301) (lf 1204359) (lf 1204359)) (node (lf 29140078338053) (lf 126455917625396) (lf 29140078338053) (lf 29140078338053)) (node (lf 4899512387) (lf 8855473088855513284672) (lf 4899512387) (lf 4899512387)) (node (lf 9224444023324234498250) (lf 1103512765085892696) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1206973497100812292) (lf 12885426187) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1417261) (lf 15705309290) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 1053968771675144294) (lf 13893198019) (lf 13893198019)) (node (lf 2023651) (lf 96766955749396) (lf 2023651) (lf 2023651))) (node (node (lf 3556941829) (lf 1035937874518523976) (lf 3556941829) (lf 3556941829)) (node (lf 16174686381) (lf 8855491092258906521644) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748167) (lf 1130493676490096662) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 118758665027626) (lf 3195139) (lf 3195139))) (node (node (lf 1270031589404983306) (lf 864774695634288664) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12953559213) (lf 119858982273078) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 137999850127398) (lf 15369789603) (lf 15369789603)) (lf 3457325))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 15369281669) (lf 12214845494) (lf 15369281669) (lf 15369281669)) (node (lf 56630687883331) (lf 1117012567778066504) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856929895) (lf 91268592222216) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695889) (lf 15436177510) (lf 1695889) (lf 1695889)) (node (lf 130304007577741) (lf 136355548954736) (lf 130304007577741) (lf 130304007577741)) (node (lf 129755929673868) (lf 1117019159881777254) (lf 129755929673868) (lf 129755929673868)) (node (lf 8121147479) (lf 10066984982) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517438318590189256710) (lf 128657491050503) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 98964502691892) (lf 12282405043) (lf 12282405043)) (node (lf 48934106505241) (lf 137998776385558) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227913) (lf 12751339582) (lf 3227913) (lf 3227913))) (node (node (lf 4228112407) (lf 9150485864056349065240) (lf 4228112407) (lf 4228112407)) (node (lf 96111964126363120197550110) (lf 1026926274868150330) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9003074083391570215076) (lf 1130514568956166192) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359035))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 12282355879) (lf 125357211287616) (lf 12282355879) (lf 12282355879)) (node (lf 8486430125394151096454) (lf 123159933796438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192090855) (lf 7969849198544423469064) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214731785) (lf 1080958477897957420) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 819749698637578284) (lf 7449468971) (lf 7449468971)) (node (lf 130855776895174) (lf 1103489669972656136) (lf 130855776895174) (lf 130855776895174)) (node (lf 206716307161176) (lf 130852622024736) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7896026205551422750854) (lf 136348771008632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1098981675319574692) (lf 1080962875072053300) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1008925627905540248) (lf 1130494776672829472) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162391) (lf 770128) (lf 3162391) (lf 3162391))) (node (node (lf 10625612834976808763408) (lf 123155503890456) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691421873) (lf 126458467762234) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143297191) (lf 16443441240) (lf 131407143297191) (lf 131407143297191)) (lf 3342661)))) (node (node (node (node (lf 548871) (lf 3359063) (lf 548871) (lf 548871)) (node (lf 11208532131) (lf 128654404042796) (lf 11208532131) (lf 11208532131)) (node (lf 5570650179) (lf 900825487046672448) (lf 5570650179) (lf 5570650179)) (node (lf 1925227) (lf 1103500669249847366) (lf 1925227) (lf 1925227))) (node (node (lf 13490135177) (lf 11543085067) (lf 13490135177) (lf 13490135177)) (node (lf 90067113590792198824411146) (lf 131955757547606) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502125705) (lf 1117018066544164964) (lf 119310502125705) (lf 119310502125705)) (node (lf 974947) (lf 108861046964236) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 131950724382778) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 9150548925446248644652) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973254165) (lf 1130491477332590612) (lf 5973254165) (lf 5973254165)) (node (lf 1720444884563640414) (lf 118758396592166) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 119307817394327) (lf 9150359763266782461976) (lf 119307817394327) (lf 119307817394327)) (node (lf 855784546461073558) (lf 8486403093894271664182) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1859683) (lf 1130514568150859812) (lf 1859683) (lf 1859683)) (lf 3162407))) (node (node (node (lf 1335435) (lf 3457383) (lf 1335435) (lf 1335435)) (node (lf 10773132750418740527108) (lf 12080627764) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6778560517) (lf 1080969472141819968) (lf 6778560517) (lf 6778560517)) (node (lf 9224444022773874507946) (lf 6272523563778688778248) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 11610988677) (lf 1785991) (lf 11610988677) (lf 11610988677)) (node (lf 26941055082509) (lf 126459138850916) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246211) (lf 128657893867626) (lf 15772246211) (lf 15772246211)) (node (lf 2056403) (lf 9932767252) (lf 2056403) (lf 2056403))) (node (node (lf 83572884127876) (lf 109959619084295) (lf 83572884127876) (lf 83572884127876)) (node (lf 16174817457) (lf 819754092120686644) (lf 16174817457) (lf 16174817457)) (node (lf 118211661586583) (lf 16442900502) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260675) (lf 104465416306736) (lf 3260675) (lf 3260675))) (node (node (lf 86871821664394) (lf 1116976278525132824) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356244535) (lf 8486529194683838267446) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772442819) (lf 16845717546) (lf 15772442819) (lf 15772442819)) (lf 3244337))) (node (node (node (lf 4630814725) (lf 3473779) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 1785914) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 123158725115976) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826572574823) (lf 7969786148149640167432) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1302663) (lf 16643981319) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486564) (lf 810742494819418156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465223) (lf 1130480481410842632) (lf 5436465223) (lf 5436465223)) (node (lf 8523800631) (lf 972859988790345750) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615582834835) (lf 125359358771207) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388627) (lf 8486367063997741006900) (lf 12282388627) (lf 12282388627)) (node (lf 8120901657) (lf 1130494776270176282) (lf 8120901657) (lf 8120901657)) (node (lf 3178765) (lf 13153992772) (lf 3178765) (lf 3178765))) (node (node (lf 10805829783) (lf 8486466127796380549144) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372703) (lf 1116998268757737530) (lf 106115691372703) (lf 106115691372703)) (node (lf 13208400242012121219142) (lf 1130522265537675312) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3522875))) (node (node (node (lf 581639) (lf 3441023) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 136352327729216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 1035951073959657558) (lf 1646665) (lf 1646665)) (node (lf 131407411994799) (lf 8781541966586139164680) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5436088337) (lf 900819990092513334) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 123156845510700) (lf 11879702699) (lf 11879702699)) (node (lf 12396716465226540187664) (lf 1103500665089097736) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130777) (lf 7010555471708161441828) (lf 16712130777) (lf 16712130777))) (node (node (lf 48929945346069) (lf 10201022488) (lf 48929945346069) (lf 48929945346069)) (node (lf 1098981675319459988) (lf 1026920777309962294) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1117015867454455960) (lf 16845635616) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3293463) (lf 7305793463174249873470) (lf 3293463) (lf 3293463))) (node (node (lf 106113677861009) (lf 8855473066865280729112) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197744801) (lf 125359358771258) (lf 141300197744801) (lf 141300197744801)) (node (lf 16711999717) (lf 16443621486) (lf 16711999717) (lf 16711999717)) (lf 3293511)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 100067638165556) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 9150548936441364922432) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098538) (lf 138002266046538) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 352267) (lf 12080021515) (lf 352267) (lf 352267)) (node (lf 129204361732267) (lf 15302606948) (lf 129204361732267) (lf 129204361732267)) (node (lf 13490495625) (lf 126458467958886) (lf 13490495625) (lf 13490495625)) (node (lf 679987) (lf 7969849200743446724620) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 900825483422728199) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 1117015864433901612) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232775721031) (lf 16442884116) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018081) (lf 7969885243834116915238) (lf 17249018081) (lf 17249018081))) (node (node (lf 119307280490633) (lf 8855247886883911794712) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107989974220062870) (lf 900819989488533558) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6778806307) (lf 1130496976098770982) (lf 6778806307) (lf 6778806307)) (lf 3309863))) (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 117659958689846) (lf 11611185315) (lf 11611185315)) (node (lf 15369576645) (lf 8412679177889687191624) (lf 15369576645) (lf 15369576645)) (node (lf 15906726061) (lf 82472499068936) (lf 15906726061) (lf 15906726061))) (node (node (lf 647185) (lf 1835019) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 15301853284) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314768067) (lf 9150621013826612281444) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 7969849205141493235732) (lf 1728691) (lf 1728691))) (node (node (lf 98966248267908) (lf 123159664713814) (lf 98966248267908) (lf 98966248267908)) (node (lf 1466419) (lf 981884786404933684) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 1130511268676403222) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3350935) (lf 130853695766576) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 8412580072309605793816) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 8855473083357955145782) (lf 35738356211759) (lf 35738356211759)) (node (lf 55531981545509) (lf 1130514568553513002) (lf 55531981545509) (lf 55531981545509)) (lf 3391797))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 15704342586) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127007083520195) (lf 9150620998433449492552) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826572574767) (lf 111059801817096) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1695903) (lf 1032199) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488437388) (lf 810742499382820908) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989323) (lf 1130491476527284232) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 130852219371546) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782161559) (lf 1035953267681312868) (lf 118209782161559) (lf 118209782161559)) (node (lf 169328347856932) (lf 900818889976905780) (lf 169328347856932) (lf 169328347856932)) (node (lf 136904298930391) (lf 16845586458) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293453) (lf 13288210502) (lf 3293453) (lf 3293453))) (node (node (lf 12819095703) (lf 963853891597418520) (lf 12819095703) (lf 12819095703)) (node (lf 105565935485086) (lf 1080973869248479290) (lf 105565935485086) (lf 105565935485086)) (node (lf 15504007367) (lf 16845881406) (lf 15504007367) (lf 15504007367)) (lf 3309887))) (node (node (node (lf 1630343) (lf 10201653272) (lf 1630343) (lf 1630343)) (node (lf 11879637129) (lf 15034024008) (lf 11879637129) (lf 11879637129)) (node (lf 48933703852103) (lf 8855473100950141190230) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080995317913600174) (lf 81373255860236) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 11879456909) (lf 1080963975187660854) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 94566456180780) (lf 11745452199) (lf 11745452199)) (node (lf 5839151123) (lf 1130485979237498892) (lf 5839151123) (lf 5839151123)) (node (lf 2056411) (lf 118758262374436) (lf 2056411) (lf 2056411))) (node (node (lf 18143619751945) (lf 14630977560) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 1116992771199549494) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020317460381850) (lf 137999447359520) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244315) (lf 891817185193279550) (lf 3244315) (lf 3244315))) (node (node (lf 864779649745617040) (lf 9150666008041444212760) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1153027620231151792) (lf 1053967664244621370) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16175128777) (lf 1130514569895690302) (lf 16175128777) (lf 16175128777)) (lf 3195211)))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 117659824472116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 123158188245056) (lf 14161633475) (lf 14161633475)) (node (lf 130307900334283) (lf 16845094992) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1400971) (lf 475143) (lf 1400971) (lf 1400971)) (node (lf 8633859947400709554314) (lf 16644784248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1486230763019452426) (lf 131956026097776) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2007267) (lf 87970862596116) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 963880277192015879) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 8634112148975479734316) (lf 16174686383) (lf 16174686383)) (node (lf 52232641372183) (lf 1103500665894404116) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248821441) (lf 7010555475006696325162) (lf 17248821441) (lf 17248821441))) (node (node (lf 972861642219094152) (lf 7896026202248525037592) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1414164371814629402) (lf 8855401025763917086774) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181459491) (lf 1130507971215212582) (lf 7181459491) (lf 7181459491)) (lf 3244331))) (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 126456051843126) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 9150548940839411433544) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 87970057289736) (lf 1941733) (lf 1941733))) (node (node (lf 1187979) (lf 15301959780) (lf 1187979) (lf 1187979)) (node (lf 103915460059277) (lf 15436071014) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906414733) (lf 1080989263351119972) (lf 15906414733) (lf 15906414733)) (node (lf 2007221) (lf 96767089967126) (lf 2007221) (lf 2007221))) (node (node (lf 47830836387863) (lf 1117010364392734806) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187603) (lf 864790088797077556) (lf 3557187603) (lf 3557187603)) (node (lf 5973401673) (lf 134700241387542) (lf 5973401673) (lf 5973401673)) (node (lf 3547567) (lf 972874282844225584) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 864774699795087384) (lf 6375612447) (lf 6375612447)) (node (lf 69823216705591) (lf 1116992771602710582) (lf 69823216705591) (lf 69823216705591)) (node (lf 195719848296484) (lf 16443113520) (lf 195719848296484) (lf 195719848296484)) (lf 3522869))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 109964048269376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118211393151171) (lf 1053952272424058952) (lf 118211393151171) (lf 118211393151171)) (node (lf 69826438324303) (lf 130851011411976) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1140957193) (lf 119858310512647) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 7896026213243641315372) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1130500272620437512) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 104464342564896) (lf 16577781943) (lf 16577781943))) (node (node (lf 6715326495144419672198) (lf 1080992560946429963) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103915996995749) (lf 1117015864970772532) (lf 103915996995749) (lf 103915996995749)) (node (lf 136904298930377) (lf 1130514567479771162) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244303) (lf 13556645962) (lf 3244303) (lf 3244303))) (node (node (lf 35736342700049) (lf 1035951069798907928) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356162593) (lf 123159664312378) (lf 35738356162593) (lf 35738356162593)) (node (lf 16577781959) (lf 16443326538) (lf 16577781959) (lf 16577781959)) (lf 3440961))) (node (node (node (lf 9740205138888510980100) (lf 819738704125280280) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450149) (lf 131954818023496) (lf 1450149) (lf 1450149)) (node (lf 44535120437257) (lf 1080981566769725526) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856716849) (lf 7010501415318493364236) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 792721505079361672) (lf 109955995090951) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16040452263) (lf 8855301941074556616748) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 1130496974353940492) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 8781541981979301953572) (lf 2105589) (lf 2105589))) (node (node (lf 10330573015638421454868) (lf 128653061865496) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11437512780695877238806) (lf 981890284097372214) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913288357382309134366) (lf 1130494776941264932) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3211553) (lf 7969885260326791331908) (lf 3211553) (lf 3211553))) (node (node (lf 8265006124671624741008) (lf 11543199788) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1153027620096835744) (lf 126452293746746) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 16175112393) (lf 1103490773510832196) (lf 16175112393) (lf 16175112393)) (lf 3211601))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 15033794604) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 7896107289032050409536) (lf 5033746499) (lf 5033746499)) (node (lf 1974473) (lf 1130534361507938372) (lf 1974473) (lf 1974473))) (node (node (lf 13490004101) (lf 1080947482513244184) (lf 13490004101) (lf 13490004101)) (node (lf 58827026571307) (lf 125358687682646) (lf 58827026571307) (lf 58827026571307)) (node (lf 13490512069) (lf 136354476015736) (lf 13490512069) (lf 13490512069)) (node (lf 16175177905) (lf 7010555458514021908492) (lf 16175177905) (lf 16175177905))) (node (node (lf 3422773267) (lf 126452897726522) (lf 3422773267) (lf 3422773267)) (node (lf 62126769446957) (lf 8633977040986658373676) (lf 62126769446957) (lf 62126769446957)) (node (lf 679957) (lf 1130512367516958732) (lf 679957) (lf 679957)) (node (lf 1941693) (lf 108862791794726) (lf 1941693) (lf 1941693))) (node (node (lf 84122774184073) (lf 8412490000317058220056) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322663) (lf 8855301946572114755638) (lf 135802505322663) (lf 135802505322663)) (node (lf 140752589619360) (lf 1130507971080994852) (lf 140752589619360) (lf 140752589619360)) (lf 3227941))) (node (node (node (lf 1335431) (lf 3359079) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 128654940913716) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530236715075) (lf 1035933475868033088) (lf 55530236715075) (lf 55530236715075)) (node (lf 9224444023324234498218) (lf 1130534362850115672) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 9887652990688889487364) (lf 13422362631) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 16107962480) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698537163) (lf 1080990369439416422) (lf 14698537163) (lf 14698537163)) (node (lf 2023635) (lf 104463537258516) (lf 2023635) (lf 2023635))) (node (node (lf 99516071190675) (lf 1053952273028038728) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607917) (lf 1053936879261270060) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441748119) (lf 1130494776001740822) (lf 119311441748119) (lf 119311441748119)) (node (lf 3219847) (lf 130853293113386) (lf 3219847) (lf 3219847))) (node (node (lf 1270046982769172490) (lf 963853888912834584) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 12685058221) (lf 1026943872557416502) (lf 12685058221) (lf 12685058221)) (node (lf 15772475619) (lf 1130534359494672422) (lf 15772475619) (lf 15772475619)) (lf 3522861))) (node (node (node (lf 4630618117) (lf 3359091) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 12885426234) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 119860190232648) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826572574827) (lf 7969741112153366380552) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1302667) (lf 15704342535) (lf 1302667) (lf 1302667)) (node (lf 103915460010125) (lf 16107159664) (lf 103915460010125) (lf 103915460010125)) (node (lf 15839297676) (lf 9150666053121420951658) (lf 15839297676) (lf 15839297676)) (node (lf 8121147447) (lf 118757322850326) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546404981246148614) (lf 128657491320938) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170915) (lf 7379562419573154644020) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882073) (lf 1130534358420930582) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260681) (lf 118760007204926) (lf 3260681) (lf 3260681))) (node (node (lf 6375596055) (lf 900803496814116888) (lf 6375596055) (lf 6375596055)) (node (lf 96114251527134608588390430) (lf 1035933474257109050) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1892455) (lf 134701986218032) (lf 1892455) (lf 1892455)) (lf 3391803))) (node (node (node (lf 73735) (lf 3359103) (lf 73735) (lf 73735)) (node (lf 15503581351) (lf 126456722931776) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 1053962173934288982) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507192090831) (lf 8781505937789120135176) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288473609) (lf 1116987274916986924) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 864785690750566444) (lf 4228243495) (lf 4228243495)) (node (lf 1513254010252492816) (lf 1130512367248523272) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 25233924214) (lf 91270471270436) (lf 25233924214) (lf 25233924214))) (node (node (lf 1253401) (lf 94568200896536) (lf 1253401) (lf 1253401)) (node (lf 1098981675319574676) (lf 900819985864540214) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1117015867454570648) (lf 1130496975696117792) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3211543) (lf 15972810832) (lf 3211543) (lf 3211543))) (node (node (lf 106113677910169) (lf 8486529178191163850776) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691421857) (lf 128657491050554) (lf 106115691421857) (lf 106115691421857)) (node (lf 135805189808295) (lf 16846094424) (lf 135805189808295) (lf 135805189808295)) (lf 3162439)))) (node (node (node (node (lf 155659) (lf 3342681) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 131952938975276) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 8412679173491640680512) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 138001997611078) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7379382255801213173892) (lf 11543863340) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90068884478223274941366282) (lf 136353804124246) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512009) (lf 125358956331108) (lf 13490512009) (lf 13490512009)) (node (lf 974899) (lf 9395896332) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 136348770959418) (lf 12013707411) (lf 12013707411)) (node (lf 11216124835161333678124) (lf 1053962171115716652) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 565269) (lf 1130494775867523092) (lf 565269) (lf 565269)) (node (lf 1720444884563640382) (lf 11140841510) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 119307280507017) (lf 774702707247513624) (lf 119307280507017) (lf 119307280507017)) (node (lf 1107989974220161190) (lf 8633977046484216512566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6913040483) (lf 137999715794980) (lf 6913040483) (lf 6913040483)) (lf 3211559))) (node (node (node (lf 1597579) (lf 3359083) (lf 1597579) (lf 1597579)) (node (lf 10773348927599370608674) (lf 12214288438) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11953940559313576148996) (lf 1116998269160849472) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175177963) (lf 76974940848136) (lf 16175177963) (lf 16175177963))) (node (node (lf 774698310208405636) (lf 1785995) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1351106279510458404) (lf 128658162139236) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15772377291) (lf 131956428750960) (lf 15772377291) (lf 15772377291)) (node (lf 2056371) (lf 118757188632596) (lf 2056371) (lf 2056371))) (node (node (lf 98966248267922) (lf 109960223506504) (lf 98966248267922) (lf 98966248267922)) (node (lf 16174686353) (lf 7084369478396991160372) (lf 16174686353) (lf 16174686353)) (node (lf 1108004270019068102) (lf 16845553686) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3293443) (lf 108863462883376) (lf 3293443) (lf 3293443))) (node (node (lf 119857371897994) (lf 83571339903000) (lf 119857371897994) (lf 119857371897994)) (node (lf 35738356244527) (lf 8634103147273783115830) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772442787) (lf 1130507971483648042) (lf 15772442787) (lf 15772442787)) (lf 3260721))) (node (node (node (lf 9463472261) (lf 3539315) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 1835066) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 9150611991234194735176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856897103) (lf 104462731952136) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433735) (lf 16644104312) (lf 1433735) (lf 1433735)) (node (lf 8707655931444491223180) (lf 7379508371979579588652) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6376005711) (lf 1103464381204840456) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 91269800181786) (lf 7986798679) (lf 7986798679))) (node (node (lf 118207768879251) (lf 131956428636167) (lf 118207768879251) (lf 118207768879251)) (node (lf 819754100241744018) (lf 864790092957876276) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526426767385) (lf 1130496975293464602) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 118760409858116) (lf 3195149) (lf 3195149))) (node (node (lf 12819112095) (lf 8634040080386325397528) (lf 12819112095) (lf 12819112095)) (node (lf 864796144030826654) (lf 105561572507706) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400242012121219110) (lf 138000521216048) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3162431))) (node (node (node (lf 1122439) (lf 3473791) (lf 1122439) (lf 1122439)) (node (lf 11879637157) (lf 12885934144) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453701) (lf 1053965472469172310) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080995317913796814) (lf 972852292208951304) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5436219409) (lf 963870384875814966) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 1035922479140782124) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1130522262853320712) (lf 1728595) (lf 1728595)) (node (lf 17249018073) (lf 104464611000356) (lf 17249018073) (lf 17249018073))) (node (node (lf 18143619768329) (lf 105563317338136) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 1035927976698921014) (lf 1499191) (lf 1499191)) (node (lf 137453652033738) (lf 1130507970812559392) (lf 137453652033738) (lf 137453652033738)) (node (lf 3326231) (lf 882809985938522174) (lf 3326231) (lf 3326231))) (node (node (lf 123705863905425) (lf 9150620972045170425880) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557105825) (lf 128657893703738) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504023753) (lf 16846274670) (lf 15504023753) (lf 15504023753)) (lf 3342663)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 12080070708) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 1053962172457893952) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545428901930) (lf 1130534361910591562) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 614411) (lf 12080734260) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 15436824678) (lf 129204227498147) (lf 129204227498147)) (node (lf 14564270217) (lf 1080992568060018794) (lf 14564270217) (lf 14564270217)) (node (lf 1666396739890462770) (lf 8781505939988143390732) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161207443) (lf 963875882433953856) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333661712) (lf 8634103141776224976940) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 52232775720983) (lf 16845537300) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249018049) (lf 972868784883367974) (lf 17249018049) (lf 17249018049))) (node (node (lf 119307817394313) (lf 9150395792063801491480) (lf 119307817394313) (lf 119307817394313)) (node (lf 9076653868811560468630) (lf 981902378725457974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181492323) (lf 1130500274633703462) (lf 7181492323) (lf 7181492323)) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 14631223350) (lf 12148056227) (lf 12148056227)) (node (lf 13490495621) (lf 8486466154184659615816) (lf 13490495621) (lf 13490495621)) (node (lf 16175177957) (lf 7969669054559328321544) (lf 16175177957) (lf 16175177957))) (node (node (lf 385055) (lf 1835147) (lf 385055) (lf 385055)) (node (lf 103915728511147) (lf 128658296356966) (lf 103915728511147) (lf 103915728511147)) (node (lf 8634058124478159274122) (lf 1035953267077333092) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056518695862450) (lf 8781505944386189901844) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237015) (lf 123159664312331) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 1008906384169156660) (lf 3691421747) (lf 3691421747)) (node (lf 1108004270018969750) (lf 1103490770423824406) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3449251) (lf 7969849220534656024624) (lf 3449251) (lf 3449251))) (node (node (lf 2214846491) (lf 8486367048604578218008) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211743) (lf 1035927978309894198) (lf 35738356211743) (lf 35738356211743)) (node (lf 195719848542276) (lf 138000118448170) (lf 195719848542276) (lf 195719848542276)) (lf 3424565))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 16107044922) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118211393167559) (lf 1035937873914544200) (lf 118211393167559) (lf 118211393167559)) (node (lf 69826438324327) (lf 9127460872) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695919) (lf 1032203) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 819749694074175532) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 1130493675550572552) (lf 7449731147) (lf 7449731147)) (node (lf 16712130775) (lf 972862187813601306) (lf 16712130775) (lf 16712130775))) (node (node (lf 100615985488019) (lf 1080989263955099748) (lf 100615985488019) (lf 100615985488019)) (node (lf 169328347856916) (lf 8412679166894570913844) (lf 169328347856916) (lf 169328347856916)) (node (lf 123709622509721) (lf 1130507970409906202) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326221) (lf 118760544075846) (lf 3326221) (lf 3326221))) (node (node (lf 855771900802187414) (lf 123159933288472) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 864796144030826654) (lf 1117002666804314170) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16577847527) (lf 16443277380) (lf 16577847527) (lf 16577847527)) (lf 3350935))) (node (node (node (lf 1122313) (lf 10200743947) (lf 1122313) (lf 1122313)) (node (lf 1450151) (lf 125357748158536) (lf 1450151) (lf 1450151)) (node (lf 44535120453641) (lf 9150621006130030886998) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080995317645164718) (lf 82472767504396) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10805715081) (lf 1080963973643681803) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 7379562415175108132908) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 1130488178260787212) (lf 14698602707) (lf 14698602707)) (node (lf 2105595) (lf 130852890460196) (lf 2105595) (lf 2105595))) (node (node (lf 48930482233365) (lf 15033630744) (lf 48930482233365) (lf 48930482233365)) (node (lf 65424633159703) (lf 100064014319670) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825364418639) (lf 1103500666699710496) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277083) (lf 7969885257028256448574) (lf 3277083) (lf 3277083))) (node (node (lf 1008894837821472912) (lf 1116976278928293912) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1153027620231151776) (lf 125352782102586) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1974503) (lf 138001460625470) (lf 1974503) (lf 1974503)) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 14631206964) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 8634103152771341254720) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962059) (lf 138004682096720) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1663115) (lf 475147) (lf 1663115) (lf 1663115)) (node (lf 1053937981860438154) (lf 1785982) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12175328513094792527882) (lf 136354072608888) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007251) (lf 90169885884436) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 123158724673543) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 8855473077860397006892) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215151174) (lf 1130534358286712852) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1157561459784024256) (lf 104465013653546) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 972865490711134344) (lf 8855256894083166552088) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1414164371814563866) (lf 9150548930943806783542) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504023779) (lf 1130512369261789222) (lf 15504023779) (lf 15504023779)) (lf 3260715))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 128655075131446) (lf 15369347237) (lf 15369347237)) (node (lf 56629748359235) (lf 963880279876485192) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906676909) (lf 6272631650169745866760) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187975) (lf 15435874311) (lf 1187975) (lf 1187975)) (node (lf 130303739125901) (lf 131957099724906) (lf 130303739125901) (lf 130303739125901)) (node (lf 15839346884) (lf 8855491124144743727206) (lf 15839346884) (lf 15839346884)) (node (lf 2023543) (lf 104463671476246) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 117656804900950) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959873587) (lf 900818886352912436) (lf 3959873587) (lf 3959873587)) (node (lf 8120901719) (lf 137998776270870) (lf 8120901719) (lf 8120901719)) (node (lf 3383707) (lf 107764890763326) (lf 3383707) (lf 3383707))) (node (node (lf 2080595991) (lf 7896107267041817853976) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705583) (lf 900825483422728250) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789637) (lf 16845766704) (lf 15369789637) (lf 15369789637)) (lf 3359031))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 11745419427) (lf 117660629778496) (lf 11745419427) (lf 11745419427)) (node (lf 127008023044291) (lf 9150666034429723279432) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438291503) (lf 7231979435594699227144) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214731789) (lf 119858311290924) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 8486322023603420708908) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 16442785800) (lf 13893198023) (lf 13893198023)) (node (lf 16577650871) (lf 108862389141536) (lf 16577650871) (lf 16577650871))) (node (node (lf 7895918115861830975622) (lf 1080992562758418538) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103915996995733) (lf 123157382938676) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709622395033) (lf 137999044706330) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260687) (lf 118760812511306) (lf 3260687) (lf 3260687))) (node (node (lf 10625612834976808763408) (lf 1053965468308422680) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 175926223028272) (lf 1080981565829988410) (lf 175926223028272) (lf 175926223028272)) (node (lf 15503777959) (lf 16845979722) (lf 15503777959) (lf 15503777959)) (lf 3473729))) (node (node (node (lf 9740205143286557491204) (lf 963853892201398296) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1351817) (lf 136352864600136) (lf 1351817) (lf 1351817)) (node (lf 48933166948361) (lf 1117010363788755030) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317723713616) (lf 91268860657676) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1204243) (lf 109955995090955) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 864785694911365164) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 1130500272888872972) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 93469628776486) (lf 2105581) (lf 2105581))) (node (node (lf 10330573011789929414664) (lf 131951596797976) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015642841255) (lf 1008911881861595190) (lf 105015642841255) (lf 105015642841255)) (node (lf 12913288357382309134366) (lf 1130496975964553252) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3244321) (lf 972885277557784644) (lf 3244321) (lf 3244321))) (node (node (lf 1008911880453030032) (lf 105564659515436) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1597507) (lf 1080992560946430010) (lf 1597507) (lf 1597507)) (node (lf 1974501) (lf 134703328395332) (lf 1974501) (lf 1974501)) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p38349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c46df50b38eba02ea858c6f90dee1a2c85650af81321bcc17b829f05760a0a856c6f5214b36dc33e8c92a0ff02ec3ac875d0e461cac3a087eb1bcf41fc03e40b18132002c35186ab0bd207540d98def1b7e1be437b808d01622fec34590a51bcd42ae42887ea9bcf02344f684970c12330c2a68de6a14b075403886f30d5a1a8c33e8db705ee125c151852f0062057a5fdc0951c021a8c35585e905be1be437b868b214a386c3c687910e461cac3d4875d17f619f47058d5f1c3a136c0e180ba97f71bcc65f8bfb05120c42852c09505be1bcc6d18d4d1b4a134433e81c3197e2fec05d82890ec21ec41884e0180d601b46cf40b1801637bc6df80ef0162013c04c82df0de6429470e8e011b6e368c17b90a984ae429e10082a2a14b37ac05882df1c02366c70dc20704ad380607780eb016a02c43ca87310fda376c236844b089a100428a8d751c023edc70d44a18c1e1282850c28917f541d637d86f70d5e1a8c1c983fd07a141ae203851d089d340e03586f304aa40a41008da905ee0a8a0d9c09b0365002e17d800b036a0f641c281b5205a4212005cdef214241ac82d903905f641d40e783d507b20e146df8d0307b6002c26884dd1c3941d617d86fb0dee0ff41e883d506de0e140e98dbf012a34bc13c90748017025415480e10015428e7ed8e0ea14341ac82d90391b59427e3b48142a13b13746dc509b81fe04148248d4ea133356c7ed8d5ca12f01e4002814286270c4c05d509581460c343a7909390c61eaa848d08b0175421e84380baa11f21443b44c258de630b461486571849423628e8d2ea1171da4844c8510eb941d6670806905be039c6b68d5520ea05bc08290878ebe3f1c0a1506b84e641aa189c76106261ec639887b0a10b420c6b081c71a41420e0df81c31a8941fe004844a80170b7c37a86f3061a409c3d4800b00d201b43918d291a721e647ed828f0c1e34ea839c093012a353a836c0ef01ce33aa835c2fb013241ac0398def20e60f541ec83db070a41b406c902d20fe36b46978dbf1aaa0b940df8093099201a481380ef1bc541fe6df907f1b09420604c901ca0ff0a9c6d6507d90c21d92839cd8520e636fa83dc069209d41e6034803f01ca05bc810c079017640843a050739bde0bec04c906b1b5a073c0ea81b5054e41cc07580ef1ae941de28e814aa0e70b9404a90730f521c8c3ac90759a5e37ac03484dd017541ce17283110cfa378a838c8390eed41be1e883d9039e0ff2836c6fb0dee030407990149b13362466b84731b1541ae3798215054541a62e3844ea0cf3f4c186506585b601ac05d90270eba0f6c39583d10f220dbc12a5063837e050a830c30d1fa6095282fc8610f1941764318772a0b71bec37c86f305a20b5404e82f720b3083c151505790c21f9a82ac8630eb5414e0e782f107d20f5280bc6af0d4601c40398393202d4146391874100f1413e05d904d8eb21c8c825c77b03c141260e99010a08f0164057504582160572821c76b208320e43c9503f828601e481ec76510c21d0281dc869108d40e6379902f813a40ba81bc7310f2940d67ed8538a06721ac418c865106140c63ca80bb0e621d820d9c6f5036540be17b829ea05b1bd4815c09b035d40a610382548367044c0d95027861a409605d90238f5240864308758a03f09f41fe501d80ae02ba80dc6f50de6136426a90199c223f6c70b5017819a033c1ec48438182030c1ec47398e72210a80ac3fd07a91cfe360873f0e1d404e1218fd8a0231bd47cac09b03650f4e3608f9487a30f4c06983d08f871bcc17f867901aa0f5239ec73d0f853fce7f987c48e771cec42e500f9fee1cfe39f8866a01b05541c9500b8d861b92388c6c10e213fae7f587c4a0130ce4803c6e9200b0d5c801c8550f6b21943da4fff8d7a3ffa39bc8570e6e1f741ef473f8e7e214c374500186020f7a28fc6cf0886147a7ffc34506cd3ff636c8fec9ff71b043744ff9842200da7fbc6cd0e211f661f0837b0fb21efe43487be9feb219c7f9c8690f653fc619b83569fdf04fc1bd4fed8e2e1bc635c86f09097212c34b47718e761dc27f5c86910a52036434880c9fd33f9c35b47b790b21eda18fc331063e03627f3c031006616c27f2c2f705353f8e31984af097d3f86433886910793f7e36683b906f13f7604e820f05ee0a727edc09f09be105c25b4fd98d7a0e8c1b24fd7830a3f56085812a9fa71e347e8c8610f511f3e43087ce9f9f0e943844fcd818a03540fb4fcb80ea119436d84629f9301bc07b8191011d3f1e41c876a9f8b11947e1c5d50bba1ada109c0cb01a200da108c21104261ada298c6db0a6201d426f84649f8301d426f84629f7f04442804fbd8d4a1ac42994fbb899613aa7dcc0f7039a062c0fb4fb781ee01bc0cb8493011d3ed60c9856c902321844084fb3830a3ec6085812c83ff02fc06681fa83f307fc06081f89f5f034c0fd4fad8de630027d5c3ef1f5303ec1994fa789ce1f9c7d2c8610ff53e8e17986768a6f14dc3538530849713e427d86b50d3e0d94125823b006d3e8617c829e9f3f085414d4f9d8dce16e47cdc855103f219440f4f998d5a1a7c32087089f2f1ad4353826907253e56373870f10a63e4e43488669f231b142a386e89f1f1b1c3744f8d8c92192c05d4683860e1a0a7c5c33f075a0e6a7c4c21505ea09b27c3c307055d) (ReplayFast.packedGroup 6 0x2d427187c38bb219e205ac1b320e6349470087c3016a03bc6db8d7f09c2368c7098e0b2052101c3ca88170fee12726bfc6f321b9349616c82db1b291f0e70081b3061a1eb442887910f8634948148d9a9a4b38046ca8255040609fc6bf47c3861a1eb442887910e8a380483987c32052095466d8db3000e42bc03e47c39c021bcc6a68d9f1a4a19ec33a84c90f86409a692cda3099a40943e1c1c31b490c3e18080b105fe1bec37b86f30f860f6c1fe81cf07b20dbc13483850ce219e433d84e304e609e4836830f062e1eb442887290ed2412416c8d24a09301a46dc8db32136071c83b4d2580d20bfc379867909c6138404a90db210a071c8248e0f19e2364470a80ff040a00fc2038018861f41b469482d9061e34fc69c87ad1a4a334423b806d10a200fc3a2807c8f870f4413487c28e57136426a872aa17f03c485f501d8182031c80e50dd8cf217dc33a50db8de619c433c867b09920c4a86bc33921ad432e8658d21036e348a86cc28f017641543cd50a582de01e283ac6f50de636d47ed8db2a0cb027417b86f3053e0a8c152820120c940568449028a00b21443c84d438efe34d642887448e63183c6d0472b9b423f6c6cf472380d202ec845814a8163002c6f78dbf016242943958da10de61bd47ed8d9f09b6349c034901505be1abc351839320ea0f440e7872707b60bdc8028d95012a02ec3ac8da30e4619f43d483148e5702c46f78dbf05be002c37a86f30d5e1a8c0359017072641d442187270192035c17b90d91fb612dc011803307fe1044824872b1a7234d469484db0b96386c3ca87310fda112c236847308e233446a18197011d1cae83986f30dea3f6c03582df1b5a376c6aa820709b6172c0df82570f221cac3ae8de301de02ea86cd0a51bbd435e1aa8ff307391f1643487c4a1ab104426350d381aa0f62868c6f50de63f6c7054c2581d6039c66a4c238de6308c612864d1855433e80186e6a19b074c81650cb837206fc6a450c98f36424c18850a59bde002c05890750e4e0bdc6d6860f1b7e1be437b868b1bc619f48524fc980a23f22802c1bf205a35325fdd0050dcd1c9e35786a3039e0e4c1ec40b1801637bc058872717f6376c2e58d9a928b36842e58e088e4f1c9c4a2474f90c61d3a812d025062140560778da2928b002c6cd472783aa06cc0589015128a41cc37a86f30e4e3f6c6ef47279bde172c103806b1b7e0b7c86490cb051e1e643cd87230e4e1ea43c7902906de0f441ed830f0cfa382a865cdef0c8a195c37c86f70dea1a2c64e50c99bde172c6df86f90dee1a2c705867d214a195c1448c02a18f0dbc81450c58dea1bcc6a68d5d0b963f6c6ad50a19f26207281dc6972076207280ac0b11bde251430786f90dee1bd43798c990c9a1a2c64b494583aa06cc83980b11bde36fc16f800b0dea1bcc6ca8d4f00d6172c6d98fdb214236d46dc84d7038602ec3ac875b0eba1c8c393872b0f521fd43c8894504aa0dbc1e883db062a32fe32686451931251637986f50b9636cc7ed8db509ae32fa058c1d5036637bc6df82df00161bd437980b11fb625145fd8d951b72353c6da84dd012e42840358db90386405405d90270eba0f6c39583d10f220dbc12d50a181de36da80acdb90386025c03582a5202a02ec06d80e701c2336c85f8cfca02b025c035875b0eba1c9c39587f50f22095c65fc01709392fee379809d05ee0a7c5fd848f20b6075403886fb0df21bdc02780f104fe023c166818b05ee40524a2c1d5016206cc6f78dbf05be002c8508cbf0c1e42c46a689451b4942c604a806b040e386c1478b0f8f1e218c3cd49459bde002c6df80b103aa428465f860f09ae0a1404a82df0df61be437a86f30386251458782cd04fe41b405d875d0e56366c3c88e1a997f02540ea86f30dea3f6c0d98d5d1b4238540e1820709ba32fc83250a1812a1bcc37a8fdb03660b7c850867d061242c46ae8da11c2a070c0358e1b09ba40c2844d0890f2142c637a86f30c1e251426b8e1d012a42c439587911c36368a858c75d0176070c6af50a1a142183c85850b980d6386a858c6f50de642942fb8c90a14b1bd43798c96a143025437986f51fb606cc16f8d5d1b4238540358e1b09ba070c3c8872b0eba02ec65fc0ef1c2502c66f7800b0df21bdc35586a30bd202c485290a10d1632fa850c6f50de642c41448c90997f1bcc8508cbea14b1be405880950016380435186ab0bd237bc6df82df0dee1bd434590a50cfa368c1038e1b0f1e1c9c3cd828f216b191c64a40b1801638046f78dbf05be02c45fd8d951b66336c26d80e7216a33f485790b8a18702ec05290c18eb221843a650b5816242d2857c4771b6d2fee379809d05ee0a7c857905a816302c40ea80710df61bdc3798bfb013a0bdc14f82a307aa416c01080f1011e062c1fe50bf8132013c05750bd941628941138aaca177191c55e50b18de62ff43238bf8a14b1bd46494bfb9bde002c35186ab0bd242c2058c00b0d461aac2f48def1b7e1be437b86f50162416c81c8bfb0d16429285cc03b1bce01f412b8741002e1c8c3f3844a97f707540d980b1001637bc5fd8dbe963f2c8c3238b1e97f72fec07780e11a1102c600581d5036636fc6f780b1216a41b45fd50b78fde1cd605d87350ec5379e3c687950e461cc43a087ed1bcd42d600590af0d461aac2f48def2163)) (q (ReplayFast.packedGroup 6 0x38a46c5c5e50cf1083647580d3018e1bd4379820d1a1f343c84d8d949a1f23ac687872b184a072c6b2816f03a6367488d81b500ce025417190209a1f00f48578d0e8e571bd4379872a841b08346c4c4dd11f6406a106cc250396074c033820d0fce21843a08d8b007e362483b8d6e9b13362c01f820d0fce21843a09117184a072c0338d891ace41de07290a4a0d30bac6dd4d89841a1fac428875d039606d404a8d889b1708343f588510eba445c0e581d3036a36b413980951b0e362603382e31ada039405d4d2387ba0c52106cc25041a348c13980d5018e019c03b86f50de636347ed84b71b160ffc208851d1b121122691cc2500ce074c1b7820d1a72445c6918dac9a73035406980cd018e1bd43798df51fb612dc6f9803507fe1474834826c9a47025461281cb036a0b8c83c8d6c841b445c0d181af041a183c6d6420d86de30940338d23041a171c8358def0bca376a106c0d501a60334379826d0cf208346c94d23812e445c61281cb03a606d406a80d30de634e433c8097222e019c2e3906b0bca37cc6b88d231b6534e66fd8d7b1b76348e171907899eb11cc2254c25836634ba47dc0d501a61bcc47cc5db0cf123ae0e581d3036606d4069806711f623e46918d311a8a03941738d3911d633d405d875d10a21e4406980c70de640a412a90a71a5123ae0d981d311f234c417381cb1a46039447d86af0d46093c1cb81a3035e019c37d86f707f234ac1ee88eb21e523e60e5807711f241dc0728c251ad141de47d81cb036606d406386f522620b9c67c910302de41dc686503f81a6031c379902904aa429c6b34cf980ce1db440b879504aa004c003903e91f323ec0e581b501a6031c03386f322620b9c67c88f91af205bc3b688170f2a40a412a90a71b711db603387490eda425a67cd13105ce23ec0e581b501a6019c07280dd19f242bc8928d0d1ace05ac08090292086050a47cd13105ce23ec0da80d501a6019c37988f910721d7c3c9825504b600442e380bb0cf23e3626e901a91f344c417388fb0366074c35786a3049e0e5c0d181af039606d406a80d300ce1bcc895913311f244d41928675177635ec3228f8d2113422412d513596ee404457282891acd44ce0e580d501a61bcc38591211af544c647d81d3039606d406380670dea42146b780e502de342e03c874110c21d94685512f8dea2e941d98b68a25b35cc7ed8d70a2571dac68c51298e160f1a3e9c8390fa534660da80c700ce1bd40b78d0b828603fc0d848fb9a32068c0d781cb03a606cc03386fb0dee348c69880e505ce342c1fc912907ba43cc47d83bd123543ce0d981cb1a46074c69883dd1a8a34e40da80d30176409c3ac82a510c240443d48d29062a0a2433d90f3179d414682887589a1706cc6a28d3903a634c417381cb1a4603940da806701a633d405d875910c21d048578d0b007a05d403c4cf5812a0244694912519e934e637a86f309aa136469d8fdb1a7134660e581d301a6031c03386f50de60dd48428d6f01ca05bc03c874110c21d643b28d1905c236bc84dc2a3006206c268cc1d3039635bc0b780e51bf206d403386f50de6426c68c8101028a14746f98fdb1bea025c26a80baa137031c84d51299b820dd46955055803202ec82a87248f43205c3d0505983aa0e3a6c0c6f31b0236a404e9058a24f449c6b142b5841e0ad2893c3991b751fbe3eb87eea24b026437982b9053d448e17991218d0a19d2860d0c10175447e3ad80ba9f4b02ec7d284e6a23b02ec2768fa59f4a1d6288dc0e5219a359288ccda90732370288bc09d21f5445687e83e2856b1bcc04e82b50541440e0b59102a227350c0ef511187662942887cd350ea144360828142a2170bc41ea5109812a0a32883c3b307bd43ee37990faa20b21ac3e3c8650f8d1e7e41c879ea20705d46915101900a1f5c3ab50ff813203d41609046a1fb215c3ee47358e6a201287dc21505ea0a8a87cca2721ef048c4be50f588e63562397c8170e5d43ce0d986f301aa19d4878cd450e16351a873c539031a14ba39dc73b1015215e42c8856a1bf1d8405d506f9aae06cc698480790ca201a7e8c33906ad3eb61518dae8f331e647e8830c9aff1bcc5e486f31afe0eb41de8c2a9aff1bcc5dc83b3170906be35786a30de6437c7d6906f035e41b46aa81b321ce074c1ea8393065a09a45ff8bf90ce235fa0d7d0df035e3552484c26f071d06be7d686af0d461bcc0d9839116e206bc8788bc8835f1bcc48486f50df61bdc0d7506fa1be41bc6aa81b31f5a1bec35786a30dee1bcc1fa839117922dc4878c3b91ba943be33d8670a1db07541c950dfa0de437c6ea50eb86720d52874d0d11be9404604d86f32021439e83690e583a60f62808c2a1053e00c40699010a1c7080415050e18d821b9a86fcd5507561bcc86f83bd075a30ac37d86f7219a0fda86fc1b30756437c1d981b301361bec37a86af0d461bdc3798391170a06be1fb81cb035d437e35786a30de60e445dc50dd8b1e3e7286dc7f707f943360e5902c836707440d950af8136426e37a9076a10b026c37a803d1a3241de08681b0a0df43346aa506d85fe0bc40584d7f8c9a37ba433c33f077a0e723fbc0f321011c4643488670e210c3e6a7860f1ab902d618086fb0dee02c417f906f20720c3c18080b105fe1abc35186f306de0e4c0ea83d507b6) (q (ReplayFast.packedGroup 6 0x37d47ed8df29b27035437980d3052219d47d681d5018e364c17382db05c236bc67b8dc09b27035437980d3052219d47d681d5018e367417182dd1b2a365c67bc325053d0a467d681d50522306660c82e905d6367260ccda705ce37ea148cdef208e3eb40ea820d0dea1bcc60c8da51bf2358467b8db907320a4426b8d6989b635668518e14852333dc6dc8207041a358404981b501aa031c03386f50de602ec3ad875d10c621443cd87eb0522183c70a8fdb096e383c1ff84110b9633d667a8e0499ef08346b08093036a035406980cd018e019c37a86f3054600d4100820f096e364470a803f09ae40c405d85c70b961d6470788611a3130668238fad039a075437d86f50dee33dc1fc8d591ad2364c6b28d9d1b2e1c2c60c4d939b261bdc37d81d5039a0fe406980c70dea1bcc100820319f60a8c6c0870b1ace30661ee8c189b2713740da8067012602ec3af8839102a1d7442887910eb221843d486f70df607540e683f9206209542e5836f1b26171c26e81b501aa034c06680c70de637cc6d78dc105460a7c01a82a508d60c44289864d0afd364e38589370dea30626b4c6f70df63eb40ea81cd07f2137410681b501a6031c3798d4d1aae35246a88d4f0e160f74151891b040235a26acc6f70df63eb40ea81cd19ee0fe426e820d036a02546c98d4d1aae35246a8820707ba35a267bc4dd208e08340da80d5018e019c37a86f3210a06bc6a68cf720e6353c18780bb0c1e3f6c25b875d218a356c1ff841110a235643f58cf499ef08340da80d501a6033406380670de60a8c8928035040233dc048803b017640c43ac85c70b9621846ad8d198e823462842c4dd208e06d403380930176364c3af8839102a1d64430874d1f5a075484f870b2109427e04980d3018e1bcc6d7829f224a0a944758d04a10b06d42bd50798e1615ea828c70b1929364e8238fad039a1bdc2c486f30dea075426e81b500ce024c05d875b10c61dcc3fa8d931fb61d6443087fb20a21c2c1cc8bf2a0a337dc6f9847709cd364e04984dd036a41346fa860f1b25413637a870b07322faa823cfad039a41da820c399207f183c5f35031a062095a7d6c5e51a5d364e2518ba3802a06923b5c6f32241179635786a3026e366c3b585e507560e5c1d58137041a075c1ba86f50eca07ac5d147278e4e096a6c2c6f516d117962f28dd49ae3035437980d3224135a6174806701ce02ec3ac875d10c221443d48791062a095c33d86450b8e308a6a5c2a71a0a411c6c34d0d85b6035406986f30cf219d42e3867b04ae1c9e7e983148bcb034c09b85e50e4e35b25bec2a31acd1dae2f28137041a034c5be876b1aae1c9c6a4476b81a604dc2f28b7d1a1a0f6c3b58dd49a331194236807c9a1f2194424c8490d2d1dae6cd85e5026e035406986f30e4e0f441b7876b05b60b841748d691ace35ec81c83250ce91dae03381050ed635cc26a8093036a40fc3ca88170ec235d405d476b836a035406980c70dea1bcc7ed84b71ae200d428e82a30296359c3b582e1208240a2686cdf90e4e35e25becd9b026e1abc35183ab072e0dd489749378dea44bc1d683b917d51d9637a8b7d18320ef45e045e58eca24dc6cd86f70bca0dbc1e886fb03b20ff40b780e5036a37ac6868d85222633e2686c20d1aaa024c0b780e5036a019c15a8dad209a0b8405d84cf09aa13648688dde99f3019c67c4d0b87320f1267fcd350f591d961ed876506de0f4449b4cfb81a6031c3798201040e3eb249bc1d9026e08340eb476d80ce02023b2c16f01ca08340da80670bca3534049910d0eca1dac43088390e821d7c3b680bb126e35f467cc03f00f124de07280c1018e019c03c8039007633ec87f80af1b2e0aec69248eb8076028a3b6c72b1b4917960b780e5041a06d468685e51aa21db46a582b511d6353a3b6c16f01ca08340da80d501a6019c379820319f21db417488171ac61e5468545e5836a34342f2816f01ca019c886876510c21d0449b8cff007601e2686c16f01ca0b6c67c493780ce05bc0da910d0ed620e43c9876510c21d0407280d501a61bcc49b8cf900f20ba4003803f17ba342e12c8c258b8e19e25eecdbb056a364a49bc16f036a0394475c2e119f11796033816f036a1794886876510c21d043b588390f2605bc07281b501aa034c03386f319f201e416d82e105d2001c01f8d8104b244942e386791b7517960b780e5041a06d40698cf905b60b846a891251a9d083606980c70dea1bcc475820d1a1e3692106cc25039606cc88b8d190bca362410645e58dea1a8c37b86f30d5a025404b8db520ea3f6c28e85390b1224da106cd19222e083461281cb03a606cc0da80671a1636bc6b380e502de179405d875d1a1a2144002909e8bcb445c06a80d30d461bdc37986ad05d636ec33c85e50b1214e46d9851d18e60efc5ee4d0d984a072c88b8d6702de03948284d0b984a072c0d98d0b220605bc6864d0ba0f2083461281d3036a019c6858005210a050c17190909a1741e41068c25036a031c03386f51a15426e0339020a12f0b8c16c8dc0a0a3019c8284d0da15e343283cc1cb20ef03946bac0e91ae9346688b820d184a072c0e981b500ce37e46bc8db901ca0254171907701761d7442887691a3141de06a80c70dea1bcc83b8e15096e00cc0d8420d841a37aa83bc0d501a61bcc26984d71c1e) (ReplayFast.packedGroup 6 0x23e2852c2dd05ce365a3e1c6f305f21f0a851c0670de6367c6d9809d05f242a284fc6f322452ffe08283750e452f262e59030920f2f2404981c10732241a5e4c0e91c39241e71482e5213e1bcc37a8fdb1c1e136c4838dcf1792387437b86f90de619f43458c030cae2ffa483c6f30dea3f6c84f8e291c1e136c172806701761d6443087410eba21443f5879104ee38a41728e0f09b6083403386ab0d4636942f482070b960974483844b089a0dbc1ba80090a26351403d816702c5427e37986f51fb6383c23b8e1ca13b0bb4892509981ea131a69cc0671c2234e47034d8d8c8a2af268cc0670de6027487d82a31b42009c01a8201041e0ba46c680bb007e1d6481888610b8e34644a2508580ce40a283fcd350f3941de18a8fd3205140662658067080e4062837c067203311dc225478da0521e346f38d9390c2171c3d48d930ce1364603386f321f60a8c6d2820f05ce0a446c85017a02e0c7a6c9c67b062935ee04e86f305f20a8c01a86f509c212da2f2c5c720610c4e03386f31b6a384c04e90fb05f203a415184771b42083c1738d8d052302ec01f8d7a841b083418980e91abe0c4c074829101aa034c37a86f32032073c2f290d111f641bc6c98df91c2a41047144d93a0de0c4c07485e521a240640e786f50de641dc5f38beb20fe1c2c6c9507f81a60354148831301d2179447d8e1ea0ef40640e7831301d241bc1cc8df6a0df0a4418980e92037445c6db48fb9852382a2f2d019039e073418980e90522445c37a86a30d5a10f429c85e5203637dc1cc8bdb17d641a438588fb1a8941a6714851d1a8d406e35686a3087a14e437a8daf1a5236e46dd851d0e1631a247dce1f11f6387280cd077062537ee6a38dfb020a0e640d44fada22e36b2702c49d20e937c67ed84a11be91d8e3b180ba9acb359417182e51be630a46fd4d65a22e36bc6d98c291ac9362e6b28d8a9b7f1bd437990189b27183c6fa4d8b9b5e0b946fd4d51896e35442088df09b1341cc37a8d8917d606a408290f09b13449c1cc8d291b721c2c28e857e9aff02ec6bdc75910c21d0403e4d7580ce05bc0a24313852209dc1894d5d80ce35726b1c51d1a750c3e0d7830f1ac535a630784a29acf1bd43858a9e9acb0b8c8344d5d817635463ac88610e82019c69cc04108e601f2691c8610ff613a267acd350ffd30a63798d8a979f0e6400a81a886270c4c6df48fb8a3a1c2c5f04313852223ec1894bc980ce41fa189c291222e002c3958313041a41cc0da806717922f3c6b18d7b224e07346a38e29020a406c05d875b10c61dcc0d44bcf80ce083414883130016445c3958bc920e606d406a80c70dea1bcc5e78c290c1e34e405d875d10a21fac67a8d231a9235846ae81cd1fb612dc6908d5b07fe104428e90f5089133d669c870b0cae035406380670dea1bcc70a8fdb096e383c1ff841119e934e637a86f309ba35a2691c3990dea2faa614d073036a359c6a7909d039a02ec694875b10c61dcc08281a4979f1bd437981af179e36e43858c98979f0e645e74c239fb638525e7c6f50de62f9a5e4d11720e606d46b78d571bf636bc6fc81cd1c0a34c405d81050eb6218c3fa84a1036a381405d875d10a21fac37a86f31bea34e47ed836f1be62df628e872286270a4406a80d30de62df433a800b1a462df414880d50de6034c33a800b0dee1bec0ec83f906262f2488b872b041a1bd46118bcf224e2f025e7c20d0522445c83981b500ce2f3a611c20d0522445c83981b500ce37ec5e7d0270de619243298c2a9793375418380d50de6034c33a8291222e08345e78bc91afe449c1348c22979f0c1c06a86f301a619d46148bcf185b191c6f74c298522445c1448dac86271bdc37d81d90522035437980d316fa19d400583f9222e0c4c6918c2d179630a41448dbb1b5e1c2c6dc4d2387ba3752189c291222e035437980d316fa19d4005872b0dee1bec0ec83f9041a06d40338d2320e61bcc1898c2d179630a432e91271bf5348e1ee8dfb1a46134426b84db21d1348e1068291222e41cc0da806720492df65be8dea9a1b1d6405d4b7d8522362433d820d0522445c83981b500ce1794005872b01761d6443087a91a463752395d09705ba36ba2f2c8fb052308340da80d501a6019c3798fad03aa073414886750cf6364c2f28d4d1aca36746d2872b0126039405d875910c21ea45be8d231b2d2df66b882908bcb034c37982911f5a073406380670bca2df46bc80e51ae2373c1ee8d0d0402081c1518db896fb364c06a80d30de60a4433c85c71f5a073410681b5018e019c37a8b7d1a9203946a88d75054600d410084b72062025c6ae4d75a0e6353c10390309aa31bd437984d509b242625becd9301aa034c37982910cf2171c7d681cd036a019c37a80931aa22df46ba903109aa13648964b7d81a6031c3798201040e2df26a8c0e5012617946c980d50de6034c14886750cf606d40338d7120de354405d83dd2047408c18a506f81aa034c3798679018e135426c904707ba34341008207054641d2823c5d91b85354610682911aa2024c6c981b500ce1cd48234d519ae23542823c0d50de6034c14886750cf619e46b885d91b86372423b84ec99f70e645f145e59b26035406986f3052219e42e38fad039a07542f281b500ce41bc6b78cfb1bf2024c07290311c0b1bd437984d509b2)))) (q (q (ReplayFast.packedGroup 6 0x405c33a8c2d19090ca60d390530946069c1948def1b36083417883d906de414c37b85890126019c17486f50de63224641865712850ca61948de29287422405d432989c60ca46ed44a3838606dc6bc444585c240a2194c1a709c20bc45d18ddf080e4064049912e834f11146fb820d034e132437a86f306523e3471484db09ae308c4a243298992427a0d3c4451b4607040498067088a128c84f8c1901761d7c41c8815034e10f41948e1d038241e2194c1c10126019c05d875b10c61fd43b98bdd179e36fa0d3c20d0dea1aac35186f30bd225140d385cb128632445f28c9507321c2c3238db90652324a0d3c75b10c61dcc0e0809317ba0e640d344a38382111404980670dea1bcc06580d71a0a306405d875910c21d3470e8e1f0e162fac1cc8db721e20a7c01d84a2979f2f3c24e4d0581ae07042228093041a019c27084e31c2638746d18e0b080e0b9c05d875b0eba218c42887730fd62e8c835844f1a7e3266289912a97471bcc89645e58fd215fe43187f488b3019c23b9134888b024c03386f50de6111422c89490afe37e46ce8df3038601d47ed8df5213e306405d87590eb6218443187410fea12741ff8017214e11b42f249498dea1bcc26784cb1ab115fe0e08459088a024c1068067213e306405d875f107220544a28cf70de61bd47ed80930382019c05d875b10c61fd44a48481174615fc1cc8beb19320704049875b10c61dcc1cc81a901fe01d41068cfb1bf6389c0c6852b02bd15fe3ad88630fea024c2bf4ba388da01d404981c100ce0ffc00b85e58bca11924a4c6f30dea3f6c3ad88630fea024c5d1894907322fac6f78c999ad2348a4a4c6f30dea3f6c3ad88630fea07040498bdd1c0a0bb424e8d18928b1bd435586a30de6383c70885e90e1632545f58c99129219141cc8c9d1b660ca61768328896f019c05d875910c21d0403e800720610ca6379809d053e0ca406c44a181f607da22cc4450126019c37a86f30196035c26484591bf237cc0e18fdb09c637d460c8def01761d643ad886110c61d343fa849d001212dc2508dae896f1bcc84e829f0946341222cc4c9088a024c03386f50de6070425b8c1901761d6c43187f5128a3f6c68384590afe0e646b48beb1a471c2c70a457f8df21274898907488b3111403384b70992024c0e08c190176341c4a2820d0eb6218c3b9875f107220546918459090211b43ae88510f2203441ff80170afe144c23385c704ad15fe0e084c917fe15fc6a28e230a5644aa683c75b10c61dcc0e0809317ba2f3c6834d238382132467bcda520f2369a22cc6f30dea3f6c3ad88630fea2e8c6838cf70e1632646238459192a19143038c9c99ef070426480d70196024c67b4d078eb6218c3fa84c9012612746df4cf79b2238546b48db88aff1c2c2bf4ba38eb221843a090a6928b035c06586f50d561a8c3798e0f1c2217a43858beb193232541cc86451b6633dc64e44b78382132406b80cb01261bcc27084e31c12367c17380bb0eb21d6c43088630e9a1dcc3fa849d00122f3c6d9909d053e341c251c2a5014d111604980670dea1aac35186f3087a133423b8d27213e30642f484451bf236746f781c31a451116693909f183211dc26680930346083403386f50d5e1a8c37981c101761d6c3ae875f10c6214441c87730fd6205489a8513094603ec222809f096e00a401980d905da44946c444458eba21443f5875b10c61fd4351843d0d5617a42668093088a41bc5d1849d12892e8e26686a3087a1aac2f484450eb6218c3fa8093093a385a222c6f5080e111470a90511c2d128e2668477213e1d7442887eb0eb6218c3fa87730eb221843fd81c10dea1bcc67d84a3013e12dc1ff84e9197e41ba251c477099a10f40498ba320de2514251864509d933ee37b85890dea33ec5ee4ba381262e8a89ac43d089211341ff84072236251470b4d2788ee133421e809300ce1bd435586a30de6349c6fc8d9d038644d46f78c190bd2348e2e580bb192a32443ac86471a4544d606b84cd01261bcc2708df5080e44bc8969018a25f1fa4845c8630fea1272693c477099a024c03381c1225e306405d875b10c61dcc89a85131a4e0344106908a9a4f024c0e0806701761d7c41c88150eb6218c3b980d70196068c3798d8920d23644151851d04022f2469351358eba21443f5875b10c61dcc0e08477099a024c0338ba3089144ce35786a3071e058a897c4e10382133404980670df244bc05d82e305ce3654898d09d098544be27080d7099a1bcc3ad875d10c621443b987eb062641bc896c5c70d0a19c2895c0d121171abc351908b224b0e3c0b2508b8382024c07f81a4862707040498015080e06a41cc8312a08f02ec84581448e4f083403386f305fe0f541ec86750cf20f6c1b7867b0b8e176482387271b3d448e04c84c2a197068c0db90cb1ade44861c283d8a2371bd43799103813e12da87ac7fb09cd43ce16f82e91b2d42b66d48d950b9642b2878cd09213a36da874c47d09cd426604f86f50de612dc20880290df20bbc84c80d898530bf461448f98de623e2862c2ef0ed542be03385e497ff07040498bfea15319f427450a780ce002403e4bc980ce2f225eec75d10a21e443ac88610e8236ec04e90fb1b4e0eac60c820d00ce1bcc5ee82ed040633e4151825502ce009c018836f06ea05746a348f985fa) (ReplayFast.packedGroup 6 0x23ee6fa860f192d237e0d380d1222e0a4400586f70df21a2c18b8d8b0f1b11dc049806701761d6443087fb215237ba3b4c09300ce349a18bc6f50de644646e88be717d60bbe3238be88523034406b820d0522308c890908285231384068911701ae11dc21e81a7041a019c37a86a30de61ab414883d906de0e1429c831705de0b643c68c6705162f6a177c4770126019c05d875d10a21fac3b48c831bd60bbc6b1478d9b9e14746954317887a36e46da8d29080e412428e876f0fde1122148c4e101ae11dc0d3809300ce1bcc47d84e101a2445c0d3809300ce36bc6d48db505ba101c46f40d188ee10f40d386ab0d461bdc37c80d10d1617a418b8291038237bc3f3867d0f1a37023f3c6f50de6327464b865719251e360338d971282172c6f34291834e034405881a701a20c5c14884770fce1e346d247e7834e0c5c3c68d9d209a369a3c6c093096e172c6f74317a1e637ba148c6f90df6069c37980d70196034418b829f0546083c16a843d0126019c05d875910c21d043fd829109ca11dc21e84bb09d219f469c4317887a1a8c35585e90dee1be434590ad1b750a466cb8d811ba2080c5e440d181ae11dc0d3820d00ce1bcc06880b70386308c6d28dcf07aa0f641ed836f05221e346dc429181ae032c37982a3053e0804152906081a3035c0d38093041a019c14883d906de03446d28dcf05b602ec80a894481a3069c0688285062e3494251c2e11b2d0c5e068820d01ae0a441ec836f09c2024c03380bb0eba21443c882ef210a3682177c09300ce02ec3ae88510fd61d6443087fb08ee1bcc80c85c70945034606b820d05220f541ed84e1019611dc0d3809300ce1bcc17782a3053e00c4100820f054a251406882db1b4235f401f807d0e821d1443088510fce1eb480c83170b8e43ba068c0d701a2069c049820d00ce37146c08407007e01f43a088610fce1c8422480190a26147428a81031a563734689818902bd251637980d7019611dc10683d507b60bbc14f82a500ce02ec3ae88510f22409c4a0c20d01ae0f641b780cb1a06365a177c0670de636a46ca82db017612dc6c987588523138406b80cb08ee069c04980670de6250417782a3041e1dac6ce8dc11b0e0b6c148476b88ee069c04980670de642943b5494189c2035c23b81a70126019c37988fba12e1dae4a080ba85df031406b81a70126019c3798da91b5e365416e80bb096e1d642e388610ce21d043d4867b00fa0c4401d803d054a33f48408d10834f08340d382ef0ed613244a28cfb11f637bc26b894899f7251426484d31293426470949458992133426884cb1b7e30a484c8e08920f138c705476b8ed6378a46fc0bb21161d6a3b5c1a705de08343b581c12196414c611476b8ed625240d3820d05de0f641c2836f07aa414c4a291170dea1bdc3798d5d0b1237bc6838675202e0c9c4a3828911bd1dae4a281a7120e1dac47c8df9222e252e37a86f31c1e36e47148fdb073240fc70a476b8126019c4a281a705de241c6b280bb0eb6218c3fa91170dea1bcc3b5894b1a3d241e4a281a7222e024c106806719f635446c580bb0eb6218c3fa89071b5e37bc68c90991be9241e3ad88630fea069c88b80931c5236e44838d191c29354686281a699f725140d391170126019c37a86f30ed6362c05d875b10c61fd44a58daf1bde34646fa809f1aa1252e4a281a705de445c03981a3041a1bd467d80fb01b224144a5870b224d33ee3af8839102a41e467d4bdd8132027c261476b834e0bbc3b58945834e0bbc88b820d128a0eac82983d921960dbc1c28bdd18ca37bc6aec09300ce36b417280bb0eba21443b48d2f221a05bc6b64c6589c6376a5eec945034e083417783d9070a0eac82990cb222e31946f78bdd1bd534662038d689907112400a8407029634ea5eec477087a024c03386a30d5a2f7429c82e501761d7442887eb211a1bd43798d1898cb37ac4a281a7041a0bbc1ec838520a61bdc2c483ab2196445c04980670dea1bcc5ee8c650176341c1458c829a0f1bd45f14c6589c225140d3820d05de0f641c283ab20a6432c033875d10a21da46328d731a7605bc082851d028931963ad88630fea024c6ac4bdd8d5a1a8c21e85390dee162437a8d290a3a31924a2cc2317ba069c88b89451b16024c03386f50de602ec3ad88630fea341c68fcdaf1be637c46f74d07834e445c4a28d8b0126019c05d875f107220545ee86f50de6341c83c8db907322f9c5f5865717ca177c7074bdd9846069c88b89451b162f7468f8df89ab3101c24e4d1f834e445c4a28d8b0126019c05d875b10c61dcc3ac88610e822f7423b8d1f0732349e0d4800500f9347e88b8db897bb25145ee8dd49a33319c226865718d12f76049806701761d6c43187730eb221843a084770dea2f741cc8beb1aba06a43858e0701fe0014081807b1a3e059c02f812c97bb1d7c41c881520f22f724a2c1a7222e024c03384e109c6308c4a28df31b6638241718d0581761d6c4318c2d8ee61fd45e74c238382070c6fc49458126019c4a280bb12920b8c6ea49499f5a069a4a2c47709c2069c17786f312831d6418988610b8e1fec251c6710cf613b2189c75d10a21fac3ad88630ee6406483783131be9069e0d384c90652427c7c68e1c865313344a441a78652069c178820d07aa414c37a86f70de616246448c831282)) (q (ReplayFast.packedGroup 6 0xb9c6ca4291a0ae1d02146c1c5039235140d98d608353019c04b90b72031001600280e91bc5069e033907681031bec37b808102130fd406840818d5e1a8c1c74005800a020437a86f30212382c7ed8e1309aa3872084c0050102136470e40d1926e1d92002c1a7000a02c400281090102083417f83d901a20b640d4836f0126368c1c288f91a7e241c70e8105037e2df20d4c10901a20b64106800505fe0f641b780810126019c8148795102e1d8405d81c31c39034600282ff0212020410683d906de0f541ed80670de636dc04e90fb20720a8c6d182a504020b6c8304005810237dc00280d10102069c1cc86f517d61bcc5f386f70df21a2c1778e1e800b3eb400240d18102308c04980670212069c00291170e5602ec3ad88630f361dcc80d8df70102024c37a8399120a06a40098103051a0a9415482a71a3634246c788f900ba031405740058102308c084809300ce0a4460c80bb0eb21d6c3ae886110c621443a087a90ee61e4406883171bee020460c86f50de60e645f390d1000a1cc46d340059846024c1cc81a9000a03fc37a890317d6083403390291c3601e41b7831302ce05746fd4317810237dc611809300ce0a4460c80bb0ebe20e440a8cf70102308c04980670522306408481a7062d0c4e37a86f30cae19341898be6862f1bd437b86f90de636dc3458e1f062e171c65f87e6862f027405d875910c21ea4379894320620dbc100893705420a9418640d181020a440d386a30d5610f42f486f50dee1be43798da30d16387c2e580d119250a4614881a701021bec37a86af0d461bdc6fb8399071e0fd449b8bc08523042404086f31b4636dc6fb82e7013a0be4151829f0382080415284a28213069c6e4808186520202083c39906ea2da2040c1a7020e02c40d386f70df2041c345808102120c5c6118107183204240d386f70df21a2c040809300ce1bcc1488def1b3a116433e84b7013a171c8129031054a438a148c1071832024c03380bb0eb221843d48109034e1bdc37c868b0dea0a4433e8c9d17d20c4e1d983148523041c60c809300ce02ec3ac88610e8202040d386f70df21a2c084829100ea0c4c6df8da70be601f4236848108fa389c703840f08c6144c2958bff1a8d17ce049806701761d6c43187f500121272189c109034e1bdc37c81070d1602041898317a22e362c22c81c1062d116637a86f31bde37cc6d7867d1fb623ea18bc09300ce02ec3af8839102a1d6c43187f50ee6445c0838081129641e418b431398461bcc37a8081020e069c37b86f90d1604241488fdb1832035c065809300ce0c4c6f78df50cfa325c812860f054a0a7c6d74313820e069c37b86f90d16035c06586f308b20a8c14f8201054a128c6d383131b49128e049806701761d744288791204e09541b7893688b3024c03380bb0eb6218c3fa8773034e1bdc37c81070d1602044a58313062f36fc5e78dba86271bd433e870b19390a4635586a31c2217a425b4109834e041c6e08dd11b9e0704049806705d602ec3af8839102a41e2083c081020e042463288f88213069c08482910e4e349416d87c31b3d0a4610682ff07b20dbc049806709c6367c70782db0386419405d90151b6504266e184e30f8630a439384a31b51041e04081a70126019c1488107222e23e439584e109c6308c7048df31a0a36ca083cc2301020a44189809300ce1bcc0838df31b3a1f0c16d8daf040e42bc33c866f0192030c33d9025054a0aa46a5410781020a44321809300ce1bd437982dd01761d6c4318773062e0e645f38beb0352004c084810708b22f942cb86c90b9a343c41444598bb242bc6cf43178126019c040829105ba02ec3ae88510f220c4c18b8db30ed601d42ec846d08fa11942078db0862f1bcc17c87c30cf2171c85143138126019c37980cb01ae138c6118d9f1be60b9c05d87590eba218442887a90f220c4c2e386710cf6409418a82a5126e0a7c1b790291b650c4e6cf80671c36428a148c643034e024c03386f50de637046e181c11fb6138c3e18dc5185236a488c8d97214a081c5f38beb215e02ec3088be50eb61b2443185cd0ee620a40d488650212041c4244081834e1bd435586a30dee1be4379843d05221a2c040800b1bde17a425b87e71b2e172c068d0b51921020661182910102445c6c581a70dee1be4345878d062d02060d386f70df20a4434580d1087a024c03386ab0d4630642f48081017607046f784b71b81020621e86a30d5617a460c86f70df21a2c23b87590eba218442887410fd61e4422c8313096e41a40388080896f19f43f340818a2608340338da720d201f4040800702ce09541b78162862710f435186ab0bd21bd46e08d971ba2373c38585cb19290a4606884770dea1bcc321829107560bfc33a86790bea17cc62383d318890a4606888f91846034423b81a70126083403386f30522425c05d87590eb61d74430886310a21d043b987eb0f221da41cc8d9d096e40a403e80810b8e0dbc00481670cf211240678513027e058c6984291834e0a4418990a505b63672189c29101a211dc04980670de602ec3b58d7b05f23094189476b8126019c05d875d10a21e443ad88630ee61d6443087a90e821bcc6ca8daf096e01f42e38005000e19bc0d482550cf60eb418a4291834e37046d48d7b05f21daa068c1a701a20a440058c2311bd) (q (ReplayFast.packedGroup 6 0x1ada4a0c1c30fe5241603c903d120924de0e781f491d71e1c3ce486985b621860708045055a2182432c7430e9e02921cac15f0dbe0e3a1c6c38d0d520e5205dc06b0175218e0e1907a8f330b643cc486181224252177c09105dd029e04880a690b301ac818485180ea3f120d4c4d30351069e16d81a6909f01b46f345318a6214ca106c0710419213607490e89097133c2764845837235d241dc4cd20dd20e604888ea906b0b84858407d80ce01f203cc06700f101fe033807e80f7019c03d425580d60952147c095051d069604981a4889701b422540a38122028a24fc097093d11260368448889f01b4227444d80da113212cc06b04b10976035825c84b701ac12d414b80d2052a0a2c0690289051e0348146829301a40a4414380d2050a24ec0970939029604880a490572164425482190b220aa3e0c8590f81206e42c88208f4721943d1472990a21ca23c3c8510f0d1fce4308d0c8e43218439047e390c21fca3f0c7e30fc11f363f187cc8f7b1f8c3de47a78fc61e9a405c81b101520be4228834905b211441647f1908a1fc2411c84510451cce4348732904f21a4417481990d2209a3ebc7d71031203e3eb880e900b1f5c40247e58fae1f9240bc81710751e2640b8788902b20e440a478190721e02392c8630e491e1643187848d2f213c34b4847909a1a5a399c8470d2d006639980188e5b1cb400c47298e520062392c72500311c8639080188f370394033879a920f0e640e082e3078911160358444920b04140349062920702747f243698d7a0da21b5c6bd06d5189e379862684db01cc13642a3813a0a8a14dc09d05350a7604e829c853f027414f48fb813a3e7a150c09d054115c637a85708c571bcc31545738dea15ca2b7c6f50add119603a846482bb01c40ae416380e2058a0b2c07102c9023e037808e815f0264057416180e205820afc07102bd171635d85c48c531bcc314462d8de618b2312c6f30c490d9e35e836686db1af41b643658d7a0d920d6c09b035906c604d81b08aeb1bd42ba446780ea119a234c07508d1118e03a846291f3105c7e048df80aa3eda424c0731f1100160028cf08ff3001467747f5800a339a3f5c00519b91f9e0028cda8fab001466847d1800a33323e1c00519c51e663cc828e8e8b1d1442887a58efe07823cfc63d0e111e6e88980788f2b0734038818520891e462d680368f1b21143d2477780ae04b23b9c3a505991dae03881cd031605723b4c3a70ecb1904166476185ba03ac1ee830c8ebf424c3cd475d8c8212fa235c07508d51cbe3cf87768be7205c3ea43fb85ce01ac0e08d0b20520fce3c888510fa106ce1fd870107e504263eb87f8817740a414490668103375404080bb0d5e1a8c0d983910dee1bec084445981220384156804501450ad600c872f0f2902ee00280bb04ea338205dc081219a02ea0d7c2810e6102ee00285f301020a040d181af0366026c0028cd919d23354668806b05ce025c0dd8375017633cc26b860f19b6404415a909d054a335c66680df008a029a05dc09700d6001437982f319d6116426580bb0eba21443c8875f04ba080410382a319b51d7e1798ba28103020413c87308eb709d43984759839a0362398c00519c11cae0a6811c8e4f103c21d457b88b614d225bc09d1f4102060408dd4872f0be433c4329817619f4811430f907220542bd42ef855a0384813425780d6095a106c18b0bf6023a068c75f01750206040820d01a20a040028cf31ace33c2068cd7101a10a362af858a841b00142f941078c8a2eea068c0d1213a1be426140a7a182029a068c0d118460a346ab40d1800a0bbc068830f020e17cc35786a3072e0e641068da11a76385c1ba8d2316ed08361cc86af0d460e5c37a86f306522f9c106860f06ea369a194c3991b090c4e51783b9148d041e06886af0d460bbc1cb8daf1b2a34a46dd83750dea36e43858ba481a31abc35182ef072e001417980d11aae334c03780f9020e138c18941079a9a34841ba86f50d461ab46ad853906523582068c2ef0e4e034403a84e305e61be408380f90e55034635786a3072e375435686a30a720e6425b86f501a22da45ed8d0703e226a409f8d2e820f1abc3518397000a1bd466c8cd1020e338a393c2f30d5e1a8c1cb80050df2336c6d78d951a5201bc07c83750e4e138c395d12301b11c9e69486f50d461ab46d985391b720ca628e8b9685df36b41778329061d184618d80d889470c7406c43298502001437a86f319c633a48208cf285df427c6aa8ddf1bd613241948dad05de41cc25188630f1e204c30887270a2615e2393c18b00e244ca308c4e31c02132403880050dea1bdc66c8ce307322f8c2bc85830a26063486381628947138c26487f5094635646f944a3899230b2194c2f300e20bbc00284a319a6357c6a480f901da0ca4189c31301b1128e84f8dad05de0ca42518399096f1bdc2c48d06894737dc0768d6e88b3001466a80ed19d50bbe17782e305c23672177c2ef1b5d0ca62718e01099241cc05d832908b2128c00284b70be70a0467144b786de0342251c4c909c6380405d875d10a21e4435786a3071e40a40688d9c88b31bdc37d83f686531d7c41c88150eb6218c3b984c91b5e353c6dc8c990af10c5e1ee81de841b0c5c6a34005841a00146aa43178c1e34a2106c20d20590c4e37c8bdc85df) (ReplayFast.packedGroup 6 0x1c41a28392a1cb01c40378ec51cae05bc77050e385b62162427c84f04ad1f660df81c10fb1435635886b5043943460e890cd8a56063c0af50cb880211c422450c98406431e174825697ff139c5ff87fea18b013c078808ea16f138c23250b585f64482858c1bf020a052a857c069038e437a856c0f3015d429e27c90a5883e1ada851c18502bd427e170825ca13b129c68550998aa6160a84bc1a3093615ca84ac8270f65424e0f98588a123288c0918978a11b1c642c5508b8246224a844c855103e16da842c6df0d6d3f3e38e8fce86b31a4c1ac5083885642062c885b6a0ff13dc2b78d970a7141ee0e78ddea0f312bc26250778dbe14ba6cac6470b22365430950758b2220744138612a0e719142cb8612a0df02340ce4c99813e027464c506b87ea0c0434050699ea239742398f5a9037206c42050678b2216e46c7cd8f1049419604c809d0c7e091c1695063847a0db2830c6571d9141461568e82a09b101c82a504b8bf209b2824c5551ec1411e0f883fca08b3e4c3875041813e026431984c2a07f403c45746378c6e1c2281ec62b0c5a18bc33b50318c861c3a816c8550f6a3f42814c54d0246401a811c63917b9406e2dc901790461ee280ac8550dcd0b461d28099013a0c9c168457b8db615ea331c663102e437a808c3bd07a53a1e15582a71d0d3bb642a87b521d539f673e82a91dd9403e04f809b0ae53f9643c8123112d3f163698fee9f5b0e9c7d642d18c760b423e5c82f0f953f062ad8f609f6f16442dc4fad847a0b4a7d0c6c71f413e7e7cf837a9f430dec3748f9f8e7a217a7c6c27b07f935b635e8d6c9f1300ac0638165115e3cbe04f809b1e5d20e601d883900f53d8636b86f09b4f0e946d34f538dae156c7f64f2f89ee15d2794d03d02853a2610c821b0d6d38a604a82d921bd389e03582030e41339e2078ce69c4704146e44e1f9b42440a70ec09709aa1fca70dc2e7039242ca70bc12906d938560e981ac9c271b243874e11839e0362707cead08fa3aa2705c4e308d13826107829a9c0f3b7c7978f41039e0bc4702c3e9079d3806029808e8e231c444294dfb8b7a37e67cd86e69be301c46f845bb8b2216ea6fbc061082537d66a286149be71a0439c885a901f35347c745518aa2203c3a54df180ea14da6f5c2f1079d379e88780a29bbf027417b80d89bb73f6c6e8c6330c4d373e07380789b9b1c943a148398e861d3c41c4dc980d2411a6e2c0f7032e023a1e3c5a90dba1ada171c2e3040e0dd412e83f3078d1d7e16c830d0ebe44226e1c63d0b89370616c8205054e0a3a6dfc67d062936ee0e8811302c9365e26f8d969b7306e484881489b6f1b6437847dd8f6e1f726dac2890c8e3ca26d9c3bd201d36c617883d89b5f163c2dc4dad8b9e36a640c881c9b4f0c841fe4da5847a0d926d1c7170e11368627b8570826b04340d6412f826a007c0974d9f8c8e1c3a666c6b90e2633326cec62f0e11365e20b84649b2b16dc6c9c81b1065364634985ba9b1f1ef41aa4d8b8d6617126c4c42b0b6d361e2578d0a9b0b108c7f1439f87660e7a158c091012a0ac26c0c1551afb1b7c29c4d7b8dbe0e426bcc3a304860db26bac71d0b0535ce38c87089ae302340d04d6f866e0ee41bd4d6d87461c226b4c34506d1359e1d183669acb12bc2ba4d638f921edc7e84d618dbe05541c84d5f8c8e185a6aec5a10c49356e257856e9ab31c6c19683fc9aaf0bdc1ea4d558d761e7a6a8c5a50b4600da6a7c6c50dd2353687e83e085630c1c1584d4b86720e826a4c20f0539351e04b80951a71351642b88329a7f0c841fa4d3b90ae1ba269cc5910c3134c617b90e49a57025c26b87f29a53026407980d89a4f1c1c25f4d25881e12142314d23a1aa440a3f4c74f0fd1112e07480dd01ce3a22148c44b052201f2690d07d0e99347e2d386248ed7044c3b54d1b83a2044c0d64d198d0a0cca689c55f0b09344608c81ac9a1b07141ba81429353039c17082071351342e27b856e9a130434683c1cb035934160718047014531963188c64823706b4815811b0add2f6e153820517b5340e2c0870899fb00fc03e47918b5e1e4240ac0d1102a15e267dc5b10d6d0b061f787f700ae0b0465f4cf781a607d2679c2f1066533c620d84190d6d0fc61f883ef0e11241e3e9890699df042c0c3812c99d70d141b24ce989a213347b08f530bb2339e243846499c7133c3f94ce181ea420266ec07103aa036266dc6330c55336616180ae99af41f48254cd5830a07d2669c321217d1d66038875899a3037401d8078999b18e438448eb840a0a3c4758230997f04b409a810f06c9327633b86751933169c3154c9788021122649c66701b1320e08581648efb0784052874f0ef9104e209843a98cf0e241c086b698cb16843154c458c5e18aa616ccf509cd30a62e18bce984b219403c4c2386720e6a164c2c9058e1c2260cc2ff0ced26a6154803b13512ffe69a807c97d7138c5f4c40f08c9101620285b697cf00c40af4be58802112a5f1c1d5059f042c0ae42cb859e1c1c1654bdb85b243241474bcf881e121c21d4bc980b203cc16380ae978318cc3844ba3806204541b3824c972f170c21d4b7d9a6a1db25b4cd3500f11e6e0db803d0f3526a6147907f00f1252e31a82d08f33025415382050f31252681e8078928b41fc03e49438fc20f82209c4150826))))) (q (q (q (ReplayFast.packedGroup 6 0x25c42a48980a25b1b3c36286cb198944968878c570c8a3172887c64d0c8e31426f3c03b1bcd43c6445873f111143be10182e704a933be0288ceea19716ac01b50c78e361a2a844c40309393d662ec90b69bcf03746f3807899ab07340798cd49e970e9c8774e818c6616b425686249b9f00f46e7467183aa0f5a337c66f01ae19c272dc64d0e1e21b43e0882106f21a4c2e74dad8b1e36bc3268dac9cab0ae4720c05b015d38be23d80e3099a15047d390ca9c5b1ffc2734db980aa12540474d0383ee3f3c0fa4cd98d86163c84486e6972f454c37348738b96431a3c3c7510f0e08c23d0c69f0d3214e2344c57122051a1e021877c8d0b1e3c12a45c1a2121e8471441ff8122025c7404065819a02fc0fa402980520194037887300e207fc71a8477221d07fe014806502d643c40328029023e44640b380cd017e07d41ed806f00ca00a40b5846d0e62059c08f911919be395c0ff8873099a01cc7228e5b22c2071c71785c107e236e472541ff88da2e5a032c873005201c403781ff1c6a040472b846f099a394468181c70a3a38b47258cd91e9601bc0ff846d005201c471a81011cae21cc266846f1ca2340c0e3851d1c5a392c34487670e9e1a1c0398e4519be1cc406780bf00ca17045cb8e4104061c942038e5509760fc471780e301463724152868506653d2e0ff806f10e6395c23791371ca138b603780711c6a01cc72282db01de44dc6e44d0383fe4492344c1ff00de21cc01480711c6a04047038e5a8d0f07fc0378e5710e600a40388e35020238f40dc80ed0d12423c343814499b3012413e8e408d1301bc0388e3503721e92343c51d1cb507fe7a580e710e611dc7988f4b01ba21cc23b806f0e6202fc00d8de11d1e07fc343868919b21c220ffce2d00ea21cc23b914b1e96037474780e522b237840378731019e02fc25e83f106660b0c68181fe9e9700a401e80790e8241f44398477005201c476281011c0e3d92790c24d05053b2e0de81e09c0f071c28e814490e700a403880751d8644b40b5803d1eaa03a47a5912d005201c403a8ec302d604047658f5501d23d640e384cf10e60eac0ec907d02860dbc703807500e63c1c0378065004e0c0416d87f3012a02447908e8d05060aec48150878c02158a439c07100ea3b0c0398f0700ca0e347a082e706ea21cc8435161819a02fc00d81f503ee02bc25e8fcea28f071c0a143e3860e0f8a765c0751d963b7a3a2c1b901ca1d12765d147037201c403a81bd1d95451e896802902ea039401e914716d21dfa8a3d12d005205d407281e0a25b01d40378e529c57037c0524db98122019416d80e11c56409a014cdb9005243c603a806f1ca6394471cc46f1cad24ce37f84c68fab01d4038806f0d5a1a8c37a87d50a7214744994db99c7211f46dc474582de1d1403c4f4b8e8201e271cce39005201d47a550e590b61baa71cc4771b7300a403a914a8faf15e43eb876e8e6b1cd427549538406095249ec3b31b6924d61448f8a908b19342e6473b8e761baa377c6a50a710dde32683b91c2508ce7198eab08ee3ab2014c06f1c5a08cc236807300e2019401484d906ee3ab472b8ec51e16071c28e8b9721e23bcc8728ee1007e039403c874120ae41f40a48845001e0054896844e86ef08cc01484d908da006c0378e2d00ea01cc038802508ee38cc7228e35226e2e5c87881c70a3a38f407683770b121c043778935026215a48b48364926b14ec03281670aae36e449e9161127d0dde03790f11c7a01c471a851d038e44dc0398e4509b214ec0328935222e451c0b3855b1c7236e44a9810506ee051439f876f0fae15f2014ce2d00ea3aac7aa802921e3064c88b402980de01d472990f100523b7a8b4c6b50d5214e28b3ce5308fe3d2a8b2c47908e239428b0c3770e7d38b603a8e2d22c211e48b1c4771ec545867ab915f89023d528aec20710b142e617090b89c7f1c448704e2d80ea01bc7298e5908ea395a3d5c7850f5538ae067806f004e0a9414d8e3f1c560a9c716515b8d8e455e8678ff09c7f0aa41568e3e9de3009400d81328467455c89240298052006c236843b0b66039403a8073004a11dc7838b971de200fc1018cf90e861e1411983510265456677084771dbd455e03a8f5908ee3d92205c8550f6a3fc2204c5f108750dde2e582e9216642ac227801508161024391837706e6455637291538e66214a8a8c6b10d4a14d28a7c21f00e601bc141514d8f6a0d6a8a5cf55229311cc7a64b978052006c5cb5147819a04d28a2d0890dd5450e360870ca28312bc3124db986ea0b9c6dc513f8406438a89ec4070939388e0df8e22a2771ed41aa51398b1e16da816d02d0dd544de0378091012e38bc25d8e548d0b0ba416d8e5d0d0a392a148d1331ca5005e00b8007052144d61d2832707f94466038806f223144ce23b847d1e9544c63a0905708911706014801b0b8210ea897c63f0e1144b667c874104a61fca895cd8f1b5d449e67f8310a24b01bc72d51239cb205c471a5119a2264464719807100de44860b48e34a23301c4889806f1c79445e012801b0259444e889816f02ea3a62889ce9d02d63ae2821c25d2086052a887c16b1d8944361ef87e110e143ee00d80270c7a190412650f38f6a0d5a845d08b10e943c603a807100de3b0c729816f1dbd43be31f82471b17362c1b250e980e6) (ReplayFast.packedGroup 6 0x273c29e89c2a563152c2a08c38938b271429e89d2961b2c342a0898c98fb1b043628c7ca55f1b043638bbaa5530a1495452ad8cfa1cd2955c33305054aa624d8618a54f103c23352a58b22184a951d2490dc94a8609f8ec6a53f4a241b2529d87720f7a94dc6471be63fea94cc5530b15468e32291a2a52f44042755295860e44325cfc6cb0d9a2e7a949c94323994a462bf87fca51f1c542b086f0a45f089c917522da45a16e2865c6db0d6e16a62d490caa45748ac01b528d90ae48e2388c6c10e214a2e09b838ca1cb43942dc520985ba03bc8134d8f8e3648222ddcd8f0b754a2611b8241006d4a1e7ce821f1fb14a1619b86cd10554a0e23085e8a01b1b7c80652818c72131a7c3c4f9078d1e9e3d38f86a4ff1f8c3a650e59046439293ec24106d5170616c85c0a4bb03bc33e82df2049455636391549f371b947cd8fb69393153429f89c898e71b343698c72a08b411441e4caf84e60e4a653cca724ba32ba93dc33702460d5a93cd0a11f6d49de10f8364a097412c141519ba33649d62c886148f4f1e9c7db4b6196c219145b147a78f4e209280bd0171f6d419e11390668fbf1f7c1ef5273894e15ca932ccf108d530ce02b813093834994619854113811f7e39c87dea4e3045c0b0526f893612fa936c4f90d6d49ae3239236a4d3126c933c423097d499629e854b1391498e32391cc986f1b2461b5261860e1a0292fc6a70ae949763228ca8a4b7216c41685cea4b30814394879d22111cb6838872ca4af191c33f5255860e1cda929c4330b89312e62589e2a4a315242a689c09beb37d4373524f8d9a1c3a625c54b1895396e3668e5a8e771cec288524da49a14fc2a48c32a49b312c29e8c70a4970cdc5cb52498d821b1c3618bb6a48f057c1c652458b2e191430a4b338d8e1b145995243a486151c2a78c32a48727042a189c8a483169410e523f8d8e1b145bd523d860e0f7a91dc6c1200d48e63239142a3f71b748fd510da21a1c3a91bcdf321c148d6326867ea467138c2315231844e1b04917d20b21c148b63478d8e863b0c741414cb58b2e32d2915c6dd0b561ada914c2f70539489e91185b8a44b42fc26352239f361b92910c0eb227d40ce32b91f32066384a8c9c63b23251cde39b86e6a43f190c180868a9bf337e4840518fa31e47ca90ec1232299486e030843aa37f46fc8f95155866e4552909c4430a86484a90cc833242f20842e65213a4261ba290ac81910a5484e42d882d0b99406e113858f203647d2908c58f0d863e72907c3370da21cca906c5970cae468a905c8550f6a0d543498f9ca4130cb41fa520784ca0e32902c6dd0725167e2cf907ea407048c4b852018dbe055429951ff865a431a251c32f094547f636d845b0a5d47ee134838ea3f31b0c37351f7844e47d619b8354a14b10748524c6b8a7e31aa1adc22706b547ce2cb86570c2547c601488eca3df137481251ed86020b328f5c41f0b6147a6270868aa3cf3de47bb846f1ee1479632b8e129287250c43851e3847e0b3248dc3dd0e16246a8f0c6d50bd1477e7e88357066e2db28d0c3a5234145368a686e8a3bb03541eb4d3b8f921b0469d51db874a368a407c3ad101d24be014892ea3b30ee440751d7a20603540ae51d583a60f528e9c033004604c28e8c4f9006d445688a86e4a39f0c9416a51cd8d9a0ee438751cb883e440a5cbc5970d862e5a8e4c3b321c23fac61150039fa2400c87051c789c20be4151803522054586361916120e547168dd885790ae21b28e1c5570a5d4706326873ea37f1b048b78832a37b20c441f867ea3170c848c551bb8d92193438651b99d6619f47564e0f9c1e38ca629c6470cae314a653c6470cae329a8dbc12313052d86323865716c146d6192868aa29b453442a51b389f61ada6c9c5911b26420a8d8c65707a546be091896ea35b03bc88e51ab8e3216228d4c4e1218d469e1d9870e9907320c0cf4da38d72368a8d2c0d303f93fce6a58ff321d5364e6c986188e231c4437451a3888617325accffb0dca1b145ac51a186420b5262cd10f18b1467e7c99196a33b191c39f440b88163e3a8cdc82f10de1c3a124c4390492171242bc85721c146660f88568a32f19347095195839603628c9c327218d46460918976a31f3514805518d8d823e728c5c23f05a922a601488a8a313085417a82a2a30f04340995185839607ea8c1c32305a944161de8867220a1c3a8c0c82f20e545fe5b0865716c945f63269010a2f70be433a4e878d821b1c59d4bff81d22ffa6d9c6cd1b652e8e0858ba28d0f037c34348458d92211273ece871cf936fe0778dbe9c3701ac70d42e3838a0b8a0d4c0e90351069e07381a6a2971b148a5513581c60292106c0f704191e6e0ba879a909703b442550898996422272ac0f51ca938ae0218e2aa1a31c6c89a50a3839a428a85ac1d521693fde08990d08feb0ee47fb47d58dea06c401986f32056035488181d30101001603780750fea1f540024d5d8c623572832c3a720c945e638a904891f70bd447d517780b209328bac5f70c0e119200bc5cb002d45ce04980951a9545c617c80d88567089c159516f90ae1b9a8b6c83f0d0145ae2ac8536a2d3007c019843aa2c3351437451598d6a0e4a641c16319060682427c4e105f2188c3394017802e213a84fc207213d454e02e8132a29714fc2788522a26f)) (q (ReplayFast.packedGroup 6 0xe8c45b867f22861c3c34084cf03920eac1808303061206cc88f874f149e404451c8ceb1ffe087c3fb85b91b5e37ec2ca8aa310b244d41348e7ea6cf13f4943c4b50add22de55486c11c722a9c503922f144222dc41288550f8e190c323864d154a2a8c2d38627149e0a1447d839b07560ef451c8345242f1b741c748b78d260cd4943420d94c638e45538aa90d82209442987bf1f26216c42a87c70f6a22dc45982a5074a0c8490b91a1059a0a149b38aa5052e293c10683d3232e308c3218aa31442169c68f8da519d60db419a86a9069228e402b8379006e093c20b85e8841b298c45a88b107560ef41df83c1147206cc9b4864d154609a4141838d009e08329b4c8531f26216c39c867f22864cec34053678c8e3bba90bc21f047a4db21e1c68103920f0c99d4e39955238e4503832d074a1c6c1fa83ab07a6190c8c94e39904a215440f8aa90bee2a8c38d86c1245e36bc510821f1fb21abc6b64825a6ce2a9c8708aa90bf218043048aa3154229d42c7864d104a0c041408681107e210440f88210b6e21142398e38904b4d9c55390e1155217e4551864d0c022a842c78717242e281c9b4936f0d023a0c9b585b9074620945278a210f7a43aa741ca07044e0ab41538a2107463f641b683f507fa0d1c3fb89031d054dbe41f883d103e3e4c6d79197044e0eac51083a307e94da69b48aa726cf18149b35369a6d22a8c10f864d21c22aa438b8601154236bc8508825103e0eac3de883f0d020c041fa83a326db293c8758a20a6d317e49b35217874a0c849b48aa1242e087c9b3936b8bf21c5c55183f5075642843028aa6a143465c8508daea42f4da45508321074a0b548708aa90bf21c5c55183f507fa1b242c783ab01e6073c0fb8f53150a18143048aa714ea465c3268443242e21b29b4c60126cf4384554533b81de133c8134eef8b22208c417933b0b710fe63238eef07f20c0491b53658dea35b28ded1bd0c254d8e0309306a15303bc8544d7f80ce35fa9b0c1c70a2e4c0a9afc0f70b154d7604e82f501b10fb6269840708910a7e08181b70349086e14f829b043618921f3c3ed07ce1c229adc62322f54d662d08626a6af3c341ba8f46a6ab039c03e43af875e0f7a9a9c5fb11e54d461d68d4291db01d403888ef11da45ac43e534f84a6173a48bc917077223ba9a6c6df127d350e19c839c83bf03940ef8d4300f54d2e0d18866a693087c6d7534780e601c435986a507254d1619c8732a68700fc5ff5341807e4cfe2668bfe9b9b373403e533d867e0eb41bc533ba4ea087c14282cca6730c041fa42b584060ad4877518b874a462a6d6c6c91b5936fe16f8dbea66b05a499a50518c5e414299bc3a31ab109263208248a38f188c8e350798c6641e2851c10b2145346636c928e8fb306dc3ec4ce985e63462145c4cb19d102ee14580ba90c7024c431533583724c0a999c47d008201ea711c0931c454cc6028808e9b4b0e9c6d2532f874e1c22996c16526570d241b34d4d9a9a1b9a994c08d02aa15640ce53279d5e39640b58ec68ceb030c0628674a64b034c06a8674a647189c47d85e8a643026404f84c4a63f026c04f8574a63b365c25f531b82b214ca98cc15907254bae5e692eaa62f05341c953158d4e1aa408e531387662cfa988cc090cae302a962c6b30d4a0e42936c261043926661d98998a34b030c8d24f9583963e52617c05f026130166028c2ea3671b7c936512da25a4b12890c345078d444e3348626855f0a2415750958a7e152460347eba22638f48908e328fa3425430a40b58fd602d43e850518cca189a78ec2a718453c6e36d91b29dd33c6c8288ee89cfb39f478e530f9e4a3ccc1548e90a60f027c9834ad787720ecc56b530d87660e72985c2ed053d421627b9084a0730bb417986269e5b0bb414d4eef87560f4a0e8c1d102bd1f9e7968e8b055a3bba05ad039016a0aa43f35135808e44d2984c1d102260572983c411006d4c1606b829aa60704040a2530185ee0a8a88dd11b01014bfe1c9838f03aa057a97ec2ff0cf135be3668d6e9e7b14747114c05980a0eb45de4f2b87660f8278cc3452109069e7388f2b1e7a069c78c4395872a0e327cfc6c11f3e3fea5c4c6dd179a1ada5bacb7517114bee1d98b66a5f30eb460052f7807a01ea97ac40f258d4bce1c992f1822e1ada977c0c301820f52976cf331dea0a9c79252bfa57e3d92975c6df23654ba6315866905354b1e1a38349006d2f361a58bcc819f01cc06792c6a5cf030c0628678979b0d3401b4b89979a0ef45c452e587260e3c17b81d507a94afe7b3870b1e89305695f8c1499631b7c27d834d0d6d31366268cb0a5c71ad41c74d818ada36042b14c4d8a923132970c54917a124160b58904a5bf3d1c79983dd1dc54b761d9839aa5b70eb44d752d99c9e3a9c0ba8edca5af13fc2ba4b7587720ecc5ba52d58db24b3a969c10f02221ada5cfc6c1173d4b4606280d503f94b3e1a6838ea59b073c1ea52cb9dda4382964c3b3232d4b1e03880cd07aa0e32962c6c318f14b0e42b9142a5830ee439f52bda57a152c29e89d4a57f14fc2a689b2a57b30fc2a089c6a57709f41b252b98756367a4e2c9c50a96150461e4c15982a15044dd52b787720f4a95ac6c1256714246fc52b18a7e15344c24b018a9214fc5804c398a9214fc61c4c318a9214fc61849c3a562) (q (ReplayFast.packedGroup 6 0x4549785427899e4472188c67d062150960dd82dd0fe5508e0098254a843007c6e2515d81d201f27e9c09522b9096e7e9825a8ec30a9c41a41e38ec20f740dd81e2a4a303bc268867d09d53dfe2438f589cd3494473484771efd494623784731cdd312e9288c4aa5b70d947ff8bc780ba04b25b7cbc717fa0eb45db4b6d976630841d68bf695b32b645c083bd17892b661dc83b316d92b5e5e383b907662dba294c5290a4a1ada4dec9bd15b22b9c1de8afe937b2b5c57283ad15e9268e4cc92db137926664cc89a29d733b8c71e81731d71507e6d08a92980b2dd4602541d9f1e2eca5e1cb7f077a2f0aa0dc15b28331b7c299541792ce048c4fc4bdb81d62f6aa0ac1cd02bd504e37e86b90d3e36062c48d80a27744ec70c483981ba20e2a08c05f0265503e0e9811ca77f016c9df540d882210eaa05c015089150260f48584933725ec0918a24933326644cd51b7a36e28b28f0c5a723c1501e1d98a4e96d70ecc1dc8b6aa5f70ee497d4c378d9630daa02cd6d025d500e010803508753f5602f8fd4a803027c04e8c44927314fc49c53ff9f1e3fac7c54fad813202747d6518b8c7e462a9fecead1d3e3a9475193fb81de4dd29fcc02b003a04b24a5c099013a252a9fbc099013a1bfc38082d2a7eb327431453f39dba05bc75f53f182d63a9a826c4d320994fbe31e8bdca4bf027c04d925ea07b1c6c6b64d3f8196032404f809d2079257e2bf849c921b0e9469f48e591ca257c144890c869f00d4019834ea7db13f42b753eb94d629bc8cb8a66a7d3488c84053e78c8e1b04372929b275e216a6cac4c70986108c24d8d94a7cb129c2b753e3813a027c63253e1874e08f416653df89c230629eec0f71c014f6e6d785cf043e093c14153d98bd2182a9ebc101038e051289dc4771c19364640f8d912275371e07480e71b8d4f5667f8314828f04040a350cf8d8e433c8fa53d38d260d5281dd03b0b6d4f4637e9098a257089c89553cf841a2aaa9c8c1f127214f3614083fc84af0b6c12b53cb899a139a9e4c26d05054cce0749332a78f07c46ac53c583d2161a9e1c6c71a994f0602a8726a77f1aec39353bd8a9a27729ddc12314554ee62a689caa76f07bc2c5432981de0ca29dac33905120e8293cd2791b3d4ece31a85a70c4d37d62cb86451be94ec61d68f8b07be47b614291eca75f0c0477747a785121e9a9d6d2d3006d4eae1139208a753039c67c52eb81ee07da57ed2eb006d0cee19d835695f72bfc57d919715f921861ee82dd10c14e9e37a8708a237446c2088080a74b420c2a49222a7470ef419f839aa743191c30a539fa6ea49d2828c5a720a142a626890a8a73b1e3c3a78458a73704340888570a733199468f5397a14227da63bcc770a8227ba971c2e704b5309e35392e2978f309c5e383bd1705005e26d8016a72b037403e4763837603b43b1539385f20a8a9c8c71d0b0d1e1e02282ad0f0e11629c7c3a307f9078e0f187af8f021eba891d12302f605bc763505da0ba06929c6c10502894e2e969812aa71304140d253879d120a6a9c2c1d302354e0e40284e6a70300ec3a2537f85520b64186537d99fe0c329bdc03b00f54de608b8164a6ef126c2b74af3867e0e72569cad31fa22bca194c2df06514dd610282a70ebd409e04a82d9054e409a9b9c609218907f607b81cd03f94dc638a858a83a3044c0e8413180a204c29b7c0f703f94db60b181610182007c047446b89be105c235536b88ea139a9acc63126b10df6034806b06f94d2686282828ee718ec3b952b982160582916c12321e5482e0aa819ea4134824346922ca413482c373512781ce449c03e516d80c20932890d2c7006e049c1b34da38d6a1aa42994b0da5622c32409c6bd224115e62bc81a520ba204a5f6c6f30c66368a40dc67f103616da1e0cbed077a2e9a106ca63041a4ae49048aa90c0a2a9c55187070dfe19341e083010642281c31e863315422a949a4916c87830fd41d5919710de0f043008aa0a413083431e9208a45f0f4c89a9236a413298c1069209154218e455386e3245d4ae6106863914c6083490492b8a6d344d46cf5349906249d41448a4ea5732a9c2fc922f0c7a2a82917caa90d821c1c37f90e110a63e4c9178a07064218d41fa92b9154948be55490e110aa1f1c360922f14423f6441286b5149e28e443381a3223d4826531821f0c7a2a849048aa30bf22aa43608f9d0b2218cc55252098e0e1bfc8358aa724124ce63028aa8a0d719346d790a1103e0eac41f906aa41336bc411885b21c144d61d59338a23f15c45494e83899e07249044e3983ce22d61e681b291630eac127838e904b0e8c67543c18c9a163c411882d0e7216dc422867f08de182453a420d94c6209442a885b10a6207c39c8f93041a17e438b8aa30c022a841e08605154e19348cb8daf0d020eac18083f5074a3a0a1e0c82510aa180455085f91546207c9a4420d949e08345508aa907820f4c2ff88b1154d0f061068aa10bfe2a9c1e088b18c9a17c455143c194c60834550882510aa1ed41de8a39116e288487585ff154e0ce45549003077e0f044298f9310b61ce445a88b1228638e433f933b246d38e63e3867f246e133c18482a7223e0e8482e8103034922de1d18595848633aa106ca6315521b0441288531f26216c39c8855103e22d44588e39154e0834503922f1442) (ReplayFast.packedGroup 6 0x72489454378d9252f2a14c2e7286d4fb626c9428895712ac9f6537f81c24dfaa42c4d32279520e34e94d8827b1c5c09e547b8de651eaa2dc06f2909325e2668c96a8871904a2d5423870a520a82dc1cd288502d682d80b4a73318e425f537b81ba4dea3b9c3270ee54e5601d939483fb062c0fe535b89c24d6a9b0c16d26c14d76039935ca25b1b8c896538d8c5e4e6279ec4d91e794bce1a692f2a5d318bc974525d89a24972909c6c524250a2e264828a9747007c5d14f198d7a3c62842c6f5210944b6360912c938b52bc4e252518e3a424a8d4c6392351478e47c84c2a2e3189431584e322e13fe602e8ff883c3037c0f05167837e4e328b2ce110b1534368479005284634328acc069038a437a3f7d1590fde3a428acc20310e6417c3a08045288239649ce883b85023cca3f7c20310e61e5c3f785cb07063d3c41d84bb1ebd20ee10188730f2e2014203883b24a23cca41dc5cb21921e5c3f7883b05023962894c2eb22510fae1f283eb0e111c2e35391588cc7072438586629efb3df48b28e689efb459c8f18f7c85230a447aa54d98d4a1acc3559476a9af18f421a84bea9ab1c642c154a38e2e528aa69c3ad1f89534609f817ca99f0ef48e054cd89163d6231bc6bb0c6d3b9633e8ee484d709ac10e4fc5867e3f126f9cdf30dcd532e32683d2a99309a41c654c78c9a1b2482254c58abe160a09ec6d50de104ee09e813b20a944be35d912ea543151c95054c38c763f3aa60c05b2159518e2ab8536a8bf068c6d053f3a1fa3caa8f1d45f1f01332e31f83a50642478a664c3a50e36518a663c43b00b6130a661cf271d260aa479a4cc19982330c32b8cc69983191c3268cc0998b33146658645199140869f98e4e889f037401d80790e8241f482b809100ce071c26c8e070a3a408400a814904a6113aa5fd12102523ffaa5ec5970cae173aa5dc1bd03761c4208dc11b0ae552e62d385ab054552de257856f09fe04b402f805720f152d62a689d4a96718ac31294b185f219da6b6c71d1ad94116822867e9037193440d54af8a92153429f89bea1b3025486c54ad80be10eaa55c3d11e8d52a676c8ebb02de3912a53c283294b0bec13654a3874652861b286a90de1467e8cf881ca93f193491b549d83da41c2a1dc6312875526e19f8d0ea7b7163c435886d103e20849ed5499899a13a21acc22706b14f4e113881f0f6a4f4c2dc50318b1a1a348188626a92f5144a4ac6b11ac93bb67768ffa988b1e44622507186560ff234bc58f0d9e1a5a02cc5a128a218f4a1d9079041e016415d9070a9271c5c1d183f6a5eb01d497a549180be474c21d40a181420aa47744e43807601140238e42a91f33c4231548d804200c40964cf7818633daa45c05f0825522602d8412a90f191c93a548581ee41eaa41c1d505f60f3a480c3ad077a303246ec8dd0512240224ec4d5093944c6a2084cd2261413604b904ca90302f406381faa8ff0984806547d851249128e8c11123a10046008838c8f9718543e5839aa8f718d48ed522b868a204c91554799aa2091ca2b4f95821a3e52a3bccf108cd51ce38c8d9c85db0bcc1768dd0a28318cc8a05201806a0a6c15082f91d0145162d7945086b3207c3da83590b7135ce31c8d729b3b1bcc6ce4ff5a3ea3fd48e64c938cd2324a6b0c3a7258e0daa64ac3a306d932261d1882500ba3ffa634c34502520da2623c3451ac1276636286c30d8e1b046448c69174a325462389d902aa155c7cb9200988f153436086c3192a17ec3609473191e1a34623842b228905f6375817d0ee22172a3ac345201951ce36086c30be232523efc7df0d0151c6320932ea8df0e9c11e8cea92130e8c1a2882512120fd2689c1ef1a2551b60918a28a8d7048c50f54698916177c6cb4c718a9a31c2a33c6ff0e0e0fd2638c54118e14c9e7628ead02d6395a4e4c9c913c538d699394671d3205e471a546782e605b471954658d4e1ad41c85463864e0fd2a30ce711ce61c2c732545f9cd211f4735545d8b4e1684305512381220b6415490249037163c40d4fd385c23f4a75cd1231d7140ce0d183990aea126c819545b8dea4cbe35e932ea8b3191433f506da0da0f52a2bc63f0b891cbe9d18867051e069639781a49f3f0ef419f813f0a8e3e7aa2ac867034615c2a29c289274548b62c891549f230cdc91688551f2151462578cdaa0e302bc0618fe30539384637f84be97cb1acc352838e934b133c0e487f293470bfc708499982ce04bc3f5477981d62f923a9c99913460ee41de89a4821304041ba82b48013133c07181a50ef241c40848753093a00240524ce381da338aa27c3a31ffd5136337867709c218aaa25cc4b1d5d51262e3844ca88f010423e915ca88b17647055443831a057aa20c47722b950fe11887890e9150f603a80d9005e11925f2c2df21650e0e266846f17c9085e10b838304d950ee2d085c49eff103c7bf54398bb619da9c9c623272550de1ba82548bcf187c34445e38bc6179c35b54358c66347aa19c74b100a2132a13c1bd284d50c60208bfea85f134417590b2a6d713349b5542d81ca05ec03d542b8046023a64bc46f192d43be1ba90ee9d133a2415154298a3a1132821c0e91afd09760ea81648027132c201849e802309d40d9400f838a01a41ba800f21661c8c802801304b9003e0078011208546b633e91aca5e3)))) (q (q (ReplayFast.packedGroup 6 0x43a41d5892b1fd64d32495c53f1a9d249e0388b7e924b4d5c763406582ce019488b911880cb059c03240cf8e324cba014c0cf0051248627886cf085640ea014c6050c0247c430488a300de24bc36680291256248449391cd10de1ce434083010bf24f6c492492780ea01cc321864d0c8e24948f08926925f182449751f18c1247c26d4c58f088616dc6d48844a65f18ec997525b8b1e496aa79d14129e31ac46ad48ef8d8a1b1c47754ef84e64f62a75c6250c560be49c34e8985ee3a2288ac1dd222a039c0c154e98eba42fa8cac09b232946ce37e8582865313441945151a2a23a3c0778e84a2a303840718f30a2031bf438283fc9f07134426e84d71f0539ee1538e7a9e7b031c1ea444d89b61132772c6df0a6a454435686b515f92e863628ba098e3132c273910101452bf68d98afc939331c44e44edb81263cf220ec09f083a52fa27fc6f50d6e13f627f84fd006d204e7728eda883b107440954c58c82131aa47c1cf03f5454e8a994110b8951ae3738855106237cc1538614a8d31b0c32291f91bea48446f9885b26ea1ce4077867e9beb1b0c6fa53f18b421eea07ec08903de03f2147c20705c20a3a9d6c3dd0f3146b62428d96a0c721243134d45a7e2393a682c3a720c532ae6538caa966f23ec817838e8fd3325c3f48d049283024c4a04b2b8a2e459a00bc0dd002d0c4e1898b3714b52c568058d4524892c0e58a854916052ca6037805127592c8627b853296332c645948b2b21422c828c0c08d0c153906a36897e8c3b1ac430e85749b8713448d64d118c12159a1e7c3cf1e8904666888119019a12ac9634d89807a03940ba8078998b09fc1b64cc1812a0b6485947ef9ed63bd47b18f570fde3c324a1ccc119891796a4285e507d9211e4a191969017130c72084be8a8315046e188471576202c55985411b121644560938d095e2a726c4c80b156610ac2cf8a8f09e20e9c5158a59067253a481d484790162acc2a0859f151e13c41d38a2b14b20ce4367858f0e6620743038d8914fd202e2ff85418b3e2a3ca74854115391eee11f94568a832b142a08a7f0b3e2a3c27883a71456296419c87bb156610ac81d87070b1a164456084af28a20af426147bb8f761634405946b1581202e383880a8f77167c5478ac50a8229fc27883a71456296419c8707108e20b43dd8ac10b42202e16394ec8f772b148d194688a83167c54784f1074e28ac52c833915522a74a748541156610d42f7948f29ae016455d88470936460456045418e020e9c2cf8a8f14b253a4a6284f114560ce45f889810a823f443d987bb0e66202c2c885111b0a2b02a74c6cb1591523e2f78abb086a165c5608059153949b614b85af24d951ae2c88597156651a62f88abaa86b12bca1a5421a91e17a29ddc34d0e554d4632191409b87181c53f42c7857a0b1c6e184bb19b54d2e0468559241543ce34790f2a4774bec5ec45e38e421e0c118459f8bc6167c54950fd81320b2a83fc2ff07a940b61d98feb87c243f48704b5d874a442c5ae45e38bc614ec5af4d7d8d661ac469dc15902392dfe00d802500de2dfa388c66d1a3d1c2ea3282fb0e15178e2f18710985301846144313966e0c4a5bfc13303391f5e3eb91668f5f03ac18687af03c92cdea788a6f077a28c2388c7010e22160a4b7c5d519cd1c462cf83a7143e0e9c2aa859f153a25d452689d928d640222cfc3a7074a53bc59b859f0e222d7c29d8a6f14da291c50c896f0672048c91d4b5f8e02160a388cb370bc71c042ab85828b3f2cdc5af85570a7636840d18513074e178c2cf8b7f02461c422cfc5e3166e2d7c2ab853b074e36840d1851316fe167c388ca2d142e22544488ffb07661c449f9885f0e7e13740ed81dd0fc2205416f91068b3f2cdc6d081a316be14ec2f18d1b0aa61c142cf902d14b5167e7fd923b1a76215434a8335066e29244038511145e10ac36f90850b3e29425bfc98312d234ec4b645e3a9de2cdc5af8557074e154c6d08d1b074a13dc5648b7f0dbe35f42f1907e97e34eec4c045e39a36178c68881d329912dfe09783d116ea26047538d1b1d7e539c0b58d072842393a5afc7010b062cda5a0cb3d10ce2cba59bc3a71442293c59b86df074a53bc36d8aab1552298c5518a3922fa4d2c55394e90a163f4259bc4f70ae213dc68d85390a66122c59b84f70ade346c29c85330e0a1bec5a04b5d9aae0b2a2f1c7050df6178a5a0c41709be346ca34885129ba0e3259bc4f71a3614cc29d81a329de0e9c5bf8b5d16be2cdc9a58b4096ff0e94a77853b17e22dfc5f98c1d17564d447f58f8e96ff293c69d934b16fd2fc629d84f729d62fc2579c3ad15e553aea758aa91a762aaaa78c3b3075a2912a75ca6d29d628c2a03d40714c553be3048b6d0dae17e483f4fe99a223fa40d654e189ee5382a76c4af098534ee69d94bca7e74fcc7fd534b8d9a1ba442a8da10f8e4d2aa75c6c70dd2215453787c728a95386a70856ea9d30ee436687010e0e1ecc3da8f930fb61c3c90f83de8bc7178c1c954e79d4e3b740b48ebea9cb09dc8c482caa9c7080c9ce9428a9c313dc6d08d1b0a61537e424826d05fa4d62388c3b30e2153760e98d10a9b72db483f54d99b42341c2c44b6d9a36368256ccad916d952f61d98d429d131aa435086af0d6a3a2208cc11903612e8636386c1174107860db81e0a253) (q (ReplayFast.packedGroup 6 0x5d477141fb818a03540fd4f1d9fce4b4a776cffb10be1f8442a87c707663bb478e9106a6c714fc9dc53578a9a14fc4e653539fce32c210dc21b0c514d3698b8392a68f06341c9532385ee52e298bc34502be042c1b35307881e48ca0b7cec502de395a97dc4bf2912130a61ac53f18694bc67fc91aa932314fc2a68990a58f14fca5a529f825e3aba944c1ef12a948ee96d948d02b23582915c431097d487e0f9832b0365268e36e826923e21af463489a2a3e30d3498b47dda1d61f7488351e1983e367c61051d1829a06728b5c345289e45ac0858392a347053401b5195a5e64bfa634c24118d145c647a8afca2d723c44125117a39a487c94e43f98e3a07c41fc44f989f22dfa838c1f320e140c6086812c9f434fec33f48ed94fe04e647681391f4240c2823c53b29a93e8629d8a750a9a3e8489b5031950228cc09c88ed1ff6215452483bd0e7e190c8c987c71402219c9d1828903460a1453d949714e53e860f8908c9b6707c40d9413991da04e45408a75120214ec52e8feb03b2423209cca3312022a04524813914b9318e27b94548af3126c6854139867e3e3c6d992c127e63e84631885509ba06f47cf81390f8e15e49864c63867e3e3c6d992c127e63e8442a885f09ba1f1c3f093a3261a441c16c8c628a6314dc298845f1b2d221e2a688869fa70a248cd4c6381d6218a62fc289290d313e94d82a7290d30f6190934923412f46142903097171c7482348ed94e623b46318c4f18be2e4c5eb86cd077a2f443e68b8a97a321c438791971b3e190c62a943518b52e2e1de86cd10ce4e8c0d182851b42525c61e8c5b09e2367c2c8949b10d523b6539911717a223b429d853f17163f4c8a78c3a9fa70ef4360916b0f9a21c438791971b3e190c7e9516b90ce068c6d08d6c971714ec8a78b8a97a314ec29f8bd1229f368468594e11a36105c29b48ed8a762f64626854d11da4e444e3511794922a045198a7d077a1cfc3218ffb10a63e4c36094cf1b3e3f4e53c943514f5203e1de833f0d824b047c7880f10aa214c42f8db3037a1f1c3df87e109ba4e8c1bc910701d63f4a476cb95181a14fc88b8c3f10aa36843e388eca2430c1c41a51198c8e21ea88bc6e721c21b1c5ca50fb860e4a72874c66b0cda0362480d0e912022de2878c03f0e8924068748901177d43a691d83ad25f62e52445c88b1a3d0cc6198868aa1970a2493a508b851234e283dc319064603627d7c0c31f5d40260e681629ff3031406a81f49f230ce48334ef191ea0e4a772c1970505390e0ea85389be31ac435a94209bbf52341b54611865618426b6ca7f0a7e29c2002c005232935860028ee489ff001427f44fd800a13f257ec00515f91076002841c9aa300147fc4d4f800a45c2694c005297d128e00284a2988b00146224c93800a35825e6c00528f12e2600291d08b5300142d44b7f800a432a4d1c0052455256e0028c9292af00149b14955800a268a49fc005171124ee0028d508c230014308492f800a4482493c005260d245e00292c691eb00145e648f1800a4a22477c00520f5233e0028dde91670014694431f800a0c7a125c0050495036600280d8806f001401b48ad906220a2454c6bd1ae5224e9d58a1a911723e42f4488385121f2a34bc7bd0d2d21fe2d3932290fb19048ed487b8e724ebc3404791998e12fa095ccc71fc5033641f9260817f12bc9c2857280eb00143c84073800a4a7a038c005046e4a242d684fe80df1c1ca0240298c6a1c22013c10b02bd0096978815e800b22a430480048037165c8d14005800a37c445985531151001600288cf00e201cc014888b0036009406688ad025601d488c83e9071a0cb449d802711e90016467807100e600a4445801b004a0334456812b00ea44641f4838d11de01bc71a9327017e0c8405783010ad2422c2368e75000a12443738e4310b61ce434084d117fe38ca03ac8cf019a22b443d9347122e00a40398071071a0eac445832d019a01d444186dd0bd2190c878487b90fe1b1443e891710f60cdc8459006804f3e444494005911600a419080050036009c12690fb22321aec1f848ad911600a41d188ad04fa0db200bc2e9002d22b6066911691130fa41c645478a8e5342066c8b3111600a4066802504fa22247ec81ad0d6a15c445648899de22222460c3a30e3a07c41fb488b916623c4467888b115122ee31e8d6c911700a41d1807500e601c403786030bf60a0c49388c1043e222c1b386b50d5214e448b86e510aa207c45d48f38c6635b2460c6bf21d223ca45dc8bb1b5e2302479c6c70d864d4a478c893119e22a4497807300e201bc478838d0506181c1d586030bf6087c904895712b6532c4aa48f180e601bc14186030bf6087c478921111e524be46786c70dce21543da8337229e0d52445c029004a006c38e8133025a0e8c8234889805201c403781f10331221e091900891072224443888b2382220a495c6392079249e014807100de07c42af819e922f153429f887e91db068c57948a38c8a498244dc4cd089121d601d8bfe80cb1b0c3228df2805300a4467806510ea22cc45188a900e601c4037855f033e076449388ed0a7e24ac7638f0d06ea226a476c8a90abe01bc038819f00ea23b48b58917127d23b60ec8065115211b445193c311d9249e0378071115222cc2af819f03b2249c4518073071a) (ReplayFast.packedGroup 6 0x438488c885a878317c42fb83c088331af4a45927d08250f061e08779128e10641d18825154e09f45c54419928e10643bc480f90aa1f1ca864779928e1b741a2826907262c6c4a383450dba09a41c7839303aa0f0435e906d0ef2057c8ca810b0b1a35a410f89d118fa489c55847798bf6203a32ec6e510be1f844298df9134610b4214833f06820d0c5e5890b0e524b048ec929d0cba52ec3bc49a38b2237e42828732928f0f0495786e30bf623b42a486e510aa1f1c1fc4881a74a2afa1fcca57157e29045079453158d0f062fd83c10dba0d14134839311024034634841907462094a278237214606240c383f90ff2107435e87f90826384413e938e87f31b8c49183f9249910661a286dd04d20e3c1c981d5083235a488581870505106636e8269068a0e3c20c892981923cf220cc3450dba09a41c7839303aa41b48f88c69134623c42d4841920fe17a2491c5490a7e30fa440c3c1068a1b74134838f072607541d585fb0d7a2bb45bb83a3104a322498b8ba311021cfc8ce864315f2251c64482690dba45ac2d4888588be17a2440c825043e0d1436e8269071e0e4c0ea83a3262e1b041d5853b1252248c2a7888524f22202494c825046e3224a278b891709248e494927912452e1636e826922d6117c83b4b7795da0d1436e8269071e0e4c0ea83ab0d7a41b4407802503a2057c358858d021635a4a57821f1ff6467442a881f0ae216e4645480f868a1b74134838f07260754836910b25de0f5440780c913952bb61a286dd04d20e4c5768b1b874620945d192da95f31bd479784f716fd2bb61a286dd04d20e3c1c981d520da1af488592ef07aa0324407821f139600942c694af21ca2ad24e5c3450dba09a41c986bd02b23e1c478480f9ad24cc414143c18bf6171c37188ed15f20f04576880e87f30fe461c480f9396152458d8a3f17422fd42158a55101e4ffa4e5c9cb15db548c570c71d13bf07c42c449cb97421524a4494b5274a2ee21e0caf90bf6171c4e583c0939f54443418a0c93971b8c47689cb13be2b841d1871d139e28fc545897d1f3e2952570cba113961b9442f87e116362b844e58bf508562e8489049df93962b0c5bb8ab4939f467489a929a9397150c2a789d5134e26744c289cb139e0cfc1de82890c8e16443e543c195f217ec37188ed0b8e490c5d086e510aa207c5c28aed07b60f045d49083174d0f061e08c6f17de3e7c4ef43c19f420f048ce4b8597421b9442a881f1946420c6564b7797421b945b8d52710a92bb65d086e510be1f8458d8ba91836203c97c8aec96373fec42a88310d824674323929b15b226f493a83091f360c1c144937495f3453c2fd86e311da171c2a48af907462c6c7fd8855103e20c45b88a3f13f628ec6278fb696e33fec42a87c70e3a0f6c5b88fa114aa318c54c4b71a45e191c5574b1b96362ee45d98b7715ca0a245d285791b252c6e36386e510aa207c3e38c1716362fdc65d8289067e323ca2f83a095c32dc45c28ae097eb3fec4298f930d822b648f0919d17e952d636386e510aa217ca9387e1164e4be46154af98dd6215440f8af91b42068ca9294b5147e420c51d54b58f8e219ca5a8a552a4f207c8415525903e522460bd08315852be637588550f8e28dc5269525101e2be47d08c16aa4b1b1ca4493a51585453e2e3914f2a474174a90ca93074640fca8484ab00e5453e2fd86e3152615b48a7551f8482017c1b6551d8dca21542c893e90a0a343aa8dc45f29ed2e165c29519860e441a97cc30707be4a7497c551787664672a8ac4ab15253e8636386e510b61ce442a88311f3616448ce864725364e841de8fa0a6d3191c41f886b26d21a02a88d29d0cfa4b029ffca6927d214fc52f476d8eda132c61651218dce217c3f088530f7e37e453493ff224229529ffd2c721f64ac2890c6c72a224ffc1d6933d22420f7a8f0cad923c1544e01b80d903d253f2039c91700e5417651c8a63149e1b1c1d6833f0dce215442987c70f7e3e2c579905d26795446a3c83ad14063f144b350d5850a43528fec55323f932f655a892f8c8e4b02039c92f006201ca65cc6ff0e020b32659ccb9196632f44aec657258125664ae8d4712b145fe8bf8a26aa1f28ec5578a09150e2994528853f28f154365208abf141e29ac49a8a56aa1707c44608c83990607540cf5509848204a464a55078a7e2a1a8fec4f723f9541638e81f10519274629f854d13a1540e29f8a34aa0307c40d054ff874a0c845c554fd8342042c0cf50b99d7e05cc727505da1720dec0df810520ba1e3a5b7c12f21223aba56bcad716dd518e3619462a9f715344f85489a9122eca4edc54d13b553e6a6e81d3026a0d9aa7bc6b50a5d53d60ea8536a9a307ac2c454cf818607da331c4dd0cc552fe02e80369bbf0d1c6ef4883867e220aa31c6c50d8e2e6a60fc597178b518c2054af995f2307ca298bc4a9734c941ec54b594ca203c5285489984232ec58d8bf728f30a249ff50298d8e0cdc81454638a0e45525fac80f17e951567fc8584a76b4b4c096509782aa518a30bc289276a425c30b542189fa15ba122c46b097d08e61228239006d4dde9bb91f2a2e310cc8b854059ff216221f8c3f10b114fce13280d8a7b707a40cc4cb18d761bcc2d08cb0a7733ae44eb53af88d6130298dc6df26354e460cd819d011246129c2ce591d5e))) (q (ReplayFast.packedGroup 6 0x1b94429880d10b620b42cb84472426110c5cb851f0cae196c2e8914b0412071c12a830f0f250eee112813b0782518c372885b105a215441881db02fe18fc2ff8c8f171a2e44032924506170c0414293e0844b04ec1e094630dca216c4168855103e076c371817f0ad20894519908329aa2e9a112d46302724e945d642218c760c9465d413b83b605fc0ee86eb10b61ce41dd85f10bfe518c2a3830b0b82088459c899f02764872110c6eb10b620b400d8bb715bd04ee27886eb10ba1dc4429880d10b620b442a88071672267c47b8bb515c6048c2cb84472426110c1108225222a144432d914b084a04ea2e0cb8d15b6228c5c845478be217fc11f86eb10b620b4a318c8f1ace2e321ddc6e302fe0eec5b8860a87771b8c2b485f728c60eea0edc17f03ba3e3c42d85470b820f0432c81db0f122a346458a888f133e3c429880d10b620b41b98a531f1e214c3df947929a626221b9c4f10d8e0dca3b4cbd517a519664a385c083b729f453c897103b629c22e0c54703ba3e3c42d8739105a1b1c371817f0ad217042f8812f1d5e39044cd88a319c6505a2e0c6e302fe15a436383ba8a8f17fc7c788530f7e1b1c0bf8139274a2ec21ddc12f16de3abc9d2820ba406286a0bfc1dd02fe082c1e094630dca216c39c86070776148651e89fb114629021ddc60704160f04a3186e510b605fc1d386410c0628f4520825114750c2e5ce8b9b11462b72105c17f146a05fc4b586c5142a221c517417f82fe25cc0bf81dd0416181c30183c11f1e216c39c830b15122a344518a0286170e9c3208a8d15122a1c128c64510f508b611687890fd9082e0bf8f8f10aa1ed493d8a1c82ff077410583c102fe181c3018f8f10b61ce4363897f12f625e44518df500ca3e6c4b382850602087c3b4417f8c0e077410583c108da180c0bf88c3155a13c47c788550d8e16449f4842d1a1e143c1a18341187d05fe36381dd1f1e0f0442d882d10aa20c46c981db12b232cc363813f1f1e214c40684f10a42452c26c885d0ee24fa4216850f02fd082e278820b0bf6180c1288993245a279a128c59722aa25a2117c9ed24962652105c60703ba17ec7c788550f6a49ec2368a29144a076e09f8f8f10a61efca69885d0ee2216c39c882d0d8e165c6c98447114637d4322806528b2173c185806b04a2170488481db0f3a151c0c08d35007a45720eed23f0dca215440f81dd04162de48418b810be22de45bd923f0dca216c4168b83003617fc5c3420b8dc648fc372885503ba15a440f822f0be204e41dd820b2106303a1ddd083136908be371923f0dca21540ee856910b61ce4416881f0776301c6089083181e1eac1a882430bfe304c1178ef4877748fc37281dd10a6203442d882d077626dc4d884f106e7165c5cb84430ba20dcc8a543bb83ba1b8c2b4820b8cb24db495041dd8bf607745bd84f108da48fc372885b0e7220b45c18597088e2e5c3038b871bea1914032945905b2082c2e780ef04aa4e0c3cb41dd8bf611b491f86e510b61ce441688551062181c0ee8c111826165c322907300ca51642e684cb07da03bc7d341dd8c0e48fc3018a670dca21540ee8a6b14ca1b9442d882d0b2e19142e7806b0e72516403280ef1bea111c42987bf1f3651a481383bb1f891eae4d99029169108be2cb8d931bea19140329459040a51ac077830d0f5608ba0eec597137226d427881dc8cb34a840b192b9039a4e120eed49b28d105fe09f854702fe076c0ee8d7e888f165c32c84470b99364e2cb865b269d30fe372885d0ee2214c406813f0a8e148c0bf81dd080230fa6b3cbaf17212e665cc93ab15b92ede372885b0e7249843238bb697ab2ba44518bd499c708fc5d74cbb859a0b54424934899472ac450793d31451323e5208a35003628f2645c739105a191400d926114052ec64bc8a8714ca534c5284baf8b2e37d43228065050a173c18082cb049e4d225d6cbb1175a2ebc00d8b98866318e419841398dc604e263ec6f5178131de38c868a8afb133c2be441f8d62107a037c6fb00dd318e076936a91e71bcc4794c4f8e2e243209dc069027504260358108856b01ac15a4c3f80ce3732615c06d20993086070912298370d1496d4c1785be370a5fbc4772261028618080a097eb03aca1245e7837a338a2bec1bd0af9003e173800e83c703ac0f140098386002220fc41f0bcd01be380806e97df4d5c63b4bcda0ca2f3200dc6cf0035109e21385930b6d2dc62fd83c1025e1b8c2b48eaf0be2424487c88ed16e21baa5e5ca19145224bc5164ba980ae131a58dc05f197d2bb695c81610692359a485c3211a0a08f458d8cbe910314fc2a689a687830f0457688811b4a341411e83210ed246247448283032206ca440caed0782341409483a70c823eb40398da50d521ad4a3785c71102117c8e1905c910317ec1e0946f0be21b8c09c8549078251bc57685f10dc604e46828129074e19047d680730956293451b8ba10bee369419a86e510b61ce44858285175222045584ba9847a1da41808d05025219046d286b30d5217c413b86810c8617a45e788f9097d242e37288550f8e4e8c7c5890a974b10c42634b858c8202ac8c14b77a73604b258dc05700a253941414aed928e0f02442c6db0d66221448b49478c8208f41d38d051b4a0d1c65f80ad05aa0b4c18c82a292173084a8e8c2a8ef3) (q (ReplayFast.packedGroup 6 0x139a116c0cf045a1b1c31d86e710be1f844298f9310aa04ec38c8639222e543c9f484230bea549409c40cf82421b1c31d86e710be1f8442a87c7074e033c123863f2762167452d892f14ad16762ff80cf824208b4363863b0dce215441880cf0b3a13c43b185911a8e526c52d892f0b81033e38c80cf265e29341e883ad1ba91676546892f152108b6090863b045a16745279479140d167631e86c70dce217c3f088550f8e0e9c12393b1149d08b636386e710a6167411685d1949e0cfc4d1459d874e190436386e710be1f8442a87c71542293c7cd859b843e4ec21ddcd47254a34e41729258845b2944a3c8b1082430eec090859b045a152429f8b50845b17bc116459b82421b1c37388550f6a142c7f843738c7a1c642fe911712450ac6301924c82430eec09085f1045b1b1c3738853101a216c4168603143a286c1b98a2482430eec32e863b0276059c2e8859b086a17c436386e710aa1ed47f890cf024208b415844358c7a157c2f7843529ae131c23590bf0931166e36386e710aa1ed47f890cf054a17c4090c12100921b1c37388530f7e0cdc1be85b30a0e45545cb859b0b3a230c2f142b18d8e1b9c429880d10b620b45468a7d06e62ae2116c6c70dce214c3df833706fa217c3f0885b0e7221543d182b107c64984183868301da192c324822d0e6d197651083bb0d8e1b9c42a87b51fe2214c2f88aa30b2e141c90745d18bfe0eee1dd85d10cba14fc5ab465d8d8e4aca2e8c5d12a0d19662a48c34877718ec32c83bb14461b1c37388550b224fa4282949b142d0eee1dd865d0ec732f4558465d8d8e1b9c42f87e110a63e4c38c8639222e2ad232cca2107762a820a0c3b702820dea281d0651a0a36947a581290a0518ee32c86030be21b1c3738853101a216c416863a8cb7164440f8d0f1f6e0cd493b465994ca164436386e710aa297c36384f12936291a2fad3990c72157c26390bf0be90c3e36386e7061e214a2fac4990bea11aa31dca5d14be0dcc53345038866245a09dc13b0c7625f209dc13b0c7625aa09dc13b0dc618ec2818603226d140e31d813b0d8e1b9c42a89790b2237e4281949b12d9174636386e710aa1ed42e88ff08c77153409d45d18a1a37e2067c6f5019d14862e88a38845b0edc8274221925a4e0c3b1417f8ada14ba09dc17f147e08b42f8817f02760884290422d82fe04ec110822d0782148631d86eb10b61ce4290463b82fe28c2116c6eb10aa285451d93d313f504ee2ff817f044218ec38c813b0dd6215440f8a3b146e4204a6c84232356007c8569280844305fc32c8221078204ec2cf823d045a18fc51e8a41162a47b4032422d82fe196411083c102760d4415285130dd6215442d881f105a1ce451e8a3b146e1b0c2cb90811f6e342c116849b231e2eea32cc2210c7605fc2e8c719288628da110c6eb10b620b40bf813b0ba2167c11f82210be2492451e8603175e29022e8c13b0b3e18ec0bf86eb10aa207c41885d10442196436d8a3b146e25ac3208b851a16368484e849b261234e459082850aa60b341698319218a00144cc46598dd621540bf8831027628f451b8d0b093641cc520463b82fe28e22e8c21f047e3edc51d457996e62ed45dd854787664792185c5fb0a3d0896323929b233a48e4741867e83bb0b7499d417f83ba0c2c112817f0d8e1b9442f87e110b61ce455f89cf158505fe11281dd061604ec0bf83c1047a167c36386e510be1f844298f9310aa1f1c55f864127622fe41bb8c00888f10045fb430b83ba089418586c70dca217c3f088531f261c6431c911715850c2e0ee8aa482ff1b1c0ee817f0dc908be78e812c844317dc110422594d20776363822f0782111c372885b0e7207742a38225125e2af44518a1283bb111c11783c103ba18fc2a38225125e2af458a830b00c9151e223822f078204ec5358a670af22982117c1dd0ba218ec22385f10d8e1b944298f9310b61ce442a87b5045e24bc55e8547114627e22bcc57922c118ee2e886c70dca216c41688550f6a077409d823f0be2167c110863b125e2af43018bae8c7739047f88a288ba31b1c37288550f6a28648d78ff08a8f0cdc7f8927b0a0e2e5c4f8422f8a8e3fc493d8507045d151e8bf91cd16c9147e3378f6a888f17fc0eec6c703ba147c372885b0e72111c2a383c114ca2ac450488a31559111e363851f0dca214c22383bb13460cfc5e583c1044a24bc52d44478a3e111a2e0c6c70cba300a28fc51f0a8e0f042e88a648a3f1b1c9d28607027107762e083c10a3e07742e8caad12ba2ad22e0c51f0a8f3e3c42a87b521223fc4511451f83ba3e3c42d813b0b3e1b1c9d2851f078204e4303864104a908b602686451bea51642e68205045a325a28fc3bb1f1e1b1c9d2885b0b3e286c3208607145221ec32285fb14490eee7c788530d8e0c3a0eeca650276167c36383bb0782111c192863b0c0e1b9442a885b103e3bbc84181dc888f29ac7d08a6e8443181c11043bb8d8e1b944298a19061f0cdc4d14255844a24bc6c6887a844b2b1c4ae8ab883bb4c4460641db8d5253dc2298916827704ec51f813b151604ec4be813b03b60f04a3186e514d2214c3df94d314a9076e09d8a3f02761bac0bfc8550f6a289c87b8ff0827707740bf81db02760f04a3186e510b61ce411283bb0bfe1704a3186e510b620b4647420989e2) (ReplayFast.packedGroup 6 0x13c4300813f0da63b1c6978ec90dda191432387ab196d08b611689d510c626741de89a6845b13c4116880f0da61fb2413d083103a209c5448a0328fa292a431c9cd130a26744d385970c8a220a407d083103a206464747ab8b2210ac760903b066a1062116c22d130e279c3d589aa8fdb1644215903b067e25b23d5c8ad28f91e8e546842d15da25fc520813f0bf22b1c3379061157118ee365920c8af318ec2bc8aa88cb719046814579938215941d187170de2528435486d506ce19bc2bc91251ed518ee56289c10aca0e8c38b86f129421aa436a83670cde15e47b585ed98a6318209ec13d0c7617b446087a30be20eac1d18a8f15922acc27886470d961c3c32d886a8f47250c3378def1176182a31dcac50bdb0e8c5c5871d1a321584a50827b2a1504f655483a30e2e17b47f694a3027a1aa433783670c76329c7b58e5d14ea1e7623f84791ea24a9c7ad47639ed639647998f0d1d220ba407393d519a117b638b83a30bda20943b1944e8bdb1c5c1d1879d0bda2a9c51c8a8515562a8463984f10cb64da23cec71707461af43378a7515462a145538ca71556165c36784f1088637bc9b48d0f1eb61bb419a94768f13191485d476980c22f3a3b1c193203d19ce899846f1ca1197606b90d28bdf15d454945d1944e17bc2e8464b86ca0d9c02e8fb088b7116c36d94f70a6a0d941b384fb178d17d617986728a3f250c28f45ef8c122b022e8ca690ba217bc560853b07461c5c7a98fed1ffa528c35483670c76542c624853d18dd17be56085ef0be918ee0c88f8c8bfb39642398f568beb0e8c7f686a906ce04a4a51871702ce52746d2827d04e609fc11b80af1e660fd47868e591d2226a49148f248bdf158455245e3885613c481d45d194d2142456045c180be52b4019812c8a13142455242479e96091c2d4cb1b06d916761d1890a8b37316462e457980ba04b401984671eae180413f843b1cd114262848abe8a432abc561906b156d14262fc866f22f210b45768a8b147e25f45618ab7027e193476444359d923b1433e8ebc885b0e8c412944f068a1b6460d810b195d10a62a4853f188630ec205c6df0aae055459043bb87761da4323926115de006c57543c79e3e3d0c30785db1e910eee5ec8be117fa006c6014373a42a1b9a1a1d39925e2440a122c08d04890d0640f8831210249a495242558d82191ca35422d93d2006c4f34209895623d209dc3c70b5224fa00cc019147e0064116813b146e342c24d8a450be21b0480a883123e628f209dc13b045a0d0c00c82550a0610d4a818a3514661b14104837284ab006411682552a061bac42d86030be220b46478a3284ab006411685eb17421b9c4298a35142a28bc51e84f104a908b600c822d0682291451b8d0b0936438442a883123e60dce1e08a3c8683006451d813b00320d0c1168a31174237e4373842310aa216c42987391f260dcc4fd83c1147a228c2bc93990bea0d0409c849b0a7646fca924373874e190429092b314824f9c522422d845a006451d422d827600641a1822d0aae53541b98a15275627ea1b9c6410b3e29043bc8a44845b0d0c00c813b06e608b442a885f103e1f848408423085628cc2af808d0932181c2fd846b22ca076451889fb07c6328a1b9c01906e61b1451a43738032190415285910dce37e47ce885510a6108c02687b51062143c21489a3142a22647e8833d24de0eea1b5c36506d21c1c3808129098e42b41464245893219042fd82448687006451c42558b2e4d12116c6e70d8a2e645994121877a465a00cc1210d8e0064373885f0fc2214c3df8f9310aa1f1c09d816714aa2b0c189833f15e63e2c79590110fea441c1bd82d901d61374431412194d20066363813b00320484373885310be3e4c3f0822d04aa155c1a1926314260f8c0ec85848687102c11686c7101e1b9a12ac22d0a120482116c0190276167c116836b003219042cf840b0d8e0484373885f0fc2214c7c988550f8e09549318a2d085a296a12aca290d8e1b9c42f87e110aa1f1c867821f2762295a116c0190816048409d83430d8e1b9c4298f930d7a19042cf837307a2155c42d859b062608b46fc89a3256602b42878335067e095475a8a4d024e2be21b9c59f06e50d0e20581210d8e1b9c4298f930686166e558926315690d0e36383428a13281c36386e710aa1f1c49a8a4e885b166c867440b8bfe102a169c09d01320b4a205c0190276033c36386e710a6174455043738d8e1b9c42f87e110aa1f1c40f8aa1149e166c7db436ba0ca0dac0948127179a10cc039436b848e19041b583730d66494a1b9c24720ca0dac64986b30491048609086c70dce214c7c98a6b14de0c4c6cf43439bf24acc287840b179508b66fc84232989048600c813b14c6033e2ab94d480331b1c09d86e30c761b9c42a885310be1f1c7c987e102420064067822d068610d42a48d6c868718f436383a7048e4ec429f8be106e60ee46cf8bde845b0064363822c86834a049cc85f5217e23e47be8138856342343fb9280845b14fc2848df9150d033e37182b10d8e4acc63540198d8e18ec37388550f8e033c00c950d125e296ca3c8a0f125e284a00cc5ff019e1b1c31d86e710be1f8442d873910aa20c43e38853045a1d8c9f48d4713464e94214842d067e0d0c1a0950d113a27f400c83e324c21a0c402864901da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32ba4d5cec51e8a0dd478549a9859e14e2460c56d197e008c23288c10a65267e4cf8538934740fc09e83a31fb20a0c35a86a9068e182ca52899d28ce06cc09480731b16103c7da87950a69267e0c4852e933b5294225826c932b0d1435e856d2475264e29b83670d6a1aa487345378f2a3ed429b4987aa3e4bd24bfc795265605724b3c5d50a51228e4b388a308e611f47ba49679ede397c23b8f6c925b152c89b490b8de6169c27ccf1b09f200da460c0d5059d22ee41283d8914739842378e62904f176c14147ed8af225fa11dc8f904751da64b38e448bdb09a4451459ba1fe436a225c92f0365069e2f6859a827b069c1d1844b06da1af47ec86b3027a1bcc354903f068e2ca4256876908961af47ec86b3027a1bcc35486b50f4718cca7547698746112c1b681a70d7a3f643598051027a1bcc35493b51f920d2435a832129fe06cc70a84b19aca2a4a225c27f034d07b604f84ad00e5079e21d84110985069e09e83a30d7a112c0f381a7027a0e8c0f68769104a377c2d484b12876182a3b4c13d048607b41d18bed0c15005e2e8876902e63b0c73b80171d911da67488f57002e3daa2e8cf0d02e63aea20ec43b0822099e3198e810b5a1d8c31541ed83ce069c09e83a303da3f641b682830d5232fc2ef85db00ae0974319887e84bb18d48d041ed834e17e409e85a70de61e8c2f88241046e08f40f6825d11d907b62d3843b082207b212ec23d046e069c2fc8569027a3df447c85a703db18cc66d87110535079e0d3813d07460cb4190827d104a377c2d48fd906da50ec3598f2d197e008c0f381ed0c16528c479856483db17e42b48f7d11d9079e47c92330c59069e1d181a7104a3f641a381e70e36242a0f3d509034e209481f8fd9122e0d1c09e83a304ba0a0c258892d03da079c13394df0c15099e133841d01b21974a3344b18e2e17e43f6425d827a54240d38fd90d660d241a383211e5a1da42e88825096223b4305825d1efa23e42ec862c84bb04f412e84b1834e12c4a514769a876249c63244b1834e32540c983212a123f641a38f2d104a40fc48b83490d661ad409e85f9292622ec74085d1084212c460c45d1924e336a0d3c13d07461af40d3844b8e36367220ed0e904ce347c25880d884bb23cc2b1423b9c1618b20d3c23d046e090ca84813d074609f40d3945d0c1608ec0f681e7207e01cc8748e8084771bcc1d181b307fa24b437f841d120618aa0d3c3a304fa2e2c139823d046e090ca848167027a1c5c2fc81a7104e52741fa81e7207e02bc039803304ba08ec46089870ed218cc9b28f95089615e4620444b9882174422589931c7639ac7188e4d1c6e39c407082db1db5264e23b8f5688973cec7378ecd1f023b5c7c282db08963b6a4c3c5ad130e23e470589030c59261e7be8a74847704f41d1950904fa069c1398827207e01cc2d68033047a1c5c1fa85f9171608dc0c983670d6a22ec48189870476336a4c3c13d0b5a108425a8a9292ff3d5c8b18e5892cf3c1c23b8f0a92bb5134313476385f20a6a314c6270c52027c03a41a787461c5c1fe413d874604f40d38763266e3f241b6490b865a17dc3f647f980be4ed20d3c1a7027a0e8c3b193dd1ab11d8e3b1813d0c0a18e409e81a7138a1fe481e4763834e04f43028568834f04f41d181a704fe0db40c88d58834f04f438d83a3278e4cdc19685f70c0a158c0f388c1034e2094227cfd9068e1fb20d3c13d07464f1c53a813d266e428ca84871b0746527411e80af1b1e3f741398605278e158c92681e70bee0cb40b3867b07b61d8c70582ff0ba20f641b781a71cb23b1c7ab844f1d211d8e196867b07b61d8a460cfff12cd22ee32e84688ba3391c78a84771e2d148661c8c7b0a7a316a284c521157d04f609e85d11fb21abc4bf8509117623045604509921604f4284490b8746174481f950900e6242c4ae497f827a2a924aec8c112b917461ed8351027a090c2e84967a65a06722e8c8c10ba125761a8813d07b617424acc033004604b247bccbf06d904f609e88f7074623041218d79197e017c31e8d8a85c739247238e371cca5184171492f8186034c0fb492d87462e2c0d98563190523de1d188f706da04a409e88c1207e01cc485c63d0866362a47bc243027a230637183c10c1522b61a2864a91470e8c1a286dd071e0f341a286dd26991e8e1d186bd0f4508ee4ab8411047610ea43dc2ff2971218e83a8fb6904f3ff41a286d9268d17b689285ec901f03940f247eda94e0fd22cec59d07461af4057812d197e0d240888fe704fa1adc3d5c0b507e91e7638e90708ce7191c8224291852219cc8a48e568c1f3d9c7ae860f1e4515e62bc8e5708ea394a2bcc47922bd095e101939d04ad08b66d883d9299e0ff209ec3a3027a15e438e822d0a7627146db94a315da1bc435486d5257a0d9c337805d025a00cc233827f0f3a314c7648f5b1cba14640b989be8f3b17f43ce8e5c8bfb191c32b853d18e908b61168a7f0af208b42b4871d0bfa147a3d1d44f18361b7496945fd874617c42fe83450dba24241e68269269917f65768ec70f5604fe521813f151d10b62fe8f4e845b17e411687a3085a2bb433791251d9225c4519813f14e108b611687a28f5725cc4b584f10da61fb44bc422d8bf219bc300842d15da0e8c2ce822d0f56209c54347ab8c021eac4078a3a8f57) (ReplayFast.packedGroup 6 0x7ac06c4183802e35d41d1822d183600ac00b879d0e3a060c1b0864b08a60f2c1e680d902224f9402e83ab0c12090c11b844f047a0a842cd821f0a76154c2f685091632250c337871d0b120fa46614509a25a115e54a8f9b0a11114e1fa826f071908b60c1827f0459113e4798016845b08b46ba8016845b005c0c182410e3a0e8c3ce824300ba17ec30485530dc223cc2ce4183802e1c7402e86bd1fb21abc35486b3276a021c0c183a319d601742fd844e8307005c6ba80170e3a060c1f48588830714ec1d18ceb002e40fc02e86bd1fb21acc35a86a90d5e4ed418d822d0072180c304811f0e3a0fdc6848571091640fc1d180170f3a0c6c38e83f703d6036426481d915da0c0402e846d0bf609dc479866f09ca126c229818312e9114e4a18a99089620c441f86811935112e9528cb50c25060e51b92a310ba26ac3b88bff030508b67ec86a90d6a0e8c3ce805d0aa614bc22b80d903d61612083c55303b5005e02e860700ba041c3048017289e08b4576844b075617ec4e4856704fe38d4344444b820e0e8c1b38349002e1ad413e81b31a0e447a116c05d0746005c11b823d04860904083944f06ce40fc48b834903b61aa4304853b08a61acc35a821f0896240c32e85fb183222dc31486ff1c8608b2225c6090a76087c22585fb116f2aa4924813c8897112c22985fb116d112e18d844a916f0a6c4ae86ff28ce0fdc1958fcd0eb214e224cc27f093122b669f8afc904b1bcc337827d0161084e2d68629042619da3cac4ad19b51a264f189e113ca47044ee42e38a9a279209ecaa11f362a92083c017048204b49cd8a92802f0e8c1b6801700ba021c65f401780ba181c02e8fd9104a0d1c00b82830bf6267200bcfd906420174304882507460db4670813d0f2a1a24456801708d6121c260401780ba3f64304813d07460db4412831b1f9a1a247d186b306420d1c14d8795116e22b445d826d07d2272419083a306da33847ec834706360a6c02e882508da0f6c4928107002e25aa083ce7328c20b8c0838bb89177344402e48ad8d521ad445446898bf601722f7d4b7152504f619083a306da33847ec834706360a6c02e88250bf609dc4568aed027a008c2b38eb91392159c35a88bb12d62494a6e865d0d1217ba45dc6b312ba1bfc1fb865d116f3e8c6e848ad9fb21aa435a83a306da209402e813d2a3e24cc1fb8be3115314cc2458538827b0e8c47b405d80ba04f222fce01011e01441b6405d8d5e1bdc02e83a31fb20d9c13d8fc9271d04f602e813d04fe209209ec13d266e01741d18fc9198904f622f805d027a0e8c35e903f2026090c6bc824b0d521acc7e488a9032a061c29a89870b8a1bfc9e648a980a24ed222fc05d04fe017409e83a30d7a0db47ec80510d521acc22f8f532769117e81f8fd900ba0e8c1b68051122e3f2409e82790502182c44281b308be0bfc1ec80c129ea0654047487b8c6625723d5c1a719862802230cd451d7d01761d1805d0d5e0d9411e84608a6f1e5429c4461874614dc38e805d0d5e0d941b3859b0f5601741d186af2575017602e88b700ba04f436f83450a6e118443d839307462e2c35e8269183623cc9a9487b87462e2c4564461827a017436f85370e3a11841f4890888c3017429b813d08c2155c90544618dbe0d1441283a30c9609bc1c9405d874614dc45484610a6e1c7409e83a3207e22ec5c583fd03d625fc02e83670d6a1aa41a48539027a45e412188f108be182a02ec537117640fc230805d07462e2c38e83fd03d625fc09e9179048608dc5c4860b0db621ea45dc27d08c314dc09e88bb0642118245dd03f1fb21aa435a83a306da1c741fe844f0f2a21ee27c853888c314dc09e831b08c20fa443d8557033e054c45d487b8a6e11841d1836d19c23f6435986a90d7a23cc9da87f9004604f41d194f91b42197488184c088c30c6c1d1836d19c23f6429b879d207e1aa435a871d027a0fdc3ca81eb0a7203642308d9710f514de3988536933f1be488d84c6932b0d144da4537827a14dc36b899529b62a4a4cac5f90a6d218e64c890a8a6f218c29b813d0dbe0d14644944f104a0e8c35e8595046e104c4ca9353183651d40aa826f133e026404f84c0933f1b7c2098afd171247ac70885331f6a0ff24cac13d0dbe0d141d185950d7a3224209944f0c661c243198e1117ba365c0f68994925718cc5ee807490c714dc412813d0746272c134802b28ea306a29bc92b10c614dc4cf8d790c15267e4d182430c1514de81f8537027a0e8c22f899f06da0d9c1a488f0933f04f429b886309f31af44c9805d06c208dc2ea84f89327177c14148638a6e0e8c81f886306da0d9c87f8349130e130420b88f090c714dc81f88631b2e0c8467089930486090439384c09327365c1d18fd910f7261c260486387460c6c1908ce1257604f429b845f0db60e8c35e86b50d66261c48b9387098254242b685d929c2376a29bc863027a0e8c99b853706ce1ad4354899302fd113e1d1844e90c740fc431887b2026182a43dc13d0d521ad40bf95090746545403948638bee04f41d1899f046e09044db83670d66245c09e823d2402087c2f886db04fa53bc321886319b621ec33a94671015218e25585f1093612b41e08c8d10c62a624dbc6db0d7a0d845c48b7f024e05fa4cfc13d0db60e8c1b68fd90d6a267c0bf49b58c96)) (q (ReplayFast.packedGroup 6 0x169c0bf823705d916a609f836506db2a4c255900f00e50d961208e1682ff1bcc1b6836502521ad435486b302fd00be01784b528410bb63198cdb0ec61892125c8e70512243a0edd43b0c62249ca75417f8d7a07b43d1413f82fe1824176824b027e005c1e886bd03b600646028dd51ae5076e125813f0d7a51ca09fc017049605fc2d48243048204fc0ed85d59302087c00c8ba108b725e44ba8d851bf5076e3a9821f0aa6076c22d836112ea13dc6ad801886c327d44f7939713d504fe2d48243002e0f442ea83130bfa0d8400c813f1d7d0d8612185fd049609fc35e8361130d17f65d1816086c30d842c085fc916f13f46ad45d58b52090c120821f002e0f44125817f0aa6076c22d85d504fe17f243cc6ff0b0517f685c8f468bab2b64602921115ad16a62d48975002e1d4c0bf8ddf06da0f442fd94b7003227cc150866f135a27d44c68db513ed16a600b817f1bbe23dc043879d06da015c2d483d10496175495c85fd20411e7667b8fa9050617ec13645fd980a00642f7c633098d175647b80871bbe0db400b85531176116c75c8cf71f524f22125c24b0c1205fa29bd0dd13b5092e0bf8607049514be4e48f4686c34084325836125b1117e49292df1461076e3258f891746076c0b0424b802e1c7c35e824b155110b600c8aa8878f034c06084528497261c00c417f82fe117c041827f11ed091e0d38f4882ff005c0bf801d005602f406381f5025a17ba0bfc01702fe092c1e3823d048e242447683d1062624b47a343c7849605fc1e383670d5210b438a86f0885b0f1c1b683670482245c357824b02fe1af46b9801704860f442978e350ea610b44e28f468a5f0d240b0842d8f3a182a1e3c24b002e0f444ac83c70c02090c1b285a90bfe1ad435485f1287622ec45b80190cde14bc6028943138a3dea1e3c959291a005c12583d102fe52b41e391790e2a17e430289090de2119c47886a526e23fe467b829b0cee4e6c6e8842d29564af44e18a730bfa3dcc23f8e66885b1d4c480854b08590f1e00b88ed12b2092c7be83c71ff245d400b8ff907a21fdc4cf8cf70d7a182c7d485d50bba21e412093b4878f092c2c2817e8497092c176cd05047a16a46d286af28e232fc02b89328497005c176824b06ce1ad41a48d070ae20f1c1e8831308c225d220ec29114e50f1e0e6897e84970bb412586010b82523400b8cf702fe16042fc826d0c023fe41e887f7133e1af46b9898709823ea48f5828304821bb49da424b802e0bb47fc8569078e090c1258365197e1aa401185f108ca14da1e3c17f05da34242b48da10fee160400b83d10d7a23b44c38019180a17042608fdb11450bb60bf83c706da0d9c11b8241069200dc176917902c21fac255897485db0f1c1b3834906da08dc12080370d661aa4357824302fe005c35e856911da2674295815d05da10746b9932529dd26761b386a90d6a1fac4ba8d0b082e14e2176c52b05d90f1e0bf83c70e2a16224c3c6f317810f1e00b83d1078e090c2d485ff0be250ec4a3c66f09f3006460289431e910f1e2e0801711da15a41e8817f078e13e400c8c052042260227cc6f30c660a4426384bf19c213e46cb43c7a91a005c1e893090c960b3c0858b6d0d660d848d580d3018203542cd812d0536114c1418023089e006470f8c05078e2a62484c715294123067bc8e6508ee3dda43cc8ed0506182c2ef829082ff005c0fc817f017a117c9fc85ef9f121fac43c417f8bde05fc4a3479d8d52546a2f7c17f0bde1e741b6836704fe1ad400b897703f23ae4984911e8f3b1e7400b80191182181462583d11e8e2dd455548c1802e0f4400c81f90d7a22ec75c875315521f0c30085f914ea19bc4608241025a3f9c96986d713823dec5558aa50c8e2782460c3650b5232fc01188b71ef922eea4680170c964ae416786a906c253dc06088ba8bdf17bc1b6836704820d2411b844b152517be2f7879d80a209fc65f45ef82fe1e7412086bd002e15b4300812d0aca1b5c2f793b50bf23f9a3cec56d14ea16a465f80570bf21e7245dc0d30b36264c22945ef87a20c4c3e1417f82fe17bc68248b79b46119a3cec4c11b2e0a42258c6050ad905fe0bf824103060d9c0968111021a12c20c1c9172402060a344c465216e365c06b821a8bdb249496f8b788b3b18bc97486248b37034c060833285db0f4418988a282ff1bcc00b81f90d7a0db41b286b50d521acc1a383d1197e16a4028943b05da18bca75860511da15b4625817f257223e475c87531ee2142673284731eed05fe3028cbf00a205fc46089931e5a414222bc0d301820a6c8288dd104da33a414142ed86da32fc028801703f20bb495c85651d7252dc4eb42ed86da32fc0288023002e0d941a386b30d521ad408782ed01860304062829b02ba14cc6e8856d0bf219da229c33327910bb6227815d0a6615b417680d70666412a176c0d90a720bb44c98464889f034c06a829b06663744a1c8282847711a4982823a83071acc3ca8916802f005c0c1950500b9112e255900f006d08b63268ca48307548400b41078536257200bc05d0c0e0e8c00b879d0e3a01740c18d791a0a513c1b68367207e087c1208107122e1824057844f0bf610c425584c10936105c2528499045a14ec1d5845312862a64225882f10de327c5cf870e88a72e8422b422d8f3a1c741fa83f70636) (q (ReplayFast.packedGroup 6 0x1aa435983470de2158448483d10692058447b49098e22041a29ec2630bb645e42298601002e52b44ac84ab0ac20c4c1e88f470a7a2a0a0c1c601074e060a47bc3c708c23fa42b8897491833db472f84791ee116a62d490630505114e13185db00c6005c08c83a70e0e48942294863884200da229d17906260f4422946218c4e23ec47b828284bf187c12f85a88bb7018c00b83d103b6251a22ecfc9042b1c042c441db82320e9c37d87070d7a11742d0821506d21ad435483470692076a10ac45d00c6098c08c83a70e02005c10a8d5d18ca0bcc11e88fb0af20a0a10ac11906be11740318263074e1c043838017042a15e67e48588842b16842bc825f0c4e085414c82831f52162212fd35b289a097c10e45798b42537c310810688bb018c305418388a252b2031c5f900c617c44764063802e018c00c85f90306090c120845d0bb610ea22ec1830232098c3808707098e2f242c44183802e098c2fc811900c6006438087070be2060c2bc845d295a176e2558a9c8af3104425d94ad08760da400f86b50b12341c2b88c9b15322acc6ca8c9e8a6f14dc47c8569138a230229bc41129b2475c81a445d86d21ad42b78a9c8307060c693811883df1c1c1d39224830704641d38183217e218a0c1c11904c617e400b8063003230141e8870103060da41a488a31fb6536447c418382321c1c00b85f900c6006460283d1074e228c47b899280c717e400b811907a20e9c38386bd1932169c2f888ed00c608dc120835d08ba242c47c8313084210ec09f40a988fe11c473040638be2005c08c82630bf2169c3838c99074e1bec38086bd01520da435a86a9068e0d24a7581830952018c042858903d207bc87480d90af221fa031c5a700c623ec2ed862680c70c4c2d383d100c612ec02a82830b3640e47d4815d0a6d018e47683130b4e32641e8922500c502a62f881190b4e1c1c1d38421295a169c912890911f623dc054471199ee162222ec5a70e2238243154263802e0f4413182430482117449285f90cde0c4c550892d152608b4255843b1ee524b62158a74848f19bc123492588ba005c21645ed9a3615c222ec11904c60d741208243046e0e9c37d80170d7a11742f68827882610ec35284208bdb29d4189870704760f4409f44a5a0f22a4a22ec237074e169c49a82ec84771a2422e85ad0475098e13185ed002e12922f6c0170032113e2fc8aa884c704641d3870704c60da435e86a90d6a1acc37d893529d502a6413862680c712a403180a9089e228c06c8579a072264a131c01704c615e4252c31307a219bc25245798af2098c08c870717ba005c1e883a7125a049c0948075124a24cc85f8cef1f92065443192a7084200dca5685b30c020a049268313133a17b2499c11904c6005c38383a70af224b40948127124a2f7403a82830b3640e40b2810711ee3eac0cf8035210e52b2496c1f9257215944ac948d296e275c75c8051011e489406194ad0b42041a2bcc26302320d7c1d386fb0e02005c35e85790c021b5c7e0948b0e0e489498e948d125a0f1c4d4492d8e0e2f745c4805710c515e600b842d14ea04643838bdd074e098c22e892d287610e42198017062624cc09380370b660f444c6899d160615e43e1d0bf0f8526761008ef9118242fc1408e950f0e3cda4c6c11904c61c1c1d3892d287610e400b8933024e2f7421980370b4206544bfc61b296624d62578a92924b212449249338b420f440fc856d18965234096810729be042c81c845e925b098c30549258e0e24ac31482fd12b9098e00b85f904c60f44926856306263d1a431c707098d098e00b81190bf21c1c1af83d1074e1bec189826308591f9e670828284c71b6c35e85f1291623b43f388bb0252218c131890991ee489414148f799c2131a45dcc4b1e8d1f9e2d386db0be2522c2b68529032a228a229c8a308d2119c06b80c5006a114a3e1c2810fcd1e8e8f387a31ede11d47b647a388e211ec7ba4795811e03e43f3421380ea084c04e862883b717c4a1d94df03b6041c02a8621a0720a0a22ecd970d12106c22e94b28c37035c062895d0666085414145fd8c0e15a21b0c361134227dc1dc89ba8b530bcc11e845305fa0a0a29bce4f1dba3afc9c08e8a8a07035c8ee44a59e9208b66558ca7045a32b222ac243287511462d68421a4021e521fccbf3183a0eb45d54365a966035c08342f38186031433b42138cde01d4310861b0192084a133c5ad0b3908f6179833283af14dc9de413f84fe228a08cc13f07f2140c09f83f9047a0d9408c836d0ac2242208cc13f06ca099c09f836507f208f42d48da50d5e51c49fb80730d7a35cc32084210c1604fc1fc823d0b523694357947106ca4fdc0398e8102322e14874801707a23414a0481e90312075a210c4310d661ad40f6842108a21154a5943f987f218141fc85a9002e0f4409f83650d7a408c6b9817f0c7201cc37a8081003212946918c05217e1f0a1fcc13f002e0d940bf801907f218043b143f9827e16a40bf8365002e17f413391790e2a158448486090de2087c35f83bb152a12ac92f807287770c4c3d18fb7103a207c7c987c5103220fc9f583f924f20eec522893514251e8e5618abf21422ada133c01700321d8a0bfc36503da41040bf8073046e099a2fec5f9002e04fc2fe801906ca1d8e54e84ab11a601ca2fec36503da) (ReplayFast.packedGroup 6 0xda435a86a90d660d1c1a48421280253ac01b84a9010a115c25182831092444c13640a980c617fc00b842d023204d405483a7217e04a41af86fb0d7a209c25240a980c617fc123801702320e9c0318313026a04a4093835f07a21bec38386bd11da10b412f882701524c840ed856284bf365c344803504cd076e03a8529114504d6031860700c6181403185ff03b604641d38707026a42fc0b0c05503cd04d603181610bfe04d4811801702320e9c12388ed04be076c1e887010e0e46ac67b8ff92982130c208843b0042007c120826d06d20a0c35a86a90d66128c22b8536826b005c12380630bfe23b412f813483b7018c30380630bfe181400b8119074e091c03181db11da097c1e88263a732365c451425f95b210ac12f416180c6181c0b080630bfe170212fcad7180a1d4c56c91392492153c911416180c6181c031860502c204643808579002e0464031824707a20c4c2ff88ed0e0e4c7445141618232018c2ff8247002e0e9c383860712b20f442588605062623b40b086890f45091e2fb806283df015404741dba17e4a020b0c019180a04d61e884b11175018e08c806302c204d42af8b5e826b04640318161011a076c00b8135074e1c1c304842d03de0d8c11b824106c2091c0ce8d1b022e447a123c063092204d20f7c01702320e9c0ed806302c20234304842d026a1c1c0f7805f024e098c11d897e83af157c38093b682c3018c00b83d10c12076c4a3801702321c04031813503ae091c304860304be0d8c18981610b050d864ab823b06c9097e03181db002e0464380813503ae091c1d381ef291a12443ce858a848f124c2c141d780c6182400b842d03b6005c03183d10c060c4c12f824703de087c1b583612492075c7a3436b9e8e153455441ef826a018c24a81ee848f097c031860303b604d424982470acd097ea5b89d700c604d402f812d0216005c18981f907a21254810413580c618240ed81350cde005c1e884f8826b046438383a7244a0464031870706d60d8c09a825f0abe0f1c6b8425f802e0464031860306d60d8c09a825f0232018c09a836b0e021c1c2638bc9253105862a9816107750dae0ed813500c60464380836b03de116e24b858286d7046438383a7244a04641af813500c60e9c380801706d652343ce858884bf0c4c12f83bb87a211842ea425f8e0205860b181cd0b1104d600b83d103b6251c031801707a204d412f83bb011a07e413f836908b60d2413c82811392058422f445b80c60da4354848f29ed0eee12f811903b604d400b806307a21bec35e81ef06ba0c4c1dd86e10a5e35c40fd926509310eee0ed813503de090411b825f00c604641d38707002e0eec6b8819d29023ebc0a78075020d0eee00b825f03f20eec75c897687774c24a0f425f80c6046438381db026a0e9c37d825f0ace02340f7823706ba0eec0cc83c79792131a1ddc6e10d7a0eec35885ed15250eee08386b701a64de212fc06302321c1c30181db026a0e9c9128247802e018c2ac831307a207bc10f824708c22db4549424786c2492422d41ef82320e9c38380170b5104d600b806307a2091c18981ef026a0234297413583b607bc370824702320d8c1af83a70df61c1c00b86bd077607e4a4692b90a7a0f1c75c89d70d6204d42b841ef823207bc00b8119074e1c1c0ed824706c6097c01081290a7a0f1c35886a5059e14ca12fc24702320d8c1af81db0e0e0e9c00b85db024e098c2d7825e8bb75234096853d021604443528532848f04641b1835f03b6005c0318707074e1bec35e82470ace1b8404683bb824e04a413180350b5e186c35b94b3095e3efa131c2130a79091e2ac948d04c604b4043853d078e1ac4167824684c71564a46810b02224894123c53d09161bba11dc5af0425076e2fd8063802e04641e8826300c608ec48083bb03b6060c12344538ac217020c1c601074e1bec38086bd0306114c37886a90bb5114e0c18601074e1bec00b86bd0ac2114c2edc3690482209a229c3a70e021c1c35983471211076e00b81190476240403183a711da090c0ed801918b6069c62a8b0917262f5c2cb88828777005c08c823b1202018c13183d1074e1c0438383bb08a60d8c11b82410bb61bc435286210cde069c7b98eb70a1a3dea310c107018602bc83c8a728bb745e42b0827f12e224041e884612612058408b857114e5114e11d80171202018c1e88247047604641d383bb002e240403183d10e02114c37886a906d228043e187010de21a9435487070a7a097e30d94b304be1882229c263077645e400b81190476240403183d1074e1c1c2b0845326da176c1b486b3068e041c67b94e712e1176e85f8a0100a21e52229c2630776158411d806302320e9c383801708a616a61b486b3068e14f608390390b51114ea5b8a728777005c11d88ed048650ec00c8a7e8477018c131801702320e9c37d86bd08a6087c121824106ba08ec30591790a7a104c21d86bf09560eec54a453d8232098c5af80170232018c229824304c6182c8bc831307a21c042b0813f0a13501423440a9918202a4284423b802e04641e884530e0e0e9c11b806304761af437d824304820d744138313027d114e08c83a70e0e114c29e8369068e0d242ed90bf00aa23de49384c28bb7046400b83a700c6176c300826322f214f41b486b506261af438387010df6)))) (q (q (ReplayFast.packedGroup 6 0x26c2294c6e30bf9099e1a2839320b2099a25ac70104ee1a2a251c06319d635a41a2802f0c5e005c35e8c69024e08b422b8075078e1084130821d0946471c69386070875128e380862f0de61a2c6708607104e4a0222bc09f017a202a1e3c07510c50f0663486f3068a005c35e8c4728ea24a4130807515f90dae47d89031e5a115c1c6422d845a01d427f86a70ade12d4259803704c2087414c8361071a33bc0a884a305050d868ea8570845b0daca00402f845a018c1a280170d7a00bc36e8269240a0f041c781d50de6169c35b8361232a14b42f4866d07a90d8600b83c10de609a436e86bd0b4e4bcc1a2838f240a075429d86e3201a24a413388f10bf633c492685e90cd64a242c24267868a0e3c00b8d692216117a0c2d0a1116236b2017c02f002e018c116818504ce0d1435e8361046e0f1c24cc4ab0b6242121b0c01700c608b40c28267005e14ec1a286bd1ad233aca4689590e0216c48428583152506160318c69005e19bc116853b068a005c35e81850dbe311ca3a81550a5224a49778cf304c2358401b80b119e106160c28361017a027c1168a930a7621e44054361802e018c116802f030a2a54549912d0a760d8410f8499212a30e4491842924f20ecc526449998d2344c29b80af08624ebc24c4537846e31a4039803706c605348374361802e018c0178185152631a437183451ad233ac04d8127006e0d8430544298a7e152461d43618e0e344c0578ba4830b018c00b818506c2027c494856f04e6309a1b0c02f030a08dc0318361225a31a411684fd085212ac4784429843e005c29d8345024e0534395906f033a4e4432c8c39124609c41c683ab24f210a20c2c06306c200bc63480170dc608b429d83451ad233ac0938701013614dc494931f127251940c2858a8137098404d85478b364c2c8858be5043914de25580368a530d14093852906d100be29b86bd002e018c116802f04ce0d143798547046e090445686b10a76506c8158633047614f46be4547802e018c116802f04ce14ec6b4853d03b604b229ec111263514de031802f07f1099e37192c71102305458689d117de4b243268266805f14dc017836302fd14de017823700c631a4116853b1ffe1c1c29b823b1a7e1084478402f805e018c63486e3002e35a467581270e0e08ec297810704c22a4c0eb860a8a5f099481c809ba3020a0a017c06318d208b429d852f046e14f41b18127005e026c04e809f0192032c69f861d193a18a2017cc69005e34a229ec23718d23ffc3838537047634fc11b84fd250e23c229bc14d0a5206743528271020e0e3417f82f70c4d14be031801718d20d1435e8d6919d6049c383823b1a7e13fc3538d5a83af02340eb92aa89ff13fc13092e5043914a60a691f104e2067222fc39308af33bc141422d80c60d1400b822d0dba09a490283c1071e07542d3892925de355c8748dd087f30d14a5b84af06d208dca7882ec845b005c11683c7949a29845028a9b153e0ecc3609254845b08b436186c1157908b600b86e5045a117c55e8a6710a63e4c1fc88531f26216c39c8457078d117e116801700c61b9422f8855103e36bc89c821f084633ac383852914d6129453445298dca117c42a881f2272108c4298f9307f2214c7c9885b0e72129456192c9078d08b600b8063045a1b9422f8855103e0d14a5b84af06d2087c11b85b90b1a0bb222fc8531f262ac422f8a64894b49bc8b0445f956a294422bd51725920ecc55b842d848e1cfa1e3c9fd148e296c52983bb8c9a49821b6caa71546293c53192c9155508b60318345002e1af411686dd04d2485c90283c1201a075437985a70d6e24a497783d521d2035c2fd8df0845b005c375885f0fc208b418eca61140a2a6c18e8a9e845b08b400b86eb07762ac4532836d156a2944a8b8aae86db12ac319817f095e1c041b643bb802e018c1168361225a1bac4298f9307760f1c53583f9958e2afc52b854715710f1e3758855103e0fe45378a69078e27fa1fcc6eb10b61ce442a881f07f210b45069517142510b692a926107661e2456143f994aa27f452d83c78b2209547db43bb8956005c319817f095e1c041dd8a6b158e295c1d9826287770db4533926719b10db64298f9306da27f450992c914150db642f87e107c607641468790845b08b45504361802e311ca3a826523aa3682116c0630dd62154634836106da08b4552870706810dae358931e86cb08dc63488b686c32a845518d8519b10d7e57983491f150d761fc8b6b17850d2614281a3292d0d1e9738c76863b0c1c8838a4c84db4fec34042679fc24982131c3d3048f190ca7941db80be015c2f741359b2e2fac312411981ae09b2054d4b71539018e054860700c502a603185ff026a04641d38707015242fc0428089027f131ca06880a8153018c09a8605048e04fc370801702320e9c18988ed07a21c0438381db04c602a434592e7101647a4208867908760bf4120831c81530464031813501521814123813f0dc2005c1e888ed0626098c13381db00321c0413e83690d6a0d242c48d070ae22a720edc3a70df61c1c35e825f1146099c0ed824106ba209a133c6fb0d7a0d7ca45413f80c604d406780a98152181403140a9802e10b400b8119074e018c05485ff062623b409a83d10df61c1c35e85f704be076c120835d104e04fa0edc0170d7a) (q (ReplayFast.packedGroup 6 0x35a413988f107260e3c0ab831d07a901ce13991f111e100be00b86bd00c651bc1a280730c7200bc04d85ff015208dc120812906ce04f4a3a8c47016a099480e83d4827b018c1a283670dbe09cc1a341298c721bec1e340a980c61b7c35e8d6919d6099c37d8261027a084c117409b80c600bc36f80730de60f041b48579096900be09f809b00e600bc0f68aa900c651bc30381d7025202a20f6c5ff00e504fe04d807300c651bc0178d690bfe090455480a98c7204fa04dc07300c651bc01786bd0de6026c05483631ae607b4a5b8c868153026c039801700c60d1401786bd0152049c094822d153902a604d802f0151075e2b485c10561026e039863900c651bc01780171ad208dc120860708ae026c13984a2813715a4a6a88b7190d01ce0318345005e1af4039809b03ae08dc12184991539075e04d80630dbe099c132802f068a005c0ac8a9c827b0d0c031409b805e04f404d824106c62a743b18b76813704f4039866f00c60d14a37802f002e33ac38381d708be12ac11d81270252026c01b82a11252239c4b2890f1232258c49e896084772ddc109c05f1751075e031813d005e01cca378345002e180c22f84ab03ae049c094821311a600da109c2610b4a151c10e8283205e0e2a0ebc9c50ad2147a09ec073002e018ca37802f1ad2087c12184b080e3018c36f86330de60d1435e8d6900e208dc12088ad0d62084c6be8501205501ce319801700c651bc0178365027a02a40938129047634fc137842100e623c4297860b03ae2aa209ec3650c661bcc031834528de00bc35e824308aa16849f18433027a1a9c6ad8a9c86cb018ca378d69046e117c1fc84af05da1ac498f83648a03055ca078390830f104c0c38037214a4bea0c3c261030e08721e3d35308ae0f1a262d0a5098913fe26194c10b110f1e3838afd006e0f1c8f58415097d12c652c8a6d15662b1450887a71581117e0178a9c86d3090c35e84550b424f8c2198439276a0da431e86b3122e10e42e2445d8db209cc97f43618dea15bc8f586b682b313dc1b08b6d1af501c60318f2f1ad2090411b86df068a005c35e853700e209940ac85291af50e2e677838c86db1c04675434780c60d14133839306c6192a1a1c1270b390a6636c8601068a1af4a4689591f7e16c435b86fb053233aa18ec7110ac90a6636c899484df09841328106826b154c2c2402f805e51bc031402f805e17c40178243002e018c2ca83451ad21c1c09a826f0b8a1ac4352818704ce09941b085ed072109be01782430c0604d403185950df60d146b480170d7a09bc09383430bfe10cc02f8299063a1ac498f893a8687049ca3a832f84c2167218ec05f0dc60a64197924d063a1a9c80784fe865f047c2118299225a1b9442a8853100e3e4c1b6831d09de144218ec05f263e00dc22e82610a8e0a0a14cd12d18621b944298f9315362a7c5268a612592545c648426f805e17fc01785bf002e1b8c017824300c635a402f8345025a044481886030b2a1bec35e86b71e321afc4e286e510be1f842b8831c830f131c02b80af097e03148e54135805e090c0318d690b2a1bec3808707068a1b8c00b86bd27c6115430185a10bfe017c219813d0d4e1b7c1378127078e098410e8299026a061c0ca838d1aae0d849e28a92826b0a6413086e304de04d430d82830cee166c7d4910b071a16240c4924d0fdd09be02f8569291a52dc08380c301a633dc388808f0ab104f602f86b7276a4b4c1e38261201a117c10e85011caa53b2067c03f288100be01785f7005e018c1c5813d04de408c31c8345002e1af40678607065e17044ac948d09320d0a137c13d005e18e41c5806304de181c2588457065e170429e8777098d0cbe36f83450d7a3ffc19786fb214e4bea197c6bd1ffe35a437d935311e109be35e8063068a0e2c09e947504c21264549413d805e1b8c09e90470c0e493209ec02f0dc604f4137856929aa0e2c1378a750b5a215440f8aa521062a8209ec02f0c720e2c0318c69027a04fe30385d5027e0cbc1a345d5815e03d41a345af885644e455b413d80c631a41c58345225a1b9409e8855154a2a4c550821f106216446b481270896098413386a70d4a15bc954821c8b5b1b9480586c518d909be303802e816b08dc00b86bd188e51d40aa826504de09c496680b503324d4c2ce45a99fce46522cec6df068a005c35e8c69188e05544948afd171200dc20d85388a5324a427e836087170e2c03185290af309cc29b45298a520e2c017862f00c6181c12f86e3005e181c35e8241068a1bcc413856929aa09fc37185691efa3f8c6204559804e4ee229bc241046e1bcc1a280170d7a1b7c4568393071e16b40ac892911e114a6031838b005e07b61208237002e09cc2518363024e07b41e3859d12522f92251c62f08ae0f1c0a691f1262a0e3435292ef03a6240c4ad862687830d1400b8c4728ea05541e08265024e13ec8ea811c871700bc03184a3071612d636f834519d635a435e8267096a523436f86f30a52027c30f8afd0ff2015c940438b8946018c67583451ad200bc31780170d7a0e2c30385c1244a1f9c940438b87161a9425a861f0a5318bc37984c31a4e015c3038412896b18bc25a438b92b252dc7df948d0de60bb435b846b070e0e2c29485370c0e170229bc2b12502181c0fc89c1217e338475c92df1efa) (ReplayFast.packedGroup 6 0x8441878a171f162bcc1d6933d067e1f641f083df00d6081c17080eb21b228b4514865323990c3e00c8b4f167a2d045a5849903465252108c15900322cbc59d8b2d07660f4c32194f3166906960ac82bd00320844373885310be3e4c3df87e1034a4eac4de89fb061e284c4468a0f07e30ddc20f430f95fe2b9c57d828f8b4e12620d2c2bd02b20844373885f0fc2215400c81a5051e2d2c0ac8313145249544fc428f8f8e28641af8b43159a43ec5a241a5965e2cec59c8b2d2a322b2a0a0ca4d15063e2c579933d02820a3c08181a4857b0af45498159057a0064257938d24921b9c4298f9310aa1f1c1878019183a28e41af8a5a861f056400c830f1472091c8e6430f82b2298a15ec15900320c3c1b0924905790d8638c86330cca46d215ec15900321c6418781ab0dce217c3f088531f26056400c863314c228dc88b8a9e8357408c38c8633095e12c47f184c300b602ac16182bd0d16525c62281ab12b50c3e1878aab061e12d450342118d821b1c1088e86866318cc2578fe326ce331a187c1590032106438c8633095e13fc7f14159802e0562106c643068105660ac8331061e28e4198836107e20834a7f91b722b50fc61068a4482b30d841988159154a28fc36384a322ad09761d284b082b30e94320820d153e403c904821f0642097416680ad02b10d8610683312756284a198c20d145908469d58ae481370fc418f871b0c7212bc6c38fe3030e199c334809b042215a2106c01708ba0cc41d290e110b61904106911906c22a9a22ec20d06620e94870885b0c82446442a87b506c253fc22e4361874a19041938360841b005c1068aa5041a289c19890e110aa1ed451f8ff1094753fc87b445f87e2046a198c20d0662005c87088531f261b0422f84a3077a13145068d9f141d0cc600b8330898b438442a87c72462289ca298a14866318e4198864323fd0cc631c820d21c221541a08a272756283218fc3f1204618e419890c71016129c18f4457815a10dc83c420d88ae0f6c10644b5a4622882258cc7d0d3e356a22bc4570e3a0e947cc8d5b11e653fc51b8a1f205225d222eca29148239047f8445788ae23cc22e85a708be1264251c9fd2462285a24cd0e110aa1f1c80893a30c860a146e844198832287a22ec8f308be16cc24c90cf275642f422e917d13f912665128a1722fa28a222fc9fb2462285222bc6332046115a22ec633141e223c22bd1ff2356061e0f5818685a30b448c98cc921a2199c0f9895488ab0a1432193b288a7169c49f444ba3920ecc5e84421850a472220fd0cf066e4adc6b7929d07721fd47ef8653038e48849e14419a75628121fcd2b126c64eac4c8436586ea0d92117c5ab045d0fc638e94d086631c6c19843c789c2107a005c6f320da03541e8826925fa1d6c00543c18faa3fa21c5c71d07e10db637994ea858f1684163436b85d6198a084c04902110da6076942686cf09cca72436585ce34321b1c5690fdd0d868c986431ddd0d1e16f92ac868b14fc9704343818a19d46f8432f8d4a47c449d431d81c631c200dc01b15790ac6278934485331b7ca6d426b8a92069a133c18d0b11090e3268ac2848304cc0d0423ba5a6454a11bc1cd071908be1a5826a845b05542ab8fbc84273d5c7b18e5908ee3102108c4910b1507b61428df481630c8405841d78922160a0c3c1f312b5060e25794b301aa046a0bfd45102b30a5c45b415785ba0f743d7413f895e4504179880a827b3bd474887871e6504ee2488562824f080c3c340b58e324e9a054c5490a9a271a04dc4c31166162a039c445161e0a3a038c5a71115018e1088cfa805f13c45414017805e17e4038806308be3cbc0178345002e1b6c134838f240a056c83689cb04cd01c601785f9005e005c35e8063068a1b741349205071e0754836845f00e231a48f88267125208dc27e813a80e3117c00b802f00c61b741a28269071e48140ea906d0d7a46540e886b10ae100be039802f00c601c404d8fc128ea049c37b832e813700bc0388063068a01cc36b834704ca005c8bc8159152501c6031834528de00bc03986050c021af40388fff1ad21c1c37d823704820f1a039c09b00c601cc0548127005e1b643048c6928de0d1459b86010d7a02d41308273089633ac38386fb17ba061a05ac02f0db2182430283450c02005c35e826707260e3c11b8363031224a44128d29083236dc8528e108153018c03980b5005e18240544073816a00bc03186d9068a51bc30080170d7a3ffc6b487070df609043048273071e4bbc2098073015e131205ac09b005e018ca3786d9068a2cdc3028601002e1af468c87150c1236dc29d85090cde02d408f829908a652341a386f506c209dc13c822f09de015c3d5813d085614444048823210616ba09ec66f20d204a65578789156102d601786d91a320d1430086bd1ffe35a437d82730b52117204dc02f0c12026c031946f08a200bc36c86050c6601cc0548c6902fe049c1b1892b04de099a054c6d90aca0d1c6db827306d901ce01786d91ffe35a43808db717ba01cc2b2409b80c651bc00b802f0db218141a286bd1a321c544c383f901360d8ca46834706d6099413b8a610152009ca11901d15362a7c5028a4d060e0ecc73e40a987224b342c4409b80c651bc0178d190c0a182438a8db70c661af44c3818326421b642288017068a))) (q (ReplayFast.packedGroup 6 0x3ccc76381c5025e0a867638e5906de38d47578dcf02023ca214dc1b30c12074485181cd02be045c2b889c90ace3abc0f9c9d702462d6a038c07103e635d212fc28302be00c400f824c83e707cc2b4425b9e0e13647874237837206dc76381d11da5084e7868f3305b6396414180e7061a0a947049177261d01c60f9924d0ad60f6c1b78071218a3a4410983cb079a4bac77180df046e171c36e826906be3c3412f82a506423ccc16d825a84bf0f6c1b7829b1e4a427c80287ad26fe20ea11bc56b249a4bac77190c51d220f6c305832d21a20ff47b481bd085a3ccc12f8f5700da136413c827f1e1a3bd416d82ee842749342b590c51d2208dc305867b065a3ccc0d980e11f720a840348ec680e307cc926856b07b6396403380710c1619ec38d832d1e66039c15083ab07960f3418a8da707fa10b412f85af04250c562b5924d1cb23f3423488b31eae3a447b1803b288204bc3a48eaf0f622fc48db8dbf07a50a8679983db06de3d1c0d982dd125e3f3418a84691ed21ea43d88f5703921f3c70e84d922523d7c7148f6b1e4a188c33c40719bca1b74134835f046e0f2c1508f2512064c8c1518635232a01c435a94dd0c4617642ba8212854308dc1e682691e1a39641ed836f088a401482f87ad0e820a847718d89253d0a8625081f701e63ccc9bf8e90846f09a478686dd06be171c1ed836f1e8e532425192e303a20c8479687931da6241c79241f38bf2181418d866f0b8207ca114c4fb212107ce18d86d90bf208a41af93010c0a19bc09783db03e64dcc140827f04f208dc7528ea11d3e21a473a4237a82e0fcc66141f38aca1c5c2c4823706361b6435c85f904520f342d6856506be14dc0f9917722da4eba11bc31b0db21ae42fc82290aca1c5c1bf94770b1207ce1e683cb0c0a17e433786b903e60f9c06c84e50972129c20e42298aca08a4140827909621652114c6d90636313c2b286050bf21ae411482370e2e1622114c35f054219bc09783db06de093c13982770366519c25885db08d60f041cc90911c82505c8db899b07e636b421a92bf1cba3b5411480e912090c6e302856528f60c6a21cc4b30add0fce72091b70c9a266a103c06b040d0e667538ea31d360e649fe424b849625821cac71d07ee07ac1ca4207840e0b8486c434d8d7610cc21c85bf11ea00dc57e87d506990d0e11f86030c7e0c848c580ad098a30f41a1828309fe24ec1f944c59996098413282a30d761bcc2d093f1049245c220cc70b08310d0e36f85b082ff1684124817e835b1b7413491f1035a1bd42b8869f1f2e309c1a183cb24e6337225ac6c50a861b94429880d10b620b422191c10c9a148c25a85d288d71ab41f3946488a319b443f434d869a13121f9c63d010a00dc219827f0b8908e623592a7097d087631e871d0b4232c42ac826f08a217f42ea8239069608743088283072a516c2c4413f8c7a168409f4287a86e491414383f308890a1ea3e9245050e0f1230bcffb10aa20c43e386470c2d17f62288037047210e4a1d45ef8b4245022f6c0851b8917a6219843911e9176e0e685ac896b0eac25a45d5879a056c1c64237846e165229ec52718cd1426317832d09621c7490f895b0d150c6e36c917906be17e435c85090e3a18cc18d89868a1345e425886d906be182400b85590a7a494400f80d9049a14222e0cc4f016221f22d8c34d263116be2578d5b0ae61a9c35a81d1017e0e422b2c5651ff916b60128fe702bd16ae31780d912b647a410d43fd8dfe1c1c1fe4235869608d22d4c5a7065618442ced0e92505165696a92468af3487c08d80d904ca0e3461385ec8237129c08d4509811e14222acc6330a8f0314254880a8a7b057c928853d01b10c6e18d83e504ee2f94083445f953a12bc22f453d8796481a29bc889050514be24d875c8a531ac435a91948a03467c89c423d85e608f2216c639085a4b9c8ff442d8c7203648d4880a846b08d4936412d825a35a204dc9f916b221544188a2d142e026c513828918be49d45148643063d026e371809b085a18cc2578501075604fc96286b103a235921accffb10aa1b0411383591f3643da28fc2692409142613282828a031b742d3835f05d913fe1a5947e88a71bcc22944fba36e3904850899a898b13ec69d44b5849e4a2a191c1551b46403207ec0ab064603f2014c6f3005112c60f588b4886f02b421b94c4895b4c048c4838e894709a436e81b329924b3ca0a425b84b60c3224cc27323121dca1a0c6470681117606c907b015603f20a8c151071a4b340cf441f82a24f6a0cdc1510336073c1c6441987aa51921f8c09d21f90d7e018834b04c24bfa189c4ad24550c3e06f877c825712bc319812a857b12b401b428f9d2220e472c425d891617a2108c6471b3e0d0443541a581de039c72b41598e3609720a0c017057a0694108830f02b21b1c373885f0fc2214c3df8f9310aa1f1c867821f22b60cdc15280190c661834189828f07e20d7c9d8859f02810fc652d8a57113e0fc2147c6c70dce214c7c98a6f148e0a3c9f5430f8422069415282bd061e215420c430f861e10668708a44861f217c3f087c70f6a0c3c0ac80190c1a0c4c5208a2f148a22641f083df1c7e0f4c61190eb01d60c140de865304464362187c159146108460d282a502b20af400c860d1d0e1b9c42a885310be1f1c7c987bf0fc2) (q (ReplayFast.packedGroup 6 0x2c11f94570e120adc2cf86030be2365c25d809f06320c84219824901021a9c3549241006e1b840d7814d071a2d748298d8102a106be4e28362810318fc35d800b047e1c2419085ff0be2515c25d809f086609240408b5d07a207547784081a8ae027c04085e909f102061c780190a81002e31f86ad0de61a8c35586af0df617c42ff823f0cde0d2c0058081097606bc16a400b8d5e1a8c058906d07a2002c876438b934a43d21b6d0d71a86087c3e382cd0fb64002136cd9f10de1ce48cd927904da19ca1a5c6bb0b8a1be435b432ba12205045f842fd980a050456c42d18cde0bf4424895c843b1b443648bbc8437100c24e927f014904d6361925b23f1031e2d080110bfe17c40c18a92805715b4a254011802e1bcc00883cd15c200ac0129179018e0cb419590530c220b4410d81350c15086e00886f3018e0f9411b40c7802e1bcc570802b004a031c10d85f106860872168c6df05a1086e00b86f315c200ac01286df00220f341e5925101b2086c168c5a704d2167210dc71d15c200ac00b86f3004a031c8bc90990c15031e168802b00220f341e5871d212616aa015c0110e3a4f8c015821b2046031a10dc3a51295031e00883cb0c66032c04f809d193a086a015c017065a0c841f288bd1196225c44788d9044e48c483588d30bf22312008c71d121a00444ef80170de60094016802b013e031c0af92c505d9004690f86df20820d2c1b681eb00220e34a32853904ca137c06c401186da07ac38e90410a121b7c8bc80110c62519c84c82770b52182a008c71d0b061c7490f890d20820d2c1b6838b0dbe154c295845100221c7448690410a1245e410e860a871712a43ac436d8e3a1bcc1fb81b30e0e1c141c5401182aa07c42ab8011033d0d2e36f91790e3a243490f8509085a1ad435086b306960db4383863128ce0fdc79681eb0c5a4264874860a885b1c7448686df243e35ec1c7815b04ca036413b94670a8d107677b8f35055a3a4a1fdc3ab189d0fe614487d11fa10fbe1d983390b1e465c43583e7903e343c28285b687830ecc81691c927560f4c71f873701d606f4172864d23dd03369e980cc87332cc41138ada872b1b9c87086c318ad0d669898b46862b04048a342e18b96136c87142a180da025c26990b2853b0b6c4a9412d825a30ba14dcc870282320212fc20f002e09320c1c6330305083638c8639041a1a2a11bc71d1aa908a62978612842b084c94890888427132c42641f388de52620efd07d20ae147426c940b1c0d0606a2a8468827f11a423380c5285502be06c8759039e519204dc06700da394a043d1b91d4901c616d8086805f38f46f38e78804b00943018071004a1aec18d8601013617fc2f8912d0ad2271478686e5025e214c14d899b236e39041f991c11ed60eac705838d1eae07442e48571005e287c9a28a4c813700943008569138a04bc5f88eae80e304bc0128603004a18042b489c51d5e0094139863d04ee1aec0388fcf282e23ec976407184d217fc139827704ca0984038918b015a0fcc0f984fd1ed6356c3374071a82e4bb414e813f15250096097818100e2026c01282810756182405781df0c0e08a20efc497053502be1ed836f17e23a847528ead05b603bc05782a5061a1eb4802895304fe3a7a057cea51d4242fc73a82db06de09fc74f8087a73a254a012c09b004a01c414080870e3a243404580af28ce1254263409b80e200940c0809b079a077c30884c907ca0fa4196832107960eac304846d04260854114c5fb046d08567198ead04fa4d0c74f4213899211b45f88d151d4238cc7568e9d063608544cc85fb0425085668a81d10712057c5d18e9b270e3a7c04981b71d4600fc170904283bf01c4012818101360eac2fd8283043e181c1148e331d5a077c14d80710bf61824012818101360eac3038283043e08a471983cd1d5a077c68a82131c6a0e2422f85ac83bf11b4248848b1d523aac020933e81371c7430483db071a24340e881df042a097c5f89091236e505c1fc92310136287a12fc36f1d423a9c74d83fb1d45085638e890d1e5a00c41a5839507de08520efc71d121a0e34258825e83030094038812f04f209a43048181075642d40ef8e3504260a6c303823685373abc44092c720062642109cbf113de26b44f5899713a613c419c86971fa1077e0c082690c12084c30383ab03be08de8db83f307a5077e71981df1d59084e5f88ead17e238cc0efc46d04e6122c74f93411d5506066ba853b030209dc90f82650962036438e890d0ab215e450f8a9f152a0d6450241818c122fc4719827700ce3a9c38e890d243e09941ed84b11d4a036407384c911f63ac475181c9204e09cc74f4025825e01c40ef85fb050201c4304856713923abc0ef80770426009430489c9075618245f891b70e7e181c1f940259bca0c6c0d9838d17ca076409b81d1039a15c40128c870d7e1b944eb885d0ee20602109c27903bf01c4304846d04260c8414d812f1392159c72c83db1d5e00f415083e91dc64e1411b81de85433c341b7838d1e8e074476983fb0f363c947718f2d039a2f9a14dc277042701c4304846d05360c544e48567025e396479983cb07b60a847578389007a0d7c9aa8cff04250c6e3538528862b0a6c0388609216a27242b3812f05433ccc76382a1038e3da214dc0710c120a6c4e485671e8e) (ReplayFast.packedGroup 6 0x26c50386cd01fa2a8409e8aa50772466c142801714423fd4886821f06021d9209ec08115562a4c51c813b149d026e43587b501fa2a840408a3923ee026a09dc6cd077a1c3c43587c727460d2443340fd810228e455586cd15261bd409d813d155221f45038a4f077a03f4387886b0f8e4e8c4339453050a068ca4b8aa481fb2a4c55586430bde2a9432380fc827b2aac0408a39027a0ef4527413d81fa020451c8aab0d9a2a4c09e8d9f0e1e091c552413d90ae2aaa09dcaab010228e45498a630772180455480190bde190c1e94127810228e43698a9309de1a4427984f51aca15d4552849b0c2620cc41b87b70f821f843e6808114720cdc1d28a63149e0eb48fa8af31fe245cc1be83e10456088c396829e823b04ec0408141267102065558a930dea02040938ccd155204745038017144248c409dc5ff1541047654986f50102049c6668aa9155604740ac940704c5047608e8aa1154a164454986f50102049c6668aa90c72463410f813d027602b48e7413d823a2a8454986f50102049c6668aa90d8237e421190e110b620b442a88310b2204f455194370cae4ddc12790d50c2904f631c822f050a49bc69c413b9526049c81186f50102333455490e110aa20c427e9377154617dc093411d9526049c811817f154a04742f58aa2823b2a4c37a8081024e33345548aab0c6e1c6c32b811c824f2a9c09d8aa9024e2a8c555864d246e0544550813d279d05460a88a070c82049c5518aa702762aa436186e710b602045498cd904a2108c7f18aa482a304ec554812715461b0c37388531f262a9c5559197238a0724326885b0e7220b442a883106de49845318287002e2a9451080c724622a82093c01714420204553813b155217c455093ab140e19040a88127154a1de455541518be22a4c2558017144209a409d8aa901022a849d59209140e087c320832105aa2e141f882830bf602b4047843b0412403471c8fe30359049e3208126827b4fbc09d8aa9154e02045498301060e281c0bf85f1047e1d9455281ed154504ee3008aa1154e020454986f5002e28842fc813b14c621f45f68a4f140e3e44552413b95462aac36483ef149d0206040809b802e2882040c09b15460204503859f150a1b3c52783390e02001c550813b0c122aa45fd850f19b104ee0408a070e02001c5508a4f0672026c551858f0b3e2a1436785e314e902061a8808107b60a941d440fd8bfe2a9a040c09b1546298c1d28081140e293c555813b155248c48708aa110aa031c2ff883101f904ee04d8a63074a02045278339140e2a8c300912b154103f6553947d1549026e07e8a63074a0204555809b140e48c422740fd81fa281c52787070b3e0f6c2fc8aa90bee17ec553924d024e2a94a8b8aaa824f2a4c2578d1f0c862aac08ed40707a503f600b85f914422aa49d5809b8be22a82040c3a31441001e04d863f000e167c00586bb0e11001e2f88603000e168c23385bf0b4a168435286b30c0208fc2ff800b0c7e0a9435d85b30102158c2b4879f29fe4c8400c836f095a19bc07e81a7023a09e4148411d8d4a1acc1c7832f072602b40ea8b5c81fb3d447938ef71eb60814026840104621e0c3c5905f0fca11142178f1104f241a2040c5f10c06001c2df85a10b1a18042ff8081225a19bc373885510623dac1148520810317c430180070b46119c2df85a10bfe069c04082811ef9020600385a10b4a1a94359823f01020b2c8c584ad0031020611f83f10be2001c2d086030bfe069c2d184670b7e1a9435986b1015a24ec7be90c504f247c400c83a5121a369c5c58ccb1a623f247dc811c800f1804301823f0bfe17c4005863f0d76515c04087090b3e0e949538151000e0b1c04d80fd0cde049c0d3826b0fde09e43f641278cde44b437388531f263dac4919095234e0d1207ec709074a0064055859f07e204ec2b48589032e07a49f9828281371aec31f800b0e1218042a0402f88863d5a003c5f1047e02041658007109204f435d863f0016515c384859f0c02180c141802f1b7215a49af402f8be208fc04082cb000e04f40a886bb0c7e002c38483a507e218042ff85b3005e0a5422e81e90b1100be42483d1003219bc60289431df63ce474b81271e25001e09e823f01020b2c0a894570be2180c35d863f00161c242cf92a70c0217fc15280070ad203f401781970b1100be0b380170506026c0d7918926ba50440c992d3296606d40178387109e055c0488de71cba392c92e8e5682af3a140ab8e8a800f04f411f80810596054435d863f0016515c384859f07e210cc12486010c06005c00389c501fa066ca08803104020a0c17a9512840306442c3419b87e206bc13c819b119e03641c68293234506be141841f26b9001e11f94570be2180c95385b3000d04f611f94570be2180c35d863f00160204384859f254e18042d9924d0276001e09e8e911dea3ccc003820308b20384786875104f234d472c87ed00f9054635d863f001608fca2b80810e12167c30086030b66035c0a882cb035e0d9c1518201056e04ec2b48ee50b110ade2c1924d027906be25484c282a308fca2b84bb0d7618fc00587090c060b1c2f8859f254e17fc33784e481030204005863f0d76130c161879e810309dc14083190c0217fc2f8800b0c7e1aec38482b710f617fc2f8808109c217d2040c63f0d76))))) (q (q (q (ReplayFast.packedGroup 6 0x30e24b808e8183125c7878ea1000236e4782804b1d9e36646cd8e01218a3b9c73f80df04363c241408f0110c21164781874d03aa05740af90cd0a7a3c1c12d83c700da250416f8f10817b018472281670216022e00b813080c305d4750816700bf005c09740458d661aa43fc403b822a14ac82d402780be003600b81328007132c78440019e1e000478380031cfe003476c80f701150036048806d1e16133c02280db00c2003478584cf004e391407c8f0105b23bfc06187fd0afe1d3c01d913d1e1100ee22c8ee7041e4e4a013cf0b099e011406d8e2d007601dc0ec80451e16030405e8d991b3642ac69a937b285a059ca548175027a3c34750810b004e144c36f8527192e226c78283ff00be3544096400d9e22003478080f91c8a03ec76c806d008a3c2c06080cf01e6212c3ff87fb1a6a03c4408937b0cbe15f40b394a902ea144c0ac40f3801a3c0407d8ed901f2391478584cf008a036c3288e2d01e3011406090ab1a6a11349f6937b0a263aec0b3817502b1033e76c80911e16133c02280db00c3179c87a400d812201b478584cf008a036c16f90a90ff61fcc4d28941038e3c0c767819b1d75000e0008f0700da3c3c0228f0b01ea03cc7808ed900063c2404b800d1e220b7c33e8368801b03c47228f0b1e1e0114030800d1e0901862679430801b3c2404b80f31db206f407a8f0101e239140368f0b008a018477f82d9035200341b4406180b63c240788e451e16018405182bb0b86097a051ce45019e3b9a030cf0b099e011406d87410e96415c402901909da00362e3867b05e5000e001874b100a011478584cf0145000e0788e4500063c2a000cf0b1e1e133c00080611e12003473f80f11c8a030c3ff8d35000712ec001400d9e1e3c2c267800d0eae2014061400d9e1e00040308f09082e02f40068e4501f203dc7808ed905be0b647888eff0c463f6c22c8e2b1dce3a849cd820f297d018678584cf008a030406187ff0ffa34d42bf874f00c23c0407a80fb01f239fc76c8e451c5600ec9bd8ea1285a059ca548f0d0a56009a030c0451e1636646cd82df05b23c4477f81511cfe1164773820f21123c1403093951c8a03dc0ff81571db107fe06280bd081e122401b84651f961784969415181e239147888f0b1efe000ea238f0480033c2c78784cf000239fc07880f3018639140338ed91e16133c02280db0ff6000c4a0816702f652a47678f0d0a560742061c0451e16028e06d84e68007019c3ff87fb1a6a179c001807a80033c2c78784cf008a036c04880011d7601a40e38fa480033c2c78784cf008a000476c80f710ea3912045ce45001b00ec78584cf008a2ffa000c0911e163c3c26780450186028c28981510fc6179c0338001001a391407c8f0101163c2418e849f054a0ab4154860d1dce352477f408b80ce391404588f882a3011478580db21e9028e78781bd01223c2c267804501b63e940ec804500ce3914045891d123e14ac2c240459e1603146cc8d9b08da0114786848108f611d47228f051e0e03e407880f7081e3dfc7808e7f1db2118c788867d05be3c3c0a881bd10a2028c29680691d75054678580451e1a11ec78284811c8a015423a8f07081e02f447a80f701f2161411781b306ba3c0a051cf0b099e024406d8734808b01142368f0b018a08047bf94450bb23c1429581511b2e3aec78780f901e203dc78481ff00d23c0473f8ed901461d343f185e700260b6430683971dfd080602280db018a02f46cc8d9b1e223c3c1008f0519ce103c692896f0b8e259c2ee85130a563aec03481c7041208a478080fb1db252a41238ea100be4b4c4429410848f335c99a422f8182030c05e88f507b108a60348f0f1e223c2c06d80c1018602f4180867d045239fc02d80f311ea3b641ec81b31e06246c1b542299e163c4433e82df1e1e071c03484d101b60244857836b102e3c0c330860d1d12308477f42099e16134406d80f901e23c0473f82df0122430405142019e16134406d847d1c8a03e40788f011cfe19f494b80a2808b11b478587691e0e03e407880f700da11bc7808e7f1db23c1404880a30e9a011478882df0bce3c3a022c0451e1d07b60c78eba808b03e478080f11cfe3c2c07b8ed901461d5c40284cd01b606f4275867b0089028e22c827f1dcd011678584cd00da0804784805501e239fc04880f71db203e478080db04fe3b9c02282ad03da1d3405141ed81b636646cd8bf50fe63c0c16c8eff0c46213c74485d703d908060788e7f01f23c0478584cd00da036c062840704fe3b9c0228459055a1d3405387e305b2127c77f860d22f507b62f88412835f0fb428a8f0e835b0624013419b822638520acc0271d41055e7158ea082a33914785876908fa339c782413d9db23914a548175059e3a8209dc2470275049e144864707361f2c3e6868d10e2367a08ec6d10b220f9c9b440b18bf21814627866f016103f619c83b30d92195c2cb8e130f9621ac3e38d0f297a13bc819409b8b22466c34787ca8103020408e8aa6810302043218aab152619343238aa3286a2a92040ca930dea020407e8aa102822aa404d8a6314722aac09e8aa510fa281c52786cd077a3f4a04dc0fd154204f455285911556020451c91cd10d621b404d87c7140e05441d3859f1442293c5428337250a4c340d1812682a32aac0408a39239a) (ReplayFast.packedGroup 6 0x38ac76c40b39c8a11b447c8513001a3a8401e80091d9e12ec78580f31cfe038c75d80b3014902f675d81b90d0d022e075831680f7144c28e807703a23aea03bc5150a3a07b47864027804e103c03b8055091210ec2f892a680ef3c2c013848711f23c2472280e9001a3a8401e800900ee3eec5b487fe80ef009c785840f090e01dc9198f11254e118c06b80010cf619f4780807b23c61bfc3208589066617e48cc407b881e016c2044077881e121c23184c91e163914030c0e9001a3a8401e800900bf3c342408051985a01ea013c0271e0a3c2c0288f0f099e043c722848d032e15a42fc813e80a33c2c76c8027001a3a8478280091e1e133c0de810f1c8a123447c868729d239fa020d33319ea084a013c00d1d423c1400ac50d1e19003600a8f05001a3aec7858cef0179003600a8f0500c23c34004800d021a3b3c01380511c8a0104060874120fa015c8b340518102018402f81910b09009e00a8f0500c23c3423d8f0a801b005478280611e1a009c23f800c804f04dc0288ecf0116009c006c00d1c89009e76c80151e0a0184786800900ee009c0cf87470f0207843bb8e7e81173c3c0288ecf00c23c340048b2b1f8e1d1c0458e450322017a045c0151e0a00249998f0a80a3342478781c700c23c3428b8137002a3c140048ed9001a39140cf8041004e022c3a0874720fa1e040a4880f06de0f6c00c94b703610036028800c804f0104a1640159e16009c78380611e1a00242668475022a1ffc3fd8d3501f23c2425d8e7f26f63914677805f03223aec76c85190372005208ac0271e0e01847868475099a04b408a8e44825b009c78380611e1a017c0c88c631db1045607484e681f301847868475215606ba013c02700c23c34040800901fe042c0868ebb1d9e06fc07c8e7f1e1602dc02b81450ede201408a8e451f92161208acf0b00c23c340748481000502de004846d0912391407480b681f3121c0858ebb021a3b3c0df80ff00c23c340048057028a423c7e3877f0e8e078476c8fc91c8a4dec2408f0a817b02f472240619e1603e472280611e0a02f605e810e80c304542428027021a0184767411581f204467228f071e161da426680e909ce028c3ff410f801250cc99940f9832a017a07ac5f10e4d000e25d800309cd03ce7858e4509021da42958f0c81bb4dec06e886481833914004807e802b415c83e8449002a051205bc4bb0eda3c22059cd2122cd028e722800916f9022e2a8942c80c3042c75d81bf0222043c20780091b32366c4288fc30992119c78785130fad015e28b8f0e808b53a426040099e16011478384cd0012018476c8167000236646cd80c1011607d406f80571c8a1da405980f302ce00040308ed90182022c0fa8057016602dc38e83db1b36366400480df008a3c1c1528d0305920b14780937d0145022e00480611db2059c0e781cd071a03d486286090c06005c195808a81eb018476c81cd1d7600240b38d9b1c8a17440b585811d421fdca38812e80af03040228f07099a00240308ed902ce00046cc8d9b03d6037c722876901d2015c079c7f7215a3a8400f805b02d6139c7828ebb0ffe10040af90ab0a26112202bcd9b1b3200040b380611db2002406081eb01be3914074871d07b6011478384cd00da0b246818ee7057e0b1402b40df8cb642fa060c0451e0e01b400480611db2059c00081f703f206d40e581cf07b63b3c7878f030126030485f8cd3054a077478040c1808a3c1c0308ed90002059c0fb81cd1d763c3c28e81cb1d9e024c0e78f03036a3f340fc892f099a01b40048e450ed203a40b58ea10fee0b046648f01182e0b7478890b30cee42aca2440579e02409c77f4053892e4312022c00902ce011424790c4808b00240308ed902ce00046cc8d9b1c8a01140298ea100ae1fdc32080df01e6174406084171b2e23e426f86db0b3e340c38481cb0b02387c0fc85a700ba4e2a079c05719aa01747eb40df8012018476c80531d42015c7d98e4509161742060c75d0fed014e72280451e0a05ac0bc8ebb1e1a14ac24588f9042a3c22022c00900c23b640b380011b32366c0228ea102d605e475d8f0d039a14ac01d848502c60c6c7e192a6808b103c0b387f7097a340c06a81cd0ba2121469280450a4a2142004c00102ce014c78280091d7636e4722816b00be3a82004c0531e0a037c72280090ed2030473f40df82ce00046dc40c1817a21d2004c0611db203048518ea11cfe059c0e88ecf039a057c07f80531e0a0024242848901be3c32004c8f91e1e002478440df82f23912060ce7f00a63c140608ea102ce00046dc8e4502f23c34295876904b621d2060c0531e0a059c00b8fd480a739fc07181670002014c236846f08fa3c1c722827f011e0a0477380231e020ab422c8f590eaa3c443d882df0621014e73f80531c8a011c05e8bfe80a739fc06f802300a6030477340f1a0b63aea060c0e301820a0478084590eae20148548f111eb24f2c78340df9cfe059c000808f0183125c2478f0d1c5e3c1a05ec4cf1e1d022e0978ea080c3022c75d816702d23a840308e4500a200040b880c31e19022e0308e4502ce02f40898f0b011600046dc8f0503a2144c7fb849704fe0a0478390c51dce3c0473f82ad0fd1022e786817701163a8205ec0611c8a059c00080bd1d4205dc0608f0c819f0004060c0c1003e)) (q (ReplayFast.packedGroup 6 0x21ac436886f103e208439c9139108a11bc33f40d98da219341dc9294819f0ef409340c398be289a025c2270b220ce414490eb1fe616ec3dc87b300961e3441787c505660abc30a86191846038417584d70382430a060c321074a2e2c04040bda272207c41f881d1f2619348cb881b23760ddc1e140b796c21a02059c0d5023500a61d28028814b16840c140a38282025e008808080f701ec2a691368123082c4cd844312e501ee4c0854b14fd01de84a892307660d12030c6c90d9e31fa02fc1891fa9015e323826c80a3015407b808e809f00445134045951e110c53f40418d860dcc2e7403b806a008c126402781ce370401f8944802b1c4c7b0400d87660f4a004c487254d000e361821c8003000403b8015090e3c12000cf0b009e3c240018f05000239140048040800700047228077081e009c28984631e1613240308077081e009c289846324664a9c0018ed91b32366c006803b031a402418d8fc2801b3c3c0008e451e1603a478884c9001a3a8401e804f1e12025c0048ebb038e011478082df213501167878ebb038e000472280e91e22035406b806700063b640278f09012e00347508009008a1d0469a907d285e0c54781836f1c0901160008e4501d20034750803d001201e2013c0270002391478580e9009e3c2403b8f7f1e22135c0068ea1007a002402f80011c8a3c2c074800d1d4200f403b80091e1e25240604027804e3c2c03b80011c8a4a9c53884811e1a17e42b1402780ee009c06e8f0b009e3c2403b8f7f1e22135c02d8727000239140018ed91b3642b4028859f090244bc2c08f0c800301ec7868077008a12240018ed900020154047818b1d76015c0068ea10202013c7848f0b0996025c0048f7f05023c4478082df01de37240e38f0e808b013c022407b80ee000c76c804f091a065c46f90c5098101de0018ed900ee07340008d991b3604440c580df01b901460068ea1001200f4074805080ef013c7848f0700ee1d9c2bf948480ef3c1c75d800d1d42040400480b28007024473f80151e0a000c78581d900ee01a4033806d1d76391478390c5031e16141408f7f1e023c4433e894f0c0a17dc2ff8951254e0c8c0a0894c80ef3c3c78580ed009e3c2426a81bd012e002482780911cfe0054782807b1d76028c03b8f7f1e220b7c1728f011caa3bfa03bc003012239fc7858f0700ee1da423a80a5218901de0278f09080e34d48558f0b01da00347508009113601dc97b8e4481473c3c78580ed037a00243d2407b9e1e3c2c07681bd001201ec78080b70cf602f47888cd7001a3a8408080151e0a000c7878009014502f616b80911cfe005478280011b32366c17582e51e063bfc15c84bd07d60cca05bc00d1d42040400a8f051e1e3c2c076804f1e1213540de800909d61ffc400908f0f024cd40a193611c0e0794289836f1e1a3c1c1ed83b51a4a140c781407b801a3a8408080151e0a000c7878f0b01da013c78484d5037a025c00483471e2201ec27587ff211e028e99a8e070a264c1c783407b801a3a8408080151e0a3c3c78580ed037a002418281e51efe1dfc783908f1c0d00560488e7f1e16013c78480090082391421194e880073c2c0278f09001a3a8400480031e0e01ec78280411c8a123400a407b80063c1c0488e7f016e3c2a001c46d012239fc7878f0b01da013c784840701463c1403d8f0d0a2a226c85580028147013c78484071e1e3c2c07684d5001201042738e450ffe01dc855889a80f711b40488e7f1e1603b424980a300071ffc00140779e1e003428a807b0a3a01dc05e8f0c814b063c78640538e821f8ca42404f9e16013c76c80ed00123c3c76580e31e0a0294004877f0ef634d407993331c8a014c783848d11f1014e3bd80f300a600240718f050efe34d49998e4521563c3c0278ed9014a003464b807b00ee077c05ec0cf1d75014e0718f0508da11bc47c8f06809f02947858053009e3c1c24588f8809f00240718f05009e3914999874b100a1d0482b8d3501d2019c02980a50706030c75d80bd039a3b3c04980d903863c3a06cc4cd01c63c1404f800121660b5c06c84e11e2219440f940c3814a014c061800901c63c140278e4526661d0483e80b28187003475080ff020203c2027c0911cfe0294000804f032e030a029c0e31e0a029400480f30e824ccc722819700a503ce28980e31e0a029482b907d192e3c1c0608f0e80a7024473f80530149038e25d80dd812239fa05ec11320b502960488e7f1e1a003475084bb0a1a3c12048c0f31e1600347508043001202f478680f90122029406e8e44814b03cc07c8055014a122407a8d96814b3c2c78384cd01e602f478680f90122038c0068ea1008602949c18756812311d40488f0681f302f478680f31e16038c0068ea10086002478480a50eae201407c8e45021a11d47838fbb05023dfc780867d1e2104360068ea100863c2c78480e3014a1d5c40284cb09cd03e624080dc817b3c2c071800d1d42010c00480bd184a391205ec0f3001a3a84004800111be36e476c818f017903ce0068ea10a1e3c12060c00d1d420024289852b27ae3aea059ce071e1d02462368d9708223c3c04880c10165024623688f90a26365c26f841109763c2c73f80e3099e024475d80f3018301542044091812200347508009000204040e38dc926060b5c3b380050e9e) (q (ReplayFast.packedGroup 6 0x1741ed81110bf22e345a986cd066e419c02b83fb160906ae2c88647017a01741ed87070dfe044436481ab0756313c835936907ea0e64418830104ee41cc3408001108220f41b8882110563e4c422870d0a3617920d5c6c900ad04e607780ba817b190408886d900ba1be411b813911b602f40124139835604442fc8237186e180453b81390386443c02e87070dfe09048358227144e2cfc9b4883121950906088860114ee17e402e813918a22f4c7c88b52846f039c08c41c381f204420d5c111021a017409c8b5518ba2f647c88b0a827304443838bec8223005c50d8a7f027202040d58a77150205049d580a910aa280453d86410682044453e41ab94fe04e45408a7b0bfe438442d873914fa49ac32383d325860b7492b84cf01de229c0e190f48273020453f82370272004453f8237035604e400b8a7d14ee09045408a1b14ba29240cf91c9001a115453c424194fe08dc53b80171126280211dc8f91a9e169ca4141ab846e29dc53f8141046e29fc11d8081140206ac539423b8152215400b8a7727a6286a11bc5ff0b4217c40c18a72846717c4a584159838e14740ac422f802e08a65028a1f27562a52112c141147508862c191990b1108762e5800081273ba40498e7b1d09086ea7e8240842b36cc012421382822a52107c20302b9080636782b0835347343fa84dd07720cdc3f087bd0e7a0f7c1f091f51fbe03ac0de81a882c747140e4949f246a0b7418484cf02c60f120ffc6c90c9a163c411882d1b5e0a742e7419f8c9a163c1b780a900824714a4f921107a6216c14e882d0e7240144229235099a03bc0cf408b83760b74045878101a102a637590e10152248c37386c50d8617ec63c40a98dce1b0c87080a903fe32a2054d0e101521bac29d90e10dc6313410082e281532a7c37590e1081647f405441ff8dce1b0c37590e103fe53ea104c1bb09a203b41e481638be6058a100c1551f2e15ea0ffc40b153d07de35d823a83e72d541de8b3e83db061c34241eb8d3a1aec9ec403b80760f020f2c03b05c1078601d822483bf00ec82741dd807645620e5c03b0bcd042601d8108838700ec4d241c18076426a0d9c03b102906c601d82b4835f00ec82a41a9807644fa0d3c03b1c4d067e01d8e1a833700ec88e418780761c920bec03b0e41034601d80d082f300ec3f9416b807642ca0b1c03b21bd058601d872882bb00ec42c415980761c8a0abc03b2049054603d8de481cf155404040bda51e0202050c017143d0256293927081273ba405082ab1dd501ee2858d1480df1b34882404b8076012a005c3a5001608da031c0bd0077005c037806321c223a437589130a1600ea037c855002e22543e39173113d018e46b8063114a227c0378093012a0e7c3e688712592230c2fc88d080df232430288d080c7020446881190aba017444a81190ac221dc091889f0077358c8b94031825e0cac09e402b865a00ac040903f0c5e1c6c34581870b1100ae0b386050c0e17dc0ab8031025e00ec03185ff065a01bc752815900f638cc073806702ce00ac1b7873107b63abc2b494c31d5a3ac428993531a0e3a6c0a88e990a5608cc53f41599c66039c033816700560dbc0ec873107b61534757856929863ab4758851326a6341c74d817d02a3024c26781c721620ca48478eb3198212dc751406f82ae17dc30385ff0c0a0cb40b38bf11336082c87c90910d86153c3728855103e3edc10f8283041a462424c856d25da505a031c7051a2a363c1d58bf1133643e48d891b6807718142ff860711da059c0ab812f0bee0cb438d832b1c1e08cc67384e302a100c60ab85f70c0e17fc302832d0e36059c8808d591b4e06cc037873102ce1fac0ea8031070a0e041c482830b5a00ec03185270b0e312c9c2403183aa0574018801f216a3c820abc6070bfe0cb40b3815707fa43140b090c52501055e3038167218a03dc6dc928082a318e43454145813a027c06480cb27e9050e04f82bc827b345468b8708825b25ac0918a14824f170c6fb41199aea020201ac46708d200d408c411b802e28a203bc6e30236148408d808100ee164449190e1231a21548238429068209543208b0080ef046c04089230cb217fc21486470dc627141e9926b07560c046d98076823714fc3018a8715224ad454541159f6e289a088c3250419043e0878641022202c605891da822345e44b885f9022225ec3648113134e0fbc4d94113885636a2088c97113e226bc4ea858f0672248206ec0dd232d043e38a810f20922612087c9710c0a262c215898f1b5217e44c4410d8c0229da07cc60514f903d61de924e811706ec04540b18de602c2030c6c300c103ce0df938881e324c407840e38abe091206fca3314ee18040408a8114fe037c003823f27ee17c42ff82a521c2216c39c8a7d14e605fc14c81a714e20f4c96192370cfe15dc07782dd09ce200c3fd87b1061a0ecc47f88fd1349037e2ff8a7d06a2037c06385f1034e19bc31e83d3246e37bc1d583011b662f74012829914e5037e2f885ff14fa0e5442a885b10a6217c3e387391f261f84071917301be30345858c57060e1a0c93083e30ca2193c1ef80f181da088206fca7d01e20f4c0069143077e2454604949f01be48d2078ca7d0c8619340d3935908423022071cbd9177e2ba4183949f0be22f4a06fc0ef099e0e2a06ec58f0c9a) (ReplayFast.packedGroup 6 0xc40168013001e1bf4381868b0d72511404e8ccf19da15a41338562813b015c37e86b9227615a42b18589031a34f423b8d368063004c00786fd0e061a2c30380570062511406c407d9bfa37fc23b8ce480631c0c00780130c0e17dc09b87a11b2e1bf43458f7f097d00b629d8030804f181c02b4013801e337c6e3802d00ae009c009809f1bc2000416d807d0e8202746f484cf0161027603e87410026009c66f8de100020b6c033809c80fb00b466f800f013e371c38286fd0e061af403e803d01f102c603387050dfa1c0c4a081791aa6071c6848d2d027a074401e8513021a054204fc0570102157c8d9409d9ad6072c6f44031a3660202016ccdf1bc211dc23e802d1bae30a46ec402d8026003c1414027801e36f2009cde104e6003c66f8dc7005a1aec35c860b08da004c4248dbd1b0636ac01880271bda183433740138d761ae4305846d049e003c1328dbd1b0633f43a58805002602741538dab215237b4a5884c909cd027667e874b100a1d0c3c2874120ae00fc0078dbd013e00fc0078dbd0d3a1c0c33e8ded289a52c49ad84e31bba376480c8041026a166411840138d761ae4305846d1b0633f43a588050e821f8c01f800f1b7a0984132869d0dfa1c0c04e860d12ba02c404f867d1bda52c49ad80e91bba004c6eb81d7190d02c634e8703054a041a04fd127017213a204ec6b9023900b666f85df005900c601f93550e962014854402d8bf602f402b401d8abe0202007c0f1005a0074007870311f2478c9df84be805b376400e805708ee378200ec7050e0600c400e827d05a50076018809d0e061a7404f862b0132007401683010d761ae435e824d1b5634046c186070bf6092c15588e511c20194471407f98d63282018c03100fe020437e828c80ff02c4018816708da003c046827704fa337c0008d83040600fc03f874120be04446e994291a5a0634851815082230bc496640b1806207c434c83e902ce11b400786a10d3e374c0888cdf04ee09f41c780011b06080c01f807f0e82417ca148d2d1b7615c40584111892e06440a84031801e1a6c35e815b02220094018411181f604440fa415b81e209dc35e812f0e0a1bf435c870302b626044b48161027a0c0435d869d0d321bf435e9091236e48c4a0b83251c8248dc32183f304ba162a0b0c6b9001e159c4e48de482b71af4097800f0d7205842b389c91aee05d468e41118d321a840e781cd072200c2074c69f087102c635d86b90535003e34c86a1016203a4007838e81e30a0466f400f816203c40aa800f0d7a0442007c00f07d202c4078852b030a504a078c0e901621a64350839281d302c413480f0816309dc07885fb00ae0a04018816701623782018c6bb0e0a1bf435c87030d7a00c2007c0f10bee003a058c27d0b8e337c0008d8301d211dc67c8dd90e82176482f90c91bd9003e07885fb00ae0a0413b80b102b6171c2898de119be00040748477090206ac6ec8de51ba617642958ded1a5a134400741ab8b3637aa058c0b102b606ac0ea81cf04fa0a046968d8319be43c46b541ab86320f5a058c15b016106162fd80f081631aec35c80b082b706140ad80f10d42147a0c2c0f10d42061407d8269201a07d20c2c08102c31bf42c4411d8cde250c6f640f18d721aec078860b27a20202088c12f02a10436248848b1bb237842238dd681f304bc09e40f384862afa078c2810e06337c3038de100ae120423e84771bca375c6ec91ad277e130a06fc5570101036666f80bd9bc211dc6ec40b185fa374a037c6cb077a3fba02bc24700ae29e2031c0170049015e540806300de02f402b8111002e2b3c302810d14fa29dc0588b4706b2030a031c06300de005c59f4063821a29dc120858f077a02f43648a7d0242396c435806b29361414031406f8222181406c8a49077a0cdc05e86c914fa1934090806f10d621b43da87c710621f048fa8fd118460df41bc837b0092040c1028253037e03cc39787750b2e41cc0b0840d293503660e18081146629cc0888d190c9a19ec1a885c7025e082c759866f1ab61ac40c140c38b1e193470988470fbe531c436886f01d607fc4108797108a20149e540bd8186090453e80bd0222037c8958227066a0ce45b386d90309030e00b8a1a817b02f40868a770b1e005c3648111048229f4326901b168e07cc59f82371c260cfc538886b09e2343a05ec11101b203e202bc641021a29dc02b80bd002e2d1c59f8acf16aa0ecc0788a7d060e0f7c3ed86331062030a05ec0bd023903c638386f9199a044205ec11101f2190405e8b0b00ae303418393d3019a1f6c41f83e307be1a0c17584d101e102f63208057017a2bdc3198c0b20ce0ce45df40bd8df2044438380bd199a29f205ec64114020334323863314f5015e32080570222017438380bd17da289a05ec707017a04442fc80570c7a29dc5f68b8f160e406c62840578386015c08ec63d14ed015e02b80bd00ba047459881ab1f222b6a0d5c0bd022206ac2fc8b8c823b190408e41ab822202f408c87070dfe06ac62783211b4e41ac0e788430cba0f6410f88ef05f60b2c14185ed2189047602b833f0e0e1bfc1238245023a06aa123c5f90221091619f8c57019e2c1202bc05703850906302811080af015c0d5c0bd00ba043453b8b55172a0cdc833864116150436300811080af044408680bd0356)))) (q (q (ReplayFast.packedGroup 6 0x21549e980811062207c1ed8011144e0454865939e82270ec41f081b7073902f618283ae8177164c2029344813b2c9c28790808043020400b83a9028202a442a881f0b66002c37a80bd013a12bc7f184230b6e1634010409d802e0ea404e8113044e002c37a80bd001b27fc50989fd141a283c323800c813b005c1d481410152215440f85b3013a42042db8a270b1a1bcc05d811d045212bc010d45103060bb436e8021043217ec05c409d8226005c1d481410152215441885b3084616d408e8a27143e1bd405e809c823b3f8c1144113802e050405488550f6a207c7db85b90b7a1a4c2118355144e3f8c005411185be055a087c017145904369e9811a820f4d2c07cc0f9010207c40f4855702aa1064a0c40f9810207c40a0802703b22ecc5c08ad91fd503d6320808680bb02a402e4083a18a020c0f384c681e715844b4855d2122043c72040f1a12204b44cd901b282d03a6301805c801f003c78e40dd801e049a06cc00f08a502d600780b4819f003ca3b40c3801e261a05ec00f1ae502ee00794728173003c20940b1801e4b4a043c00f1f9d01960918a168097012c1fc40418b2e02a442d873906de37d4322945900ca081402080ef010d028658e8b25162e067c593408781761d7a03ec12321e6453202ec05d00fa021c00585a1013f17c40c1408780ba17c492480570a921b944298f9300fa021c51f8ac3156e03cc07a8a54810f005c03e805d0be2015c2a4809f24921b9442a88310cde00643c4800b1be60c040438a45157a165c5e28a2c810f020438e805d0be2005c371919d075636cc110812f09ee021c9bb899a813f28a455f8a41183e2ae204eca29145a27e450b8289274101f62ff805d828201740138a3a80bb015c02e807d013a05042a4809f10aa1ed484891de813f3feca0e409d95c2020203ec05d0282288a03dc29100ad00ee68c8080805f43ac19c802e80270ecc00991c8805b0c1c3ee400b80162a74040802d0ac21c542c1403180162a72016c02d12e900a62158056801701ec3068a9f001600c454a80a124622814014803b1536067c54b8269000220d48e48a4c8077020445580a1153e27641b08a970076293203dca9f001600c454a80a910aa02849188a050c82207c54c90830682015c3038a9a8063002c2ff8a9b005202a44298f93153e293496480308017002c53082130bfe2a7c51b8a9b0772532c018c5f1152d00be42f87e110aa1f1c795910717b64b72016c017143e00b44ec8887149900b654e802d0c12015a016c02d002e287c54e89d90a9e1ba442a8807005e048c80386950a2210ac2f88a94805f2a5c0168a9d13b2005c2a78a1f024645345fd821f0d2a1cec211842b152a17fc31e943b1536129454c402d810245e40168a830a8a002c040846d02ce17e40c0802f152d00b604085551506181430085f915362a5454b8113153d00a60058a60804b0374061400b810200c403d870700520284005802d004a2a7405488531f26216c39c885510621ed454f86c107b648e493586471b3e495c07781c9099e4944405849b1abe184c46e8693204e0d5203dc0290e3a009454e8a9f0062191c91740318062002c012822f153900a601680111531002e005807b1529002e0058a9b001e02041d2871d130e009454e802d01522154193820d1531002e040800b152a003c040871d005a009454e80a910aa2a7c014864106822a62037c00f0c6a1bcc7e78080804b0204050802d023234644ba8017025e15540918d17115e0092016c06f005a2a72037c06f042601ee005808080df084c54f86c100de005c5028a1f146e0cdc8b787c910da293406793a301ea0a143219359153101be0168a9d042600c62ff8a9a805b00b408c80810aaa2a0a016c1190102158454f80a1146e25d493d83370f661efc0378a4c804f0dbc0a08a65004e0dbc0a08ab4804f0dbc0a086c7004e005c373885310be3e4c0d48a22804f02041dc94cb0d8e35340ec91ab06de050455840138d820f4c80192cb0e6e195402482a711d5003e009803119de004c016808d001e14ec01386990d721a7c24785fb04f237b46ec8535043a2fba018c07b001d00b66f08057001e11d423d8dd9005a375a007c027001e1bf4381868b0062004c35d86b9013a182c13c827f0b8e01f40c78de4813b004c24b8de48063009c009800f0d761bf435c87030d1600c424b860b04f209fc2e38027001e360c6f68d2d1bd237846de800105be13740e380ef041d01f6009800f218a360c6de800104ae3402018c031004e003c37e87030d161a6434f8e251b96350429985831c42386470682df09ba01a40e3867d01de32142b788f908da066a018c43d004e003c37e87030d16004c34c86b91bca125c13c81ea804f009c040402d80261aec9e04027805a015c0078dbd1bc203bc01380130d761ae4305827904fe171c2ec80011b06376416d82570406133423a846f1a0205746f28dd7218a237c0c78d6b037234b2016c0130dfa116a013c0130dfa009c24b802d1bb253340118dc50b1100b60098027092e015c6f0846f1bae237c8d540279bc2379401680271bb100b60098f7f091e375c23d8056804f11d4013401399be0274018802d0026003c37e87030d16027c6f0802708fa01f47bf80bc80fb380c295807c813f1a6434f8d3d11521e8402b8f7f08fa34ca04ec0130c0e) (q (ReplayFast.packedGroup 6 0x643068097003e022c009867b003a02a4532802f14a10076013822480270064045860d012e007c5588a650026294200cc01f156a013c00c804100e6007c04f8057020e01dc5588647003a0c2a04fc01f0a922ac4532951714a10106045867b003e22e453291110081022e00f8ab480ff160440940418d82003415283d31c7e353439b84dd037a0102027c0c1001b002c006809f00fd003603f80e9011601fc2ff836f001a013c52a8a5707b643844298f9310b61ce4360926b251a367c92b82dd099e07241e280ef0fa62274068404f8116438442a87b500fe17fc04b8fd10c0617c402b85490a0e002c0558299009e2adc25a8a8a809f0ce45cb861714150036005808b00fe17fc04b800d0142015c2a485f10156013c051861714d102ae870885b105a21544188ab9157e18ec9bb84f71519013e0518a671142013a051d0e110b61ce41dd830724d62ada04fc5a10bfe027a045c07f01d201fc2ff8ac70116296c03f80c70152215441887b5012e0ce47e885070be202ac55e947d1585022e537808b1222028c57a408b8152217c3f0885b0e721fc442a87c70f6a01fc04b83391fa2044c05e8123024a180c2f880570a92022c287850701560f8c930868301da13440e081df00da120a055cb23172e2c9a045c07f015221543da809721d618f42f88fd1024a217c3f080bd06721f1c2ff801f0c1a1684045826f11d6308c1d0800b0756068c6138d6481470dbc054885b10be1ce43f092610d060f8c91e82eb04110286301807e805f21543da802e80ff020404e801f00fe2b84532407f803e025c03f8ab514123bb4528408d811a157ca80407f810202742a4805700fe007ca828027014228ec046853b002e4d2c10d81db00ed028604e853f003e03e4543407f8a92015c04e80a1011a14ec00f86e300fe03e40d040a18a92015c04e9505004e152402b853f003e2a1c9948a3a813b025c00f8ab512f21b044438a50812f005c00f8a23002e17c42ff80970b42060c50f4097802e025c2ff8a290c0608fc02e885b0e72001c38085f10c7e289c05b8301059a0a146fa8a24812f005c04b8a2701d202a44298f9310b61ce4416885510620dbc08786c1143e27e404086f50bfe28a4323926b251a367c92b926106020c0c18481c90756133c8078287013a144c44881b2813b005c2f882151699025e00b85a1143e17bca2885ff0ab208ca045c5a10152216c005873926a24982043c0eb011501ce00f8aae809f02a442d873906de058ca65404181d60442010c0870101007e00f81410152215440f80410139007e00f81412412088c11580a910aa207c0208057084e002c02783510f8e1ed41b78021054a025c7e8808121f2102c54580a1156e09a4000806b04b201cc3c78d4b0206061a050c01f028202a4429858f0401025e52a804f808216cc198800a8083008432086070142013c0a28457095e0104a10404f8142050404b804f011a16cc00f83510042041c0b3846d054a01dc04084370abe038c0999187051e12ec96b40a1828202a442a801f012e047c3da8fd11499025e02780a30282013c04b8099004202ac05080ad0c8208d40578313006d02be046814d033206742af918503f63ebc05793ba8147541404040a1812e013c236801f028202a442a808d265201dc0508423086212ec6c880810456157c72c8f6305162ffa050c04f02824ca401080e30101025e04b804f028216cc083808d009e059c2368021054a01dc00e828e812f013c0a080210c8208d40468081086e157c26191d10285013e0278607028202a442a87b5003e0d5c3498fd10042207c2db84230eba296c0a080a910aa00843208a4d095e29541a08a56809f0084320860701022f7421b801f06a2050405488531f26215472091b7033e0d04360899b21f21bcc18980d901ea13bc8d7920906a608d439984fd08962932020c2972289007e00b81410152215400f8a27004219040208a29068228b2020c017003e289c0a080a910aa0084192820d0101007e00b8897002e050401082350082007c45b8a1e808301043208037015a53b450f40418956287a010c02102820104027808100222832027c017008200840a080a910aa02049e9804e808302040208021065a0504054820d10a901060868141015221543da881f002e010404b90810a1e2b4a04bc10d004201040a08b2500222c4a020c10d0146010459380bb15e1010608681410152216c39c80a30082025c33f8855103e2c7c2fd809da106015a020c021021a05040548855103e0f6c2d985c71b5e010405040978146025c0a0810d015221543da881f02363f4404e80bb812e050405488550f6a43ac115810d1fa2028c3e3881f10a60dbc2d986c10176049c08a80a0824f1b0405488551062214c2c88647268a4a94277849b023b15bc005411b814600840a0810d01522154418881f07b62bd45788fb7290e4fec935411584d200040398d4b1846040c0d840a38146008204bc0210282005c0868ad5033e2b441348001159a045404b8a26822b0504054885b0e722154418836f07b6495ca43813924d50436010814101522154418881f01024f4c08d810d002e004451381152102191c324864516c609a40008b452192422c3c7840312bd04360a080a9021a215208dc141015221549e9811b0042005c0a080a910b61ce4340867f01de) (ReplayFast.packedGroup 6 0x9400e8e5700a23d32005c0070006001400b800b1d5a00340fc8ff922f2018423480911ea90036040800b1d5a001400b800d000e000c7208969235e18042fc909107e60334079400da3560202005c003002e378c01886ed001618042fc8d97098212fc319800f1865002e00b8de31eaa01b40188f4d00f643147e4800d266209fc1408e8f04f23b8476280db1de601147988047000206e416d8257005e029a002c01702ce378c002806f00724c9c0168023001623e40158031985e524400186ed0b7e02c2005c0311dc200e400293271a12002a011c00322f2008a01cc003007245e4040403980623b840e6816703a2057c08b8012806301bc00b80051cae059c0bd817502de3d8c756805f00f614ac0d680d523a6118a011c007002e001472b816703f204bc77081751d59001600b8005004601047568167025d008e001802301ce000c3048003002e059c0068ead03a23b4408190c526da3a3c1b78605008646dc72085f904f209fc09f899b00023bcc7aa80310362531a011c017000a3b840b38f6302e205dc7628ead001b042c0984005800600141b781670c124f74862827905023bcc747800100e23cc2002c00301ee059c00291790c1240249ee9331218a023c0f78ec51de63ab401180391e9a01a40808f65038e00347aa85f908cd003620084d904f20a040008f3122a2080c16d81ae800b000c0b393730006059c07b8005007218240474005800a09e40004005800e000c0fe8ec5000a3d8c0b68ead0c1200b2002c00703fa3b140b3936f039e3d141ba82e725a203dc8d280051da204147b281b511be3d3403b8ef304f638048a8848d001a3d5203bc375036243bc1ff84010f263d547e3848d08c6144c0a54021a2f2000a004c0091d52008475640738d921b2c544406f8c12000a02cc6010005001e040800300b2001a013ce33004e3aaa031d2a700c63cfa032c1cf07ad018e0108f4480c317e4001404b8c0a000a016cec51ec605cc0b88e571f923b82015cf4d1cae00ac7aa40198032004a003c601000d0046719802b1d55001e08c85550c1217e400b8007025e00447548ead005a0084755813f1c65004600b812f000e17e430481190aaa4a9c7558ead004e38cc14081ef11be0ff40414007802e001c0f8806f0c0a005c00381f100de004409691b7009601761de80568097005c00381f100de17e44cd805d1c8246dc1f986c90e1e21ac436881f1042411430090910b1e44e40168844800f005c00185f90232155402c899b236e0044096805700960ef44b4800728da048443687c11f8a2872025c00300b2004438e8da7002e17e430080f08023005c02c8fe5023215542fc86050022018c1f9804a80bb005c08f8609011a01ba02cc5610231015e032896c809f006408e404b8cde37ba022ce8f1e620ab477940419d8a05a47704031887e015a017c44100ad00b62378056805711cc02b402788ee015a012c47900ad008623e8056803f11fc02b401d88e2015a00dc44300ad002e2b9800a803313dc005400d89b20562003c0170055000e0408031003e1bd400e80f5005a00bc001800d004e001c00c802102760ecc00d802500ed006e01880070032007c010813b00e612bc2b786b5017e47ea003c0030042007402e801f005a00bc323800d010200c437a80f5004e0ecc04d82850c82001c10886cb0036517c1b6402d810200c400e864100ba02d200ec007002e02040188003001a01f425580b3003a00bc31c80b50752181c18f832d0bee04ac97e8db3003201bc03f401d800e000c006807d044e007c0188081003a0064010813b00e600440168026803b007c3238003001a164403e80070082012c0104007802e0072001c5ff005e17c404080310c7a16cc33d807700b2059c301804f014a00643378597008a000c11c80610b9a20a44108831108249148398681050a126c18084c3097e170c77e808b1cda42fc65c8006811700fc9d482a7040a50fa001c5971a16102c24d8003243241ca022c0770b2e015c0188081087a01146d08d0b09ee425c2ab8531093646f423a84770b0a1dac7394045808a01da027c6430bde013a02cc67b0062005c097806f00b216fc0c1808a80b30164045c04f0cde3aca03fc227202e0d6a006c00d156501f60068a10808b00340224077801a2aea039c00d148501be0068bf080bb00342a0404f801a250a020c00d119900be0068ac4804f00345364021801a296200fc00d159100760068a2a803700345474019801a2b02009c57100150036006801b0c06015c009854f047e017442d882d10aa201c3da800727ee17c41528097003e048c03e800b02fe0d5c19d8695067a1444026842504621e0c0be81a711aa231ca1b88be8027003400d8603047e01744298f9310b61ce400393f70dee015c2ff85f10c7e004c04b802112ea05fc2a4898312f625f400c80fd12d9006e04e8013801a005c37180130c7e08fc00380e90bfe1bdc9fb801b0dbe13fc1a1871f045a1eec0fb834c803700340098603047e01744298f9310b61ce4416809700ae1524074800727ee1bdc2ff85f10c7e0084005817f0032006c5488a89151603f4525401b80161524278801d1586006c563401d8cde020400682a5015612d455b919d0c8e49ac92b8f6b0602078c03f4019801a0a945378a691142078453540138032004c037800c8027))) (q (ReplayFast.packedGroup 6 0xac00e8017236e04bc010800f06be0164030801f0c8208e4008800480070a94040805900c20084015801d003e005c320823900220064848899b1c82000c02b850102460ecc00540198102001c030802b003e008411c801100b2005c00e812f001e0d7c002cea922d200940024011802e00ac00e812f00b2007c014909100224314140827f04f2004c000400980120012009c00706de3a9473a80711d3d001e01580070026037c9848018802700ac009801d0101004e003802b012a36ec00940078102018401380210056007400f8007027e11a432e80631c9d001e015801d002e00b40138021003e00bc01880330122394c7a0803d1086001c3a28ede8067005c015801d025e26642308843000d00c6017802d004e00ac010801d003e005c7618ebf0122210c0038998805f00ac00e8017005a04b44cd91b7004e008400f8033000200c401785cb1d7e3b2432e804b183100c6015801d003e00c47614033a18a005c424827104ea024c1659416806343147a08e8d1086010c0038edf02d206e4187402f9336024400d85cb02d24a4c006402d804e005c015801d025e008400f8ea71d3219744218469000e3aac74e81b9005a431413f828104f239d40258e9f1d4a00040708c1904060794759402d802e00ac00e812f004e3a9c010801f0cba11a40024027802e00ac00e812f0042007c0168e99005e38cc004801700560074016812f003e3a640178005804e0012017d0c51cea09fc14082791d3e3a94a718000805b46dc02e812c804b015401288f68057020400a8582800703cc0014007800e24da012d3730005008e00383a8803f1574001401d8ac2000a00ac7150005003e36c8002801b001c52f400b800e2862002c0030c12000c002803b00150016007827f00060054002800f001600342ad8de3002e1bb42fc860108d201ec06e834f2435005613e800e800b001c26480d501ae3cc41e7801d002a000416d806b001a002c002801f02f205ac3a083651d8a063c0c4818d1cae3ab46c48ee0803f003400581c503763b140c68ee0803b003400581a501d6065c770401584e6003e00186050006001c005800d0ab600541278023050617e4300801d288a11a49538f670196035c062800e803b000c0038015049e008c0068ef31cae00fc141801d1eba002c2b08f55080e007c770818d032603ec7628ead291e04247a240238502008a007c0d51e9a0ccc00786350475008e001800d0016063c76281951d5a04047798049032e3b840dc801d1eba0054101806b0ab63cc416d80eb0bf230ac7aa8e0b08ce3d9c7c183ff035d007e72b8f5d1eaa0014072805300f10076001800b001a156c47c8f551de60054101824f00c200747988283031e065c7628ee1037203ac0f28f670cde4f7c427860d1e8a4eb4791401d8006001c005800d0ab623e47aa80050502395c03d84bb1d1e379c66882a50e8208f482f88731ecd0056000827900063bcc00680051cae019c37682770bf2180479881a527521d043a187e30e9e00547aa807b22d2500c22c8e8f0132016c25d84bd006e3d741ff841509a6127c00e82d11092183a00ec60d04ca0a8c337860e802b000c005800d0ab6378c70588f9006a033c7b38f5d04ca085c1bf82df1a563b140e28f44801b000c2fc8f63001a365c00a8e57003e3d3402792a6802b001c0068279000209fc779802306de0054234846701aa140c019816513550056001800d1b2e002c7e080150dfe02240428601003a2f3c0128f4d1ece003c312814500ea053c7de40238006003400586050112021400e80251ece00ac9538f4d0c02008c007402b800600740128f6705d2254c3c98fc700560354065820300d6365c7ae800b0c023f0439386ff1e9a100c026800f03da353c07f80748057002c0028469287a144c0a981b502923b12012c4e30ced008e0058d9700463a042334023800638447e0401d8006365c00580c901a6035c234846517d218047e0841b1e9a1bfc6a7866f1ece003e0148128801b3d8c0058f55004a007472b8f4d05023cc4006827904fe12ec0008ef31eba008c015829d001e3d1417f82f71ece3c8c30785cb0ec100ae0018f551ec6009472b800b0c0209e413f8ef3003a3d3425d8f5d0046034c2038001040645a41408f3100aa378c1b7802b1dc200b40b286d729ee02e2016c0eb00023b144d581b905fe07947b3402b8002080c036818b03223b144d58ead02020bfc02481871ece1e3c4394023800e3d8c0128e570016008c1b7802b031601944d5402b800e008c1b784d31ec6009472b82811e62000416d80051dc203ac0158ec51356146471183d703a63b42015c00709a601b40028671010e3d12011c0071ec6009472b82811e62000416d800b053a1e4c8028fc7001e3d140118ee101d60a840da83d4804700140c581911d8a3ab428c8146801f101c16d800f01d63b840c581911d8a0424756400fa06e401426982a103ba06ec762818b1dc100360018f63004a395c302828122a23a3c798806d001609fc779804504f2000416d820304ae4e744a98873005e3d9c337860d001a0be417f8f231e8a081c1db8798801b001c1b7800105b619dc2818f651e8a26ac0e4818b05de0f74770400b802e00144b4800b025e4644756400b800600340059370801b001c001800b1ec607e47fc871522f21bc436a84691eaa) (q (ReplayFast.packedGroup 2 0x433780230185000600b802b0102007c00e802100c201640018005025e00040034005a36e505c1f990911336390403980290009001e0048e328003005c0158081003a04bc0018061003e4314140827f04f20004009941707e61072002d1390b1e207440f8819107e1734930801b0019000e00380810006) (ReplayFast.packedGroup 0 0x4b0006020400a8061002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38349 : (runProg 6 (evenMask 217) (s38349,get4 s38349 0) p38349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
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
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h84 h92 h93 h102 h104 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s38349 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,(R (R Z4925 u14 14) u78 78),Z811,Z811⟩,⟨(R u1 Z1663 1),(R (R Z5583 u93 93) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6612 u104 104),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R Z166 u20 20),Z4028,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5001 u14 14) u78 78) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1836,(R (R Z5817 u45 45) u48 48),Z1836,Z1836⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6965,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4389 u45 45) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z5249,Z1182,Z1182⟩,⟨(R Z2131 u106 106),(R (R Z6062 u28 28) u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3203 126),(R (R Z7578 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4749 u14 14) u78 78),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1379,Z5437,Z1379,Z1379⟩,⟨Z2499,Z6360,Z2499,Z2499⟩,⟨Z3472,(R Z7823 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z869,(R (R (R Z4945 u14 14) u48 48) u78 78),Z869,Z869⟩,⟨Z1706,(R Z5642 u127 127),Z1706,Z1706⟩,⟨Z2758,(R Z6690 u111 111),Z2758,Z2758⟩⟩,⟨⟨Z247,(R (R Z4069 u14 14) u78 78),Z247,Z247⟩,⟨(R Z1074 u93 93),(R (R (R Z5036 u14 14) u48 48) u78 78),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R Z1895 u38 38) u45 45),(R Z5841 u48 48),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u121 Z2953 121),(R (R Z7097 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u42 Z450 42),Z4490,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u84 Z1219 84),Z5305,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2212,Z6172,Z2212,Z2212⟩,⟨Z3317,(R (R Z7645 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R Z598 u92 92),Z4811,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5480 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),Z6428,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z904 84),(R (R Z4963 u14 14) u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1771,(R (R Z5680 u45 45) u48 48),Z1771,Z1771⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z6796 u28 28) u92 92),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4102 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,(R (R Z5052 u14 14) u78 78),Z1114,Z1114⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5864,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u57 Z3019 57),(R (R Z7249 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z512,(R (R Z4624 u45 45) u48 48),Z512,Z512⟩,⟨(R u57 Z1250 57),(R (R Z5333 u48 48) u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u42 Z2246 42),Z6218,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3351,(R (R Z7734 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z719 7),(R Z4842 u48 48),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1569,(R (R Z5513 u45 45) u93 93),Z1569,Z1569⟩,⟨(R u116 Z2598 116),Z6500,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),(R (R (R Z4983 u14 14) u45 45) u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1808,(R Z5706 u127 127),Z1808,Z1808⟩,⟨Z2848,Z6849,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z337 7),Z4236,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),Z5218,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R (R Z5992 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3069 u127 127),(R (R (R Z7448 u28 28) u92 92) u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z543,Z4716,Z543,Z543⟩,⟨Z1322,Z5409,Z1322,Z1322⟩,⟨Z2287,(R Z6284 u111 111),Z2287,Z2287⟩,⟨Z3388,(R (R Z7758 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4886 u48 48),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5558 u93 93) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2651,(R (R (R Z6550 u28 28) u92 92) u104 104),Z2651,Z2651⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3712,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z825 1),(R (R Z4931 u14 14) u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1674 1),Z5593,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6632,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u84 Z184 84),Z4042,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1032,(R (R Z5024 u14 14) u78 78),Z1032,Z1032⟩,⟨Z1848,(R (R (R Z5822 u45 45) u48 48) u127 127),Z1848,Z1848⟩,⟨(R u116 Z2922 116),(R Z6987 u104 104),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4408 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1198,Z5256,Z1198,Z1198⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z6084 u104 104),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z7591 u28 28) u92 92),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z576,Z4779,Z576,Z576⟩,⟨Z1386,Z5441,Z1386,Z1386⟩,⟨(R (R (R Z2504 u104 104) u110 110) u111 111),Z6372,(R (R (R Z2504 u104 104) u110 110) u111 111),(R (R (R Z2504 u104 104) u110 110) u111 111)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3786,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,(R (R Z4949 u14 14) u78 78),Z883,Z883⟩,⟨(R u42 Z1720 42),Z5647,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2769,(R Z6708 u111 111),Z2769,Z2769⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4074 u14 14) u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1079,(R (R (R Z5040 u14 14) u48 48) u78 78),Z1079,Z1079⟩,⟨(R u102 Z1900 102),(R (R Z5846 u48 48) u127 127),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2957 121),(R (R Z7129 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z480,Z4500,Z480,Z480⟩,⟨Z1224,Z5310,Z1224,Z1224⟩,⟨Z2223,Z6188,Z2223,Z2223⟩,⟨Z3321,Z7659,Z3321,Z3321⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4818 u45 45) u93 93),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5490 u48 48),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R u121 Z2547 121),Z6452,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z909,(R (R (R Z4967 u14 14) u78 78) u93 93),Z909,Z909⟩,⟨Z1787,(R Z5689 u48 48),Z1787,Z1787⟩,⟨Z2828,Z6825,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4111 u14 14) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1121,(R (R (R Z5056 u14 14) u78 78) u127 127),Z1121,Z1121⟩,⟨Z1977,(R Z5871 u127 127),Z1977,Z1977⟩,⟨(R u57 Z3029 57),(R (R Z7256 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z518,(R (R Z4646 u45 45) u127 127),Z518,Z518⟩,⟨(R u121 Z1271 121),Z5343,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2256 42),Z6236,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3357,(R (R Z7740 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z725 7),(R Z4869 u48 48),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1579,(R Z5517 u93 93),Z1579,Z1579⟩,⟨Z2629,(R Z6516 u104 104),Z2629,Z2629⟩,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z4987 u14 14) u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1816,(R (R Z5795 u45 45) u127 127),Z1816,Z1816⟩,⟨Z2855,Z6859,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z341 7),(R Z4311 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R Z5223 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u38 38),Z6008,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7502 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4735 u14 14) u78 78),Z547,Z547⟩,⟨(R Z1338 u92 92),(R (R Z5423 u45 45) u93 93),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2292 u106 106),Z6308,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3425,(R (R (R Z7763 u28 28) u92 92) u111 111),Z3425,Z3425⟩⟩,⟨⟨Z791,Z4891,Z791,Z791⟩,⟨Z1640,(R (R Z5563 u45 45) u93 93),Z1640,Z1640⟩,⟨Z2665,(R (R (R Z6558 u28 28) u92 92) u111 111),Z2665,Z2665⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R Z4935 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z5620,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2738,Z6652,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4057 u14 14) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R (R (R Z5028 u14 14) u78 78) u127 127),Z1049,Z1049⟩,⟨(R u116 Z1858 116),(R Z5828 u45 45),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z2945 57),(R (R Z6997 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4417 u93 93) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),(R Z5292 u48 48),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6124,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7596 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z583,Z4790,Z583,Z583⟩,⟨(R Z1390 u92 92),Z5451,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u57 Z2512 57),(R Z6392 u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),(R (R Z4953 u14 14) u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1739 102),(R Z5672 u45 45),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u126 Z2803 126),Z6727,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z4093 u14 14) u48 48) u78 78),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5044 u14 14) u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1909,(R (R Z5852 u48 48) u127 127),Z1909,Z1909⟩,⟨(R u121 Z2961 121),(R (R (R Z7134 u28 28) u92 92) u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4511 u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1228,Z5315,Z1228,Z1228⟩,⟨(R Z2237 u111 111),Z6200,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3326,(R (R (R Z7692 u28 28) u92 92) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4826,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1556,Z5496,Z1556,Z1556⟩,⟨Z2556,Z6464,Z2556,Z2556⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,(R (R (R Z4973 u14 14) u78 78) u93 93),Z932,Z932⟩,⟨Z1792,Z5698,Z1792,Z1792⟩,⟨Z2832,(R (R Z6840 u28 28) u92 92),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4115 u14 14) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1126,Z5203,Z1126,Z1126⟩,⟨(R u7 Z1987 7),Z5964,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),(R (R (R Z7357 u28 28) u92 92) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z525,(R Z4665 u48 48),Z525,Z525⟩,⟨Z1288,Z5354,Z1288,Z1288⟩,⟨(R Z2267 u48 48),Z6252,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3375,(R (R Z7747 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),Z4873,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5523 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2637 u52 52),Z6532,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z999 84),(R (R Z4993 u14 14) u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1820,(R Z5800 u48 48),Z1820,Z1820⟩,⟨(R Z2873 u127 127),(R Z6878 u111 111),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4346,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),(R Z5231 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6020 u111 111),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R Z3120 u92 92),(R (R Z7524 u28 28) u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z553,(R (R Z4739 u14 14) u78 78),Z553,Z553⟩,⟨Z1352,(R Z5427 u93 93),Z1352,Z1352⟩,⟨(R (R Z2344 u110 110) u111 111),Z6324,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3437,Z7772,Z3437,Z3437⟩⟩,⟨⟨Z803,(R Z4897 u127 127),Z803,Z803⟩,⟨Z1652,(R (R Z5570 u48 48) u93 93),Z1652,Z1652⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6572,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z4939 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R (R Z5631 u45 45) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6674 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4061 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1062,(R (R (R Z5032 u14 14) u45 45) u78 78),Z1062,Z1062⟩,⟨(R Z1866 u104 104),(R (R Z5834 u45 45) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2949 121),(R (R Z7043 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4464,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),Z5301,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2198,Z6136,Z2198,Z2198⟩,⟨(R u126 Z3304 126),(R Z7627 u111 111),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4799 u93 93),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1461,Z5475,Z1461,Z1461⟩,⟨(R u57 Z2522 57),(R (R Z6410 u28 28) u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3517⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨(R u84 Z894 84),(R (R (R Z4959 u14 14) u48 48) u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1757 102),Z5676,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z6769 u28 28) u92 92),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4097 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,(R (R Z5048 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u102 Z1956 102),Z5857,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7192 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z496,(R Z4596 u48 48),Z496,Z496⟩,⟨(R u57 Z1242 57),Z5324,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2241 u111 111),Z6208,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3335,Z7704,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z710 7),Z4835,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1560,(R Z5505 u127 127),Z1560,Z1560⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6484 u111 111),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z941 u20 20),(R (R (R Z4977 u14 14) u78 78) u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1797,Z5702,Z1797,Z1797⟩,⟨Z2837,(R (R Z6844 u28 28) u92 92),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4120 u14 14) u78 78) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),Z5209,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z5980,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),(R (R Z7413 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z535,Z4683,Z535,Z535⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5389 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2277,Z6264,Z2277,Z2277⟩,⟨Z3382,(R (R (R Z7751 u28 28) u92 92) u111 111),Z3382,Z3382⟩⟩,⟨⟨Z758,(R (R Z4882 u45 45) u127 127),Z758,Z758⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5531 u93 93) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u116 Z2645 116),(R (R Z6542 u28 28) u92 92),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3614⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z3976 u14 14) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z4997 u14 14) u78 78),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1827,(R Z5810 u127 127),Z1827,Z1827⟩,⟨(R Z2877 u127 127),(R (R Z6936 u28 28) u92 92),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4367 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5241,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),Z6044,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3197 126),Z7535,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z561,(R (R Z4745 u14 14) u78 78),Z561,Z561⟩,⟨(R Z1363 u28 28),Z5431,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z6340 u111 111),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3449,(R Z7787 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z4921 u14 14) u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1656,(R Z5577 u93 93),Z1656,Z1656⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6592 u111 111),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3694,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z4928 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),(R (R Z5585 u93 93) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6614,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u84 Z179 84),Z4030,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R (R Z5021 u14 14) u45 45) u78 78),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1842 u52 52),(R (R Z5819 u45 45) u48 48),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6972 u28 28) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4390 u45 45) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1186,(R Z5251 u48 48),Z1186,Z1186⟩,⟨(R u42 Z2138 42),(R (R Z6064 u28 28) u92 92),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u126 Z3204 126),(R (R Z7588 u28 28) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R Z4750 u14 14) u78 78) u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1381,Z5438,Z1381,Z1381⟩,⟨(R (R (R Z2501 u104 104) u110 110) u111 111),(R (R Z6362 u28 28) u92 92),(R (R (R Z2501 u104 104) u110 110) u111 111),(R (R (R Z2501 u104 104) u110 110) u111 111)⟩,⟨Z3488,(R (R Z7834 u104 104) u111 111),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,(R (R Z4946 u14 14) u78 78),Z873,Z873⟩,⟨Z1712,Z5643,Z1712,Z1712⟩,⟨Z2761,(R Z6692 u111 111),Z2761,Z2761⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4070 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1075 u93 93),(R (R (R Z5037 u14 14) u48 48) u78 78),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z1897 u45 45),(R (R Z5842 u48 48) u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2954 121),(R (R Z7108 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u42 Z456 42),Z4492,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u84 Z1220 84),(R Z5306 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2213,Z6176,Z2213,Z2213⟩,⟨Z3318,(R (R (R Z7647 u28 28) u92 92) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z599,(R Z4812 u127 127),Z599,Z599⟩,⟨(R u126 Z1539 126),(R (R Z5481 u45 45) u48 48),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2541 121),(R Z6432 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z905 84),(R (R Z4964 u14 14) u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1773,(R Z5684 u45 45),Z1773,Z1773⟩,⟨Z2825,Z6798,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4103 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1116,(R (R (R Z5053 u14 14) u78 78) u127 127),Z1116,Z1116⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5866,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u57 Z3020 57),(R (R Z7250 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z514,(R Z4630 u45 45),Z514,Z514⟩,⟨(R u57 Z1251 57),(R Z5337 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2250,Z6220,Z2250,Z2250⟩,⟨Z3352,(R (R Z7735 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),Z4845,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1571,(R (R Z5514 u48 48) u93 93),Z1571,Z1571⟩,⟨(R u116 Z2602 116),Z6508,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3579⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,⟨(R u84 Z947 84),(R (R (R Z4984 u14 14) u48 48) u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1813,(R Z5707 u127 127),Z1813,Z1813⟩,⟨Z2850,(R Z6851 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z338 7),Z4240,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),Z5219,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),Z5996,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,(R (R Z7449 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨Z544,Z4724,Z544,Z544⟩,⟨Z1331,(R Z5411 u127 127),Z1331,Z1331⟩,⟨(R Z2289 u106 106),Z6292,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3390,(R (R (R Z7759 u28 28) u92 92) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z4887 u48 48),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5559 u45 45) u48 48) u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2655,(R (R (R Z6552 u28 28) u92 92) u104 104),Z2655,Z2655⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3713,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z828 1),(R (R Z4932 u14 14) u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1675 1),Z5594,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2713 116),(R Z6636 u104 104),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4046 u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1038,(R (R Z5025 u14 14) u78 78),Z1038,Z1038⟩,⟨(R u116 Z1852 116),(R Z5824 u45 45),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2928 u104 104),(R (R Z6992 u28 28) u92 92),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4409 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1202,(R Z5257 u127 127),Z1202,Z1202⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6104,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3231,(R (R (R Z7592 u28 28) u92 92) u104 104),Z3231,Z3231⟩⟩,⟨⟨Z577,Z4781,Z577,Z577⟩,⟨Z1387,Z5445,Z1387,Z1387⟩,⟨(R (R Z2506 u104 104) u110 110),Z6376,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z884,(R (R Z4950 u14 14) u78 78),Z884,Z884⟩,⟨(R u42 Z1726 42),(R Z5649 u127 127),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2770,Z6717,Z2770,Z2770⟩⟩,⟨⟨(R u102 Z289 102),(R (R (R Z4089 u14 14) u45 45) u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1082,(R (R (R (R Z5041 u14 14) u48 48) u78 78) u127 127),Z1082,Z1082⟩,⟨(R u102 Z1902 102),(R Z5847 u48 48),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2958 121),(R (R Z7130 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4502,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u84 Z1225 84),(R Z5312 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2224,Z6192,Z2224,Z2224⟩,⟨Z3322,(R Z7682 u111 111),Z3322,Z3322⟩⟩,⟨⟨Z638,(R Z4820 u93 93),Z638,Z638⟩,⟨Z1553,(R (R Z5493 u48 48) u127 127),Z1553,Z1553⟩,⟨(R u121 Z2548 121),(R (R Z6454 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z910,(R (R (R Z4970 u14 14) u78 78) u93 93),Z910,Z910⟩,⟨Z1788,(R Z5691 u48 48),Z1788,Z1788⟩,⟨Z2829,(R (R Z6829 u28 28) u92 92),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4112 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1123,Z5193,Z1123,Z1123⟩,⟨(R u7 Z1981 7),(R Z5872 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3030 57),(R Z7275 u111 111),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z519,(R (R Z4648 u45 45) u127 127),Z519,Z519⟩,⟨(R u121 Z1276 121),(R Z5344 u45 45),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2257 42),Z6240,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3359,(R (R Z7741 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z733 71),Z4870,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1584,(R Z5518 u93 93),Z1584,Z1584⟩,⟨Z2632,Z6518,Z2632,Z2632⟩,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,(R (R Z4988 u14 14) u78 78),Z958,Z958⟩,⟨Z1817,(R Z5796 u48 48),Z1817,Z1817⟩,⟨Z2863,Z6865,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z342 7),Z4319,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z5226 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z6012 u104 104),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7512 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4736 u14 14) u78 78),Z548,Z548⟩,⟨Z1339,(R (R Z5424 u48 48) u93 93),Z1339,Z1339⟩,⟨Z2293,(R (R Z6310 u28 28) u92 92),Z2293,Z2293⟩,⟨Z3427,(R (R Z7765 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z794,Z4892,Z794,Z794⟩,⟨Z1641,(R (R (R Z5565 u45 45) u93 93) u127 127),Z1641,Z1641⟩,⟨(R u116 Z2693 116),(R (R (R Z6560 u28 28) u92 92) u111 111),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4936 u14 14) u78 78) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),Z5622,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6656 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4058 u14 14) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1050,(R (R (R (R Z5029 u14 14) u45 45) u48 48) u78 78),Z1050,Z1050⟩,⟨Z1859,(R Z5829 u45 45),Z1859,Z1859⟩,⟨(R u57 Z2946 57),(R (R Z7000 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4419 u93 93) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1206,(R Z5295 u48 48),Z1206,Z1206⟩,⟨Z2189,Z6128,Z2189,Z2189⟩,⟨(R u126 Z3301 126),Z7604,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z585,Z4794,Z585,Z585⟩,⟨(R Z1391 u92 92),Z5452,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u57 Z2515 57),Z6400,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z888 u20 20),(R (R Z4954 u14 14) u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1744 102),(R Z5673 u48 48),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z6738 u28 28) u92 92),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4094 u14 14) u48 48) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5045 u14 14) u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1911,Z5854,Z1911,Z1911⟩,⟨(R u121 Z2962 121),(R (R Z7136 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4590 u45 45),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1232,Z5318,Z1232,Z1232⟩,⟨(R Z2238 u111 111),Z6202,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3327,(R (R Z7693 u28 28) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R Z651 u93 93),Z4829,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1557,(R Z5498 u127 127),Z1557,Z1557⟩,⟨Z2560,Z6468,Z2560,Z2560⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,(R (R (R Z4974 u14 14) u78 78) u93 93),Z935,Z935⟩,⟨Z1793,Z5699,Z1793,Z1793⟩,⟨Z2833,(R (R Z6841 u28 28) u92 92),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4116 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1127,Z5205,Z1127,Z1127⟩,⟨(R u7 Z1990 7),Z5968,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),(R (R Z7358 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z526,(R Z4666 u48 48),Z526,Z526⟩,⟨Z1296,Z5358,Z1296,Z1296⟩,⟨Z2273,(R (R Z6254 u28 28) u92 92),Z2273,Z2273⟩,⟨Z3376,(R (R Z7748 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z745 71),Z4874,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5527 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2638 u52 52),(R (R Z6534 u28 28) u92 92),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3915,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z4994 u14 14) u45 45) u78 78),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1822,(R (R Z5801 u48 48) u127 127),Z1822,Z1822⟩,⟨Z2874,Z6880,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z362 71),Z4350,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),(R Z5232 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2097 57),Z6028,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R (R Z7526 u28 28) u92 92) u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z555,(R (R Z4742 u14 14) u78 78),Z555,Z555⟩,⟨Z1355,(R Z5428 u93 93),Z1355,Z1355⟩,⟨(R (R Z2345 u110 110) u111 111),Z6328,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3443,Z7775,Z3443,Z3443⟩⟩,⟨⟨Z804,Z4899,Z804,Z804⟩,⟨(R Z1653 u92 92),(R (R (R Z5571 u48 48) u93 93) u127 127),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u116 Z2697 116),Z6576,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R Z4940 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R Z5634 u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2746,(R Z6676 u104 104),Z2746,Z2746⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4062 u14 14) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1070 u93 93),(R (R (R Z5033 u14 14) u45 45) u78 78),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1871,(R Z5835 u45 45),Z1871,Z1871⟩,⟨(R u121 Z2950 121),(R (R Z7058 u28 28) u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4467 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1213 84),(R Z5302 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2200,(R Z6152 u104 104),Z2200,Z2200⟩,⟨(R u126 Z3305 126),(R (R Z7633 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z595 u92 92),Z4800,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5476,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2524 57),(R (R Z6412 u28 28) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z899,(R (R Z4960 u14 14) u78 78),Z899,Z899⟩,⟨(R Z1762 u106 106),Z5677,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2813 126),Z6775,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4098 u14 14) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,(R (R Z5049 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u102 Z1957 102),(R Z5859 u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7217 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z497,Z4610,Z497,Z497⟩,⟨(R u57 Z1244 57),(R Z5326 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2242,Z6212,Z2242,Z2242⟩,⟨Z3337,(R Z7723 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z713 7),Z4836,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1565,(R Z5507 u127 127),Z1565,Z1565⟩,⟨(R (R Z2585 u54 54) u58 58),Z6492,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),(R (R (R (R Z4978 u14 14) u78 78) u93 93) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1799,Z5703,Z1799,Z1799⟩,⟨Z2838,(R (R (R Z6845 u28 28) u92 92) u111 111),Z2838,Z2838⟩⟩,⟨⟨Z334,Z4208,Z334,Z334⟩,⟨(R u7 Z1135 7),Z5210,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z5984,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3058 121),(R (R Z7434 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z538,(R Z4690 u127 127),Z538,Z538⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5390 u45 45) u48 48),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2278,Z6268,Z2278,Z2278⟩,⟨Z3384,(R (R Z7753 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z764,(R Z4883 u48 48),Z764,Z764⟩,⟨Z1606,(R (R Z5551 u45 45) u93 93),Z1606,Z1606⟩,⟨(R u116 Z2646 116),(R (R Z6544 u28 28) u92 92),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3615⟩⟩,⟨⟨⟨Z163,Z3986,Z163,Z163⟩,⟨(R u84 Z1008 84),(R (R Z4998 u14 14) u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1829,Z5812,Z1829,Z1829⟩,⟨Z2878,(R (R Z6949 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z368 71),(R Z4371 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),Z5242,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z6052,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3199 126),Z7538,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z564,(R (R Z4746 u14 14) u78 78),Z564,Z564⟩,⟨(R Z1364 u28 28),Z5434,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2425 u45 45) u48 48),Z6348,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3469,Z7793,Z3469,Z3469⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4922 u14 14) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1657 u92 92),(R Z5578 u93 93),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6600,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4929 u14 14) u45 45) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1668 1),(R (R Z5586 u93 93) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6620 u111 111),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u84 Z181 84),Z4036,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1023,(R (R (R Z5022 u14 14) u48 48) u78 78),Z1023,Z1023⟩,⟨Z1846,(R (R Z5820 u45 45) u48 48),Z1846,Z1846⟩,⟨(R u116 Z2911 116),(R (R Z6982 u28 28) u92 92),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4392 u45 45) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1191,Z5253,Z1191,Z1191⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6068,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u126 Z3206 126),(R (R Z7589 u28 28) u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z573,Z4775,Z573,Z573⟩,⟨Z1384,Z5439,Z1384,Z1384⟩,⟨(R (R (R Z2502 u104 104) u110 110) u111 111),(R (R Z6364 u28 28) u92 92),(R (R (R Z2502 u104 104) u110 110) u111 111),(R (R (R Z2502 u104 104) u110 110) u111 111)⟩,⟨Z3489,(R (R Z7843 u104 104) u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3783,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z881,(R (R Z4947 u14 14) u78 78),Z881,Z881⟩,⟨(R u42 Z1714 42),Z5644,(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2766,Z6698,Z2766,Z2766⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4071 u14 14) u78 78),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1076,(R (R (R Z5038 u14 14) u48 48) u78 78),Z1076,Z1076⟩,⟨(R u102 Z1898 102),(R Z5843 u48 48),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z2955 121),(R (R Z7118 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u42 Z460 42),Z4494,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u84 Z1221 84),Z5307,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2217,Z6180,Z2217,Z2217⟩,⟨Z3319,(R (R Z7648 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z4813 u93 93),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u126 Z1541 126),(R (R Z5487 u45 45) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),(R Z6440 u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z906 84),(R (R (R Z4965 u14 14) u78 78) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1779,(R Z5685 u45 45),Z1779,Z1779⟩,⟨Z2826,(R (R Z6808 u28 28) u92 92),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4104 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1118,(R (R Z5054 u14 14) u78 78),Z1118,Z1118⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5868 u127 127),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z3021 57),(R (R (R Z7252 u28 28) u92 92) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z515,(R Z4633 u45 45),Z515,Z515⟩,⟨(R u121 Z1265 121),(R (R Z5339 u93 93) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2251,(R Z6224 u111 111),Z2251,Z2251⟩,⟨Z3353,(R (R (R Z7736 u28 28) u92 92) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z722 7),Z4847,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1574,(R Z5515 u93 93),Z1574,Z1574⟩,⟨Z2611,Z6512,Z2611,Z2611⟩,Z3589⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨(R u84 Z948 84),(R (R Z4985 u14 14) u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1814,(R (R Z5789 u45 45) u48 48),Z1814,Z1814⟩,⟨Z2852,Z6852,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z339 7),Z4244,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R Z5221 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5998,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7452 u28 28) u92 92),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z545,(R Z4732 u127 127),Z545,Z545⟩,⟨(R Z1336 u92 92),(R Z5416 u127 127),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2290 u106 106),Z6300,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3422,(R (R (R (R Z7760 u28 28) u92 92) u104 104) u111 111),Z3422,Z3422⟩⟩,⟨⟨(R Z783 u48 48),(R (R Z4888 u48 48) u127 127),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1634,(R (R Z5561 u45 45) u93 93),Z1634,Z1634⟩,⟨Z2658,(R (R Z6554 u28 28) u92 92),Z2658,Z2658⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3716,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z840 65),(R (R Z4933 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1677 1),(R Z5597 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2719,Z6638,Z2719,Z2719⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4055 u14 14) u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1044,(R (R Z5026 u14 14) u78 78),Z1044,Z1044⟩,⟨Z1853,(R Z5826 u45 45),Z1853,Z1853⟩,⟨(R u57 Z2939 57),(R (R Z6994 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4412 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),Z5283,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u42 Z2151 42),Z6112,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7593 u28 28) u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z579,Z4782,Z579,Z579⟩,⟨(R Z1388 u92 92),Z5449,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2507,Z6380,Z2507,Z2507⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z885 u20 20),(R (R (R Z4951 u14 14) u78 78) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u42 Z1732 42),(R Z5651 u127 127),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2771,Z6719,Z2771,Z2771⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4090 u14 14) u45 45) u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1088,(R (R Z5042 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u102 Z1903 102),(R (R Z5849 u48 48) u127 127),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2959 121),(R (R (R Z7132 u28 28) u92 92) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4509 u127 127),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u84 Z1226 84),(R Z5313 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2230,(R (R Z6194 u28 28) u92 92),Z2230,Z2230⟩,⟨Z3323,(R (R Z7688 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4824 u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1554,Z5494,Z1554,Z1554⟩,⟨(R u121 Z2550 121),(R (R Z6456 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3839,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,(R (R (R (R Z4971 u14 14) u45 45) u78 78) u93 93),Z915,Z915⟩,⟨Z1790,(R (R Z5692 u48 48) u127 127),Z1790,Z1790⟩,⟨Z2830,Z6835,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4113 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1124,(R Z5194 u93 93),Z1124,Z1124⟩,⟨(R u7 Z1984 7),Z5956,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3031 57),(R Z7283 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z522,(R Z4649 u48 48),Z522,Z522⟩,⟨(R u121 Z1277 121),Z5347,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2258 42),Z6244,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3372,(R (R (R Z7743 u28 28) u92 92) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z736 71),Z4871,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1585,(R Z5519 u93 93),Z1585,Z1585⟩,⟨(R Z2634 u52 52),Z6520,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,(R (R Z4989 u14 14) u78 78),Z969,Z969⟩,⟨Z1818,(R Z5797 u48 48),Z1818,Z1818⟩,⟨Z2864,Z6868,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z343 7),Z4322,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R (R Z5228 u48 48) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2055 u48 48),Z6014,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u116 Z3105 116),Z7513,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z550,(R (R (R Z4737 u14 14) u78 78) u93 93),Z550,Z550⟩,⟨(R Z1340 u92 92),(R Z5425 u93 93),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2294 u106 106),(R (R Z6312 u28 28) u92 92),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3428,Z7769,Z3428,Z3428⟩⟩,⟨⟨Z801,Z4895,Z801,Z801⟩,⟨Z1642,(R (R Z5566 u48 48) u93 93),Z1642,Z1642⟩,⟨(R u116 Z2694 116),(R (R Z6566 u28 28) u92 92),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R Z4937 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),Z5623,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6664 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4059 u14 14) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1053,(R (R (R Z5030 u14 14) u45 45) u78 78),Z1053,Z1053⟩,⟨(R u116 Z1860 116),(R (R Z5831 u45 45) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2947 57),Z7005,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4421,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),(R Z5296 u48 48),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2194,(R (R Z6130 u28 28) u92 92),Z2194,Z2194⟩,⟨(R u126 Z3302 126),Z7614,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z587,Z4796,Z587,Z587⟩,⟨(R Z1392 u92 92),(R Z5453 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u57 Z2516 57),Z6404,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),(R (R Z4957 u14 14) u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1750 102),Z5674,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u126 Z2807 126),(R (R Z6754 u28 28) u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4095 u14 14) u48 48) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,(R (R (R Z5046 u14 14) u78 78) u127 127),Z1103,Z1103⟩,⟨Z1914,Z5855,Z1914,Z1914⟩,⟨(R u121 Z2963 121),Z7141,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4594 u48 48),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1235,(R Z5319 u45 45),Z1235,Z1235⟩,⟨Z2239,Z6204,Z2239,Z2239⟩,⟨Z3328,(R (R Z7696 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z705,Z4832,Z705,Z705⟩,⟨Z1558,Z5500,Z1558,Z1558⟩,⟨Z2570,Z6472,Z2570,Z2570⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z938 u20 20),(R (R (R Z4975 u14 14) u78 78) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1794,Z5700,Z1794,Z1794⟩,⟨Z2834,(R (R Z6842 u28 28) u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4117 u14 14) u78 78) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1128,(R Z5207 u127 127),Z1128,Z1128⟩,⟨(R u7 Z1992 7),Z5972,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),(R (R Z7361 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z529,Z4674,Z529,Z529⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5362 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2274,(R (R Z6256 u28 28) u92 92),Z2274,Z2274⟩,⟨Z3378,(R (R (R Z7749 u28 28) u92 92) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z748 71),(R Z4875 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5529 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 Z2642 116),(R (R Z6536 u28 28) u92 92),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3974 u14 14) u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1002 84),(R (R (R Z4995 u14 14) u48 48) u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1823,Z5808,Z1823,Z1823⟩,⟨(R Z2875 u127 127),(R (R Z6891 u28 28) u92 92),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4358,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R (R Z5234 u93 93) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2099 57),Z6036,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7527 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z557,(R (R (R Z4743 u14 14) u45 45) u78 78),Z557,Z557⟩,⟨Z1358,(R Z5429 u93 93),Z1358,Z1358⟩,⟨(R Z2347 u111 111),(R Z6332 u104 104),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3445,(R Z7777 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z805 u78 78),Z4901,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1654 u92 92),(R Z5573 u93 93),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u116 Z2698 116),Z6580,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R (R Z4943 u14 14) u78 78),Z859,Z859⟩,⟨(R u65 Z1703 65),(R (R Z5637 u48 48) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2751,(R (R Z6680 u104 104) u111 111),Z2751,Z2751⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4065 u14 14) u78 78) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,(R (R (R Z5034 u14 14) u45 45) u78 78),Z1072,Z1072⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z5836 u45 45) u127 127),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u121 Z2951 121),(R (R Z7072 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,Z4477,Z436,Z436⟩,⟨(R u84 Z1215 84),Z5303,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2207,Z6154,Z2207,Z2207⟩,⟨(R u126 Z3306 126),Z7634,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z596 u92 92),Z4804,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5478,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2525 57),Z6416,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z901 84),(R (R Z4961 u14 14) u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1765,Z5678,Z1765,Z1765⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z6783 u28 28) u92 92),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4100 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1110,(R (R (R Z5050 u14 14) u78 78) u127 127),Z1110,Z1110⟩,⟨(R u102 Z1969 102),(R Z5861 u127 127),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7238 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z500,Z4614,Z500,Z500⟩,⟨(R u57 Z1245 57),(R Z5327 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u42 Z2244 42),(R Z6214 u104 104),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3339,(R Z7727 u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z714 7),(R Z4837 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1566,(R Z5508 u127 127),Z1566,Z1566⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6494 u28 28) u92 92),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,(R (R Z4979 u14 14) u78 78),Z943,Z943⟩,⟨Z1802,(R Z5704 u127 127),Z1802,Z1802⟩,⟨Z2839,(R (R Z6847 u28 28) u92 92),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z335 7),(R Z4221 u45 45),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),Z5213,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z5988,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),(R (R Z7444 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z540,Z4711,Z540,Z540⟩,⟨Z1319,(R Z5401 u48 48),Z1319,Z1319⟩,⟨Z2285,Z6272,Z2285,Z2285⟩,⟨Z3385,(R (R (R Z7754 u28 28) u92 92) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z775,(R Z4884 u48 48),Z775,Z775⟩,⟨Z1614,(R (R Z5552 u48 48) u93 93),Z1614,Z1614⟩,⟨(R u116 Z2647 116),(R (R Z6546 u28 28) u92 92),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3616⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3990,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z4999 u14 14) u78 78),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1831,(R Z5815 u127 127),Z1831,Z1831⟩,⟨Z2888,Z6950,Z2888,Z2888⟩⟩,⟨⟨(R Z386 u104 104),(R Z4373 u93 93),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1174 71),Z5244,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z6056,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),Z7551,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4747 u14 14) u78 78),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1365 u28 28),(R Z5435 u45 45),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2426 u48 48),Z6352,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3470,Z7799,Z3470,Z3470⟩⟩,⟨⟨Z809,(R (R (R Z4923 u14 14) u78 78) u93 93),Z809,Z809⟩,⟨(R Z1658 u92 92),(R (R Z5580 u93 93) u127 127),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u116 Z2704 116),Z6602,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4930 u14 14) u48 48) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z5589,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6628,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u84 Z183 84),Z4038,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1027,(R (R Z5023 u14 14) u78 78),Z1027,Z1027⟩,⟨(R u116 Z1847 116),(R (R Z5821 u45 45) u48 48),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2917 116),Z6983,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4402 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1197,Z5254,Z1197,Z1197⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6076,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u126 Z3208 126),(R (R Z7590 u28 28) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z574,Z4778,Z574,Z574⟩,⟨Z1385,Z5440,Z1385,Z1385⟩,⟨(R (R Z2503 u110 110) u111 111),Z6368,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3784,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R (R Z4948 u14 14) u78 78),Z882,Z882⟩,⟨Z1715,(R Z5646 u127 127),Z1715,Z1715⟩,⟨Z2767,Z6700,Z2767,Z2767⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4073 u14 14) u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1077,(R (R (R Z5039 u14 14) u48 48) u78 78),Z1077,Z1077⟩,⟨(R u102 Z1899 102),(R Z5844 u48 48),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2956 121),(R (R Z7128 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z469,Z4498,Z469,Z469⟩,⟨Z1223,(R Z5309 u127 127),Z1223,Z1223⟩,⟨Z2219,Z6184,Z2219,Z2219⟩,⟨Z3320,(R (R Z7651 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R Z4817 u93 93),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨(R u126 Z1544 126),(R Z5488 u48 48),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2544 121),Z6448,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,(R (R (R Z4966 u14 14) u78 78) u93 93),Z908,Z908⟩,⟨Z1782,(R (R Z5686 u45 45) u127 127),Z1782,Z1782⟩,⟨Z2827,Z6814,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4105 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1119,(R (R (R Z5055 u14 14) u78 78) u127 127),Z1119,Z1119⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5869,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u57 Z3022 57),(R (R Z7253 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z517,(R Z4636 u45 45),Z517,Z517⟩,⟨(R u121 Z1270 121),Z5340,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2252,Z6232,Z2252,Z2252⟩,⟨Z3355,(R (R Z7737 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z723 7),(R Z4848 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1578,(R Z5516 u93 93),Z1578,Z1578⟩,⟨Z2613,(R Z6514 u104 104),Z2613,Z2613⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z950 84),(R (R Z4986 u14 14) u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1815,(R Z5792 u45 45),Z1815,Z1815⟩,⟨Z2854,Z6855,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z340 7),Z4248,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R Z5222 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6004,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7491 u28 28) u92 92),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4734 u14 14) u78 78),Z546,Z546⟩,⟨(R Z1337 u92 92),(R Z5419 u93 93),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2291 u106 106),Z6304,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3424,(R (R (R Z7762 u28 28) u92 92) u104 104),Z3424,Z3424⟩⟩,⟨⟨Z790,Z4889,Z790,Z790⟩,⟨Z1635,(R (R Z5562 u45 45) u93 93),Z1635,Z1635⟩,⟨Z2659,(R (R Z6556 u28 28) u92 92),Z2659,Z2659⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3732,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R (R Z4934 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z5619,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,(R Z6644 u111 111),Z2735,Z2735⟩⟩,⟨⟨Z189,(R (R Z4056 u14 14) u78 78),Z189,Z189⟩,⟨Z1046,(R (R Z5027 u14 14) u78 78),Z1046,Z1046⟩,⟨(R u116 Z1854 116),(R (R Z5827 u45 45) u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2941 57),(R (R (R Z6996 u28 28) u92 92) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4416 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1204 u20 20),(R Z5288 u45 45),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6120,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7594 u28 28) u92 92) u111 111),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z581,(R Z4783 u127 127),Z581,Z581⟩,⟨(R Z1389 u92 92),Z5450,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u57 Z2509 57),(R Z6384 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z886 u20 20),(R (R (R Z4952 u14 14) u78 78) u93 93),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1735 u38 38),(R Z5652 u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u126 Z2800 126),(R (R Z6721 u28 28) u92 92),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4092 u14 14) u45 45) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5043 u14 14) u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1905 102),(R (R Z5851 u48 48) u127 127),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2960 121),(R (R Z7133 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R Z4510 u127 127),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u84 Z1227 84),Z5314,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2236 u111 111),(R (R Z6196 u28 28) u92 92),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3325,(R (R Z7690 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4825 u93 93) u127 127),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1555,Z5495,Z1555,Z1555⟩,⟨(R u121 Z2551 121),Z6460,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3841,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R (R (R (R Z4972 u14 14) u48 48) u78 78) u93 93),Z917,Z917⟩,⟨Z1791,Z5696,Z1791,Z1791⟩,⟨Z2831,(R (R Z6839 u28 28) u92 92),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4114 u14 14) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1125,Z5196,Z1125,Z1125⟩,⟨(R u7 Z1986 7),Z5962,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),(R (R Z7322 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z523,(R Z4661 u48 48),Z523,Z523⟩,⟨(R Z1282 u93 93),(R Z5351 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2262,Z6248,Z2262,Z2262⟩,⟨Z3373,(R (R Z7744 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z739 71),Z4872,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1600 u93 93),(R (R Z5520 u93 93) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2635 u52 52),(R Z6524 u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3884,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),(R (R (R Z4990 u14 14) u78 78) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1819,(R Z5798 u48 48),Z1819,Z1819⟩,⟨(R Z2872 u127 127),(R Z6874 u104 104),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4334,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R Z5230 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z6016,Z2083,Z2083⟩,⟨(R u116 Z3114 116),(R (R Z7522 u28 28) u92 92),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z551,(R (R Z4738 u14 14) u78 78),Z551,Z551⟩,⟨Z1341,(R Z5426 u93 93),Z1341,Z1341⟩,⟨(R (R Z2342 u110 110) u111 111),Z6316,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3430,(R Z7771 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z802,Z4896,Z802,Z802⟩,⟨Z1646,(R (R Z5568 u48 48) u93 93),Z1646,Z1646⟩,⟨(R u116 Z2695 116),(R (R Z6568 u28 28) u92 92),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4938 u14 14) u78 78) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R Z5628 u45 45),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6672,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4060 u14 14) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,(R (R (R Z5031 u14 14) u45 45) u78 78),Z1056,Z1056⟩,⟨(R u116 Z1864 116),(R Z5832 u45 45),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7008,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4434,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1208 u20 20),Z5299,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2196,(R (R Z6132 u28 28) u92 92),Z2196,Z2196⟩,⟨(R u126 Z3303 126),(R Z7623 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z590,Z4797,Z590,Z590⟩,⟨Z1393,(R Z5473 u45 45),Z1393,Z1393⟩,⟨(R u57 Z2518 57),Z6408,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),(R (R (R Z4958 u14 14) u45 45) u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1751 102),Z5675,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u126 Z2809 126),Z6760,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4096 u14 14) u48 48) u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1104,(R (R Z5047 u14 14) u78 78),Z1104,Z1104⟩,⟨Z1923,(R Z5856 u127 127),Z1923,Z1923⟩,⟨(R u121 Z2964 121),Z7144,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z493,(R Z4595 u48 48),Z493,Z493⟩,⟨(R u57 Z1239 57),(R Z5320 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2240 u111 111),Z6206,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3333,Z7701,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z707 7),Z4833,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1559,(R Z5502 u127 127),Z1559,Z1559⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6476 u104 104),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4976 u14 14) u78 78) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1796,(R Z5701 u127 127),Z1796,Z1796⟩,⟨Z2836,(R (R (R Z6843 u28 28) u92 92) u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4119 u14 14) u78 78) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,(R Z5208 u93 93),Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z5976,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3047 121),(R Z7388 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z531,Z4682,Z531,Z531⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5384,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2275,Z6260,Z2275,Z2275⟩,⟨Z3380,(R (R Z7750 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4876 u45 45) u48 48),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1604 u127 127),(R Z5530 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2644 116),(R (R Z6538 u28 28) u92 92),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3613⟩⟩,⟨⟨⟨Z141,(R (R Z3975 u14 14) u78 78),Z141,Z141⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z4996 u14 14) u78 78),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1825,Z5809,Z1825,Z1825⟩,⟨(R Z2876 u127 127),(R (R Z6907 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4359,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),Z5235,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),Z6040,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3195 126),(R (R Z7530 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z559,(R (R (R Z4744 u14 14) u48 48) u78 78),Z559,Z559⟩,⟨Z1361,(R (R Z5430 u93 93) u127 127),Z1361,Z1361⟩,⟨Z2418,Z6334,Z2418,Z2418⟩,⟨Z3446,Z7778,Z3446,Z3446⟩⟩,⟨⟨(R Z806 u78 78),(R Z4903 u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1655 u92 92),(R (R Z5576 u93 93) u127 127),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6584 u104 104),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R (R (R Z4944 u14 14) u45 45) u78 78),Z864,Z864⟩,⟨(R u65 Z1704 65),Z5639,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2757,(R Z6688 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4067 u14 14) u78 78) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1073 u93 93),(R (R (R (R Z5035 u14 14) u45 45) u78 78) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z1894 u38 38),(R (R Z5837 u45 45) u127 127),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2952 121),(R (R Z7085 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,(R Z4485 u48 48),Z440,Z440⟩,⟨Z1217,Z5304,Z1217,Z1217⟩,⟨Z2210,Z6168,Z2210,Z2210⟩,⟨(R Z3315 u127 127),(R (R Z7643 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z597 u92 92),Z4810,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5479,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z6424,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),(R (R Z4962 u14 14) u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1768,(R Z5679 u127 127),Z1768,Z1768⟩,⟨(R u126 Z2816 126),Z6794,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4101 u14 14) u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1112,(R (R Z5051 u14 14) u78 78),Z1112,Z1112⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5863,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨Z3018,(R (R Z7248 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z503,(R Z4618 u127 127),Z503,Z503⟩,⟨(R u57 Z1248 57),(R Z5328 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2245 42),(R Z6216 u104 104),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3341,(R (R Z7733 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z716 7),Z4840,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1568,(R Z5509 u93 93),Z1568,Z1568⟩,⟨(R u116 Z2589 116),(R (R Z6496 u28 28) u92 92),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z944 84),(R (R Z4982 u14 14) u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1805,Z5705,Z1805,Z1805⟩,⟨Z2843,Z6848,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z336 7),(R Z4224 u45 45),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),Z5217,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R (R Z5990 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3060 121),(R (R Z7446 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z541,Z4712,Z541,Z541⟩,⟨Z1320,(R (R Z5402 u48 48) u127 127),Z1320,Z1320⟩,⟨Z2286,(R Z6276 u104 104),Z2286,Z2286⟩,⟨Z3386,(R (R Z7755 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R Z779 u14 14),(R Z4885 u48 48),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5556 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2649 116),(R (R Z6548 u28 28) u92 92),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3617⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4014,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5000 u14 14) u78 78),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1833,(R Z5816 u127 127),Z1833,Z1833⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6961 u28 28) u92 92),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z387,(R Z4375 u93 93),Z387,Z387⟩,⟨(R u71 Z1175 71),(R Z5246 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z6060,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),(R (R Z7568 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4748 u14 14) u78 78),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1378,(R Z5436 u48 48),Z1378,Z1378⟩,⟨(R Z2427 u45 45),Z6356,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3471,(R Z7808 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z4924 u14 14) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1659,(R Z5581 u93 93),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6610 u104 104),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38349 ok38349)
