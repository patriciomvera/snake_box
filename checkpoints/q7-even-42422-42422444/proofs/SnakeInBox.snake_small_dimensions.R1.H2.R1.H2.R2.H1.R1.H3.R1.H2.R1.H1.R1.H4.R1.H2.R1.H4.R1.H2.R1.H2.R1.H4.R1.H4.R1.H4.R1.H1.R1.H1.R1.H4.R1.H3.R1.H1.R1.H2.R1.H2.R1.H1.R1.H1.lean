import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s43754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424615) (lf 57349) (lf 57349)) (node (lf 15100813465) (lf 8486421107193269551156) (lf 15100813465) (lf 15100813465)) (node (lf 1663171) (lf 9150666042126304673878) (lf 1663171) (lf 1663171)) (node (lf 1630363545428901930) (lf 1130514568956166192) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 9887797121270329483274) (lf 15435874311) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12416589989) (lf 8412679167994082541622) (lf 12416589989) (lf 12416589989)) (node (lf 1495237412451287052) (lf 1130517864806744072) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056439) (lf 134706147213416) (lf 2056439) (lf 2056439))) (node (node (lf 46732801155093) (lf 8265060162915189489688) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 123158993305676) (lf 16040452267) (lf 16040452267)) (node (lf 963886882651390098) (lf 1103472078725873686) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3195139) (lf 720657310145576980) (lf 3195139) (lf 3195139))) (node (node (lf 88520954912905) (lf 125355869110316) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802102669479) (lf 8486529206778466173004) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025212065) (lf 1103512761327796256) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244331) (lf 828755801064947750) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 1026919677798596660) (lf 12013887651) (lf 12013887651)) (node (lf 14295867589) (lf 8855473106447699329120) (lf 14295867589) (lf 14295867589)) (node (lf 69826438324327) (lf 138002669437008) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647215) (lf 131948912263179) (lf 647215) (lf 647215)) (node (lf 90068884532267570048622602) (lf 8855473083357955145782) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 1103473177566429196) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 6051252706886319079432) (lf 8523817079) (lf 8523817079))) (node (node (lf 12147925125) (lf 8486466127796380549144) (lf 12147925125) (lf 12147925125)) (node (lf 16174686381) (lf 14362034262) (lf 16174686381) (lf 16174686381)) (node (lf 1540295949653041234) (lf 134700241453078) (lf 1540295949653041234) (lf 1540295949653041234)) (node (lf 3293449) (lf 999913476418306068) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 8265105209906579554348) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639129) (lf 8855401042256591503444) (lf 12416639129) (lf 12416639129)) (node (lf 7181459523) (lf 134701181108260) (lf 7181459523) (lf 7181459523)) (node (lf 3178813) (lf 8781505956480817807402) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 15369347237) (lf 1080962874132480052) (lf 15369347237) (lf 15369347237)) (node (lf 1892567) (lf 126452293779558) (lf 1892567) (lf 1892567)) (node (lf 62129856913489) (lf 134702925938750) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957257) (lf 774702707247513624) (lf 5435957257) (lf 5435957257)) (node (lf 24741897609229) (lf 131953878499386) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 1103464382010146836) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1117028512710705334) (lf 5903624713299868942348) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 100615985504407) (lf 8855473066865280729112) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824099) (lf 126458870415456) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 1130507970409906202) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326229) (lf 101165136805910) (lf 3326229) (lf 3326229))) (node (node (lf 120957017735308) (lf 9150620983040286703660) (lf 120957017735308) (lf 120957017735308)) (node (lf 102816351084699) (lf 9150611997831264501844) (lf 102816351084699) (lf 102816351084699)) (node (lf 1603338648727093284) (lf 1130517866820010022) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3211601) (lf 111063023288394) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1188963496369373188) (lf 12080021515) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 88859811120685952352403462) (lf 126456051843126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 1103472077786349576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1153054011731837104) (lf 1130534361910591562) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1543675923) (lf 102264782405656) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 102263037837370) (lf 3288719403) (lf 3288719403)) (node (lf 16175079633) (lf 1130507970007253012) (lf 16175079633) (lf 16175079633)) (node (lf 2105589) (lf 7453250294686092181516) (lf 2105589) (lf 2105589))) (node (node (lf 18143619768329) (lf 819749696221659180) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 1032298) (lf 1499191) (lf 1499191)) (node (lf 1810645) (lf 1130500274231050272) (lf 1810645) (lf 1810645)) (node (lf 3211553) (lf 122058140024864) (lf 3211553) (lf 3211553))) (node (node (lf 14966579355) (lf 8855274923874838855732) (lf 14966579355) (lf 14966579355)) (node (lf 11732412989545260630046) (lf 117656200626262) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16040911015) (lf 1130517867088445482) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 122058542219326) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548869) (lf 3342697) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 7896161325630509187124) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 123152416637018) (lf 15235375299) (lf 15235375299)) (node (lf 16175177901) (lf 138000521166896) (lf 16175177901) (lf 16175177901))) (node (node (lf 11610988677) (lf 16107044875) (lf 11610988677) (lf 11610988677)) (node (lf 828759099600830600) (lf 963870384271835190) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130306155323589) (lf 138003608567816) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056419) (lf 5903624711100845686792) (lf 2056419) (lf 2056419))) (node (node (lf 10268876947) (lf 8855355973274968883224) (lf 10268876947) (lf 10268876947)) (node (lf 8781505959783715651750) (lf 131955086458956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 1103475377260806166) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293443) (lf 7674593213570546450452) (lf 3293443) (lf 3293443))) (node (node (lf 6789122479188201341064) (lf 136350985551916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 100617327796375) (lf 8855473095452583051340) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890896033) (lf 1130496975964553252) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244337) (lf 909828290939273254) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3424627) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 1116991671688183860) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295801989) (lf 1035953265735155812) (lf 14295801989) (lf 14295801989)) (node (lf 69826438324271) (lf 16443179112) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1695889) (lf 1080989262411497483) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 100064014712886) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 1103478675124649996) (lf 14966989007) (lf 14966989007)) (node (lf 8523800679) (lf 720650714149552136) (lf 8523800679) (lf 8523800679))) (node (node (lf 7822230218758660702340) (lf 963853891597418520) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 14362165334) (lf 1466419) (lf 1466419)) (node (lf 1540295949585891350) (lf 134700241584150) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3244301) (lf 828750302432985110) (lf 3244301) (lf 3244301))) (node (node (lf 102815008776339) (lf 9150548925446248644652) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622837) (lf 1026937269984641108) (lf 16711622837) (lf 16711622837)) (node (lf 15369789603) (lf 1103475378334548006) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 936845485422542896) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 1116991672091082804) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613961) (lf 1117024657037197418) (lf 1613961) (lf 1613961)) (node (lf 1657386792662138960) (lf 1130514570298343492) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731940489) (lf 8264952076524132401176) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292645) (lf 918836585679126586) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716473473078755344) (lf 1130491477332590612) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 206716307161176) (lf 6493920523659648335884) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 118208171532435) (lf 1116976278525526040) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187605) (lf 15033417824) (lf 3557187605) (lf 3557187605)) (node (lf 12691900403601495457816) (lf 137999044771866) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3277079) (lf 122055857733654) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 94566456573996) (lf 2214846491) (lf 2214846491)) (node (lf 1126002723126591642) (lf 9150621005030519259220) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9003074083391570215076) (lf 138003608813606) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375445) (lf 12348883032) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10268844169) (lf 918836583665713159) (lf 10268844169) (lf 10268844169)) (node (lf 12282355879) (lf 12214845494) (lf 12282355879) (lf 12282355879)) (node (lf 113263389532354) (lf 1103475376321282056) (lf 113263389532354) (lf 113263389532354)) (node (lf 1153054011597390000) (lf 134704133898320) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10134659219) (lf 112160387203096) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 8486529196882861523002) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906966672) (lf 1103496267847827476) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007261) (lf 8781505939988143390732) (lf 2007261) (lf 2007261))) (node (node (lf 48930482233365) (lf 102266124582956) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638307581975) (lf 7896161338824648720460) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269340878) (lf 1130507970812559392) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178789) (lf 122056528822304) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627843104918) (lf 117659824472116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 860289795624386718) (lf 8855446079352376918102) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66527500755045) (lf 138003608846378) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 107759119564868) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 3422904355) (lf 8855392017465150701620) (lf 3422904355) (lf 3422904355)) (node (lf 11953940561512599404548) (lf 1080990361923141722) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1080994217999302828) (lf 138000521297968) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 253969) (lf 112156226453515) (lf 253969) (lf 253969)) (node (lf 101166882275464) (lf 8412724203990356328502) (lf 101166882275464) (lf 101166882275464)) (node (lf 8707854109071898132676) (lf 1130534357481406472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859763) (lf 666607518621007880) (lf 1859763) (lf 1859763))) (node (node (lf 14295408787) (lf 8412670144302153367576) (lf 14295408787) (lf 14295408787)) (node (lf 11216124826914795126800) (lf 14227816532) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531272257522401300) (lf 134702523662358) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3482023) (lf 122058139926548) (lf 3482023) (lf 3482023))) (node (node (lf 828750302635278472) (lf 9150503889449974857772) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653869361651925158) (lf 9150666036628746534988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564941984) (lf 138001058660388) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3309875) (lf 101166210678822) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 9150593965840568942644) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311429) (lf 1080989262411546724) (lf 125907840311429) (lf 125907840311429)) (node (lf 132507192058031) (lf 1130511271360757822) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 113261375897744) (lf 94568200896536) (lf 113261375897744) (lf 113261375897744)) (node (lf 102266259734699) (lf 112162668904506) (lf 102266259734699) (lf 102266259734699)) (node (lf 16040714443) (lf 1103486371706159116) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 855785093397463048) (lf 7986798647) (lf 7986798647))) (node (node (lf 84022336846697872777953286) (lf 8486511163792654336024) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 92484965266054652776169490) (lf 15033172058) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14967038103) (lf 1130491477735243802) (lf 14967038103) (lf 14967038103)) (node (lf 3162383) (lf 720658410730946582) (lf 3162383) (lf 3162383))) (node (node (lf 10403094669) (lf 1080958476085837868) (lf 10403094669) (lf 10403094669)) (node (lf 1531963) (lf 116556688998484) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 134702523793446) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 936853188446388286) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7231862348606289805445) (lf 10200743943) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 837769593363054646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 1130480481410842632) (lf 1663051) (lf 1663051)) (node (lf 132507192107217) (lf 138003609059396) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10805715081) (lf 9150395792063801491480) (lf 10805715081) (lf 10805715081)) (node (lf 97318390243469) (lf 954865382698156090) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206735) (lf 1130494775867523092) (lf 15101206735) (lf 15101206735)) (node (lf 1153058410315284664) (lf 7453151215494289850380) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 963857191877664914) (lf 6715425585324827770924) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 101716973740197) (lf 136354743648356) (lf 101716973740197) (lf 101716973740197)) (node (lf 190221619183690) (lf 137999044902938) (lf 190221619183690) (lf 190221619183690)) (node (lf 3424537) (lf 828753601236353050) (lf 3424537) (lf 3424537))) (node (node (lf 4228112411) (lf 100067638165556) (lf 4228112411) (lf 4228112411)) (node (lf 434221) (lf 116556689129556) (lf 434221) (lf 434221)) (node (lf 57731273482279) (lf 1130534359494672422) (lf 57731273482279) (lf 57731273482279)) (node (lf 3490133) (lf 999906882167013438) (lf 3490133) (lf 3490133)))) (node (node (node (lf 106507) (lf 14227767303) (lf 106507) (lf 106507)) (node (lf 127005875364007) (lf 918834387998048310) (lf 127005875364007) (lf 127005875364007)) (node (lf 13826089154) (lf 134702523547656) (lf 13826089154) (lf 13826089154)) (node (lf 811059) (lf 16443490392) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 123155503644696) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 8855473085556978401338) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 138003608666132) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563640382) (lf 5903633724897170210836) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10330573011789929414664) (lf 8486340038001930223660) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512780695877238806) (lf 963882476483821644) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926440472734) (lf 1103496268653133856) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162407) (lf 828753601907441700) (lf 3162407) (lf 3162407))) (node (node (lf 1297054836638023696) (lf 126455917625396) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 105015575691422) (lf 1026938369899003990) (lf 105015575691422) (lf 105015575691422)) (node (lf 1621361843598311524) (lf 1130534359763107882) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490145) (lf 122059750047824) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 8265105214304626065460) (lf 15235063971) (lf 15235063971)) (node (lf 14295802051) (lf 1117024657037197402) (lf 14295802051) (lf 14295802051)) (node (lf 62129856929871) (lf 138001461477438) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647179) (lf 116554273030155) (lf 647179) (lf 647179)) (node (lf 58827831877675) (lf 8855464076158700388406) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 1130488178260787212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007269) (lf 7674521149379438624776) (lf 2007269) (lf 2007269))) (node (node (lf 14295441557) (lf 9150539907251877609496) (lf 14295441557) (lf 14295441557)) (node (lf 11879702701) (lf 14227947604) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 1103489670912180246) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178761) (lf 882786897804951572) (lf 3178761) (lf 3178761))) (node (node (lf 50031738707987) (lf 8855392013067104190508) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 8265105231896812109908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 1103496268921569316) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 855785095679164458) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565667) (lf 1035926877456089140) (lf 125905692565667) (lf 125905692565667)) (node (lf 1761475) (lf 1080989263351119972) (lf 1761475) (lf 1761475)) (node (lf 131957436039342) (lf 134702925807678) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 3288473613) (lf 8486276976612030644248) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131685) (lf 123157785346106) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1130517865075179532) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 74773770731528) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279781031942) (lf 8486529178191163850776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 16107044954) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603545) (lf 1103478676064174106) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293455) (lf 828753600967917590) (lf 3293455) (lf 3293455))) (node (node (lf 14832377997) (lf 8486529189186280128556) (lf 14832377997) (lf 14832377997)) (node (lf 34638576050203) (lf 9150593983432754987092) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603338648727339076) (lf 1103489671985922086) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391821) (lf 122058945527876) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122313) (lf 1026915279751708683) (lf 1122313) (lf 1122313)) (node (lf 10846928735012479320070) (lf 117659958689846) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829174300739) (lf 1130485978969063432) (lf 58829174300739) (lf 58829174300739)) (node (lf 132507191877809) (lf 138002265997386) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027071633) (lf 8412535036313332006936) (lf 14027071633) (lf 14027071633)) (node (lf 1062946280693907596) (lf 8265105217603160948794) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16174948557) (lf 1130500273425743892) (lf 16174948557) (lf 16174948557)) (node (lf 2056379) (lf 666609717644263436) (lf 2056379) (lf 2056379))) (node (node (lf 1253401) (lf 8855247897879028072492) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319124) (lf 136354877866086) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101305045) (lf 1103473178908606496) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 999889287967440928) (lf 3195163) (lf 3195163))) (node (node (lf 12819112095) (lf 8855256909476329340980) (lf 12819112095) (lf 12819112095)) (node (lf 34638576148511) (lf 1008923970718351446) (lf 34638576148511) (lf 34638576148511)) (node (lf 13208400238713586335782) (lf 138001058709546) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3490135) (lf 999913479236878398) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1155085) (lf 15033171975) (lf 1155085) (lf 1155085)) (node (lf 11208532105) (lf 954863183674900534) (lf 11208532105) (lf 11208532105)) (node (lf 42336231399437) (lf 1103489669972656136) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 16443490408) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 131951596797976) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 1116994970625966138) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 1130534358286712852) (lf 14295916739) (lf 14295916739)) (node (lf 17249018081) (lf 675621313871790100) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715094462613) (lf 116559775957036) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091751) (lf 9150548943038434689100) (lf 105015777091751) (lf 105015777091751)) (node (lf 193520556769360) (lf 134705073881120) (lf 193520556769360) (lf 193520556769360)) (node (lf 3309863) (lf 999913477492047908) (lf 3309863) (lf 3309863))) (node (node (lf 10805829785) (lf 12080627764) (lf 10805829785) (lf 10805829785)) (node (lf 1614019) (lf 1035945569153761366) (lf 1614019) (lf 1614019)) (node (lf 61030076801067) (lf 1130507971886301232) (lf 61030076801067) (lf 61030076801067)) (node (lf 3424613) (lf 14899019864) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 90117) (lf 3457383) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 8855355988668131672116) (lf 15100813457) (lf 15100813457)) (node (lf 1728707) (lf 1080981566769725526) (lf 1728707) (lf 1728707)) (node (lf 1630361895557480490) (lf 1103496269726875696) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 9887797121270128132100) (lf 15435874315) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879620745) (lf 8486466144289054965814) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082885) (lf 134699301928968) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 138004682096744) (lf 2023651) (lf 2023651))) (node (node (lf 46732801122309) (lf 8412634115505134338072) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819226791) (lf 125358016593996) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 1130493676490096662) (lf 1744981) (lf 1744981)) (node (lf 3219847) (lf 720657311219318804) (lf 3219847) (lf 3219847))) (node (node (lf 101715631349909) (lf 126455380754476) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802102669463) (lf 8855464088253328293964) (lf 135802102669463) (lf 135802102669463)) (node (lf 141302345490641) (lf 1130534359092019232) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309867) (lf 828759099599880230) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 1035926877187555380) (lf 15235113123) (lf 15235113123)) (node (lf 15369609413) (lf 1035951068054077536) (lf 15369609413) (lf 15369609413)) (node (lf 61030076833871) (lf 16443179096) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81605370723245044590002182) (lf 123152416636939) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267569981440010) (lf 1035927978309894198) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 1130494775330652172) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 7010483398720960593928) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408773) (lf 963853890255241240) (lf 14295408773) (lf 14295408773)) (node (lf 132503030833297) (lf 123159664394326) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104419557713788950) (lf 137998776336406) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3326217) (lf 936830093333495828) (lf 3326217) (lf 3326217))) (node (node (lf 10671579283) (lf 8486466138791496826924) (lf 10671579283) (lf 10671579283)) (node (lf 16711622839) (lf 9150548947436481200212) (lf 16711622839) (lf 16711622839)) (node (lf 7181459491) (lf 137999715991588) (lf 7181459491) (lf 7181459491)) (node (lf 3244351) (lf 93465468403754) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 1116991671688314932) (lf 12148056197) (lf 12148056197)) (node (lf 15503909059) (lf 9150666050922397696102) (lf 15503909059) (lf 15503909059)) (node (lf 62129856913457) (lf 138001460822078) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288604689) (lf 98966247473176) (lf 3288604689) (lf 3288604689)) (node (lf 3020251149) (lf 136351925076026) (lf 3020251149) (lf 3020251149)) (node (lf 12396716465226540220432) (lf 1130485979774369812) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2039929) (lf 6051198665889813790732) (lf 2039929) (lf 2039929))) (node (node (lf 118208171548823) (lf 9150620972045170425880) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824083) (lf 15033253984) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332377) (lf 1130511268944838682) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 101165136936982) (lf 3162391) (lf 3162391))) (node (node (lf 120956615032972) (lf 1035922480751755308) (lf 120956615032972) (lf 120956615032972)) (node (lf 1126004372998078634) (lf 1026937271729553492) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1099008066820260036) (lf 134701315194918) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244369) (lf 114361558040656) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188963496839159814) (lf 837769590141796359) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11745419427) (lf 12214681654) (lf 11745419427) (lf 11745419427)) (node (lf 99740291233317385855918090) (lf 1130493675550572552) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1085498367919390896) (lf 134704133767248) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812111379) (lf 8264979098121896673304) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 8412724206189379584058) (lf 3288719399) (lf 3288719399)) (node (lf 15101206673) (lf 1103489670777962516) (lf 15101206673) (lf 15101206673)) (node (lf 2105581) (lf 855785093665898508) (lf 2105581) (lf 2105581))) (node (node (lf 48930482233367) (lf 8855256905078282829868) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638307680295) (lf 136355548954736) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810637) (lf 134702523744288) (lf 1810637) (lf 1810637)) (node (lf 3244321) (lf 101165808025632) (lf 3244321) (lf 3244321))) (node (node (lf 12819095703) (lf 9150422829054728552500) (lf 12819095703) (lf 12819095703)) (node (lf 11732696719070832476190) (lf 8412724221582542372950) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 16577781927) (lf 134701583630378) (lf 16577781927) (lf 16577781927)) (node (lf 3440987) (lf 1071961172301643838) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155655) (lf 3359083) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 8265096207105371308084) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 125351439925338) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 134705074012208) (lf 15906676941) (lf 15906676941))) (node (node (lf 13758472325) (lf 16643981319) (lf 13758472325) (lf 13758472325)) (node (lf 101166882275492) (lf 1035927976699183158) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912724033677) (lf 134699302060040) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056403) (lf 7010429355525432049672) (lf 2056403) (lf 2056403))) (node (node (lf 99516071190675) (lf 9150503878454858579992) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 136353133035596) (lf 1450033) (lf 1450033)) (node (lf 1531272257522516036) (lf 1130496975025029142) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3318163) (lf 7674611227969055965204) (lf 3318163) (lf 3318163))) (node (node (lf 720660063086346376) (lf 11543756844) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015642742935) (lf 9150621000632472748108) (lf 105015642742935) (lf 105015642742935)) (node (lf 141302345375905) (lf 1103478676735262756) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260721) (lf 936849888703545382) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1409359877) (lf 3473779) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 98964502954036) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369543813) (lf 8855473108646722584676) (lf 15369543813) (lf 15369543813)) (node (lf 110621361578709332567834670) (lf 134706147819630) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1433759) (lf 125352782102539) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 9150666024534118629430) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040730831) (lf 1130500272888872972) (lf 16040730831) (lf 16040730831)) (node (lf 8523800663) (lf 8781370829800298774536) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 1008889885857890328) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 131955757547606) (lf 3691421747) (lf 3691421747)) (node (lf 14967038163) (lf 137998776467478) (lf 14967038163) (lf 14967038163)) (node (lf 3260685) (lf 7010483406417541988374) (lf 3260685) (lf 3260685))) (node (node (lf 102265185853586) (lf 963864886713696300) (lf 102265185853586) (lf 102265185853586)) (node (lf 136901614280857) (lf 116555346821204) (lf 136901614280857) (lf 136901614280857)) (node (lf 15504007363) (lf 1130496976098770982) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 122057602564144) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 102266795671606) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712265) (lf 136347898544234) (lf 1712265) (lf 1712265)) (node (lf 1657386792662138928) (lf 1103496271069052996) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10805715085) (lf 8412526029114077249560) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292621) (lf 8265096210403906191418) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448525) (lf 1103472078591655956) (lf 14027448525) (lf 14027448525)) (node (lf 206716307046488) (lf 828743704692031500) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 118209782145171) (lf 9150666008041444212760) (lf 118209782145171) (lf 118209782145171)) (node (lf 29140480991253) (lf 126459138850916) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900407449987498008) (lf 134705073831962) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3293463) (lf 82470352125974) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 9150666019036560490540) (lf 2214846487) (lf 2214846487)) (node (lf 9224227823600260169882) (lf 1035944470984310868) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1099008066820014244) (lf 134701315325990) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391829) (lf 130856783380590) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10268844169) (lf 102260621656071) (lf 10268844169) (lf 10268844169)) (node (lf 15503581351) (lf 8486421108292781178934) (lf 15503581351) (lf 15503581351)) (node (lf 113263389532354) (lf 1130496974085505032) (lf 113263389532354) (lf 113263389532354)) (node (lf 974947) (lf 138002668781648) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 116558433779736) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 1026922976736215098) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1130517865612050452) (lf 1728595) (lf 1728595)) (node (lf 1941725) (lf 7674755338759085572108) (lf 1941725) (lf 1941725))) (node (node (lf 48929945329673) (lf 7527109346167288709164) (lf 48929945329673) (lf 48929945329673)) (node (lf 65424633159703) (lf 8265096220299510841420) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008928926440472734) (lf 1103489671583268896) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195173) (lf 87967910264864) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 12080332852) (lf 1318945) (lf 1318945)) (node (lf 105015844192430) (lf 9150593984532266614870) (lf 105015844192430) (lf 105015844192430)) (node (lf 66528037642343) (lf 134701583761450) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375457) (lf 1071978770259099716) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548883) (lf 3506539) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 9150539922645040398388) (lf 11208532131) (lf 11208532131)) (node (lf 11953940565910645915652) (lf 131948912394330) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1957999) (lf 1103512762401538096) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 1008918473160097803) (lf 385041) (lf 385041)) (node (lf 101166882259080) (lf 9150593966940080570422) (lf 101166882259080) (lf 101166882259080)) (node (lf 8117504253868195217548) (lf 1103463281961631756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1728691) (lf 5903633718300100444168) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 8486457120597125791768) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124826914795126800) (lf 123159530176596) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112149942421) (lf 138001058545686) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 7674701299961603538964) (lf 3514795) (lf 3514795))) (node (node (lf 828750302635262088) (lf 7896161321232462676012) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9076653869361651925142) (lf 1080976069211586636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9445746397716005126304) (lf 1130507971080994852) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375413) (lf 1071957877524906022) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 8486529193584326639668) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182341) (lf 1117018059967381604) (lf 125908377182341) (lf 125908377182341)) (node (lf 131957436235982) (lf 1130514569895690302) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1187857) (lf 7822194189957278826520) (lf 1187857) (lf 1187857)) (node (lf 102266125508770) (lf 116560715481146) (lf 102266125508770) (lf 102266125508770)) (node (lf 1827023) (lf 1130507969470382092) (lf 1827023) (lf 1827023)) (node (lf 7986667575) (lf 122058139828232) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517438318590189256710) (lf 8855446045267516456984) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 15301640282) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951382) (lf 1130493676758532122) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211535) (lf 8781370837496880168982) (lf 3211535) (lf 3211535))) (node (node (lf 14832328853) (lf 1116987273641672748) (lf 14832328853) (lf 14832328853)) (node (lf 4228341803) (lf 8412724220483030745172) (lf 4228341803) (lf 4228341803)) (node (lf 57731139264581) (lf 138001058676774) (lf 57731139264581) (lf 57731139264581)) (node (lf 3162443) (lf 104465953390654) (lf 3162443) (lf 3162443)))) (node (node (node (lf 73735) (lf 10200743947) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 837769594705231926) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 1103463281693196296) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192107185) (lf 134703328591940) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879456905) (lf 100065759117336) (lf 11879456905) (lf 11879456905)) (node (lf 130304007577741) (lf 8855392020763685584954) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948559) (lf 1103475377126588436) (lf 16174948559) (lf 16174948559)) (node (lf 1153058410315284664) (lf 7674512144379207122956) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 963870386017198226) (lf 98967589650476) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 99517816152213) (lf 15301853284) (lf 99517816152213) (lf 99517816152213)) (node (lf 190221619183642) (lf 1130534358689366042) (lf 190221619183642) (lf 190221619183642)) (node (lf 3490073) (lf 7453250302382673575962) (lf 3490073) (lf 3490073))) (node (node (lf 4228112407) (lf 7822239241346715402292) (lf 4228112407) (lf 4228112407)) (node (lf 173726729928748) (lf 9150666041026793046100) (lf 173726729928748) (lf 173726729928748)) (node (lf 61029942616103) (lf 1103478677137915946) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359063) (lf 8781532989073698357310) (lf 3359063) (lf 3359063)))) (node (node (node (lf 221195) (lf 14227767307) (lf 221195) (lf 221195)) (node (lf 1035927981531652258) (lf 8265096208204882935862) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1679437) (lf 138001058430984) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 16442523736) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 125354526933016) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 1035930177333149754) (lf 7449600047) (lf 7449600047)) (node (lf 5839151171) (lf 134700107366420) (lf 5839151171) (lf 5839151171)) (node (lf 210015244697662) (lf 828744804740546580) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 10330573015638421438472) (lf 837764095804915756) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015777091763) (lf 8265105227498765598796) (lf 105015777091763) (lf 105015777091763)) (node (lf 122609909481630) (lf 1130517866417356832) (lf 122609909481630) (lf 122609909481630)) (node (lf 3211559) (lf 855785095276511268) (lf 3211559) (lf 3211559))) (node (node (lf 10625756950164884619280) (lf 12080463924) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 860289795624386718) (lf 8855464093750886432854) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1621361844068098150) (lf 134702523875376) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3514795) (lf 114356189331536) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 8412679166894570913844) (lf 11476983971) (lf 11476983971)) (node (lf 15369543875) (lf 8855464099248444571744) (lf 15369543875) (lf 15369543875)) (node (lf 62129856929839) (lf 134703329247300) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 253959) (lf 116555346771979) (lf 253959) (lf 253959)) (node (lf 58827831894059) (lf 9150611981338590085174) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854109071898083468) (lf 1130491476795719692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007253) (lf 675614716802023432) (lf 2007253) (lf 2007253))) (node (node (lf 99516071190661) (lf 954846692342661144) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030849709) (lf 131955623329876) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002017000365523092) (lf 1130514567211335702) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 7674755343157132083220) (lf 3211529) (lf 3211529))) (node (node (lf 10404224882845061103626) (lf 9150539918246993887276) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12416639157) (lf 8412679184486756958292) (lf 12416639157) (lf 12416639157)) (node (lf 6913040483) (lf 134701180977188) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 855777393594843178) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436579) (lf 8855473082258443518004) (lf 125906229436579) (lf 125906229436579)) (node (lf 1892547) (lf 1117018060370149476) (lf 1892547) (lf 1892547)) (node (lf 1080995317645164718) (lf 138001460691006) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5435957261) (lf 774702705905336344) (lf 5435957261) (lf 5435957261)) (node (lf 3288703019) (lf 125356808634426) (lf 3288703019) (lf 3288703019)) (node (lf 62128917192783) (lf 134699570364428) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781975) (lf 1071931485487562760) (lf 16577781975) (lf 16577781975))) (node (node (lf 87421443301523) (lf 8855464059666025971736) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550856883) (lf 16643981402) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 1130500273828397082) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195157) (lf 747680007421476886) (lf 3195157) (lf 3195157))) (node (node (lf 14832279693) (lf 9150611975841031946284) (lf 14832279693) (lf 14832279693)) (node (lf 105015911276715) (lf 8486529211176512684116) (lf 105015911276715) (lf 105015911276715)) (node (lf 1603338648727339044) (lf 1103492970520854566) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3457357) (lf 107764488405060) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9739988966106397196292) (lf 94565113888779) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 12214550582) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 1130488177992351752) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507057660081) (lf 138003609108554) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14027202705) (lf 8855256894083166552088) (lf 14027202705) (lf 14027202705)) (node (lf 1062944631225090188) (lf 1008908577555562554) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432081) (lf 134702523645972) (lf 14027432081) (lf 14027432081)) (node (lf 2105595) (lf 8781316788803793485836) (lf 2105595) (lf 2105595))) (node (node (lf 18143619768341) (lf 810742499382820908) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002839869819446395028) (lf 15436071014) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305037) (lf 1130494776672829472) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 828753601639006240) (lf 3244315) (lf 3244315))) (node (node (lf 14966595743) (lf 9150404814656219037748) (lf 14966595743) (lf 14966595743)) (node (lf 69823216705591) (lf 1026938369496268886) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040911075) (lf 1103486373719425066) (lf 16040911075) (lf 16040911075)) (node (lf 3277145) (lf 122058542088254) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9887652990688889487364) (lf 15033171979) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416589991) (lf 8855392018564662329398) (lf 12416589991) (lf 12416589991)) (node (lf 44535388872717) (lf 1103492968507588616) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 16846143592) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 136349643374616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 116561923440716) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 1130488178931875862) (lf 14295916691) (lf 14295916691)) (node (lf 17248952545) (lf 675621314945531924) (lf 17248952545) (lf 17248952545))) (node (node (lf 88520954929289) (lf 117659287601196) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015777091735) (lf 112158642487372) (lf 105015777091735) (lf 105015777091735)) (node (lf 193520556769312) (lf 138003608764448) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326247) (lf 122056797257764) (lf 3326247) (lf 3326247))) (node (node (lf 15100813471) (lf 918833286070501428) (lf 15100813471) (lf 15100813471)) (node (lf 13624713411) (lf 8855473100950141190230) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 1103489672657010736) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457381) (lf 130849266532440) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 155653) (lf 3228009) (lf 155653) (lf 155653)) (node (lf 123705863905425) (lf 9150503893848021368884) (lf 123705863905425) (lf 123705863905425)) (node (lf 1859779) (lf 1117010363788755030) (lf 1859779) (lf 1859779)) (node (lf 16175177957) (lf 1130517867491098672) (lf 16175177957) (lf 16175177957))) (node (node (lf 11611021453) (lf 868359) (lf 11611021453) (lf 11611021453)) (node (lf 12416491657) (lf 8855401025763917086774) (lf 12416491657) (lf 12416491657)) (node (lf 114912724082829) (lf 137997836812296) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 5460866824533992112136) (lf 2023635) (lf 2023635))) (node (node (lf 10182836929063844724740) (lf 8486421091800106762264) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16040452263) (lf 126457528238156) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369477) (lf 1103473178237517846) (lf 48933972369477) (lf 48933972369477)) (node (lf 3252619) (lf 7674584206371291693076) (lf 3252619) (lf 3252619))) (node (node (lf 101715094446217) (lf 11543593004) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642841255) (lf 9150611993433217990732) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025113761) (lf 1103473179177041956) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178801) (lf 855785095410728998) (lf 3178801) (lf 3178801)))) (node (node (node (lf 106663500726404) (lf 3359091) (lf 106663500726404) (lf 106663500726404)) (node (lf 8338730055520019054755) (lf 98963160776756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758931077) (lf 9150666047623862812768) (lf 13758931077) (lf 13758931077)) (node (lf 61030076833839) (lf 16443490488) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302673) (lf 1080987063388209163) (lf 1302673) (lf 1302673)) (node (lf 96218878664867) (lf 1080963973644107830) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027448523) (lf 1103475376589717516) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 7674566185375712411656) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295670933) (lf 8855401009271242670104) (lf 14295670933) (lf 14295670933)) (node (lf 16174686353) (lf 125358687682646) (lf 16174686353) (lf 16174686353)) (node (lf 12618104419557713788950) (lf 134705073799190) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3178765) (lf 8781587009179482718228) (lf 3178765) (lf 3178765))) (node (node (lf 12550660251) (lf 963864885371519020) (lf 12550660251) (lf 12550660251)) (node (lf 136901614297241) (lf 963886876946251860) (lf 136901614297241) (lf 136901614297241)) (node (lf 15504023779) (lf 1103512761596231716) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 101166881636400) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 15369412773) (lf 9150666023434607001652) (lf 15369412773) (lf 15369412773)) (node (lf 126458200178882) (lf 1080990362862747750) (lf 126458200178882) (lf 126458200178882)) (node (lf 62129856716849) (lf 1103512763341062206) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436088337) (lf 7822230218754297856024) (lf 5436088337) (lf 5436088337)) (node (lf 3288703013) (lf 12483280954) (lf 3288703013) (lf 3288703013)) (node (lf 101553901350691461298487312) (lf 1130488178797658132) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1693419988264484952) (lf 6124985642184786214924) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 118209782161559) (lf 1035911485635477528) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482805) (lf 131956428636256) (lf 1482805) (lf 1482805)) (node (lf 66526426865689) (lf 1130514567479771162) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211543) (lf 855766398478565398) (lf 3211543) (lf 3211543))) (node (node (lf 120957017686156) (lf 1080958476085968940) (lf 120957017686156) (lf 120957017686156)) (node (lf 1126004372998078618) (lf 1035944469642133588) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1099008066820260004) (lf 137999850078246) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293521) (lf 122059750834256) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10268778629) (lf 12214255627) (lf 10268778629) (lf 10268778629)) (node (lf 12282290339) (lf 131953610063926) (lf 12282290339) (lf 12282290339)) (node (lf 99740291233317385788735498) (lf 1103473177297993736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9445818464107209818288) (lf 134705074274384) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1812127763) (lf 8486340027006813945880) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 8486511182484352008250) (lf 4228259887) (lf 4228259887)) (node (lf 16174948497) (lf 1103492969312894996) (lf 16174948497) (lf 16174948497)) (node (lf 2105565) (lf 101164465717260) (lf 2105565) (lf 2105565))) (node (node (lf 48929945346057) (lf 9150404810258172526636) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638307680279) (lf 16107159664) (lf 34638307680279) (lf 34638307680279)) (node (lf 123710025162959) (lf 138001058627616) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277089) (lf 855771896036704288) (lf 3277089) (lf 3277089))) (node (node (lf 14966579351) (lf 112162266251316) (lf 14966579351) (lf 14966579351)) (node (lf 105015911309487) (lf 8486511197877514797142) (lf 105015911309487) (lf 105015911309487)) (node (lf 1108016365720846502) (lf 138000118513706) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473755) (lf 999913479639531588) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3391851) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 8412670159695316156468) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 1080989262411497562) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676909) (lf 138003608895536) (lf 15906676909) (lf 15906676909))) (node (node (lf 13758734477) (lf 16643981323) (lf 13758734477) (lf 13758734477)) (node (lf 96768164659336) (lf 100062672404534) (lf 96768164659336) (lf 96768164659336)) (node (lf 130306155323533) (lf 137997836943368) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056371) (lf 7674512142180183867400) (lf 2056371) (lf 2056371))) (node (node (lf 117108257235091) (lf 7896161310237346398232) (lf 117108257235091) (lf 117108257235091)) (node (lf 1369121227842879504) (lf 13691240524) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1531272257522515988) (lf 1103478675795738646) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326211) (lf 7674638249566820237332) (lf 3326211) (lf 3326211))) (node (node (lf 828750302635278484) (lf 7896125292435443646508) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 135801968320663) (lf 1035940072937799756) (lf 135801968320663) (lf 135801968320663)) (node (lf 1153045214564942032) (lf 1130500274499485732) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309873) (lf 101166210547750) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3506547) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927599370608674) (lf 8412724202890844700724) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125908377247941) (lf 9150621013826612281444) (lf 125908377247941) (lf 125908377247941)) (node (lf 110620845065368920025317422) (lf 138004682702958) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695903) (lf 131948912394251) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 1080963974583681078) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1695947) (lf 134702523580428) (lf 1695947) (lf 1695947)) (node (lf 8523800631) (lf 738665111585325064) (lf 8523800631) (lf 8523800631))) (node (node (lf 30238650343447) (lf 1026904284635807768) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959857203) (lf 136353804124246) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631447) (lf 1103512760656707606) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293453) (lf 7674566193072293806102) (lf 3293453) (lf 3293453))) (node (node (lf 10805797013) (lf 1008900880974168108) (lf 10805797013) (lf 10805797013)) (node (lf 16711622809) (lf 1080980466318393428) (lf 16711622809) (lf 16711622809)) (node (lf 15504007331) (lf 1103478676869480486) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 96764003287088) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 7527109351664846848054) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027366537) (lf 1117024657439916144) (lf 14027366537) (lf 14027366537)) (node (lf 1657386792661942320) (lf 134703328460868) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 11879456909) (lf 8486313005409049673752) (lf 11879456909) (lf 11879456909)) (node (lf 95119232770189) (lf 8412670162993851039802) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573325) (lf 1130493676355878932) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303956299961) (lf 7010429357724455305228) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 118209782210711) (lf 1080947481909264408) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557072917) (lf 15301689444) (lf 3557072917) (lf 3557072917)) (node (lf 12691900407449987481624) (lf 138003608715290) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3326231) (lf 1071939182068957206) (lf 3326231) (lf 3326231))) (node (node (lf 4228128799) (lf 1080958477025542188) (lf 4228128799) (lf 4228128799)) (node (lf 483381) (lf 1080980466318524500) (lf 483381) (lf 483381)) (node (lf 1892455) (lf 137999850209318) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 130854232637544) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1187977) (lf 102261695397895) (lf 1187977) (lf 1187977)) (node (lf 15503646887) (lf 918834386655871030) (lf 15503646887) (lf 15503646887)) (node (lf 13826097355) (lf 1103478674856214536) (lf 13826097355) (lf 13826097355)) (node (lf 974931) (lf 1103512764549021776) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 117657945423896) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 9150611983537613340730) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 134700107235348) (lf 5839167571) (lf 5839167571)) (node (lf 1153058959936815324) (lf 999910177346502668) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 48930482233353) (lf 837764094731173932) (lf 48930482233353) (lf 48930482233353)) (node (lf 11437512784544503578662) (lf 8412670172889455689804) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269340830) (lf 1130511269347491872) (lf 123160269340830) (lf 123160269340830)) (node (lf 3227941) (lf 1071944679627096096) (lf 3227941) (lf 3227941))) (node (node (lf 53328528793625) (lf 123157382692916) (lf 53328528793625) (lf 53328528793625)) (node (lf 105015844192414) (lf 1008923972731666518) (lf 105015844192414) (lf 105015844192414)) (node (lf 66528037642341) (lf 138000118644778) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408225) (lf 111057654448202) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548899) (lf 3244399) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 954862085505450036) (lf 11476967587) (lf 11476967587)) (node (lf 11953940565911115702276) (lf 136347495776346) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 62129856929895) (lf 1130534360165761072) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647185) (lf 1026932871938015243) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 8486529194683838267446) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1130484879725854732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224480056518695862450) (lf 6051207670890045292552) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268876933) (lf 954846691000483864) (lf 10268876933) (lf 10268876933)) (node (lf 1369155862660497424) (lf 125358553464916) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1098999269653364932) (lf 1103486372377247766) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3547567) (lf 855765298966937620) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 8265096202707324796972) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 1117004866230616140) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1153045214564843680) (lf 1103489671851704356) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391797) (lf 855775194571587622) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (node (lf 15369281699) (lf 8855464075059188760628) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172895966150788) (lf 125352782151780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131957436235950) (lf 1103496270666399806) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1140957193) (lf 7895981166252251250712) (lf 1140957193) (lf 1140957193)) (node (lf 102266259726498) (lf 117660227125306) (lf 102266259726498) (lf 102266259726498)) (node (lf 1958095) (lf 1130514566540247052) (lf 1958095) (lf 1958095)) (node (lf 16712130791) (lf 855758701897170952) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546404981246148614) (lf 9150593950447406153752) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550840499) (lf 15435874394) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348821) (lf 1130494776270176282) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 828752501456273430) (lf 3244303) (lf 3244303))) (node (node (lf 14832328845) (lf 94566456442924) (lf 14832328845) (lf 14832328845)) (node (lf 4228341787) (lf 8486511196778003169364) (lf 4228341787) (lf 4228341787)) (node (lf 55531981545509) (lf 1103486373450989606) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195211) (lf 104465953521726) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 11543085067) (lf 188423) (lf 188423)) (node (lf 56628540137507) (lf 112162400469046) (lf 56628540137507) (lf 56628540137507)) (node (lf 50032947060803) (lf 1130484879457419272) (lf 50032947060803) (lf 50032947060803)) (node (lf 141303419363537) (lf 1103512763743715396) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14026940553) (lf 7822239225953552613400) (lf 14026940553) (lf 14026940553)) (node (lf 792728653582860428) (lf 9150539925943575281722) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353743) (lf 1130496974890811412) (lf 132506252353743) (lf 132506252353743)) (node (lf 136905708437688) (lf 666609716570521612) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 963870386419859607) (lf 7822230229749414133804) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 101716973625493) (lf 15435907174) (lf 101716973625493) (lf 101716973625493)) (node (lf 190221619118106) (lf 1103472079396962336) (lf 190221619118106) (lf 190221619118106)) (node (lf 3522841) (lf 122056126169114) (lf 3522841) (lf 3522841))) (node (node (lf 10805829787) (lf 7896026217641687826484) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 1080980467258097748) (lf 1564735) (lf 1564735)) (node (lf 13208400242012188368994) (lf 1130500274902138922) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3408215) (lf 909831585313407038) (lf 3408215) (lf 3408215)))) (node (node (node (lf 352267) (lf 737287) (lf 352267) (lf 352267)) (node (lf 11879637157) (lf 8412670160794827784246) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921925) (lf 1103486371437723656) (lf 44535388921925) (lf 44535388921925)) (node (lf 1666396739890462770) (lf 134706147213400) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161207443) (lf 126454038577176) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 1080966172667363386) (lf 11879702699) (lf 11879702699)) (node (lf 5839151123) (lf 137998642249748) (lf 5839151123) (lf 5839151123)) (node (lf 210015244632126) (lf 7010438369321756573716) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 88520954929301) (lf 8855274919476792344620) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107957927) (lf 8412679180088710447180) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 134700912541728) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 101166076330020) (lf 3227943) (lf 3227943))) (node (node (lf 1297089471455674384) (lf 131953475846196) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1597507) (lf 9150611998930776129622) (lf 1597507) (lf 1597507)) (node (lf 1621361844068098148) (lf 138001058758704) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3375461) (lf 1071971067906162768) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 9150548929844295155764) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 9150612004428334268512) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826572574823) (lf 138002266783818) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385055) (lf 123151745499147) (lf 385055) (lf 385055)) (node (lf 90067113590792198824411146) (lf 1026920779055136822) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1103472078054785036) (lf 1695823) (lf 1695823)) (node (lf 2007221) (lf 675614717875765256) (lf 2007221) (lf 2007221))) (node (node (lf 117108257235077) (lf 8265105198911463276568) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174686383) (lf 136353669906516) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269653250196) (lf 1103496267982045206) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227913) (lf 999910177883373588) (lf 3227913) (lf 3227913))) (node (node (lf 10404368998033136959498) (lf 954857687458938924) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 101717107974297) (lf 8486466160781729382484) (lf 101717107974297) (lf 101717107974297)) (node (lf 7181475939) (lf 134705073913892) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 999903582289903658) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 12148121765) (lf 9150620987438333214772) (lf 12148121765) (lf 12148121765)) (node (lf 1761487) (lf 1080990361923174502) (lf 1761487) (lf 1761487)) (node (lf 131407076245678) (lf 134705074126910) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 2214731785) (lf 8855211858086892765208) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131661) (lf 126456320278586) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 138003608600588) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781943) (lf 5534689831825006821388) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615582834835) (lf 9150611964845915668504) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388643) (lf 1032282) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348761) (lf 134702523695130) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227925) (lf 792716003695263766) (lf 3227925) (lf 3227925))) (node (node (lf 87971266199692) (lf 1035922479409578028) (lf 87971266199692) (lf 87971266199692)) (node (lf 105015911276699) (lf 1026937270387376212) (lf 105015911276699) (lf 105015911276699)) (node (lf 13134550210374361710628) (lf 1130514568285077542) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3490125) (lf 111063023157322) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9739988966106397196292) (lf 1080958476085461003) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 123157516910646) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979607107) (lf 1103469878763061256) (lf 58829979607107) (lf 58829979607107)) (node (lf 141303419117745) (lf 134703731245130) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7674638256168252833928) (lf 9150404799263056248856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1062946280693858444) (lf 102261695660090) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353741) (lf 138001058529300) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056429) (lf 7453178237092054122508) (lf 2056429) (lf 2056429))) (node (node (lf 13745439023113) (lf 100067101294636) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098977826827436180) (lf 16107044970) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843421) (lf 1130496975696117792) (lf 1843421) (lf 1843421)) (node (lf 3293467) (lf 7674593220167616217120) (lf 3293467) (lf 3293467))) (node (node (lf 10671579287) (lf 102266661453876) (lf 10671579287) (lf 10671579287)) (node (lf 69823216672815) (lf 1080981565830021206) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007335) (lf 1130507971483648042) (lf 15504007335) (lf 15504007335)) (node (lf 3293529) (lf 104460584681534) (lf 3293529) (lf 3293529)))) (node (node (node (lf 9887797105876965343236) (lf 15301640199) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879637129) (lf 9150539923744552026166) (lf 11879637129) (lf 11879637129)) (node (lf 1495239061920104516) (lf 1130514566271811592) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007251) (lf 134706148130926) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 10201579544) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 117661435084876) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 1103469879702585366) (lf 14430134467) (lf 14430134467)) (node (lf 141303889133792) (lf 7674539170375017906196) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 101715631349911) (lf 11543461932) (lf 101715631349911) (lf 101715631349911)) (node (lf 135802505339063) (lf 1008918473831350348) (lf 135802505339063) (lf 135802505339063)) (node (lf 1585320401054597152) (lf 134700912672800) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162411) (lf 90166933520420) (lf 3162411) (lf 3162411))) (node (node (lf 123705863954585) (lf 8265060178308352278580) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161584323) (lf 1035945570495938646) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098570) (lf 1130511270421233712) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506533) (lf 130856782774376) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 286725) (lf 286725)) (node (lf 1008894837821472912) (lf 918833288486420532) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161633475) (lf 1026943867054456922) (lf 14161633475) (lf 14161633475)) (node (lf 16175177933) (lf 134701986283568) (lf 16175177933) (lf 16175177933))) (node (node (lf 13758505101) (lf 868363) (lf 13758505101) (lf 13758505101)) (node (lf 12416589961) (lf 9150548930943806783542) (lf 12416589961) (lf 12416589961)) (node (lf 112713566560397) (lf 134705073684488) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 5534689829625983565832) (lf 2023603) (lf 2023603))) (node (node (lf 10182981044251920580612) (lf 918817893981454360) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16040583343) (lf 13691076684) (lf 16040583343) (lf 16040583343)) (node (lf 48933972369429) (lf 1130494776001740822) (lf 48933972369429) (lf 48933972369429)) (node (lf 3285391) (lf 828753600833699860) (lf 3285391) (lf 3285391))) (node (node (lf 101715631349897) (lf 131952938975276) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015642841239) (lf 1035940071595622476) (lf 105015642841239) (lf 105015642841239)) (node (lf 141302345490593) (lf 1103475378200330276) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211569) (lf 882806693175001126) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 1080962874132348980) (lf 1351717) (lf 1351717)) (node (lf 15369674949) (lf 1080987064327864416) (lf 15369674949) (lf 15369674949)) (node (lf 69826438324303) (lf 16846143672) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433745) (lf 123153758814219) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 1116992771199942710) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712335) (lf 1130496974353940492) (lf 1712335) (lf 1712335)) (node (lf 8121147447) (lf 720650713075810312) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283269) (lf 9150548914451132366872) (lf 117110136283269) (lf 117110136283269)) (node (lf 1080961229026328720) (lf 126458199326806) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1540295949653041174) (lf 138003608682518) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 3195149) (lf 6051252714582900473878) (lf 3195149) (lf 3195149))) (node (node (lf 12550627475) (lf 8855401020266358947884) (lf 12550627475) (lf 12550627475)) (node (lf 12416622745) (lf 1008922871206723668) (lf 12416622745) (lf 12416622745)) (node (lf 15369789635) (lf 1130534359360454692) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 855780692129726512) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 15369281669) (lf 1080962875072053300) (lf 15369281669) (lf 15369281669)) (node (lf 1712325) (lf 1117019159881777254) (lf 1712325) (lf 1712325)) (node (lf 62129454063665) (lf 1130534361105285182) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 7896017195049270280216) (lf 5436219409) (lf 5436219409)) (node (lf 26941055082509) (lf 8265060181606887161914) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078771728) (lf 1103469879568367636) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 206716307161192) (lf 6272559594774731063308) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 100615985488019) (lf 1080947480969691160) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187621) (lf 136354475212896) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769369) (lf 1130517866014703642) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227927) (lf 999913476552523798) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 1116987273641803820) (lf 1302559) (lf 1302559)) (node (lf 1126004372998013082) (lf 8855473099850629562452) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1099004218327990436) (lf 134705073930278) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342673) (lf 14899675224) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122437) (lf 12482723851) (lf 1122437) (lf 1122437)) (node (lf 15503515811) (lf 136351656640566) (lf 15503515811) (lf 15503515811)) (node (lf 113813212455107) (lf 1130494775062216712) (lf 113813212455107) (lf 113813212455107)) (node (lf 1153054011731607728) (lf 138003609157712) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 3422773267) (lf 9150422813661565763608) (lf 3422773267) (lf 3422773267)) (node (lf 7449485359) (lf 1008908578226700346) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353681) (lf 1130514567077117972) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007277) (lf 122058139861004) (lf 2007277) (lf 2007277))) (node (node (lf 18143619751945) (lf 819749698637578284) (lf 18143619751945) (lf 18143619751945)) (node (lf 30239992635415) (lf 16644030584) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025162911) (lf 1103486373048336416) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326241) (lf 999903581618815008) (lf 3326241) (lf 3326241))) (node (node (lf 14966841503) (lf 116560312827956) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309471) (lf 1008923971389489238) (lf 105015911309471) (lf 105015911309471)) (node (lf 62129454243941) (lf 134705073963050) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490139) (lf 122058944741444) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3441003) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 8486457135990288580660) (lf 2886000675) (lf 2886000675)) (node (lf 11953868503918561476612) (lf 1117018059967332442) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906480301) (lf 134701986414640) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828891648401540) (lf 1032203) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101166211170440) (lf 100064014581814) (lf 101166211170440) (lf 101166211170440)) (node (lf 130305886822541) (lf 1103512759717183496) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859795) (lf 666607517547266056) (lf 1859795) (lf 1859795))) (node (node (lf 12147925139) (lf 8265096191712208519192) (lf 12147925139) (lf 12147925139)) (node (lf 1369155862660497452) (lf 117661971955796) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1531270608053633044) (lf 1130500273559961622) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3449251) (lf 855785094202769428) (lf 3449251) (lf 3449251))) (node (node (lf 828746454143238280) (lf 8855355984270085161004) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 112158642618444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1013431976714698912) (lf 134702523777060) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326257) (lf 122058140074022) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 8486511179185817124916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 1035953267077333092) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507192058063) (lf 1103489673596534846) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695919) (lf 1117024657037197319) (lf 1695919) (lf 1695919)) (node (lf 95669055742114) (lf 1116992771602710582) (lf 95669055742114) (lf 95669055742114)) (node (lf 14966972619) (lf 138001058463756) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 828753600028393480) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447000599) (lf 8412724187497681911832) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959873587) (lf 14362329174) (lf 3959873587) (lf 3959873587)) (node (lf 16577716439) (lf 1130534358420930582) (lf 16577716439) (lf 16577716439)) (node (lf 3326221) (lf 720658409657204758) (lf 3326221) (lf 3326221))) (node (node (lf 10805797005) (lf 94565114265644) (lf 10805797005) (lf 10805797005)) (node (lf 1116994424628740248) (lf 1117009263874228308) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1035953273856082082) (lf 1130500274633703462) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260741) (lf 1071953475720118320) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436549) (lf 837769592289312822) (lf 125906229436549) (lf 125906229436549)) (node (lf 13960249480) (lf 1103458883646619656) (lf 13960249480) (lf 13960249480)) (node (lf 1657386792259289136) (lf 134705074176068) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14026940557) (lf 8855247886883911794712) (lf 14026940557) (lf 14026940557)) (node (lf 130303739125901) (lf 8486457139288823463994) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178595533) (lf 1103473178103300116) (lf 132505178595533) (lf 132505178595533)) (node (lf 140754200477940) (lf 7231790286609372577804) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 819742003801809042) (lf 1116976278928293912) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1387137825643986964) (lf 131956697071716) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 50033349713947) (lf 134700510019610) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408153) (lf 1071939182069088278) (lf 3408153) (lf 3408153))) (node (node (lf 2080595991) (lf 1116987274044571692) (lf 2080595991) (lf 2080595991)) (node (lf 483373) (lf 1117009263874359380) (lf 483373) (lf 483373)) (node (lf 61029942616163) (lf 1103512761730449446) (lf 61029942616163) (lf 61029942616163)) (node (lf 3473749) (lf 882809986475393086) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1253513) (lf 13690830859) (lf 1253513) (lf 1253513)) (node (lf 127005875298467) (lf 9150503894947532996662) (lf 127005875298467) (lf 127005875298467)) (node (lf 13691871426) (lf 1130500272620437512) (lf 13691871426) (lf 13691871426)) (node (lf 811091) (lf 1130534362313244752) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 10201284632) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 1035930175990972474) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 134705073782804) (lf 6107603027) (lf 6107603027)) (node (lf 210015244697710) (lf 76972793987084) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10330320810210796666888) (lf 8264979109117012951084) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11437512784544503578646) (lf 9150539935839179931724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160269275294) (lf 1130514567882424352) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309861) (lf 122056528953376) (lf 3309861) (lf 3309861))) (node (node (lf 53328528744465) (lf 125356405981236) (lf 53328528744465) (lf 53328528744465)) (node (lf 105015844126878) (lf 8486529212276024311894) (lf 105015844126878) (lf 105015844126878)) (node (lf 1621357445551800420) (lf 1103512761998884906) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3440993) (lf 1071967769371279434) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 963869282344288308) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 8456585306) (lf 13758931139) (lf 13758931139)) (node (lf 69826572574827) (lf 134702926594110) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 253963) (lf 112157300195339) (lf 253963) (lf 253963)) (node (lf 58827026571307) (lf 1026920777712959542) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707854109071898132620) (lf 1130485979237498892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2040053) (lf 7010438362724686807048) (lf 2040053) (lf 2040053))) (node (node (lf 12147957909) (lf 8855392002071987912728) (lf 12147957909) (lf 12147957909)) (node (lf 1369155862660481040) (lf 126458065109076) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1098999269653364884) (lf 1130507970141470742) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3383707) (lf 7674728321559367811092) (lf 3383707) (lf 3383707))) (node (node (lf 50031738740763) (lf 954857686116761644) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651826838) (lf 963886874530332756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214430625952) (lf 1130514568150859812) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3506485) (lf 91266445148198) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499043) (lf 9150611980239078457396) (lf 99517413499043) (lf 99517413499043)) (node (lf 1695939) (lf 9150666049822886068324) (lf 1695939) (lf 1695939)) (node (lf 1080995317645164718) (lf 1130517868430622782) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 2214731789) (lf 8264916047727113371672) (lf 2214731789) (lf 2214731789)) (node (lf 1417261) (lf 12482986042) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1103496267310956556) (lf 16040845519) (lf 16040845519)) (node (lf 16712130775) (lf 122054918209544) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546408279848181766) (lf 1008889887871205400) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170915) (lf 868442) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 1130496975293464602) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 738672808166719510) (lf 3260687) (lf 3260687))) (node (node (lf 10805747853) (lf 9150593961442522431532) (lf 10805747853) (lf 10805747853)) (node (lf 3959775259) (lf 8855446078252865290324) (lf 3959775259) (lf 3959775259)) (node (lf 57731139018789) (lf 1130507971215212582) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375437) (lf 1071961177267748926) (lf 3375437) (lf 3375437)))) (node (node (node (lf 319495) (lf 94564040146955) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 116560447045686) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979623499) (lf 1103464381204840456) (lf 58829979623499) (lf 58829979623499)) (node (lf 141303419363505) (lf 1130517869235929162) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879587985) (lf 8264961083723387158552) (lf 11879587985) (lf 11879587985)) (node (lf 1062946280693907620) (lf 954865384040333370) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101206733) (lf 1103478675661520916) (lf 15101206733) (lf 15101206733)) (node (lf 140754200461496) (lf 999880490532110348) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 963870386419851410) (lf 8486313016404165951532) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1098979476296319140) (lf 131956831289446) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1558295504352788506) (lf 1130493677161185312) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162395) (lf 738678305724858400) (lf 3162395) (lf 3162395))) (node (node (lf 10805829783) (lf 8486322028001467220020) (lf 10805829783) (lf 10805829783)) (node (lf 34638576148527) (lf 1117009264277127252) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563847118798886) (lf 134702523826218) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424599) (lf 936853182003937342) (lf 3424599) (lf 3424599)))) (node (node (node (lf 614411) (lf 737291) (lf 614411) (lf 614411)) (node (lf 12416508069) (lf 8486457137089800208438) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921869) (lf 1130507969201946632) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023669) (lf 138004682096728) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 10201415704) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 102263037968442) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 1103512760522489876) (lf 14430150867) (lf 14430150867)) (node (lf 17249018097) (lf 7674521155976508391444) (lf 17249018097) (lf 17249018097))) (node (node (lf 84122774184073) (lf 112161729380396) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957911) (lf 963882477557563468) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287299617) (lf 137999447425056) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260711) (lf 855774095059959844) (lf 3260711) (lf 3260711))) (node (node (lf 10625756950164884619280) (lf 136351522422836) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5033730115) (lf 1026938371241181270) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801099) (lf 1103486374122078256) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391845) (lf 122059750178896) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 963869284760207412) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 1026943868799320160) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826572574799) (lf 134704134553680) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 647199) (lf 7114276875) (lf 647199) (lf 647199)) (node (lf 90068884478223274941366282) (lf 1035927976967716918) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 1130493675819008012) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 8781325793804024987656) (lf 2023543) (lf 2023543))) (node (node (lf 117110136316053) (lf 8412679151501408124952) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686289) (lf 14228111444) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 1130517865746268182) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 936830092259754004) (lf 3260681) (lf 3260681))) (node (node (lf 10404369013426501148682) (lf 963864884297777196) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 136901614297269) (lf 963886875604074580) (lf 136901614297269) (lf 136901614297269)) (node (lf 7181492323) (lf 138003608797220) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 855777394668585002) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 11611185285) (lf 1035926878798266420) (lf 11611185285) (lf 11611185285)) (node (lf 1892559) (lf 1117019159479009382) (lf 1892559) (lf 1892559)) (node (lf 1974385) (lf 138003609010238) (lf 1974385) (lf 1974385))) (node (node (lf 3288473609) (lf 9150359763266782461976) (lf 3288473609) (lf 3288473609)) (node (lf 3020251173) (lf 12483117114) (lf 3020251173) (lf 3020251173)) (node (lf 53331750395921) (lf 134699570495500) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577650871) (lf 5682263784414951669772) (lf 16577650871) (lf 16577650871))) (node (node (lf 118207768879251) (lf 1026904286380720152) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388627) (lf 125359358771296) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882073) (lf 138001058578458) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277077) (lf 855785094336987158) (lf 3277077) (lf 3277077))) (node (node (lf 120957017735316) (lf 8855473077860397006892) (lf 120957017735316) (lf 120957017735316)) (node (lf 105015911211163) (lf 8855464092651374805076) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603336999258325028) (lf 1103496269055787046) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178833) (lf 122059348181066) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1188959098322862084) (lf 12080021511) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144912193109417990) (lf 125356540198966) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99739700883462732043010058) (lf 1130491476527284232) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1153054011731837136) (lf 138002266128458) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1204243) (lf 819738703521300504) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 1080966172667232314) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 1103486372243030036) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056413) (lf 828753600296828940) (lf 2056413) (lf 2056413))) (node (node (lf 48929945346069) (lf 7822239236948668891180) (lf 48929945346069) (lf 48929945346069)) (node (lf 1098979476296204436) (lf 16643981418) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832804045) (lf 1103478676466827296) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 855785095008075808) (lf 3178785) (lf 3178785))) (node (node (lf 12819095707) (lf 8486340042399976734772) (lf 12819095707) (lf 12819095707)) (node (lf 69823216672799) (lf 1117010363385856086) (lf 69823216672799) (lf 69823216672799)) (node (lf 16577847527) (lf 1130514568553513002) (lf 16577847527) (lf 16577847527)) (node (lf 3359067) (lf 1071961172301512766) (lf 3359067) (lf 3359067)))) (node (node (node (lf 81000834017446539126980612) (lf 15301640203) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416508041) (lf 954863185017077814) (lf 12416508041) (lf 12416508041)) (node (lf 1495239061920104460) (lf 1103496267042521096) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007219) (lf 138004683014254) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122323) (lf 7822338305145354944536) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 13690945612) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 1130491477466808342) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 7674566191972782178324) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462601) (lf 123156845821996) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 9150593979034708475980) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025212113) (lf 137999447556128) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195179) (lf 1071978768111616036) (lf 3195179) (lf 3195179))) (node (node (lf 10805780625) (lf 8412634130898297126964) (lf 10805780625) (lf 10805780625)) (node (lf 15235326147) (lf 1117010363385987158) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098538) (lf 1103492971191943216) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p43754 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82410782b51ba9449686691131b5e026c8a990e3015e4554892914ea2ab44fc70651118db244428a9c6d900e601d469d8dd521620bfc8a8c01f0569453e8a582f100ae028c39a87050eea450c02b86d904b242b41048dd5229b0bfc15a51438db24422892d143224a45160d78d60a19b1b6486683eaa28707240e58d3b218a343a866d1131b5e43f48618dd5041e32ac04d914b05e2015c1b082590eea1c1439a90cd00e2071c0ec80a3016e3582866d1431c0a36bc87e90c31baa083c178805706c209643bb87070e921dd43828735195601c48a590cd014602dc8a2514b894645265c18e00a28f112c63750cda19a431469d81c9228b38348178d60a28736bc87e90c31baa083c178805706c209643bb87070e921dd43828735195601c405d84a101464334706805700e2128417887750e0a1cd405d80a3038e4506259913f8a6215ca866c1c706c236bc02b8d0f224a072c8588d611c1a037c07590cd19b2147c09a815f1c1125364df913f1389251e3228941129a18844a3513f8c42273289ec0df01ca438469b513b9706351289cc05b000a04c2189c313014544de4208786a25b44b40515135905e1d1a899cb6516ba18845ab51318e8e44be4178734a25b1cdc82881308f1b028c32283138e720c4c385c70b0f1944ae0e78d26a25317ec68d512780e601d469b511386061b6488983eea24b34ec0e78d0ea24734dc0e78d0aa243364415c8dd8a23f20fc3a1511d80aa00b405e81612237016c88cc0a3217742ec38c511383ce1b648898e26a22f1b6410d82b4a22b1b64889c37907d5444617f83eea21f4174186510d85c6015c36c80a30e6a1c141f5877506c20962885d0ad22130d841f5510786060fba86ad0d50ee144160e78130a2070c0c1ca5101907e1dc287fc8410eb143f636e86d905b20b7417f90f6a1f7029405383eea1f30b7487bc215056943360ec86d9219a15ca87ac75910821cca879c1d921e31b64877c2f907dd43b63af81f2a1d707c405190e9a1761d7a873c6d921cb07641f750e38db20fba870c1df2161437e074814ea1bb096486dc749102e1dda86cc13100b6435e3a190d5907e1c62869c7612197210439d50b5908e20921f6c48508d9026e1f690cb01361b646978e7f07de02bc17f85731be2147c86980df01ca42d2869c0550db20fac1f7836105be0c0c09c8dd121a31d2c1078259219f1c2c3bc50cd815e0fba865c1e71cfd4326424880d90862032863c77901461c2c39c50c58db24302861c6d905fe0ac204dc1c70db2026c1f750ad841e096204dc1c7013a026c36c80af06060bfc6e88df11cfe083c2b9851f07d60d8412c87770e0e1d248568d530356037c07880eb1a5e33e409a815f1ced42b60e790ad1a5d430607881aaa17f0c3405190bd8f0a42ee41f8730a173031c18687850dfe1cc4051849f10432e0c73047118e22208285bc6a10de2403e80786c4a16b42c46a950b389721242858c6d9035542be25985728e2f1c5c3ff85d4a0271a8480943ed87da42b61bd8e2c87db1b641f5c3ed01560faa855c6d9060e18f405683ee8f3f1a6c210855f0a291c5638a879e843f087410f8694a1531434853c7d10d921c4e389883aa143428442250a5828a0e52851c6a10de51e564218794a13f1a7484f50a18e2e20c4364509f86660d6284ec0af0ae11b4634b86f70da1426e34b86f70d9d426635086c8a12f086401250958f9a1432848c69709ee4242849c6ad0de5423e08b908ea123049428b4799908e1e62847c697066a0eac1ac508d8af21f2c42187eca11707fc844c119037d421e2788552a10b1a6c27b85610232145a841c12f06dd20a641486748f9b20dc3e6508181f203dc34a47538e261d4a83fc7c90fbf211c3ef507d8d2e1b3a387c70f0f3a0dba83dc7c90fa7211c3e950798db20f141e38341055d16be00f80210b5d41de2b180870406070283ac22306020aba839c6b30a7a41c60978522a0df0bf4157481b8dde19244228847103541b62bc906b906a20dc3f750698d32170c3758514a0cf13b42855065878a0f2410a906385fe0aba830c5310a5603ea2c5c4010b152e0e256840108e12e065c08b830bce17b45c54b83972217a45c44b81970a2e0c2f58b808daf1be436b4001800e0004171825b20bf0c4482ec77120b720fc3c243c98db20f2282cc0a5015215ba82bd04b0da9415625981e520a714c42b55051902e1d22827c33506ad086610b82190d2941362578470a0971adc2b450498d9e1ad435b8444a08f197c334904585f6410e25b80b0a083156c24b503f83b615aa81ec6b50da9131624f84c4a07740bc64450398ab6126a81bc6970dad40d606b8326a06720fc3df503185f618ea2c5c4ad08d1160e2c585890dd915fe2c1857f0dd915b634e82450b95120e1fd84828ad315b40568568a05f076c2c284a90add120e241902d894a11a211dc24f04760092815c6a70a8e1b22814c5630dd9409e10d82aca04b115c30050238d8e16ec810c8330fef210c3fb501f8ab61bb280ec26d0729406e22b8556a0331784800501781de03e40df501589a2138c05850138d8e4046378900f906240364238844a0171a9429f86c8a0131a1433e86f9074a1b4a803d007176e14dc5f450078a7615045d050058d4e1b22801c4f909f6009230dc6190c36028a800c21b05fa09ca7ffc4f10aa1) (q (ReplayFast.packedGroup 6 0x1b741cc839304d2445c13b82d71309465e8b88d41232e46a282dc77d20b60c328d4c6d92351465e8cb80ab22e21a343408269235a0e628d7c64515e9465e8d291a1232e445c4c286dd05ae09dc69f51a9a3562afa8cbd19722e246a48d6d1411a9946a669a8d410d1a1a0436c8cfb07320da48d3d1ab14a1465e8b88d410d1a1a0436c8abf23560e640f28d4ca2e346948d086d923061bfc8cb8d3b22e234d402b82e307d60fbc8558361015a07642e686391a62097c31f80c320bd46968d086d9234a460c8d191a1234a1b648c183ef03ce35328d2d19f234e35044c291ab06320c843468681235209b41c891a51aa146a631a89c91aa5469e8cf868d0d0243148d3827b073246a48d5ca6307b62d828d4d1a71c864696344867905021b742e2827b0d0226145a6832106322d742f391a516a9469e862868d0d020e4c8cf8a6316c20f6c70c51a58bca12d431c51a383be0fba8d0c3cf233f1b6455f519d85461e043bf882f10821dd43c38815233717348ccc3150c7e18ca8cbd18303be438a8cac6ab0de5464e5c18e32a32338cc2518e46a31b1b648c6518f83be0fca8c6c2b30562007c05590b0a31700bc02f51898bd2408a8c3c0c5014607b426050c583ba43128c2c029005632cc0d88ce0a3070c1c17c86fea3030c1c1f7517f8916023a422c847108a428a39dc73b10821c6a8becd370bf635128bdc6690c7145e61ca81e307dd45de25580b0a2eb001c02f5173896e15ba8b8c30b0dfe1b641f5826d215545ae36c81e306f60fca666cccd02b6340a8b1c1e306f6053a888c83f0ef92aa68888aa9194d45565c18ddea2a720bc3ba514f9a163354635913d82ba04c2891c0bf01723142888c2c7057a3622886c763221720bc38e50c380ae45aa735c57503e939260b081f09a57128c8b1470580aa028c89881388dff444c37f91632216444c382914e8e0f031c051470580ae1bfc885809b0e0e0b9c88986dd0db61a2434087051a560a1433085e51706346c63e8e5f0c86174c4a081611ade439c17f8ddf22a645526d1c6450c8639aa695c6ff0e0e444c04d86dd0db61a2434086610bca39246cb8da31a56190c2e982d71b12454c8884e498d1219e436e85c51c920a32695c6d91a5539265c18e5f0c86174c61585b71b9b11247244d7f82ca3962695c2ff056a0fbc01180ad08e1327e06180bf18bd1bfe04d86ff0bf6444c36e86db0d121a0433085e513932d54899861d16c11c1636c870387420faa37fcd2b193e373402b809b094601dc38382e71afe430c4e487031aba072c05187350e0a1dd437f8c6b050a37b46c485d30416096a37fc0570396028c39a87050eea1cc437f871902c2016c0038ded0ba6096a381c09b0e0e442c03b84a31b9a327c6958d7f13921c0c861913d00ae0b9c88986dd0db61b64344868103b2439c05783eb06c20e8488681af035a329c66a82c71b120a1433085e51bda31ac32185d302ba2502886c0772246028c39a87050e8e04e428f85731bd1272686180b30186031c05f80b91aba37846358ca703b2061c01e808f09ae081a381d0c31392072c89187031ab9272602b82e70626190c6f64703a186077c85880eb19aa015c17386d9035e0fac6538361006201ec39287270dfe1c0c3b8878704be0c4430a861d139135fe6958c9f1b9a015c04d84a300ee442c38382e70dba0adc87e8d7f05ae0a146f68c6b0c8602fc18981cb224606bc6ae4d7fa1fa34ac6e6809b094601dc38391130dba1b6c36c86890d020bfc15a90e7003e08248709171221a030c33085e51afe190c2e98c11187a115c0468b88a2e3072c0e78d309a57373404d84a300ee442c38391130db234ac68582ff056a439c00f820919fe43840618cfb03924432695c5fb1a5545be3bf916da26e0c42695c6dd0db61a2434086610bca34ac32185d31879327e889910b229d2aa615c8c9e954b2aa4552861d153d45ae015805a9b9b026c88987070dba1b6c34486810cc217946e691618c8644ca885d11322c2442a8b1cb831b7945664208726a21745640f19113221645046e4510b8136458c0f190c5224e1c1c15d910aa2d345047335167a28232f2885c20f00ae17ec17386d9053e1dfc3818773221545962dd90b58cea42d43fa43b7876e2b728b1c1e3228237a28b0c1e30db20bfc15882b507e608c41bd828aa2bf01d402b820f102a0a7c3b9915d90821dfa8acc1e322b144be8978774a2b7015c40a5159a282455e5c18e5aa2a71b648a98c3ca2ab36f463e8815017e417a4a6c6171299451e398883f0e492bce024808e95df1b64579861715dd449636f803d007e070a888c9bd137f270c30b89be87db12941f650cd8e6a028a6fec20905692056107825a8e0f1c1c70681e322811c1e8928091219a026c8898daf05e2015c687914722223754107881518de02f46b081af228634ec12c80e50eee1c1c3a4813102ba06dc66c4815a226026c8669147222244940598df5007a36bc6ea820f22960bc402b86dd0db61b6434486810cf20a1433085e51c2236342e282d70ba6023c12d87750e0a20546fe8e050c8226fc316915385322bc26fec48b090a37f470085b70bf630a28a3d12503b2358406280bd228e38128a7c6d90d1a1a041ca83eaa24b026c8a591131b5e0bc402b86d9224a02ac0e381df1a7601cc05187350e0a1dd470885d304b6) (ReplayFast.packedGroup 6 0x34bc31c86591a3e2e0c24f8d1a9bfb44740f28cfb00e6076c67f80bd01561b6415891e9056e486464b43e180e60bbc0e380ad01561b646fe87790ee21dd43f4883f105e1ce43c287a301460f841dc8d0b056a0ac401182b708e20c3468d8d0f0946127c8fc43d78d1a1a0409583d723e248cc1ea839924620da491a922f23714916016805ea37f128c8df51b98db238348dc8a4aa4630f5c8f8923306d204ac346868107aa0e6491a82ef00a602fc920922f246239fa917d22f246948c603982ef0db249146f483b9149e294c9188a50a48b071c05680ab0db20ad41588023056e11c485f84a31cb5490e15b82b0a48302b4055863d0c72173431f923b04bd48d688e922ca4670f5c0559235246548fe2e98e4293930bc402980bf01461cc439a883f105e1e143ba831504b618fc30a85cd139148f617180ad015618f431c85cd0c7e096c91dd05d062948e615a8d5ca46f184c37f523583b6079c6b440098012017a413c843104e19d2919ce3f21ce35ea918c1c72462097c3bc87e90e72028c22d9156a46302b405585cd0c4218f473f51b980e60bbc05580530db20ee46f482b5056247a410482b7197a096405a802900f646e43bc522f86d20bbc09581c700a601640ed8d7723a61d2440b8777240148b66a681db1a6147c61eb8d5b03b637228a1c6d914b62cf41ed8ab687af0f5c0f38dc9228647c290dc05324350f5e0b0911d07ae48bc9168d40a45f071c1eb922f02c202f417790d8a45f0f5c88e81611a6a48b607291bc8e3b0ee41f043d783d604ac88e81e90e3a0f5c6db522ba2161e221ebd22b1946447469a8161017a071c05580530db207c4910876507ae0ee440b8dab0f160ac48f482b7061a36ba915d11d1a6a01cc0b080bd038e02ac02986d903e248843b283b9102e36ac39582b124530adc90c522181ca01cc910819aa44f4464031471d82c202f40e3922903e61d8c417871d244d48a60f5911d0db20d841f583691a82039409581e902c2071c02985750ad2147c0998743107e1c64913c161244b02f4911c05300c548863ad8759105e21043a387610266487e0f9851f0aea15a290ec4d70b2d486e016805aa43300a403d521782c202f417190d89b4f37c48ed8da6a3e31b7c0f5911d0382014c0b081c7242e474c3a1883f0e321d2440b877702c202f40e380ad0156014c86c805b05c60ba41788007005a47c412e91e90b9a18f46f8521782c202f488e81c70156436417182e91a7647a469b521580ea01dc8aa521380a6446a908c2eb05c237e2901c2eb05da47dc72350bb80a642ea8facc9b0362332288ed20323ea07540f081df038e372471f8d7b238237a4713807505d609dc6cf911d241f455c05680ab094647dc73f520d8bf6396a905c053005e0172904c2bd23ad481e1798df0a40b1b6c36e85e10cc1480e8fa81950efa431468391c11a162e0c68d85fb1a5e47f605680ab23ef178431e51f583c243148fa8d269bfb02ac36c90ad04b237f468551f583aa01648fe91f5017a327c6b051f5a3ee07540f081c723ea0bbc86c81611af5480605586d9215a09646fe8d5ca1b3014c89c87e90ef20964008800721b147f68fb81d503c2071c05580530db247d417791fd1af6058489c87e90ef242b412c91ff9bfa37a289cc0530e421d2c89c51fda3ea0bbc8fb81d5038e02ac02980bd016a326c0d891e9199235740ae80e1215a436c098512fa25e097a8fbd1f723f543a605190e903ed47ee86281e11a4d47e668f91a51a5d47de1b491f583be457a8f9cdf906d2343a8f8c6d91b1a43dc6ea51ef85f618f28f6d1ed1aa5476e10a91daa3db0ee46f847ad905e1eb28f5c21505b147a636c82cb0561479e8a380a2a3cb1ccc05150f5814643d40cd5033814640cc26051e38146131c819d0330e61478617d865ea3bf37541dc8df8a3bb106c11d51db8db20b2415951d9a21a07c26bbd1ad1aed475e02980b500f601748ead10b0e51474e0728130a3a3077c87751cf80ea0a728e6c16b02ca330a8e5c6dd0db2472616e82db238f0bd415a51c58db2470e1e68abea3831b648db51bf970635ba8dec053017a072c0f88131226a1d8a8ddc7c70f4e1cba8dcc7e90e5946de10d82fd056946d63c1801723671fa438450bba17601728d8c03d038946b68d68cff02da31628d6c16502c6317a6bbcd231aee058464251a58cb218e2854c4ef0a8a42a2389c7130fa141ae835857aa3431a84363519790921f8642187e0906b20dc41a51718e72028a8b6cd41218a345a87ed0f321f9445e3ec87f3109d1f2e42187ca8efb46848d29171232e445c3be915f83c238fa3bed0c5222e345c3be8d69039601546fc86df0db206ac00f802101d607148d98ddd22be45b472391ad093a128c2388e32a35b0b8403a80c3235945b625a86db0dba02c431c80cf0cd1457e6fc8ddd05c201d406180af08e238cc8d883051b6e457c10785cd053e18cc3bf863f22d946c66fc8ddd05c201d406191b11c8d46ce8628d170396030c02a86d9231a0ad404680af05be0c042368e471c6601dc8d8c4a3235b0c4c3218e428efb445c6fc86d903aa06ac0d7801f01d632cc6708071017200c403d87270e4a210441f87870efa46b415a82df06020c4472386451c6e40bc71f51ad996601c46fc8ddd05c20a7c107820d1b6e364c13b8e18a22f43148d4868d0d02))) (q (ReplayFast.packedGroup 6 0xbec1828307060238346e48e3f1bd202fc10781d11ca2116c8ce4e5180a6028c398883f088e1c64728512b9b3e12ac72d819700e6066402c86d90c72196470691151bd246d40e8912b1c7e45ac1f9838b052146d617080bf0c7a173402991f71b92083c40a83e30eea116c41787810545367e72d807300a6399c060849f1b3e02bc16f82fb060a0c1c1808e0d1b9238fc6f4820f03a247e26cfce6703321b6425a8d9f1bd248c40e891b4a46318f42e68e5b093e0304039805323ee372417492309b3f18e40cc86db0dba1b6415880b1064619a20f4c0530db2470415a8dc9042a0bbc0f48d9ea45f02fc05a8caaa43f028c398883f0f7e130a8fcc0a307c61cc42e6883f0c661e1431f82bb0621447665a82d9057a47e288ac6dd0db20ac415a80b1042a44720cbc197243e0c1c88a8e3ea43f066436c9115236b0fbc71f511580e6066436e86d9077237a48e083010562445415a8dc91cb6082410a82ef243e46d4733521f80a6030424f83e3241f1734901c4b50c7946d625386390162196488ec0cf05b9445636c8301056a008c6b6c4b108e1272631e848b8b9a0f8a1ebc301056907a6051802d1391066605580ad223a066405f80b5018207a469d8c991a8e0fb48d2925483d32e0c0f481db1cb607a40ed80ab015a0f5c8fb8e7f238237a40ec8e3f08ab0ee436c83e18bf62afa0f4c199017a0f5c0f491151ac907a60cc80bd016a326c0608d7307da35bc1eb91c11aba07a46c185fb0db235a41f083b907ee2b746b6845509162b221f0c199017a02d464d80c11ae60fb46b783d7238235740f48d830bf602fc6b08093223a449c6b483b91af6079467f80e507c209d46ab43e180a600b410691b5054507a60cc80bd015a02ac917863883330f5c05680ab03322e0c8fb9254833344741eb91c1224e071c05680ab00a606640f481d703b2076c894920f01461ccc4208759033a494492e41e9833244741eb91c1224e071c05680ab00a61b640f481e703ca44a41f08b83240649443ac88410e66028c910919107722b8456e921f0c4e360a928c19d033e03941dc8d16a40702ac05683d703ce44a488e91c1224e071c029923524a2028a30fcd171a36005600a8464833344741eb91c1224e071c05680ab00a606640eb81d903b638fc8948de9241e0ee4051873310821d6492b8d2683330f5c0e380ad015607a40f381e5225206649018b8323ee46441dc9221243e187a910cd2f0946346a90fc0532441480e8e091f7246944a690191c11bba47dc903419983d2079488e83d72382449c0e380ad0156014c051873310821d643bf8b8323ee49440cc819b0022039415191291a5d06660f492510e6a20bc3a38731107e1d7c0f381c703320ee490f8d68a4a31cc441f875f07ae47049288d5c8c3f187c6c15235a2aa128c6f85109a40e48d20f4d11d07ae470489381c700a61b646f4920f24be07a41f0809b05da028c39a882f0e8e349c8848d7aa4bf0f5c90791c11bd2447489381c700a6078c71f83b905d6028c39988410eb2066c002911d07ae470489381c71bfb014c6fe525d81ca342a91acddd05da391a90fd23502c2487c92c510982c244248e9525b82ba017292cc05302c204ca92bc0e5033549561eb91c1223a494e3be917d1aa511962fd8464a4a30f5c8e081c703ca3924685520785d6481a728d18b1ca1493e36f81c0a4430584910524da2161f0a925c5fb24930a8c008819a802b0bac1dc8013002a068422e82a28c3f128c8df81db22ad186630c861f16c146f60b091bca46b38fc0f28d16a3ff0ae46ee51fd8e62028a8fcc3b912d11e8e90882e51bb90f868fe83d787c237248fc80ad01561e8c31e85cd07ae075c1f0911d00a61b646a68d7b00e602f48ff92471c1a48f4104820f2469491e05680ab0c72196473392399706127c72d51ff838e028c39a882f0eea02ac36c83e3102a47fa91ac2b51bd148ce8938d372463083c1f1522f817e03046b086591ae5486605586d90412083c91c50bd814642f418a51f9815a02ac3d1863907ae078c36c91f905de0b8c1748ddd237237e28fcc0ad01561e8c31c83d703c61b646db82eb05ca36ac6d791b986420ac23d1c3d703c61e8c863d0c705e20bcc6db50c79ba20bbc72347a387c239fc3d183d703c60f8488e8dc91c7e35348638de9077246e48f8c4a322ad46e68638de9041e44746a68073038e014c051873310821dfc15185fb22ad431e88e8d4d00e6071c05680ab00a61b6415a8023042a11c46cf8e5b005a128c6fec0a313931cc441f871900bd1e8e1eb81d707c202f46bd43d787c20f5c693461b8a6611121f1d0c704b50ede2fd83b687c30f5c0f28d0707c6447467d807303ce345c17781db19fe02f434686810732071c05680ab00a60f8412d85cd0c3618f46878d2f1706346c25180a30e621ccc41f88410e4a1dfc6fe8d0b077217ec151461b87c6447467d807319fe02f468b81c700a646a491e8d2f0c4627221f1c0ab0db2082410782b51a150f8602983d703ca079c68b911d19f6341c0ed8cff017a0f8403982ef0d1a1a041cc81c7015a02ac3bc87710fd220fc39c878507c647cc18a91a90c7e186c31c8d2e87c707941eb81db19fe02f488e8cfb00e6341c0f38d1705de071c02987790fd21ce40518775105e1e8c3c0872d015a02ac6fe8d0b041e0ee41f182a30c4e) (q (ReplayFast.packedGroup 6 0x210441787590efe1ed43a392751b8a2e0c8a087810c3e165c382928781ae4a1617a80b0a20f12cc004d2391c7e07a494290c700e6074402980a30e6621043ac81d1032e01cc0048af117061ccc42087b5032e01cc883528585f618f42e68dc903a201cc177923780a6028c398883f0e32017c00383e2a35b1b641589129864602c20f4ce3f093a01cc02981d1096a431c0f480a2a20f396c6f4845f23d211dc65e41e997061ccc42087b5001243c40e8849d015e065c03981e8a1e31ccc420875903a2065c0398da79b4e2bc61dc819e83d307a472d84651bd10026398883f0e320022262c0130339065e0cc86d9032e131457880bd017e030494190ef24f12bc60cc86d921e2441c57850f1a1e244a491b91f9225343c430984c5251a444e5c19190a1e3131404d918115e3065c2628af1033215cc2b790f10aea147c02c8e371c764a0c8a0902f235a072468b80e524b243b63a1883f21d943c657884c521e2498404d84a12252444c6fc82e7250944a65788197033215bc87884b90dbe1b6c17b912921e6165a894c4c515e243c4930809b094244a494250f183321314943809b09424a3487886fea51b431c942528ba282345c71d80e5039e0594944c0a3226204ca943c4b915e2065c36d86dd233a4a1c16f917aa50f13148c092851706127c719518183321b648c05285832e0664262807300a6450468b8e3b039e0594913519d83324672941ce37205e35a293ec63f0db22bdc30e8aee95e312cc0cb4aef8db22bbc57844c5832e066434686810db20f5426280b3017a02fc05a80c124f249dc1dc84b324f62e0c93e902f1ade356c8a09231073233fc6c1928186d249fe2fd8a50a4fb0f5434686810db2395c8b4926f1b820e641b4923114a217ec737527b85ee02c293ccd61205e381293bd273205e35748f48c9aa4e732e48f48de0a4971d643bf924a898b2e0c26252458db61b7425c84a11042467e182917a9cb311c41fd846d0dba0bdc89580b1019a40e2262d24503a2065c0cc8053098a12742b9856f0a3e15d48cf91411a363964072816502661d0c41f875f24e6498473084a11cae40bc0fb8d6ea4e7346c17592571b79467e92284c50772116c8cf52058e8640bc41f8d831aee43b2886c0631aff44340fb44c5a48a0bac0e8819700e6066402980a30e661cd4420882f0eb21dfc3a384c5249645042598d1b0ae6039428f8d7f0265131692282eb00e6074402980a30e6a20bc3a38197033212cc2b9851f24ea48146e284c50f02450468d5205860a18e431e9273240949d60cc84b30ae6147c029926b01ca04cc0b28e76a4e70bdc8fb44c5832e0664259856f0aea15cc28f924505d601cc0e8805301461cd441787470e6621043bf8731107e1efc1dc86d91b8a083c15184570f0249ac24586330c7e131493784dd156149be8b48d1e8917014c245526ba28234ba3c0c1d100e61e024e4c053139100260298008a4970ee417581d100e6492a934c575098d498e25484b71cdd49165c181d1032e066492f9263248a128425192352282395c8e09221205e34ac1b48d6f242e49a47005245a4c60bcc0e8819700e6066402980a30e6a20bc3a39245238245042598d0b0ae6039428f813302ca3792922d263032e1c14935819703a20bcc039805301461cd44178747248a37160cc8053228212cc683857301ca147c09981651b894916179805301461cd441787470e6220fc3c283d503321b6493780af0ae6147c8a08e09248a0acc938c2b70619491639a882f0eea1cc441f871900a6082410a825906d249146814e0980a647cc7048d0f02ca04da937c1990dbe1b6c36e86d905620ad410a82dd096615bc05891150196165a936c20907c549ae0cb819924d30bd4933c6df0db612cc2b780b101b6035c2cb470585e601cc0e881991b56450425987051a1549962548572a4c7065c92f81991be239848e08dd124c6127c8a08e6f1a5e40bc0728369237a360a931cdf1238237441ea90c703a201cc0cc9141096634bc382c57301ca0da428f87049b4f1cd441787750e6220fc38c8df1238237441ea90c70332014c36c8da705ea082c90d82b504b2056400f836106d2053c697525f896e497c930c30523ed497e0cc84b703a248c492a9141249236ac6f28d0b24bb059492bc36921b1495617282ef1b5d494625b85730a3e07440399141249236ac3c08d0aa4931b6c36e83010c7244543345231896e46762b786df0db60bec31c86590b2e035c058478181ca0da438241979706065c73f80730332396c8ce80b3017a02fc05a80c11af6383465e8e6721e638fc8f48de90bf60ee43c082f72453129c0584781817e383405a8cbd23d237a40498e7f1b92083c1518781105e1dd491485d31cf548a60498053102947a617a91e8a33b396c8ce8e3f032e1bfc8fcc19921e146760cb8e7f094601cc02981d105e6028c39988410eb21dfc8ce91c11bd217ec1dc9248a33b065c73f84a300e6074402982f301461ccc420877f1b9246746f485fb0772083c151519d832e39fc251807303a2014c17980a3233a38348da86431cf546d617990bca33b1cc441f872500e61b6417a91e9056248a465e44db89b602c21f9c36107e545ae1fd80cd093544ae2528e4781b602c204dc09b1c8d3946046849a9b3f00a403f41979706065c03980531cb6367c255912b05be) (ReplayFast.packedGroup 6 0x1fa43ae819e9c8f131400a849d034200240cb81990d1a1a0436c8e3721c60ee46e0926f22d20da41cc8a4e95bf45041cc9142898b00540cb81990d1a1a042628adf1bca128c91a91c122ae2e0c8a08399228638ca6f2c68d0d02026c6f88e7f238240bc6c18e7702da450c4778af187420e4256fc015034239bc25189c99706395a3dad14b1c29131600a8009033211946ee925f1bd1119624e924888c738146ea83012229005600480150dfe460400ac015034200240cb807300a6118c56f91c10f46028c39988410eb21ed472389c915e2026c5c18e33098a1192578c46315e1272672381a108c601cc029801500122b7c8e087a301461cd44178747032e06646ee89c91bca15cc8784de5832e37948784e478342118c0398053002a002456f91c10f46028c39988410eb239648848e471c6d44260cb8af180e62bc272cd1c11bc2391e25592609c63111c7184e098d121a042f24adf8342118c56f919a95c30acc15b831295bf0684231800900e6014c56f921101461cc441f871915c23824223918b1c613826039805301461ccc4208759032e2bc2570c1a108c601cc029800915be48440518731107e1e1425a80151b82083c245919895bf12d4004819915be49246ee4adf8342118c25a801500120b9472c446383a207249418dc4802b002400a86ff230200560d080091c0a065c03980531bf207442318e1505e6028c3998735108220bc3ac877f0f6a1d1c8a48adf238200546ea4adf894e37e40e88e091b5d118e00481a11c0a12ac93081a1001238142558df903a2065c039819900a64954051873310821d6492491df033d068600486db0dba12e40d0849d0942127c4109245230219a4250849f104248e424e819703321a3434086d90c720c048aa8b83228238cc6de83991a360ee41b48a4e8343002423186ff0972002436d86dd08c619940cb80730332014c36c8ae1227e44bc8e091091c8e07440518735105e1d1c0d0864515be43c41dc8de50ae50686231912f238244240398053032e12e400486db0dba19945708e4703a2028c39988410eb21cc441f8719032a0682897d13f033244bc231919ba18e01cc02980a30e6220fc38c805f00e6014c051873310821d640cb8005033944fe57084b900121b6c36e84630cca065c89f91c12336391e04d8ddd0c8a2e0c723519ba382118c0cb84b321e144fe2598dc5032e118c25c80090db61b743328ae11706431c057807300a61b6489f809b1c66191460983130bf60adc1588ddca27f12cc05786d9227e0ac415b807300a642fa89fc463032e43c20d0d1ed03412b8625c80090db61b742318665032e01cc0298df91c2a2b840e882f32382028c6d78735105e1d1c89f8e099c1a06642b985310a3e382289fc00909663832231d1810972002423184b521c5118e0cc84b508c644be0e881cf1b8a44fc68b44638972466c25a8009032e01cc0cc8053225e36dc5c1924905c638cc6ee80a3041e1ccc24588410c7a18cc3ac87b5014e18fc18982b7057a0ae46598d93008e023c23984630532067a897c4b900121b6c36e8669225d396672c8199249144be03980530972466c17280a30e6621043ac8731107e1c6489784b9233612d431c83011cb1466e004807303321b6c36e8df903a212d492492611baa36bc92a820f091619a4319512f87720682871c6db0dba467a72cc07300a6028c398883f0f0a36ac8cd92369c8f38cc2fd8c128343065c039805303412b8636c91df1c2a2b74570861715bd00260cc800923820bdc871849d233a47dc897809b0946391c7338e571cb215ba8cec49d0942127c9308820a1c7002417b81990db20fbc871800905ee47040cb8199139247dc8ce8e471c6d272625984b521e227228f8c4b5094e39ba877c4a71bc1438e87190ef00120bdc0cc9261233a46969338e3ea33b0bdc8e0912f832e066493390f09bcb147c02985311a1637940728165026543c636c8de91cfe2e0c90650efa1de438e004819905ee438a877d0ef09663712877c009238212d40cb86d921de377404d8b83076f0edc71950ef8012470425a910900e6014c05184b9032e1b6c36e86d921e243bc1dc8add15c2185c32f8adea1df12cc6f441a18342001402f4dc583a238fa004c1990db243bc0044a8da25e028a0f4c2e92159002600481e91c6e036c0cb81990db22a34547809b170638cc05882f5076e3772547c2fb23492a3600481e91393129c71b41e98012065c0cc868d0d0207440f4849d139215bc9188575170645041cc92211b8a34ac1b48a8f0c4e2a326e2c0591cde481493a49c9939247c473f49c9893a0bec31c86591ccd07a60e880730332014c0f49231218e028c39a882f0e8e37140f48009096607440398053033248c486380a30e6220fc3af856f0aea15cc28f80590f0249bc817914119fe35dc0fb461f82da07ca0f4c1d100e600240f489c9218e065c36c8b830c3e4674906c3b9241a2b728cec199220f399c6f48da781b64a124e4c19905f618e432c91ad1b823784177820f1391187e0e8807300a6028c39988410eb2065c6d340098012187c24e84a1093e4674410461f8c3e0024039819900a612cc2b9919d0a3e431c945470590821ed230fc0090332187c250849f2462208230fc1d1001212e40cb80730332014c36f86db220e15cc2b7851f2462431c05187330e6a)))) (q (q (ReplayFast.packedGroup 6 0x8043328d1f092e325c691864508ee47344844463832e122c8638add0db206640d580eb034243144e4848b218e065c56e80090efa331414a84630946116c24f8de51cdd118e8c680770db206640d580eb01be0684862805301461cd4417874708c601dc0298cd1856e42fa231c0531a1e33642318dae998b1b640cc81ab01d6037c86290f121a12b7600481991aa638c469d8d451a6a01dc2518add1987074c0498ae1a28233ea56ec0bf00121df402986d901461cc439a883f105e1c643ba8add19f60da454682590c2a08245704add817e002456e80e9198a430c0b58d4895bb00240298add2436016c6998027005e085401283f91a852b760cc805302b2053c1b0917504b1205656e8d2e8c3738046ea85fb1c29122e25a9261096a065c0cc86d91cbe43140d580eb21ce0c04245809703a607346878cc31a1633fc01581af1a46325c8e692088917065c25a8e5f218a06640d086d9035603ac873830101be4954029861b0ae6147c2458dab1a0e33446de807502ba04cc3a488170e6e441c051448b896a066430d856f032e1b6c36e848b0c661e8e2708668891712d40cc861b0ae6147c0cb8e5f218a068436c81ab01d6439c18080df24aa014c2e687a3102a01d4107877909161fa43a591071a3644261b48138a20f1a34340839900121df4877c45b2285186e6e48197096a397c862819903421b640d580eb21ce0c0401092550f4643bc340868b0c3543be02985cd102a1de46938cf10fd20da40ae9138a1cf066436d86dd0c7202c433486df151d1e8e66a87a31a15397e92a8009033234ec69a80bf1cbe15cc2988cfb1a92074c92e4e5f80123532547c0d9019e07124e4cdbd1a36339c3d1c36902ba43620d0c0bd017e4514917419fa4221e8c6ea419780121df40cc86d90342067c6a0809b035600840cb85fb1c6611c42578e3e832f067c0cb82f51bb9067e0d081990dbe1b740cf8e5f23820bdc54789c91c6212e4236847122d649ea72fcb830342431c0cf80090efa066402986d921de43140d58a8f01be03ac17a91070ae6147c86890e70bf636f468d8ce7041e0da40ae81350e92205c3bb82610ba6397a873d0c51bbe342c0e990f0a1a3014c6978df11ba2074c1b490d121cd441e17a8009012639fc8ab90f18db206640d580eb01be4314004877d00a601dc25185fb1b563354685815d06d204c43a488170e6e028c05e80b51aba06bc65350ef83321b6471882f50562396618f80b0951f1b7c36c8a8e9c630024929419f80121df4718819f238247c487785fb1706129c72b49c980121df40cc8d471aa644ac8be419f801238c472c8093015e06840cc86d9218e43c486281ab003e037c07582b51706067c25389c8a1e3129c6a34e59815e00243be81990db212a493184af1a8e395c0d585fb003e0ad46f04e31815e068400481990db212cc04990f12382481c72c90c50356007c21f8e30a1e3002425980930342431c06080af03321b6472c90c50356007c06f80eb056a2e0c0cfc49d00121df4029819f00ea028c39a882f0e8e439c2fd8dbd1a36118c67350e780a634bc67c84631ba1067e24e80af00a601640cf8dab1a1601dc1b480a32262453a72cc0c1093a02bc004877d00a61b646a98b8322fa35148ed91e9056201dc6998c99056e028c0168477228e01fa723c1d31a5e346c56ec5fb1a15118e1b4913c834300240cc86df0db20bec23183b705f600240cc86df0db212d456e84b505f6066472381a124ce48e2723c2fb1c8e18e20d0c2fb096a18e431e85cd03420edc4e480090332014c346868124ce46b404991430732431469a82ef2465391e0cc832524f538c6346868104e635de13d83929a6f0bbc6d541a185f600240cc86df0db20684231cd41035603ac25a846283430edc17d800903321b7c36c84b503422b766a38a8f835603ac231c4630161068625a9261076e272425a8b8305f618e431e85cd03420bac03a80090332014c91880932472028c398883f0f7e2a3c91b8dbc951f18fc1db89c900121df422b84c29393002405e80b5018235cc65c81af1a8d1bfe015925a83430edc00481990dbe1b640d091c11a6e06ac07584b524f6118e06680d703890ede2558a8e832f00240cc86d91a82065c6ee41a183420bec0048199096a18f431c85cd235a45546f08dab00ee127c1779267012648da0d0c0b5018249ca0cfc00903321b646a28ddf032f45440d5409383a6349c8628d4c8013002405e80bf0126065c6b086ff060e439a0cbd1f90127118c0cb8009017e02d40608093033e1b640d08cb301360fb41db41a18db2065c0d08463801202fc06080bd08c649e47064463801202d405e80c124ee06648838197001202fc05a80c10126129c0cfc6d91c0a38dc737927307722b742fd89c8812735dc2558a8f001202fc0cb8df9228606646bb84ab151e002406080bf08c637e41dc8197016602c41828daf0122024c0cf4d778012030405f80b303323814262c2fb002b12d405840098012005437f9181002b065c36c84c5002a06861dc8ab6802b00548898015093a49847238015013e12740d0819900a6016472c8e3f0ae64a0c81785310a3e345c6bb80e524b21d0c41f871900b600bc7184e59832e0664346868115be396273bd141073139660cb84c5002a450c1dc81971b92027c050819f80e6014c1b090ad0ef2) (q (ReplayFast.packedGroup 6 0x32f473386d908ee25ac15e8e0c9517066441092550dbe1b6c92783e114a7015c0e880731bd20ee41078a8b0e6621043bf829d056e294a545ce6714d7127c05180c7018a3582529c03d149f0324526c6df0dba33140474821a4aa0744039800918ce32046358c6f00ae031c24f83b9041e028c39988410eb21dfc14e82bd18a220840db8c5510c7038c0cd48218dbe1b6c4e483e1896e165c2b741998db2066405581c707c235046a28d3500ee015c177882124a6354c8ed91e90562128c6998c99056e00cc4318749016e48b2431c00918b611e423b8d43089a351a410cd3505de015c6a28077038e02b405586d9076e18f46a385cd093e218c8f482b51932082441048639a8a0edc6a3849f015602b431e85cd1a6a002462d81c70d1a1a243458a4d0176031464c8d31007a075c4314a4d85de015c91943e187c22a2a431c1b7050603ec21d82250049208605d83e287c30f840048c7d050e38721f0c1990dbe218c0ed8a530332218c3468681149a0e6441090c707c2112c1f086890d021b6c36e86d90cbe179452783b915ea1b7436f8dd11a5e0da46734a4f9be236ac68b85d31bd9218e3468681149a0e64410886323d2294434486810bca29aa431cde90772218c5274a4d833207945268a5188962722527c6d914a217ec73f4a4d833207940eb8821218e071c36f8a5300e61b646f483b91cfe35ec73384a30bf6492c06288410e6621b4051482180e606640e380ad015618f431c85cd104236f402b82ef149a346c0728369149e0ee410782610ef21fa43ae819a949f1b648dc8dde949b079472d4821833202b405586390db246e4346868110420e640cc80ab015a18f42e683b700e6071c0d08cfb03b6345c1dc8a4d1a0e37046ad805501ca127c06290f4949b076c0048a4d06d233e462c4a4d841e015c05580ad0c7a17341db81c70dbe1b7436c8a4d14a2293c130849108b61de43f487390146112437f4d1783b601cc0e38de11aba36ac685849f018a015c1b48a8c99f71a34340882107320edc00486df0dba32246f488630772339e5268cc588921242410c199015a02ac31c86d9237206640f28073034237a46e4820f00ae07940eb80ab015a18f42e683b7038e491c6bd88211ccd293636c8a51149e115c5264aa5850e2722545c00915b9294e8f481c08eb70ee493f43e1801231ac1dc8ce683330f84004819887c30f8417a91a500e6294c36c83e105ea0ac415b91e923b61a3434081d124ce2a7c3ad8a8b073238248ab8a6b8db61b7432f86df092e39fc4318a6b154a188430a8aac8eb700243ad8c7c953f036c9144a8b87c21b6417a82b5003e47a436f868d0d0233123adc0091922128c63380570eb529ae5458a9f08ae29aa662c2870722053c0bb81c29987036c631c4a90161294e1f084b505ea46b431c475b8012319c6408c6318a20bbc019847701761d268f3807e87c30f843a48cc31a811d260e881cf1b8a122e8a08d1687c3449c004848b198a494c3a48add0d1a1a041cc81a10db20ee41f08dbd1a36398402b820f01ca0da45298a510c42396c13084b30ae61de428f87e90e9604e21f0c68d0d020e641dc8ce70eb61b641f0836919f30a1c68948639a4e0da46e4475b87721b644318a51102a17ec0728e7f096615cc28f81390e8e20bc3ad819a95bb2b7463b43e187c23742673c0090db2319c62c928119211d266629253091606840048c6b1bba36ac685805701ca0da46f484b30ae6147c09c8749102e1ddc1418d8904160962662c2fb096a18f466284410ae5331617d873f13912b761438e1893930024644448b8dbe1b6c56e80d32282122c0bd820708961632245c48b1392450456e81a11c7e45049299127198a455c1dc914102561b6425185fb10da492c6bd88410e66028c062844b24dd33168a08e7e99670c740584af58bf649f457a4add8012450464449c985f6272406b801493930edc17d848b0342449c25a863d228217346e48e5b1af6399c02b820f093e208606283e28e7f034c05846ff8012317c0628c808917002463582871bb106860d082eb05d236da0d0cd371bb9066662d82871a7d065e25b90e28127205c39f40098012460c36c819907de002604991930012024c8b68d410db206640d580eb19c205740cb81a1230a1df403b848b1b6e47046ee819f0bf6026c37f9213039638fc6b48743896e40bc87146ff893a4982245c0770012024c8b68d410db206640d580eb19c205740cb81a1230a430c38d88410e4e122c0e58e3f1ad24a0c0d78cb308ee01f2245c197012637e4004916d1a821b640cc81ab01d633840ae81a121861c6441f87430e620b8c03b80df00a6028c099849d0a3e15cc71f40939706024a231c6450985024e004877d0916024c8e08e31218a391c2458093238238c436c8199035603ac0cb81a1218a00243be920700a6016423188211a36339c6ef802b02ba01d485d80a3093a49143138e571cb640bc0c588fc88c7122c04991c11c621b640cc81ab01d6065c0d090c500121df4903805300b201dc40a84630146128c22d849f19f239fc737815d205e062c477446380121df48e0881500a61cc441f871908c617ec37f8cd488c71cc441f871900a61bfc67c40938916065c00481990dbe1b6c36e86d9218e2b7486281ab01d6118c0e981cd0126343c6978d1b19fe12cc2b7902f035e) (ReplayFast.packedGroup 6 0x450230cc0c3039a01dc3d2863f091618646a347a58186073402b90bc8f1b0a746a6461980ae12ac31c863306021734919448b8c8e354214ec19900e60a747198db71bf218640f5878d0136464471f81db2506031c2458e19001231dc1428d9304160b8c02b923f07c51e360f58db71bf2002463b8e3f03b64a0c3c68d93050a38623c6c4b700e61d6c245c1cf09151d6e10580c7093e0b8c02b870707c61cc42e6883f0c6618f43c2863f060247fc1884619853a06647198619013637e434486810db61b7433085e522c2390a30cc00918ee38fc22586188c370c0431e4619896e37e46b480c303921b6c6db82e300ae01cc36e8e37093e29ac398883f0f7e186430d80ab22f5186e71b92690add18663238e42853b01cc0cc800903a2495414e86190c36076c817875b18fa36f47008e611cae015c25080c70c8a028c398883f0f7e25b43c5c0d124d2081a3adc199053a186430d81db205e1e2c3ad86db0dba199434486810bca368c899478ba4aa07440398e151ba239bc02b849f018e028c398883f0f7e38b40638009192203440c382071d0615d43c0c647098d1d6e36d86dd205e199434486811b5e179470885d3076a2bba38ec0090db231ac64083b90bf646ba30dc29d033239fc70686890d021b6c36e86610bca458473d4619853a066492a81d100e61a3434086d90c3202ac30d8dbd1c0239846b780570186396c0f283991a3646a41b48a4b14d20ee431386171bbe490c189461b8c3202ac0cc829d0d1a1a0436c861b03ca0e6438e82b10f02356c67f83690eb51e0615b868d0d020e648a1925503a201cc36c8781018646a422d878b12d6341c02a83130c2e0ed4562478b92d637423c0c68d0d020e646d791f30eb71b6456f471d8d1a1a041cc92550db2119438e8d5b1aba360c67f83690eb51c768a181d100e61b6406191a908b6205402a80a30e6e205c3d2871d0bf62bd46d5471d83a237446f883690e39186e0cc87b51c1918660cc829d24aa0744039861b1b7a38047308d6f00ae030c3c08e5b0f1a15bc7358765102e1cdc3c580a30c320c523c6c49d15151e060048c7d1cc21b6c36e86d90612377c3ac83b901922afc5628e5b0162185c25486651581186e36d8199053a49540e8807300121b7c30d87810f6a294c6ad8c5f1b06208402b91bf0db202bc25482b11ae60adc063878c95eb0da456fc3b51495294e92a81d100e6030c5298dd11a5612cc2b78e6b0eca205c39b80a300aa45046834a5381860744039805714a6128c0518731107e1d7c5458e6b0add2a2e02b86d9015e33441584a5380ae030c0e8807314a615bc2b9851f1cd61d8c417874724d603948844a5380ae1b64057926305620adc85c47b5853a27246bd8dc91cfe030c22584a300ae07440398e670c8a46d23c0d25503a236bc6b087b500ae38343c084b30ae6147c52991411a1e47cc07290dd0271294e36c820904160acc1668d8c94a3015c12d4781995602dc52680af0ae6147c3c091411a1d293636e86d921f20ac230dc199053a0c2430d8863249e032425980b092e7191c741486380121b646488c6b0bf60ee455f461b8332294492789c924aa294c6e444658db2186c8ef8abe853b066436e86d9053a0c0415882b5042a0b7423280cb002a1b740cc829d0602119436d80ad10c618e2232c6db03321b7414e83010db20ad41048465015a18e44b98a8b0012319c64f8057247925ce00486db0dba2a2c63744658dba0c0436c82b1056a085416e82b724aa0744039800908ca293425b80b1019225cc6374a4da4aa07440398e0d12e6032400a49738012319c64f896b80ae42fa14ec29d015a02ac31c81990db61b744b5886383b6218a4b5c29d015a02ac31c81990d1a1a0436d86dd12d607941cc897307722934545c44b0cd1293600486d918ce31641b48a4a92e7079492a8dd51b563574685805701860da4920496b8db6066436e886394a219a214ec19900121b7414e8c7d1bbe0ee4431896b1cb640bc52682d7050a38724b6c1871c3925ae6ef8e01001231f436f86dd0db20b6465a82bd1cb640bc72b849712d611ec6e64863801231f436f86db1cb612dc410c56f0f07112c2cb47599bbe380436e86d922390a7614e8759089640bc4e44759853a12ac36c87591b560ee455f8ab708ae2ac46e484d70add1d660cc829d0956015c528856f0eb20ee436c8abf10422ada3acc4ab0ade15d492a86d91baa357406187830eb22afc410c45709ae2ac23c1c68d0d022b7a3acc1d100e61a3434081f50eca205c39b80a308b639dc8d543e1889a126214ec1990dba208414e8dab07720f843ac8a4d05ae0a146d947599b5e36ac6e086df0dba1b6416c8497194611dc15e896a87c30a7436f86db07c2372214ec199104249540e880730dba015c545875912da218c1dc820f149a0adc16b8973053a0a143c187e90e723884383c49f0e0d293601e80d1149925ce36e82d7050a37d2431d2551baa3784063886292db12dc2b9851f0ade15d492a86df0dba1b6416c849715ea0ee464b8e0519720af44b9896d08ae25aa64bc49f193232ac063878122ce325a64cc49f00ae074403980bb08ee40ca57ad2551baa329c6f080b910c7127c928475980ae49540e88af51bd20ee4733849f00e6383406380a30e6621043ac81b710c633c257ac6df0dba0b6424b8de90772))) (q (q (ReplayFast.packedGroup 6 0x68603b90c50e6e1c9a051c197032a1a3434090c501360e4c3be81992286116c1db80770db2119424592550e3a068412d80ab038e47ec6fa84591aca43dc36c80c3217e028c5258735053220bc66a87470ee911660cb86df0dba06c41f0c3e1092d096e86281950efa1c743c586df0cf21a3434486dd0db206ac00f80eb038a0d6404682510846170a04dc199032e4314004809b18fa38cc7008d1b04fe0a1492a80551b7a365c1b4820b04b21de43f4872d04b606bc65a83b580e202e4163803300f5096e0cb81990136002463e827f1b7a0a146cb820b1c6649548628d1b00aa0da412c8771107e1e143468681073238040ca877d0db235bc0618a4b061a0a6415b918d1bbd026e86286790d1a1a041da827f050a0e6404d8187035a0d7433c86810db61b3c1d7409ba18a11941da8195034245b46db8d691bf2390c6c981cb0186026c8af90b08137082c1718077032a1df406f80eb19c200dc04d83e304b6116440a409b80ee174c04d84b508961d6c71b41a1a18a11943468681073201dc0ca877d24aa450c22d845d08ae1c9c0e9873301561cc46b08d5b1aae0da490c92010ef21fa439c8709014602e48fa80e103411cc60e99255218a119441081b10e6120864108a4d10c62aa485f4863995636346ea82c100661d22399d0c508ca495439386d90356037c07587331ab6355c6648369041600dc12c8815802e46cc3bc47338db206ac07581d324aa431423287318e66030c05190bf0e620adc41f918d0ebe07c40ad8ccd05723352399c4651b5e33646c691f3041643743ba4727a18a33fc6878d03039a030c85f82b70572463468543b580ee06543be90c500121a343408c7718de316438382e500aa074c64f83b5231a470415b839921de42fa383c077035a06bc862800918de31648918c5118aa0b9402a81d30062205403d872710821ccc383903b1901205600482b7057a46346354737a382221414e8814876b43140048c6f193e316462f81d310c63154070815b076a00248628c5900aa01dc0f887630eca20bc40b87470e6e04cc051851f093a15cc6444863801231ac63786dd0db206c462882d9057a0ecc4b4477581c2056c09841998012066413d827d18e51d0e0108434834300dc00b4199832e4314004868d0d020e640cc8add0db207540d5801f0e86035c0d781950efa43140d083b7098a112c36f86dd092e1dd20d0c28703411d0e36c91c68dff1bfc8a1448b8916344a1dbc00918e506868a180090dbe1b746338c7d18b231ac1b484570bf6295464883b7092d06660048add032e0654862868d0d020e643be86df0cf21b640cc878b050e0a0c1ab81a123d20bd415a801f038a21a436f86dd092e1d0a38ec71d228506860cb8199050e0a0c43181a090d301bc36f86790d16113428a812890c7112c0cc478b807e1e2a3bac7751c391e2e36f91b08eeb450c40a845714aa0da46d585fb1ba106860cb90c50d1a1a041cc81a11c3a1a2434682252286431423281950efa1b7c36e807708b6117422b8dd91a26074c2458a55092e12440d8803d1b66083c85687790fd21ce438487c50eea105c01280df002e1e2c66480371aad1e2e8c38e208eeb1ce43a580a30262038466480c519d51d0e8a18e1d0e3b115c689848b14a91bfe22b8a5489170da46d9446580aa015c6834199832a1df486280090db2319c63e8c5f18b20bbc0e68369033232442fd8c6b05ea0ad400f90b1076b0784644419980ee015c00486d905f60edc64086ff093e028c39a882f0eea06641308209041e0ad4635419985f6483a0cbc0090332065c62d827f1a7d065e0cc800908ca0ed40cc848b0f16065c13f8e1d1c4e1d0c431419789160ed40cc91c1032e1c723dac1d70f4b0dfc0a741978012322481d81968e3b00246378c7d0db61b7464889c9205e199438e478b833247040048c6b04fe3762245c19904fa122a3acc1d70161186601184348917002413d8c72876b0ed40cc800908cb31dc13f8e18876b1b6c24581992382002436e86d9076a31f46ef875907722b1455f8e5b08ca398430b86611581119601e91c10dba0c1425b90e30c721ed413c82d6876b122c0cc861908960ed222ac13d01f50ed63c58199091618648e086dd224a09e416b8455149e0ed222ac49f094639ba1dac1992382122c3c583b507721b7c36e86d9092e1154435886d08ae21a222ac1992382122c30c827904fe1e2c1da81d1033e449c3d2846508aa25cc710486388aa38b21dac6db0dba199436c8dd51be2378432283b515811e963d288211ac202e464d4821818602dc65547b581aa136404747a581461cc441f87250f4a36346558033058201ea3d2caa9062518668e080090db231ac4e483b910c60c1425b8abf156e438c31c845709b22ac2245c1990012122c30c478d88ea2df2245c1990012122c3c5819904fa0024648800923821154635478b853a066230cc27d18ed122e13e8c7c853b12d4930419983320a746a286190f1a34ec8178d4703b634d402b80771a824954245870703a62b82245d02f1a8e031c24f81db0012316c398883f0f7e122c69f81870f15186614e8d3500ae351403b81991a82495469d877d0db234c40e680c30f1a18649298d530946028c398883f0f0a42fc18a82b70c2a49b415946198186350469a80570efa1a34340861908b6450c1b083992482) (ReplayFast.packedGroup 6 0x1bc0c94db78df613842cb4daf8f9a142a6d5c4f70a2d368e21685c89b3f1afc0a283928c03185c3004d978f221eda6c9c7ed0af1364621390689b1b158428a4d8980de113a6c1c83b0d9135ee84a87e29ae720cc3644d6f847a0d726b4c1230a3535962d485a70049358625c85789abb1504286850b01fa102c0e2849b0afb07ac25c857c9ab70c6c8944d57840607ec0584d53824a0d726a8c1190a2d353612283569a930cd41e14d478602351610a82ae9a8701dc03a8d309a8320d44074d3f897a11fa69dd0871a6f1f8c69ac8350d9134ce25484e789ce02c2698c59d0c0534be27785569a570bfc1df918e9a4f01dc25187b29a47032c0584d1f88da11c41fd90389a3712cc0ea852b040615aa68bc1db01b2318a689c02f1a1f02fc02f4d0b817211e401a807e9a0f15740e24d03895618da67fc60f0931165605480a70c71163e2ca86e50b1d316e03d8c5b03e533ee0e6805a99f30544678c3a102ad33ae0e98369026120fe15c820d107d339e0eb820699c307641034cd98cb20c9a66ac5db0bbe1a52668c5610dd9333617c83268807101420186949993435452841a186d2068486d8258998b0da407081e921b604c2661c00500c121ae27b851485a70b4c4354cbd8fe21f8c2a84cb98416486c86a8258995f0ccc1ab4cab89661112651c1e30161327e2c28206993700a423d8c9980ba325e8ea807c99231c8c646c779098d32260f2814e990b02d4014805d0e364564161807a8cb7197432d86ec990302d4014805c98fb0bb486643e983ce0fa263bc3b903a2066a639c36107e131be1f783f106760f22635c2f903ce330a62ac1e718a9319e27b879e98bf03a40ab470783c61c1a62dd1590ec1316625b896a8c5b0b8c2e986430c593156183904298a311ec03e4b7d8aee07ca57ac0a7014a0fc2577c2e30ba6190c82f8a5095c3007c1284adf821e08cc0124add8a12041a554c1e710512a9623984c2951b0fe42224a8b857a00a403d49738e32026c4b9819a94d7147c529c5cd0889293e10c8250949b00b402f49c9a19e1c84911497387620faa4b6c69d0d2e0eba4b5c3070c7521b6253844490d7123404748698b36408a431c3070029211e103855d0385210e018807a90831364334483f85c245bc14f48378f8e19d2417c3b107d120b6067917e8dff01d415c820d0dfd20ae1ff83fd0d2920a618383f0904b1bdc81b48238fb215e2410c39702a1206603d88110e51205e1e68104902b433c390805e872f1afc1c8438f871e1a1c1cb4811a216017a031c05300c5028e02b80a288cb014c23246ff85c21bfa1f1c05707c5202e02b8a8c88c7031c231480981821302403c2e50629201603891d690071a5c82448018d2e415a3ffc6d920c91fee0e592168ff301c46cf405f80a6017a030c05300c10176029805c833701cc0cd425980ae096203fc07100fd020e0388082853f01d414f419d80e6067203dc07100f5118603b846084bb015c12e426180ae098212fc05704bd04e602a813882670154099413580aa04d209bc055026d04c602a813088bf01dc22f407d80e201f2040c07101011fce25e847c854701d415142a180ea0a821f0c69707c11ed60be87b48fe320dc41447e9906e20023ebc8370fad1e7641b879c8ea320dc3a847e7906e1fe23dcc8430f711f6e41788048edb20bc3b6473d905e1cf23d9c83f23f91ea641f87b28eab1ea43aa47d98fe61fc23e8c7f30fcd1f1e3f987d88f7b1fcc3e847bb8fe61ef23d8c82310211eae41188028f4f208c3dd47a190461fea386c8470e191e46423880a8f17211c3ff477f8f4e20623bec7a710111de63d387c68eeb1e9c3d843318fd20cc23b8c7e9100d1dbe3f4876e8ed7205c3ed4765902e1d92380c8410e011d6e42087aa8eaf21043b54675905a19d23a4c82b0ce91c36412867487a71e841e943318f220cc200bc70d002d1c06380801680b702f4029805a83d3015c0f4474781ca015488247398ac2422a39bc6b520f91cd62b090908daf1a5c36b47338d2e40f22e2c6990b890d6e34e835a86bb1a741ae43c58db20f1228bc69b0a2d170e34c85c28b971a642e545c78d32171a2e4c6990b91147634d851c8a331a6c28c45158d36145228dc69b0a350d6634e835886bf1a741af43578d3a0d5a36ac6970da91b4e34b86d287971b641e543c78db20f1a1e1c6d90785065e22881968e631ad484d472d8d3a413a004c00919091c9e0048c7c8e3b002463b470980123232383c30722ed1bfe82d829e8d9f075c0be814e80b7476402d448b83ae05d486f44658aee443222ec76303e1116630782d687c31adc36743b785ca030c186425ba26e1dfa0d0c1d100ae0da48e94063817e018a0cfc1db0ae5065e01b86d907d600dc17c868d0d021b640cb9178833313642484197806e1b6417c83ef03ce2a9204dc83f0ead00de04d80371c39028e8568299221d00de01b809b1c3100de0518197035a06bc03b81950d1a1a04862809b07261df40cc87072286116c22b81a12382067c689805503a6096c13c8aa91b223374657803701721d2212dc199013637d20d0c197032a1a3434090c501360e4c3be819901461c1c0d786df0dba122c1f086fe8147026c70c81970332026c1db8077032a1a3434090c507261df48a1845b0146470413c819f0342067c6fa8d6503a601540619121217d)) (q (ReplayFast.packedGroup 6 0x360e35285210f8e360a937c1cb017a49ba93cc6bf073149de2b08daaa4eb1a3c28d527386d21fea937c1611aff35fc02e526d8e320172935c2c700fd499e41c86caa4c7082c12c52618c3a175292fc6a50d91497610783e2a4b7174c8fd515b85d2456a92cc845234149563ab87868e4f18243764197832e1c9a929cd7f24354946362924f8e1a20c2925c5a50b89492634e9028a48f0bbc92b52458d421bba728c60f1ca149061059200a47f41ac3655131839e44c291ec7d90af548e60f58188a46b18142e152338b3616e2918c60d0dd948be0978f48a45b04042885221a4361c6412b87b2a43348ac188521787aa0e6274cce9902b63a32908c6f31047208c427520f82c2059c77b520d8a46482683d850aa40f13b4902907b20e548160808e76a4030b8c1f151ff8d1e1a4c11251fd86760f128fdc20b05e22942408c8110f8547e600e8023200614628fac0a9014e18f28f9c3fb08d147c620486948ccf05d40a8426185d20982331c6630dc6199a8f4d1e90d2947b680a858ca3d312c4204846aa3cf355c8da51df8f621f928edc1510731475e41987f70b71475636c86eca3a71a8c36251cd8d7e1a52436c86d089d471e35c91c187461b4a338c671069d46fe2ce85b8a3731afc29951b58aba164a8d9c39d213d46c60ec90b8a35f46b4337866d0bfa432437751ad9d0615428d5c6a10d89469637581c1037e0114047519f8b4a170a8cec7bb0ff9466e30b8df58b3a37d42fe51998672044c1ae51938c2a167c2fe51918c1e023416c518f883610ac012518b874e01bc0c7474380321d0a8c3cf811f1217ec7c951858fce207a8c0c23d05a93326664805ea2ff03f42864daf881636ba8bec06f032145ee20691798cea45d63de850aa2df115c7ff516d8ac6125a41ec83d0d9145ae2ac8daaa2d30f6c80951678b3a16ea8b2c69106b9458635390a8a2bf115c2fe51578a864556277850ca1071acc841515189da14e4286514f88ae180a387c70f10951c561b787151079452e014805d23aa1fe28a4c6b70da5451e3f8884aa28b435c09851438cd619bc29051418dc21b6c110c22104461a5289fc6e10db60d0489ec69504460f2289cc7e10fda15ea89bc571014a13a2899c0db09d144c60729064a25f082c115512b819a0b2c04751298d521bc2893c0d720d1449606b81db016121164228830a24713bc2a951218bda170487cd0210d8d43be87783af21f207641f59121015e0fc2890c1d921720f240d681a706ba090c119911d8872009288ac59d0b7d444e800828ca21f35042ff510d8c9644263888838a20f20cc3e5850ca20b1f3440750f9866a0faa87bc59b0b3e2a5a877c1d921dd43d676a81651d7943c68cb8552a1df081c873c6f907c1438e06c80cb1da5437615c91cea1a300a423b807ca18f012c09450c38bc209ca85ec6f920f942ee0e780e503352b7601c8adca1730bfc05850ad8e3e017239dc5090e76017284ac3bd07d5424607080e51d7d1cee39d8106a117324402e506983b202c2832c0552511417e0278024a0b716ac35e869484b70b84186825b239d415e3228314a09f07740788156a0931ae41cf86d2a07b17fc819c3d5052a0f0a741c7d1109e1f943d886170bfa19ac3774e7f819a023a72bc6270ddd38fe2b1808d03890eae3438e3f0756395c1e689f91cfe0f3434383ab0d721adc35a869f0d0a27c44f489d113da15741ed832f0a2e279c84984ed13e621242cf88269cff1ae471f86870756395c1e689f90d6e27a44e883db232a2124425884f0f961f843eb87d91cfe1adc4f4869f0d0a145c81e89e69cff15842b189e713ca39fc4f54e579c7e2b147418ab90df2395a741c6b7156a1ad455e869f0d0a40cc37788491096213c3e587e10fae1f647418517156640f627685350a4140ce3108abe9d0715842b18ab315622adc73fc4ed0a6a142c7ff84750af1395e3438e3f075627741e88969158a1ad455e86770d02157437686091582187472b43ab87560d6272bc6f90d6a39fc55e4e3f8d6e1a7c07e8e571d062b148198ab51582046430e8ab320762ae437c8e3ea07739dc3e4900d0ddd38fe72b8e83158a40cc71f8ac10c3a39fe1e889690d3e19dc340855d04021bb42cb860d097239fc55d4e3f9c7e3a0c4ee50339c7e3a0c4ee86f71d0603f435b869f0cee1a041e88969156a04643048ab30dda13b42ae8ab91cee14d4817c7c90fa61482741ce3f1cae0f3c1e680fd0d721adc34f86770d02254c4e889f913d20f6c08c89e71cb627b437c855d04021bb42cb86090c1a12e44fa89ef0c3a39fe2f3881a9c7f1a1c71f4e7b8b3616ea73bc4ed0a6a143272dc4ed1cb539be2cd91649caf1ad43438e571c7e397a735d1951ccf15ec730c7d9109d397e1e689f09cb714d48ca850d0f9a212a72bc6b51579391e1d483589c8706b42c84e3f875638de08b83589c6708f41ab4e31822e0e9c1ac4e2d8d0a389e2b085169c43156428a4e1d8d4242a270cc6170de1385621185c29c230f548ca4e0d88421472704c5150d1e170a702c2ff07e1380625b863a9bf3033c2744df58b7237c63f3880e9bdb023416e4de98dee1bb26f2c6050cd13786067808e9bbb41f434185c49bb31f2c3fb85b90cde142a6eac4ed0f96142a6e8c24b06b9373619a835c9b931afc1c94d979b2e18026e2c4270a39370637d86ec9b7b) (ReplayFast.packedGroup 6 0xf129fac56126c14fce1e88982a0d741ac36453f188164f4a9f7d0210d894fb62d482350b894fae302919ea7d31a843518b8ca7cf146c2059114a7cb1aec34a53e386760f941e153e18962198a9efd00d21254f763f1884b0aaa4c6e98d90a2a7b718849c690c922514f6634b86d906761ae434a53d787e20f0a9ead06d23554f4e87c91bea5d34e342f492e8a7a34e3486493c0a79f0cac8bd5175a2ea1ff29e6c4ef272713b45ef4a258dde4e4c2bc49af935e0f4451253cb8db240a29e4c6fb278f15742c653c5832a0a541e453c393d627b49858d370fa228f442793c18c421aa43774d738656209c6b953bf881a37629c3c26d270d4ef6277859d0d424c2c3f187e50fa21fc43d8884f065234c481990a2a77716748d588330fee20342dd82bf1a614ee61e88988a76f0f444bf53b587a225f29d9c9f927630f444c553af8fbe4c2a9cbc55b272d4eb619483c8a75712e43098662a7530a546985379a6f21ff29c8c6eb0dc64e428c4c59b0d4646229d3c32b0d621c329d2c3250cd14e8e2a08a2ea3c3478433451efa3de19a29d0c6910ffd4e7e35e8394a73b26241e889f6a7370f444c053998dee471a9cbc4dd0b1932ce1928cb2a6fb4df44fc539589b2197a8cec481233a16fa9c9c4b90c26197a9b9c6a326e547c620391f0a72313842c6538f8a6e15045f1538d8b3e18842fe538b89c2197a3b6c76d04554e261e88978a70f1af4961538587a226129c1c4eb0a194e0619082d6a6ff17a48e9536986424da29bec62113e14dee2dc902123554de63de8510a6ef1a945975375894a12c433253738bd21b1a9b8c3210cd14dbe60e853517e94db62069066a6d71b6419d905aa6d3090416b536789de2cca9b2cb3d1ffe2cba9b1c3070cc94d8680185150a2e0fec0888024a6bf11c4252849aa6bb0c84331535b815a0fc29acc55f085e35a29abc6a11a694d5600f8021056a02bc2385329815602b4994535385fe468a6c9c7e11b254d461e68ac2a69f008400e8128a69b13bc046934b8a823574365534993ce0f345595347879a2ae29a2c3cd156d4d0e0ca81c0a6830cac1a7533f8846394299ec6a126714a2634b9288a67713f40125339820242a299bc32105b94cd60fc80b0a6671bec2c64d5d8ac620cc41d87cb0fb23572998c0d903814cbe3e8884f0ddd4cb626c8e50a517167c351928aa657088c10a85c4a6530ad40118470a5771a8c95d91929a6f1a842a08d3726154c9e98992f1a5e2212a992c5eb23a54c8e211919e8ce719cc286532190661b1a98fc8330d954416882850ca63b102c287531b87aa06541e25319832a0f543f8832907894c5e4069315903a1922989c6a90c3a1bba5e2cbc517994c4614882c9051d2f1630e8bc49843185c3108c20a61f185c3108bc6a61b185c3108a3aa61713bc2a85309804a0d0c983c4ff0d2941fe2778d2f20fe142a982c0c7243d37a634b8de88b271bec2c95303a14e144262fcc5f03214c0611f8024a5ff02ac10352fd8c2a2f2a422c8450d914bee30b85ed201d4be63de883b23554bde26b858ca5eb185c85b52f38f62213437852f1906a4682977c34d20454bb630e9128a5d7075405852e99a82474a973c2410b9537c66f885baa5cb1a8481152e390661b12970c3010cc14b7e037818aa5bb14ec48652db88920a3296cce710aee35e296bca3b0c42291a96ac3010c714b4e2a0853514394b462a0854311a1316e05b8c5a95bf090c56f4465818211928ebc5e923ad49863549260a59f031c82b461f817a187a81dc6ab207544de2549136998b074c66241a185de0682231c4a108c54a9e35292a6a59b035c673526b806649aa8d7c617235d314605d8c50a24f0be489347a38df61e8a420c6071081326e05d8c9a900f030c40348018dae200222fc49f08bd39462b18e508ccf075c33351b38bce39ea861c30521850b4e06782d28ff302d43fc513b80e601dc89d514983c24a52813c6f9229122b608b91b291570bf481348a9808e0942450c2870cc5217605380a9055e008c23548579156215c430485b896e216618080b090af0f4442d807300ee228442e860510b2350c40987d10aaa215a450c07300ee183430488a91a86204c3e885551141216e456860910b54b2e25e8578915721844558886a5934afc963c71320154b1635290a7257d22ae1e888550c1a22ac40987d100e601dc2aa8876915701dc03a8d430c0222aa961c33b07214b061d69036a57f04048a852bd8d0a41f295dcd410d914ae60b09246a56f0cd41e24c5f82aa317c0c952b585720eda959c4b125630c0431b52af896e4ab60f3856e84c3083c13052ab879a230a574c5ed0bd62ba2954c40d22294a9e29b92a589da1492951c5590a2d4a8635786a50d56311a484c93b1212103448b529f819a0b441934b8b979210345c548058052201294ec52b215d436e86d8136a5371a5441592998b5a0092807c6a1201e1bba22fc3f708ea117a94bc2011aae15940a8506f843641ba94ac0f903554a4e01d85b708211c9e2ae86fb0e4d18d610982728c6718cc0578634a3c7191c8f152918eae1dca947c5390a7a14fc5dc51d78d46166c8eb86c6a51b166c2f4928ba49e1b1a944c6f90dd94a0e277850aa5034284377527f86c234aa897c2c704160b8c93f87290eda454c8978259068a0d841d7527f858e01ea93ec1d3248d))))) (q (q (q (ReplayFast.packedGroup 6 0xf24837894d015a38140a883a3072925362b1944727ee008c00f85010d0a426c2898125078a0f541e4822320de0a543ff843125aa1794a6493a9213616747bf93b107a23fac424880d129a17fa7f5d195134e4bb44d14f7f8ad227e49868feb1efe16dc7fe513d8db244f49fb54df87a2261aa6ec3351c8f049472354c3a9862c42a6dc563024a3832a6cc17902fa06faa6bc42128115176a2e93f6a9ab006c00f812889b7503429144cb8996136aa69cd2f29a3477c2fe54cf89de154c3f187cd28be13bc28694cd81fa391aa65c431299111f622b847ca9934e6c4f754c7a76a27aa9d4d38513e541fe22b840d250641fc3e781950f624ea41e454b9845252e2a62c97707a22792a61ca5711d62c3ca09c4f1282552ee36c93f70792007ca5d54c194aa2bf4a09d413210d52fe3ef87f4a97b100c22254bb8046140411054b9881a4aa43fe87bd0a1652de2768b20a96b2c948398a5ea9670ea439654b18a6612cc2b754998036007ca4c54af837e0704a4ec0450251523635784ed22f151865ae84bd160d517e2a1853511d9404680886c89a771a9469d50b3881642caa13d13301b602bc193516194ba4584478541d81ea054aa0ac0d9040e4f0e05684e89a9b0f5414a8d48904750347ff443188621b0c9e191dd1a9a10c436193c323ba208c59888231692208c5a18823289a2c4c41184310d864f0c19a8b451c621a84a0a8d352833151447854158fc6203c42594151601208e21886c3278647744118d4da83210c436186fc904710c436193c3289a208c5b08b3729462c62411c4310d864f0c8ee944d0862353459c8b3d0c2e2c442a08aff097a50744118b212577110459a4d4da89a10c436193c31a9a2c7c5b28b0d0a82115c25e942725754f0619a8e30a577150495d8b5b274311045974d4da9462c6ca4e91ae886310c45af8d4d291a27ca218c43127422cea9d7c0fd06b94e86a468d4d13d528963f68849144910c62188b47291a35344f64d939b261542218c43127422d9ca468d4d13f14e869d093c3275e47745b153afa74246bc22b8b0aa7435234a268d4d13ce4e84343946b213627d29d0d3a10a6a51ac4fa86f707c227a29d0d3af28be102c42493c128d627c49f589f49a9b0cd46a651dd866a093ca308605274248d48ee85c4a95b12bc2364d4d875235328eec1a723b952ae12285c6a95313f434a54218c2e5082a53c1b106b952960ca9122a9471a842a08d350fc6212c89190a3294306541ea92b6a93f0654a37549d88ae2beaa2fc4ef0f961f84285850d2246102c07e819528bd093e090824f06b9526e1d486d2a91b0d14a465499825251c2a4bd08d250552563f187cd250528963558a24a92751c4a48c0490385523e2789072a91b4f0c1e893b1270a25f4218897708ae46bc9e8898729171cc44c1548987461b528c9c4572325521e70280a503b24692702c3c91c0a0f12a2ec01b003e5172a42c42b0b8d308e30a8c22a9070bd41e154818c2e1ab43775469895e11aa9e1d469278627aaa0ed41d22124c929e1d469278627da3ddc1950f754f0e2189469289a27b44f989e70a824f0c34893af081648d4a4053afa50627943e48457275d4f0ea26843128d2279c9e1948193ea51ae4fc942913c94f0e302946b032a448c3f187cd250627e44f2840b08ae4fac9e153a18c0a51ac9d083410686463aa34d469277151fe1d090a4a8fb1b8c2e55475842a50c2a34c43128d251d2a3dc5a50b8d4eb614a93aca8f3181492554778c0a172aa3ad44d271151ce35390a7a14e4a0a836d06d0d91517ea2f87ff27ee172400d86eb28e306fc0e180cb011d51be277901aa8db010c146546ba8be1ffc2e25469a7620f449db938512ee25f469bc4571a6d519e12385caa21f443c3634e15a712279a53bc6a70d4629da218c60b0862518470a44318ac6182c00e808b08624d7aa32c3d11329518e19586a706d951862d485a72879517e34885a927ed51760949446a8b750e41e15459844a0aac058545797060662551c6a10d4e1a8c5515455834e1ffaa26c4272899514e2b081190e722bcc0e154518b3e18542ff544f8d4e1a944ea51ad88ae46b2a26d40b1b19512e0ca87fea8935124464853f143151262a3853b118d502e347940b0b8d511ea1983c5288b07640df540b848e502aa21c5610a39403e30b900ea88350e41e2543f917e14f44d4543da8720094a1dc1a727ed3d9e7ec85771ecd50e61a08343004950de5328a6323262982a1ac6a70d4a2962a19c1bf0386032c103535fa6be1262a18c2f5055d50be12385c6a85b185c922542b89ee3632a14c457235d509e6c98ffea07b167c310903d2251208e29d8823248950262b09408a84b1af413685a50bc9505630b8457204a50542fe829507aa19bc1e3819520354e862e193a10b95508e2758514a84344348d0541f87aa5002a0ec61d0bd61922a0dc0ab03ce41e2991c60b2645506634c860b279546b627891aca82f06542ab54018d720cec1e183c520de06940d39400a82b185c2fe866b0de11eee0f581be88ff1eec23f44098812170aa09c7e30fae41caa08c3fb08dd503e1e889c4a81b1f5c3f1540b846a400aa04c1190a39501e8068e10a80b181c6f454038c124752a00c39925860e940a853ff83620f1a9fec6bd0b5a1a529fdd06f07854fe62af808b085e126a9fbc3c920c6) (q (ReplayFast.packedGroup 6 0x4e244aa5021a0421b2aa2ed02b2875511e063864505ce0c4aa1dce3111d5507e14b8b1c9ae71a9c6b9540f9b261f8aa03c32509ca198a9fdc6c5204340848b353e78a8a14dc48e539b8bda1b1441987358fee1f2c8b387350a194d9630393ca89b71acc26d52098a821b2441987cb1cee14342778b20a11f52fc88a44db825e136a33ac6b3065619d226dc4db0aa538468ba92a8852f0a5c2188e11167d41ce1ea8e669c23384414b8b42a03b115ca694e119c220a5c6114fff86764fec9614e11a65e3842733c6ab09e243c43794e11852e38446114e47803e50ea708c3351c8e399c19a908f052e38445894e67866a391c36c8563280a423c14b8e669ffb132c24d4e6796922cc45918b1311e22d1427786ab0c2e1bbc42487cb0fc245442a980fd032a3ff2708cb231c2214e44784e11966241fc5804c27866a308e9db89ec984330846118c269b270cac35987f095c3399c37947fd80962b823e3c53526d912ee2b19404874b3dfc86486f4852f10c41d2829709762ccc5a68b53160650a43f58b4e89770a5c218939b13de10c414b8b33211e12ec5a98b25169e23cc27887c70dee4124a5a44bba11e0a5c1d284311b262d34581942916650a5e1d2829709761ff47088fff07a21fac4c34fff8fd627d2708d3b3298a38444c3898508ae4f44a454e1187a227cc4f4859d08ae1aac2788fff0fc61f943e887f10f62213c1948603206646523fec4bb298d1ce628892a90e6b03f4113835c8977423c14b83a509761ce439a87fd0fd62d723fec6b7066a1ff4708907f0a86426c47c4e118fd62c6a3fec6b716121bdca4d47eb8d6e426a39cc4bb211e0a5c1d287390fd62d7459488f70dee13c43e39073238e298a3e3c6ab0faa1f1c3f0884f210e528437947eb89760e9439c908f066a0a5c2ce87eb08ae4f4470887fd24121ae4a00839f07ce0d64087812502a2407458b520994ca1cc453047fda7a20cd484783610d5a1ff42b081251ffa06542aa87e50fa21ec442786031a9a1bca708d45f20fd1ff634b94c3162e065435a94ba8fd7423c4748b090dee1fac8e38a548fd72bf4278836120e653043e38195109e384495b4739a11e0cd45868b2f16c223f439c845709e204949b283590fc60e7c3eb907314d112ee1d2908f052e2bfc59c8b372732296c3f58735162210343fe84bb22291ff64778543081a0cd43fe87bd299a14423f5d08f11de2c8429e94dd162213b4206920920e50a5e1d282972766531c3f5944707a251aa14bc3a5265e0a5a3f5c9772852261239ccb0d167a2d8447e8b1f08bf150c83f4297a11e364c14b8739211e18fc59488f728c2117c29e8579032a1faca0392b68e73423c19a91af08ae2bf422f83a90e710a5e14b897c9b272c345978b3d16c223f425e84f108ae14f46c943a588620e949f394c89483503c52043a58ac61b64a0283a527ce4bb239cd44b06ad0e961d286b7129a1ce42b183a527ce507c458897d130a254c2ce8c6712f20404a59915712ba1f2419d87df294a5172a0fd3e7288e158c1d2873927ce21d4a0f86b70b3a52cc36a83d107462742a59c4ef0a061ab4a4088490fc2209c8918329032a5172a23c3d113e5507e6338e149be3167432582bb058a37c47bf53e7874a4cbe35b92f387521b52882d1051efd1ce64c58739211e27561e889f8929b0eb436a4739967a0e949d983350e6a2c7c25d88fd07520d6407e91570f9e1e848d9873316b512ee11394b2874b1b642b19405086212ec5a784bb08620e940ca8b530e72423c4c089d516651ce65a98b2508be2cca25dc3a5032a1b642b194050976423c39c894d25db537c4fa494da5da25ec4be894d13094bb643a89d587a227a44f9894d8d56421c30b932e90eb0f444f54739a5da12ee1d281950db2158ca028739097625ec4c3845f12f912ee39c83a5032a1b642b1940510ea0f4414b84bb08be27a243acb2b167223e427890870fc61f443eb884f20e64654a0f8a6489770cd42b1829708be2ca425d839f299e0d640928b0e8977185c52c948110921fdc3f0880d2246154c7bf94c309d60afc09293e688bf1aac27890870fc61f443eb884f232a1bbc1ea86172802298c83988f6852f21d45908b3711de21dc355853d0b3a185c3778849109e1fdc40687d91efe17f42bd8579057e0a5c0f681ef097644548f2870508bd1ce61d2819527660cd459e88fd165e421c27887e30f9a1f5c8398a6929b60e7c58f835901fa45421d2c3a5129a423ca6543a5929a1b642b194050d2e1ce44a692f3074a158c36c940513aa0f541e2832907a225744bd898712fa261435694e093ab253497983a50db2158ca0294df270a167430b86f51092212c4068f7f052a0f2419483d112ba25ec4be86ad09e21fc21d2c9d50d720e9436a49d5a11e1b642b19405288e0f541e2832913aa27ac4f989d113ea27a4a70c59d290213c48a35447a11e1b642b19405288e27ca4eac6ab0d5a2752a23c59d13d627444fa89e90d5a424c30b84f11092203441393ad1efd4bce4a692eda11e4eca39cc33b0d720e94a0083c90ffe52ec1f2906f02321ce41938395037e05ec1445079866a53224a6c94d0d261a1c19a83430ac63ff42b1879f02520074045842526be1b8c83e4ffd837e50cc05581d920f125362b1894d0ffe52cc3cf945c9fd74bcc7bfc59d0bfd25369fb801f0d0a) (ReplayFast.packedGroup 6 0xcec4458fff216615049c450b3a94225e27ffc3d11117039c19a895301ce0cd414b832910ea222c2a089e6911716749d986a125f627d44f384ef277a45e422b840b1116279214bc2972772039c19a90b2974f1aec34a85ab8b564a620ccc607084206620f6ce4707860f1483781a523b5039e0f680e7276d07b60f680e7184526363e9900d09e2148c379812b242d07b6a1d80e71686039c0f68c229117158c88241eda2c207b44c680e71c8e1b645d383571c6e089c9be888b22ce1fd48068791207a50647ff488ba6fa1a742f48fff0a8a222c4984fff8d3a2ed4445c88b27752e9e71881ed131a167435080e722c22e9c7ff835d044e408c2f4937d28324daa5d3d16103da039c5d3815929692e9e5d3854512554df69f38b990a7e243a9b5c44117693ffe1aa8ffea2c307b44c686a101ce1b2459890a116253ffe1cd9161162526962059422926f14fc49b498d81ce2d220f6c0e7052e07b451841efa22e148a0f6d43b03d9039ea4580e703de14ec2a38541131a0f444d288bb210a265a4c6d48b03de15042a380e729860f447ff898ca14b17b4810d2f128593ffe4589085271126362a3853b299615a445a94090232535c205945308322634237819508ae51741a68f1c83df07bc9c280e683df039ca61948b03de3ffc97d9021210a0f444bc84ef2942217c35f83a126fe42941368982a0431a8472386d907a222c44c3933912f21b2434d856109ee20cc418883b106a203480687d927ba40f42bc845108ae260c25c902112ed4d66350885f0d913ffe2ce936b07a24d644bd84f10742217c9bf89830d7a09b47ff806f07aa0a3ca258e66a6d70f444bd88b109e2217c80541ef83de4eca9acc97b09e235cc4ae531b8c2e526a850c4ef10bf20cc41887e1201a4c6c2a94845852a20347bf46298f962892073d48b01ce151c0f78629108a421446148458a7627a2314d48b01ce15040f789e681cf07bc4f980e70c5213dc2b0869b2986522c0f78e470db2217c35092fb13ea428435f913d032a2114377937d27fa4daca1e81231b55211642487e1108a1552850d085118613dc2b0869b0db227448158833106220ec41a880d201a1f649ee903d0af2114422b89f109722794810c6bb0c0e4d6494d849090bf07bc4fc484588ae319c4f24629a986522c0f7862920411d7635088448c534bec35089e710be21844fa93bd20fe116c4f2856306621fb442485790af6428c37781cd018a18a490f433193ce13bc3e594570a15039ea61948b03de42841b0859d27661a844f494cd09e20ec47339195032a212442593f7104e1f5c10480e70a460cc43ae90baa143530ca4581ef289e27e44f490a1232a53361ea83c5032a34ea933d2670b754d5e8ca93571095532e29d85411325530e0f794c6a9170a5c0f793b921670a5c4fb49b3a91626ca0f7d43b03da408485981ee9a7714ec69d547fa006145aa2ed11508ae1fd43ef8554a87704941ae85611c8e090c11993bb2006106428d53df881650229ddc23304860092859d4a321662cda904c39b06ae0d6456f843b166942ce2a086a124121b144198831101a403481e90b2a41317a4859d4a30d42391c59a90b306ba08cc121843b004942ce07e84412411403e3ff81ad06b107be58c81ed204207bc456900f0a8e23aa807c6a1201e4fec11393dea01f17a472bc8ad0d3a391c36c8b170d7a0e6c136835706b23ffc1ca8adf07ce117c0a841ef83de151ca1d41ef8b3a1a84588897903de1b149dd900f163620cc41d845108ae1fdc3ec8afb0b7215e42b18607216507be7188b1114ae17b4350945d10e621c44758831107620d480687d927ba428c72b857b0af2115c1ee83df03dd515e205910492cf256c6b98966a04307b481093b2a20b181ca2b5021963e44145b08b1f167a15049ef82270ffe065469d8b2f204217a4a30c44116b544165b09105032a2cf42a0907f1c8e29a458686a70ac634d43f18d2f08a2518411393fb0bda2d9430384d90466090c2488417004951861ae80fd022e42a447e51058a821ffc1ae80fd167a13bc28691050f7a184c41d86c90d3e518455141ed88620a5c0f68b50a83f0cac35687f083db0a5c0f6939ca2af1afca3f41ed852e07b45a3488b89fa16ac9f24627881a4de495441eda83e455c14b8b6703da2d7a22fc4fd20b507b64568335052e22344458b3b11f6150c22f8627256e35240ca829522461f943f087b10fda07b47bf4627866a0a5c59d88ad11f6117c2a1888b111a0f54a61819522461f443f0884f0fda1bd40f6c57b0af2185c314862703da07be0f7921ea9870cd43ff93df87361cb28abc297283e299c5af833527be4adc6a48195052a2d9c2ce8b3b224653043f187e516c61f9c3e687b11a62114422b8b0b0ac6181c8ab835d044e44542058198a2af03f408b915711f54f7e19a83d527be1ffc0ca8b671676448c8cb9092a7bf0cd41ae80fd022e2d9c47d8b3b22ae4f7c3e454c18c2e520486485fea97f10c459f54bb88620a5c5a854b59c6224aa8b0c33506ba03f408b9160a9673dfc324864b018e096aa50c98512fa25742ce84ef1ae5526e2f682be8fe7115c3f9548b87a228a2a35d07f12ed499e3d09266a8c30cd434e913d07921a3c83785e4a20b0cd43ff83c906ba0a5407e91049be30484121835c857f37c440e87f7101a459c15f8f7ea8bf))) (q (ReplayFast.packedGroup 6 0x4641d7898e94871a843538aac931f16742f687f71486102c20c911508de08a47de89b108ae263a521c5ed0a2a13ac6b98a6492cf0a5c1118489108a40242ae89672751271e82781be92cf16743659267106608a43fb91bf081614542758d7312ce4bec4b149b38bd217b451d479f8aba108426b879f0a3a13e44d986e3093612440db89c6908b40249d48489201227e442289f4938f41342c749b38aba165c2c681b7209a124a4c8c29522f5122680482230d360a5c2ae84890df64d948e386930d0e0d0419d85170232048c83e8251075e3dd44c893611f7a26cc4e38229148526ce22b89b29c87390c89e51c7a01212248e387eb2739471e804939d052e122411186fb238e4af495151c7852e1bec90491c71c19482614b86fb0aba16442cb940f09aa15ca244d00909124e72706c1fb035a3812244c2970df21224343907c89130a5c37c91c7091121d614b86f9238d122614b855d0db24a2430886f904461a6c246887522d621ac0d684890b2d21d614b82230df2157436c92890c221a6c2468875034a15cc2668e0d0b2d423e847901aa2f71144301448d852e157436c8e05283607ec24650b78402165a721c1ad1b6d21d62ae8e4310e938360d68e0c932326441148a0489cf135427350a7a0fe3dfc228829527fe124a83fc59d0bf92636355898ca013395c1114f4188ae2de272bc335287521d628e84890b191ce655186c4866313bc2768bdc84470cc419a93a90e721674198833b066a19fc1948223052e21d437d93651cae0f44a504e5793d627444f284ef0d4e45ea4d7c12f1e8121d639c833106760cd41948223216e21d427783d10b3a27d44e885ed0d4e494239cc9af0663088c804833116324ea414b86fb0d3a4d945b08b070d4210348538b36866340241118e570e720a5c37d855d0662254c4c5897d27421a8499c937d11610cc611190091cae1ce443a907f298a0a5c2ae93b30d421b241e8833110651ce614b86fb0d3a4d9436c8e470e72482483f8b0d0d4234d4407884b073640f41ab8b0525d24eea904c59d167a2bfc206937b0bd248229d0d46b12f91ce637d869d26ca1ce4277907f26b22c3239cca5b15fe1a9c20686c910661fdc3e587389caf40241118e571c294ba635e84029caf0a5c37d869d26ca167458f8afb0d422c4422b92e91cae13843648833101a34c42fe82950c260f0c1e48663034a4e6e17c83f0a16f52844a95009a0124bb41119009216d441e8198f7ea16f42dc70a84ef275217b44ea895313161a848d593fb069a441a4ead31b13a94dfe35e85e4a3bf4bd49d950098446477c8045315a7760d5a85bcb3d166e2ce4422c6170bda42dc8d583d5106621141e151dfa3be2d9459c84ef26b1477e2f691df16c22cdc8d584ef10661f2c3f0850d01fa0d74a5287fea3bf477c4c5897d0d4213bc9cd51dfa6360afc59e8b5b09de4e6c35293a0a0e313bca5b5009a0122c62813c617221a46aa804c9791c232c6c98d8b1e96f713c4838448d891a0702111c22316f63842246c55d0dda12348da4e11866a4e725bdc2970d0e42f24d7c3351c29088e11189af16be088c5bd89af1c222cec83f8b0a9c23088c4d78b1c96f7088c4d78b7a9b5f272c1148a44972f1fdc98a4b7b852e1b645bd86fb28092dee4c48b6316e311048ef49afa1ce0a5a4cfc2970752409a1cfc201040606b48778358844736bc1118b1d16762c2c83f8b5e8447088c0ca899f073e26bc58c84ef0aa61f8c3e69283081a2c1a4cfc2970aba1b649448611073e267c5b88b0f20fe2bf25b8c59d044606542788b7116f641fc2a987e3273229546c989e496f72dec839940096f713c49bf89e696e32c7c83f8b0c933f2dec5cb899f16e252e450b4b7b8b3a0a5c37c8b7b1622471c27686ab15fe296c9e789ea96f72dec4da8bb11456103427682291c210e7e14b83a90dad088e14b855d0db24a243ff83c527ee0f24a43822327b24024a4c839f06ad36be6d793b8a81f0694a0d517f8d5607bc37744db89da1acc09784db0a4606543ea81bf0f9645fa9dccb5f052e4ee437d86d9280b181c924939ca7732d9c59d8b630c2e2cb43559418950f1aac3568a86a7131ad485e4dafa7724e2414b8daf16314e2614b93b9280a36be9c486b909de1be42ae84d725ee4ff40ed8e050ae606540d784af0aa6124c6d787e2a80b1b6414b855d280a2c6c9c4869f0d6a503c30b941913260afc5ce5419a1e21bbc0ca8849108a0f22a07c99d057e2f2a878c6ab09e243c437753fd8df248729dec0a90ae54ee636c82970aba50149c486b516722cdc4be82bf16694e2685e8296a16b42d48d9537f95f62c6452b8b0f20361674a07537d840248729b5c95d130625ec6c985e70c2a203c40f94b2a53327cc15f89f0a42f13bc2788ba2a3bf2d7c5ac82bf8bce185415f50b389be13340585079925e14fc5f14fffa3be406a14bc0e7052e52fa218c53b21650a5e073843120f2039c21894c9052e049493b8ffea3b7151c4884fff81ce10c4a648fff052d42ce2a3891e852f0a5c0738431216653227ffc29701ce10c4092835d0ffe06547ff5161a71e441629d8b9aa1672c545a994a316653ffe5998d3b1649309e0929276852f52ec073c297184e039a14bc297270a039c14b833513e50a5e073829706860d0434985610a2e1454091888b8832009214bc0e7052e) (q (ReplayFast.packedGroup 6 0x3bc0e1532ba6560ad2a52c6310569528605392fea93707540d55499838a070407590c6a92b0134094548b867e06aaa43c1d9037951ae2368036a8bf16a4a0d545d804a069ca205457827e03eaa29c6bf29514a86084845493334a844cc544f83b23812985d4952615512e2a38b6aa87f50fc4db5335a66a00daa1ec6d91b81107e20f84f90a354c1e35d9306a87743ec103541b8c0a1712a0cc1e7078950360d3810f03854f8626793e0a80b12a42b8540185ea0ac29ffc1dd02a14ff602785c298a300d462853d9842a0aca9e7c33506b14ef60ee80f1029d3d0647383cd11a12f7e5ef8f4117fd3c061fd80249df311bc2d383fb0b913a3e7978f011d1e058477c53b9826600343d953a181c204ca797cea71d36059c7974ea782b60574753429f8bf60a7a870c023003e06ac87080ad272711c401b537d872a0e449bdc1e302a14dd605293bca6d705341ca5365860e18f257ccaf9139d4d8645683331041473619991cc904320841c74bafa42e4e4c5d75335a6ea11b238ac6a10e2a426268fcd1f1e294c6e0be80fa958b0f3c56252fb8d7a471c34a52f187f24872974cac505322d8295ecfa71eee0ae47cd5299872a03d607a8694a503471c1c84af998960a6457c52798d7e4c1a933c5c50d22169c2d4835d24a3043c012521d866e0ce4012517b883e45ea8e3c33d238d20b6024882ca41307940c851df827a062a8e3c33f0049470631e8662a15742ac01b50118d4240428bec6a1250145ee092900e936b26d4a19510782da1192853cac307b6299a7d8cfb10aee3d7a824cac5079a27e2807d19906ba0cdc012448d91b61232804c6bf09fe0cfc34a4e578ac2400c01281110a2d37062ae8dc09c8f4abc2b7856903ca49e2721c08d22d9384608b835e9be308042c74d1f9e8a057475a4c0395660f6c52b4bfd83ca0e3a3cec79d10952dc62ae9288955b03b40778694950f1a845434a41815202b410349d583fe4cd24dac1db037d26c62b18cfe93571b940df49a7840e06f24cfc085038126663518bfc932f27441ed89dc92a34bc49224923a01e0d5a46dc8db0a6e236c2a288ec873f0a5c2ae839f0df6181c26e88758b2e163410181fb208d0e7e14b879f073d119e8838e18873f07b41cf887508ce4ea458c8545115a23da43ac39f10ea07b414b84671246254414b85451162264e100895f828a0e848be49519332267452085ed28be1a842ce833b0aba135c8d0902327a6404c419822708160f5440690a706b9248e708892313aa22ea491c545115a23e42a289b088cf07b41cf846710ea1afc14b939d0df2470243ac1ed073e248c9d481ed10ea25444af8537135642944d3495f933242944ce4951852e257c10084d70b1e503c857487583da0e7c49188752739248e456846712b6257c4a885370a8a248a4afc95f0a6e1514494931b1249257e4af931b1742258629f891692bf246c29f8ba491b72c3c29f88ea88cf0a5c23388db1311237e228904091b70a5c23388db16c60a5c2338b7091b70a5c23388ad091922f65e9894b0a723002246cb1d165a14e447d44678df241221cfc2970aba0e7c37d860709ba4d942cb858d0cfe07ec70281af092e347c233904c873f0a5c3cf848d073e22f49d493b3214a261a45ec39f091a4ea49d9931b11770f444fa439f866a38c446d848d03da0e7c4cb854511750e7e46d8335091a07b414b855d09ae0e7c2c78597281e1b8c70288df0a8a23044cf88bc91bf26744cf899891b70a5c0f6848d12be0cd42ae84d7073e163c90e940f0dc6381471888db1632151447b48db89ae264c2a2896111be4c6c46d496191f21a9c2f6896093634c6c47e499389ae264c53d8a7f133f17b435089609327135c35389610bd217b42208bc692c3167481193d3044e102c1ae81b12071257e14b84d71559256e4ad85370a8a22d24adc9930a7e22ca4a8cb9f0a7e2452246c99f273a0a5c3cf8c03133e4ea414b90e70b3a0a5c37c86970aba0ec426b90bd27fa4bdc34386b503f6391c2468573035e02bc257849307e2109420b83c3004a0a54104895f12a216744ad84ef26d6261a4adc9b1136a53044b0495192b22544a60895a92bf26744cc94c112bd300e4cf8297217a1ad41e8929913e929064ce86171331267e72b8335052e135c556839f133e163c58e940f1c0a2d7c0ca8b3b09de154c3e8884f16c6299ca408b66873f0a5c26b8aad066a391c0fd8e0d1c0a0d741cf8a411a920aac6f8911c955b0cd414b855d155a165c2c786e3281e38142b980af095e2904a539040955b0cd414b855d03f63834702835d035e290405785730b1a1b8c68f849694830fc44c7cd451a9121164cd89a90a7222fa244c12f12c9088e35984f108ae2deca06855083db07b411182970aba1a4c28a851702461064a1c41ed844607b442284890d360a5c2ae916b09ee1afc7214963a752102c8df4845852e1574244916b1c1a36da244c69b052e1bec36c855d0dda48249c881fb215d07b6244900904460a5c2ae884512c6263c0f6851d0d96102c41987f7237e4ea20f6d3a929be046414b855d0d9620cc3fb91bf0816145434284f703da0f548ef498f891221142f694de92cf1a843528c0292c72114244900904460a5c2ae89670bda29043cf859d14861b2441987f7131e4a8c28e84eb081635cc88a822912c5263e2f68a410d86) (ReplayFast.packedGroup 6 0x1bc04394e10bce1d142328c650ba6323c183959288cb056401580610e3e1dac2a4850701fe11923a2c6e10d2e1b9ca86446580de021ca7085e70dc21a5c37384650e8a36c4a86c30505ee19845b1474584a6174c14882fb1c551196a70859b2b160cac358806f010e53842f3859b02b21b8434b86e7104e1e6c232950d0e8a4144865871f15ba018463c8c65088e0bdc17e827723c231b463482d718c20ae44e5446587aa01bc0ac85d306d256440be958f039a564c6478465017a39b439d84471ca9564e33f869706020f0c9a8558f85be360462e82fb00c2563c6af559185be34b462b82fb00c23434ac7c721017e56363858314ab170cac3588697104e21248498b66a9c31a5c34c8b50983f0e84a704c1b8bd217ac60d86990cfe1b8434d86e70d3a5614506831d0cc20c0418383c3079a2b3260dc0fd00de1a6433f86e10dce14242a0958b1836478418e84470cc2386c1808307074238bc1e18a91183d562e37486e10402062c2988590810f271c21e8086ab0b1a6434d95852b1317ac2f68bbaab0b1a6434d93a5977e17a45e34a8f8dc21b9c27293a4810f01bc4e380fd2af210f421c814301fa1ba40588a8f00de113c058808713aa1ba40e240878d321a6c0248087086955e64ea818a938f1a5c4e38b2ca9cf1b8437384d3096a197a5f2c31d04d20a424e3c0fd2b0a1514374869917ca539c03795790326062c1d089c6aaf31a64ac2854529ce1504abc85ed04024e3aabcc20117d1539e48f85ed12492f96ac285450a8256245f2887512392f9610086990cf619dc5f185e903f207fc5f2957909a6539ca7580b0ab13150407e86e91b6e4f9c0379587aa9e064c0c583a1209d561634d8b0e90eb1ba437086e710e9560ea71865e90eb138443a55818a8a247aabfc4e50cd155f6080894aaaf71a5c34e8943020228f2a73c63129cd55e637086e723c2197c31789d4aaef1ba437084e3040a165aabac6bd0731443e2cf86150bd6443a464c3cd119155ce04282dcaae30c2c96743e985fe0fa2668c69b19a137666ec92e2aadf0aa41e4556d8dd61452ab5c12507a22322ab4c2412acf18342e255658abe10b428a5279a4f20092a71c4b729c5558e302865eaac30a2c146806f075d50660f09418891f260c5aa8299157906e634c81b9091e18345794a3992ae277c14c8a38aa7702fc323953aaabf008c00d945aa45748ac90d41ef8d5607bc379555d89da1aac8ca853503dd54162b09504a98700f4a61555b808e3782a39c54128e555668b58559009a1452aabc6170bfd555630585caaaa70e6c657481b8bce1874354881aaaa30c04a73554f8dd206faaa6c2ef04bd552e5ad8abd07b62982aa4c0b500bd44262af851c9e6f44243274ead860e18e274ace9502da3cda74acead02c63a52aa3c0e50265551611082acaa87072c0b0805aaa8318e42f2553f879a08aa915d22b061954f60f2815493531c2c40348bf841a0ae412d46ff9d923b0c37f8ec6891322fc24489a8a1db072c8768130a17f01d417082b9217d54ee1708314aa731dd439754898d725222a9bc0d119cd3f6e37c859696fb03145be4f679ece3f6aa9ad4332a67075c0df53ff81e24ffaa98c03f025154be0688206aa5b12b42008444aa57174c8fd877b0efa17baa34c3fb28d154a62508578aa4f182416b552581d2054aa91c1e302a954863e592beaa3f40542c7551d828a0642434c6a310d1546e05f921900bd1866027861904a1546624f84c2aa2f1adc36a5515875209141ab86870d221b4c37185c4a6af14ec9ab53338ab2138499952f989da14dc97c850caa2713842275511824a427aa87c6a30c421bbaa86c36d06e2074c099550ba28e1bca4cac6930d0e14ca459c995116e150445949b7933626dc2a188be932b151c2a28994908b256c42255098c3a17ac8b451858c9246142dc4a9195c60f6c54855078c2e4f4c83f84750c9154168018514aa071eac42652cf8b3a1e843d892cf0b754c5e98b85fcaa03013c7804df9890a37e2a7fc7ed109215e432086eea9fb1fdc3e585c1069a143a0dcc1b90dd943fe063831109861de43c7419d8056038c05e819d21fe0172a7dc475252553e606a8c6383ce318a64cc47919311cee015873a9e6f058479b470f8d561c3c8ca419b879a066aa7bc0e109ea148a12bc2570bad53d62768520a0d715048355109a2121b1aa79c15d02b63aa2a78c32d0e194bde194870ca59f3dfc113829505ad49d630692750b9149ae2ad92f6a4a70b9c96749b1811a26c26a8c5611aa106662af81989b47182c6d15221817249aa421c0b7108508e630682388ccf03a433350e18db24382897c0b5225d44b602b92208537015489640a38536028a24ac0bd24a5124e24a86eb092544c60399130a9df010484b54eda87a0a5aa75c26b0bc953a62e193ed231d539e06c9176a9cb089c2e054e385f644928f7d1ef0cbd53860378145031d50be19f833d0b4a10ec8c7942f238d537e05580ad0c7153760a58394a9b70e4c13b8398a4f3471c93c54cf827a0e52a66c2790729532e18e86310cc55316342868701f5515ea1c80250212069c27f9456a987032404750f3a1e600daa5fcb5b0b3e2d82a5dc38f04ea1714a5cc6910d060e4a87fd0ff0e3552de277850ea96b079c1f754b3828606428bdc43322f552a627d81aa847316a411c85c4a94f)))) (q (q (ReplayFast.packedGroup 6 0x488c74252579d7a43d492b55d1ab9a3b2aae7c2771d955636ac68720ab9b071cae68ec10d9e05f407881551d7e07447668af521dd57360e48ebf1dae572e298904eab930f348e755c7810a0712ae2c5771eb1570e033844eab8315142a38bb2928b18241908944ab7f2cfc2a08b14ab7b56a41e789dcab77297c1ed8abaab7325744b483db131556de295852f043d56d631a8292ab67429c5b355b194ba0f6c55c4ef182ca05ac0b68ef09c9302f472449b7916626da24dc563093556be8e38dc8ab5b05348dc55ab89e2476aad4c3d1079a25a2ad3cb1115f645bc58755a58ac61242ad1d2ab11c15466a8c8f1b08f23b4aa8cc47b08ea3b42408c0c110225462ad0c161026d567e05d8477093e46ec03d559d809e10d28a5c0b52295451e02486990d36451a382c4752a3217ec3e0870508c1451e1fd9146aa3311d4a8c559785e248da845c0c1211546ee8dd84c2ab270f240ef83c2ab1707f42c84d7b89de35ec2a85587a68e27b2abec4470b8553462ae82011b6d33c60c98cf103154fbe1368290a64f13b429b850ca5df0e6c84f52d1884e21aa946c0c7117d476e22b94d10aa1466e19086609bd3183c8144bcb9ebe058479f4bc3889a22825ddc77d0ef52ee676185b71d9d2ed630585c2951f08f47084a358c1237a2519d3ef237d26ce24d8497081611448cd4945847a0b5a4a1c58d0dd6197a49dc6e90dc2165a468c40d237d232e49a84bd1215216634b869b0d3a2914abe8bd2903b1b8437386688fbb435c09a478b936628cc2f58a348b7b030405f8e028a9749ec2f2425d841609721b7c3f908690d2e3fb85c0810f16f4043836f0a12141c42c81010a961a643c5834b103a247a1a5c5410202141c284834b0fba207635094fd26411f7634c844112710d2e34c834b125e1a64993887512751e2e2de808706de142428388590202152c34c8929127e11045e189448a971a5c493854b0882250c3ee894b0d2e1a6449e859b0b721fd43c59261129d1f762ba87dd1afa15dc53b8e688fbb2a3cacc82068a971a5c49a88750d2e1a6449e8859129653f440e8697124e24d44a7844123b6152c4a182df0fba187438586490c96231e1e888c5818e0c3242cc6990d2e1a749688859143a28dc51888750882291451e8a490b361c5e354861d0b721c5c3fa48598d3a1a642a288c711a2232a2dec36f010e1a6434b869b0d3a21644628a09142628342a38a0b10ea110450a8a110b7a283a42cc8590d2e1a6c5da854716392ed61b7895b8d3623aa42cc8590d362e642208bb5010e1a6c34c8bb30b361a5c5dc86a325dd2436190884090b30dbc04386990d2e1a6c43a8859121a244448c89170882244c48d85bd8b3616f48d0485986de021c33d86770d2e1a6c373815f02d205ac5dd8ba307a2256c5e58b9d1c5234a46be8c8b0406075c143827f050a0b5c2f2843f10b12f2e34c869b17361a5c5d1808717870d344344bbb90ea021c34c86970d3611045dd8bd517862f2c8ed8bd710d20f44113899d0d461a6c373831905ae0a548878bd097771a6c34b8b1d088221d404386990d364684418900d251a2eec9898bbea51b021c34d887508822c5c8d088390f561a8434d859b0b7a17549878bcc8b7b20e43d592608697166c35186c7251a20cc1a587f70b79519637486e12b2602c2468c69d0d2e234422091d711994b66105905785c629421b7c36f20ad399696c8e651ae14e86a328a0a9ccb15dc7325147890e10d282bc08700de03f40c58e790a6203f4ac34a77888e394a1b7d58b01fa451c60f806f02b2021c259853106de1424645802b00c21c64390911f0e16394c69484472742566c734809d0122390455491271d02415c707436fab2e00ac34d869d13ce03f48a3958b0a621a6c2208c1f02b2565c030871f0ed6152453b80870d8e20c43cc871b21961c6488f8d2901c204d41b7959b83a64e821b7c32b06de0384083559780de021c645558ba28e021c33b867d0a6605f471451478d36451c587557b81ae0b728a3c2010d2e2c8c2a08b2c938f030490547458dd21b840fe85670b210526acc9228802b1b84373865f23c20052043c9c70d321a5c34e8087088211940a488e70e8a55ea473c6990d2e1a6c5e4414982921104232867f0dc21a5c34d86e710ea0c74330861306020c1c1e188e7163a1a5c34e8543020228c2473c6990d2e1a6c34e891911a2250c49e894f11ce141c2cd86a90dde0cb48a34149888211948ed958b151e565cacc867d01fa1ba433f869b0d3a052429881e101f652ba0a4ca8f2b2e566433b867d0dd21a6c34e853303ba0524a5755998cee19f40ed81d70a65565e21e80b0a3b71ba437091db1aae07ecac9c56523d9476e37486e10b22165c2b3901488cb1a648ed85452b2621d423289392b2b17ac49d55938a8a1504ac785e9125d476e34c869b2b0a21d4ac885e923b62ecaac8cbb50a8e244a3a2c745146e179c522558f8a821514498558b8d321a5c34d8bc90d2e1a743a292d114611196ac285ed0bd21192a86c5410a8a24ca5e4cbc117a6179c5e447458d321a5cabd81011296179c49e44658a8a2502043c9c70882021c34b846516b21a643a28b4b183717b45ab47458cfe1b8434d86e70d3a21d418e866106020c1c1e18745159e0f3450747458a822d02232c0fd138e307c04386971836299c34b869d13ee) (q (ReplayFast.packedGroup 6 0xbc91588110986575c76850659d0a48ac76c92230e421c2ca9d480b8042586c22295f504c23a1487a922b0a3e3af406f874dac0e04ca130c0212c36111476a851f2bea3af417480df00d611241308ec11db23b3c0e5857721da04cc76d874d24261de476495fb2a991d2e010961b088a147cafa8ebd05d2037c3a58133215a41923a5d5f521e904e64058ebc826b586cafa813520a21c7c95c8e850e963b1409c8ec921ea29aa867cd131d9d29aeb0292228fbb111c87a920b1d9d04e63a3813905ee49ecb068a6a8e974ae4742813520a21c7c3a590cf05d249a43ee8ec9012a04e295cc1350e9a1de4035844b08923b047698ecf1daa15dcaa695fb1d9204e490995dc8fbb0ba43ee805ea4d3343c3eec00704b104d6afa8ebd00421d1c64a8c932bf23b3495c8091013e072c0e78ed71d823afc03580f701f23a143ee8ec5026a11149348cd521c65876b0e8eda826b57d475e80df0a3e43d409a526982723b2417480210e8e325464984450b9a335412f8edb0ef619143bc92688fbb024418187dca57357d475e80df257157e6afa8ebd01be074c95cc13110170984afc429b9992202a130c06b25723b0209cd5f51d7a015417480df00420a6c17d82f705f20bd476d8ec51d9a3b1c0e98075027243349158ed31db2174c13090cf08961d2c74290f519d50a6eafa8ebd05d2037c3a380b10e7e02cc06b8e851d8205840e58131053642b6828800321591f763a380b12bea3af406f8021192a324c0e581cf1dae3b0475f806b1a3603dc74285e3088a147c87a87dd2445583e9008ec494d7583c76d4139a26a454c09c8a6b04c1587e1b48258ab2f565c76c561d8c563b62238c02108e157d607880f32bea418476b55f58e8e57d4b0dc4b31dad586676b85312bfd585e059922b0162129c76956158996162ab09c5d31db158461e282b4a45300b46fe45e38bba178c34a51f781aa48a2174c2e923ee3b6c1739602a3ef12d48fb560f8bc20c9431b51f785d20b7c8fb42e985be007c3a38ec505e20b8c1748edb1d923b1cb0782af1ab618e2b07cec505e212d476d4da785e23b6c3a384ab1b4d58362508a9f1da5582e0b081cb000a016ab04c4a105e64332afdc57724563b6432395d70991553691584b91da2546424f84c0a42712d43a382fb0e7d45de17d917685db02f40b6805c853f0bb414f50ed8942072c02a922b0aee19043df84c6a1230da486d954c8e8f3b549098ec50e8e3b4c76b81e71d9a079475e836903b63b040f09091245615dc0b190eca573058c76a522b8182031491547478e8e112c7424747a4263b1495c80bd1d82075c0ea81d91d7a3afc76683692bf61d1c0d09051000e1c7c0305607a1ae488a95cd2b91dad565e1789596a573484c76281c703ca079c0ed8ebd1d9a4ae476055f9a1ea3a12909d5f92bf6484cb015605818602fc915cec100d63a12909c0ab1d9609fc13b8e851d865814390870b2c0e3b349158ebd03ae3b0495a83b71d8e0adc909560783c648ac75e431585ce0c52b02c0632c051d1e0eb81d51d7a1d1c75f55fb9daa43d40b681d71d8148aeafd922aabf32ee4742522b97723a1491581612bf148ae91595f9abf23b02b01d2011d9157ee0f38ed6a45748040558ec91d0a3b3417280bd2b9e3b0c91582b705723b1c909c21b055d480613d8eca862b190c18a4863abf6484a315c0b121720c0c17c8ec71d8a3b2403a820f10c602fc3159200ac031784affc4b5088957f60f18156abf700b49dc552b860a12d431b406b80d62ee613f8eca80d701ac224952b01a212d4afe8ec72bf654ac7628ed905f63b2406386472bb6083c1748ecf1d862ee401d82b924864954117552b88923b647628edb2bfe576ca9555ff9db2190c92e552b9d862ee4a9554fb87ee53eaafec4b501a20c04afdc0b12bf3076c76b48638ba6218c76d55f7815e02acafac5731dad57ce03a820f24014c1632293048717072c0e68ebd07163b3207ac0f301e957c628f94bca4d349a42b855b7992a324c24f8ed11dae56dca9655ef82b205848e7c14f1d7920be17082b9105e473aaf6c5311dad57ae2508ed287d30efc1f453b99d9609dc76147bf8f861efc89a93b8abd3073417287b2abcb0194af295e782fa3b2a940d0d504bd369e17182e91d92369c763406580ca01ae2258ed280cb05fc0a2849f09423b4476d84012a5a01ac35e85e100ca4a02af2c19306fe3b14742814502b20d8404a849d192a324c0c9838306ee0dec7669223297a1c642e691012a9901ae2508ed71db601ac62a505f9056417aaf1cc951926486c02e8ec3004e084c017802510563b3aaf0cecb06fe3af2aefc02d24d957762508edaa9f3004412c526d8182017a92ecec9050e3b2a3c0c0c70f01490e15c8310a4770de4765506380ea4972639cec71a563afa3bfc25f10164404001926c8c5702442e9915b0ef61dfc31585fb0c5b2e0c768462b87aa190c2e982e30c5a18ac2508ed31dae079c91d820f1d8e0bfc68b94f91d823a148318c7304bd48ee32185d305c648ec52850638ef644043be87190be6488c0b6875c87c7190c2e983e300ea01cc0078ec71d7e2bbc1df82ff24850f8e171805707c60c4c104820f056e418c76355978ba63324acb55db850a3b2aaeccc551d993326001800f1991575e239858aabab02440e98ebd0a624ffc0ac817b2ba7) (ReplayFast.packedGroup 6 0x3b140328e852c0a0ee476c87890629098604886351d8a0b8c0328e852c0a1d1c24e826105d243d476690b91d8e1ddc769874b1db6111c767802f00ba1c6476c91010f4b174c8ad47779dae024431a8ec505c658140328e8504c20ba476684a118aa3b6a3a5ced7012218d476282e32c0a0194742826105d25762130c0950e8e1d2c130476f9a26111c767474b812a1d1caf295ed02ad04b61b080950e8e056409691ce8dff074c75e83612ba118d631a86ff1da601947428ed7041e1104afb46ff8c6a0bf476383051db60244b0280651d0a3b6432195cf1d8620fc31685fb0f123b448858483219d18d63a3961b016118b6170924281233b240488ed888c312e4a8c881107ee49b430a87190f521182315d5ef1d810fa6648926c8547082c016926d045e1dbc3904091ac1e02443a385d3098a3b6a04cc02d10290246b0780650e8e586c94280b11d8e02448ad91010e320194742922302b20a8c87a406babda3af2032d25d2bb6026476d80651da603543a384a701623b0c1f48ed90c860b7cb02806b1d82174c1058a5115de454c15c87891d8e201c17f8ecc8133019476980d50e8e129c0589605061602541828301060e3b147638ecd2bb63b0c14586ff117e028c1b083691d7a05fc0a7406587d23b6432380950e8e026475e862b0c5a1e3c3bc87811dae14c40ab806502a118b60358ec1012a201c7668ecb02fe458a04cc62b1daa02640358ec103963b6432396051dae01b431684a1093e3b6c7688c552bf63b344d487c48c5b0b8c02b91e2813301ac76081cb05c6015cb028ed900ee02640078ed1080212b476a81630f021f0c3df91530a3e294c528462b80d63b042bb8ed48bbf0fe4012420fa40212cc02987471d92177c22285311d7a43d4535910b0c56083c058462ba4560c0c17e83051d9a3b1c76d81d300ea58222efc3f91d9e00bc2008ed11022176e3238ed88717176c1c583611d92581404a8ecb06fe0e041ba8ebd2bc6582c8a245db82c25782107c5db012a1d1c7648ecb041e05643d290f4841f09dc76187210e161c6488880950bbe3b343158ebd06fe1ed410781cd1d8118ae38c91110bbe3b3413b8ec30e421c2c88f80a9192a324c0e9820f06c20e041ba95f1026d083e05980a7041e09cc80095b71d8e438c95a8ec08bbf029c13b8ec30e8e0de41399001041220bc76345dba77200b41f1c0b300bd0e2610e838904e50ee61719605012a1d1c8859153244649a40ac90f506c2053a174cebd03a6495a048ce85017a3b0404895e7054702543a38261abda0542048cebd21ea581476482f71d8a0be4766836905f63b6c2e982f51d8e456c88087190eee41440488cc30261083e02990010c6a3b1c761807505d600b488d4135888e3b3c74280950e8e3b146d381351db603e476482911a261c64880820f1d9a098476095511d8e07a41b083690d9e3af2130d605012a1d1c0e692571dae14c467c420f8e8e129c18380b1099640542728ed718b2110489b4135826a3b447628da71d0a111c76784a709721d1c251820f01622a7c05990e30522565c76081cd039607247668ed71d7a3afc1bd95ca841f3b6476285d309463a140178747014e18ac766820f1d8e0bd476482912c0a344cacb871903a6440475e825f06c25732107c747041e456c2fd87732202457438c82a300c20ec41dc90f521823afa09acec51d0a111c767802f1daa3b643a381351db6174c13080a705d23b2417a8ec722b6440438c82ed00c23b040ac8c9f1dad0ba676c8e852c0a344c390870b062909863a39614826b10043a396151d0a111c767874701f23b24689871922020c1c1808ecd1d8e456c0f485cd06d2586475e40f981b645da06fd2471d890256afa8ebd00aa0ba464a8c9304c2025406f8ec50bc23b6c76c80f91d7e01cc0e7813522e21c2c90083151d9104d613080df1d8a09ac3a3961681f303dc07c85e281bf037c74282610b9a04d41b095f51d7a0da41f18ecd0122073c0968ebf1a563b1c4e4915a87c757d475e813506d23b3417482610b9a025406f8e8507c60d843a385df1d922a7c769922b20c6176c76345df81be3a1404a82610b9a0ba4b028cc9246d176e6958ebf00e648da1f1c2f905fe3b24763960520c5037e09a95f51d7a18b41f4874704c20254afa8ebd00d63b040e580df23ee3b4c91585cd192a324c7658287050a3b247618ed924820f8c0398edb1d7e177c2ed908081bf173417c826b05fe3b247628ec72c0a57ca04ac0951d0a04d4afa8ebd01be18b6766836907d32ee476240df812a3a1424e874700da02c41838edb089657aa04ad5f521ea037c04a922281bf037c769849f0c5904ce5548ecc81bf127406f809f2bea3af438c911f0266147c09a87471db23b5c1f48ec90e96138c2b8474b8e421c2c38c9101012a1274130874b1d8a178418a8eda8e9709842e681352bea3af43a3836922b63b3485c8ec687d357d475e87470e950986afa8ebd01be0084b0d84450a3e0984769844b1d0a43d41f4809f012a04cc86b87dc87d33b5c1308ed32c3604d4afa8ebd0e8e0fa4764874b98d6036c766927b06d23b121f4d61b04c23b4c2258e851db257d475e87472c0a1d2c0e581d31d823b348718c550c563b6a130d61b026a0d84afa8ebd1dae098474290f51016072c0e981cf1d823b3475f91271d920fa48328ec6a15b))) (q (q (ReplayFast.packedGroup 6 0x1aec34f868704c2268448e8bd9267242a41748a1884c32d2435d93e72132098409b42e981fa35ba130c4ed10621f4c34f86870a4604bc495885f11c509761ed832f025e14fc38a40e7879e0adc0738ab884b314dc9b6420f86ba102ca72413988164cb209bc6bd14b904d60f3857082670924093835c8263107428c412d8db2334206fc60f1c85025e3488683072102563068241249501ae183906880cb234c47e83db11c1003e37281c4801b077ca43400785f63362001c0031d8a480400640039d96000c1778ecd05e23b6c0038aa91dad001e001806b1d7a0194742800f1d82058400380b3012a3b0c90d87192202447c1778ecd013a02a464a8c9306c20df41b9813704ba147c2e694bc812b000c17182811d91003e00380d7001b3b2400182e51d9a0b8476382e71db60b8c762923b2031000e0358007016601947428003001e025487184a1001a3b5c76d8ec505d204ca04ac065012e001c06e8ec1026a4ee40358ebd00ca3a140b080971d92003c00380b3014e1d1c90d87190e42444438580df1d8e4ad404a8ecc81bf1c8438580971d92003c00390191db63b64321880715ea3b3204bc00f0006027c0358ebd000e02cc05380651d0a1d1c06d80d72c1a3b4c7608edb001a058476b8ec51552491c766400f80060d840078ec5013e01ac75e80070166019474290f521b1003e00380651d0a003476990e301b60e2c760400d80ca3a142508ed71db617841074003827201ac75e800d0eee003406f800f1d8a000c1c2800721c601ac75e8ed7039e3afc0328e85192a324c1078d1b0bc5000e003800d08c21c64888806b1d7a073c75f80df001e3b1400183751d92029c3a38d2b1d8e4ee404ac20d105d003606f800f1d8a000c00380b300ca218c742400380d63af400380b3014e0194742874700ea01cc04b8003001a3b1c75f805d077e1c6488f83f30261003e0328e850e8e0254761820b000e02cc05380df04c21c64880825906c2003c88883811d9220bc7638a5100d63af41f18d2b225a073c75f400f812a3b0c10582610e32440412c80df000e02cc0328e8500a604b400787b284c3025476180651d0a00b41dc409580d6019474290f50129003e03a8073001e3b1c75f927f04b102561c08ec901be0f8c13084610e321c8c8808779000e01ac75e81cb1d82438c76b81cf1d7e02a40328e85012a32546498d1b0bbe3b3c2ed90ac8bbf013c1fc802504120864528852f0b9a2a32230c00701660194ae9426184c2001a1f1c06b1d7a001c05980651d0a01d403980971d8e3afc93f90d88703037c0358ebd000e02cc0328e8501ae3b040e590d906c20dd403a807318e50dd60358ebd000e035c76081cb04c302cc0328e8500a6489a06fc06b1d7a001c05980651d0a3b340e982611d92035c760816101be580c130c00701660194742805300d63af476681d306ea43348a987b30e320984762836924d10986130806b1d7a3b340e980651d0a014c00380b306ea1ecc38c83811d9e0f8c013802d1d86084c04a85de87c701ac75e8ecd03a601947428053000e02cc1ba87b30e320f8a1c0c0651d0a00bc00380b300ca3a1404a87470e960174871862a86eb001c76683751d82438c0328e85000602cc76c86472b1a017a1bac0651d0a000c0358ebd02c233ea130cecd04c23b141ba83811d9e025403a8ec7043601dc76880072a023b0c006836100d63af40e980b300ca3a1487a838287c7019474283b987c6001a1c1c13121ae486a1c0c375001a000c1b0806b1d7a074c00380b300ca3a141c08ec901ae3b040b0914500b90e061ba80771da201d4763800d06c201ac75e800700ca3a141c090e3237a3b021c0c00701660e0439087230e161de476c864709860c4423982b710b90e06032874b1d090dd60358ebd03a6001c05980651d0a014c3d987190ebe0e041ba874b1d9d0e060358ebd03a6001c0328e8521c63924760437580d63af40e980651d0a001c0598095192a324c765837507020a6c9148ec28537084c82f426180d63af476681d3000e02cc0328e85248e04e609c806babda02543a3815702a257940ac8361000e02cc05480651d0a3254649806b1da6438c06d8ec103263b241bf837b07060ddc7628ecd297a0b8c0e685cd0efd01ae04a874702ae0544af28361000e02cc05480651d0a3254649806b1d92035c760819304f60dec1c183771d8a3b34a5e82ef039a173414d40918a761504587406b80ca12e404a874702a2001c18595e701b9001eb0d80651d0a0ee40038ebd03a63b34130876e800f01ac37f8ed304c2024431a8ec505c6019474280950e8e055c0a8836102b21ea438c910103d2096412f8ec7000e1734a968a8d01623b44767830108c23b6a3d4c0651d0a29ac048406b80d63b3413080651d0a1dbe3a38ed718aa5872035c3b903a601aa1dcc76f1d8e098404886351d8a0b8c0328e852c0a014c3a383b9219a01dc76884ad01620c0476d87a90b9a33223d4c6351d8a584c441476f84c2024431a8ec505c60194742960500a601d486683b980ca3a14048863507723b123a5c02f24d91bfe13080910c6a3b1417180651d0a58140298747094e1d2c05883011d8e01d437f90cd22161dba37fc74b094e1d1c05883071d9a0c0476386351d8a07440e686ff1dae3afc76081e921aa57523bbc1cb1d811d2e76d80910c6a) (ReplayFast.packedGroup 6 0x27064e089cb0bce26ea8c1c6eb0dc642da68dcc3f1a350936306824d0472463a8bbc69309f213ec9dd8d52895f10349bc839c88e307842578471216145c634386910bc94596046860f26bd368eab2868f1b45458e0a283a11b913bd62b395ac9d173a2c0b28ef49d0f058c743514587de0be49b1424d849a170a89cc6910d1e052c07d424d9aca09342e55103a38e440a89bc2312601440e35f91032b5d44b627b8e2095a72b4c2f58acea23b02f493e509183a64242781cf0329e63cc288dc54528954436612854317a5442658b8621163143d613f839885d70bbc1758f809cb30c6472c50ed848251da872d5bb16a5438e07995fca1b31a44343868d0d2608848db83d70bc943562788520823b2a1c3598aae821b043408e802499f71aa467d419d83920672869c2ef2c3d433e0e595a0a1831aac3774c9f83b6327a1cfc5b1073d07b62d881ec9c5b183c71650ad8bc254aa851c2b72b79001e06d8006951f0e9c54748e7ab0a239a84bc0292a9105ee0bd9536a1130be48724df9894a37e2840c4b125a9266636189989e6b181c79a50738df249aa835c4f72ab141a60ee90c0a0cb12d45c18ead006d34ce06c8d3289b714e426d50638682516282fc33f2531391e25b8e46a0771284a2350298d6a179280fc1db252d248e19a8922a0331aac5bd4ea782be3a9a7ffc69d2399266635089989f6315049f34f738c1a4da279ac6f727293b6eada82909db3012c84b4ed7839e551a76ac0210872054a1c6c38d08053b4e2ad85970dc61242768d13522a653e46754ecf83be42e2766c5590df21632765c123022216aa764c55b0c16135c21184909d8f1bec9cb4dd9881a15046ec4dc58ac204646e24ec589da3572327c30b0972193a668c60919a13b0e14b860f27953b062b090889d7f1814abf445d875a1cca082c4ed0d4a1504364906b106620c441d87cb0fa61f6499390670a4653dc2bc80390396056c08280c50e7a117275eca8d089d3a1621485189bdb183c6f64cc38bce330a741c32f2105392688686c69c870f94a8f4e2d88464b9a708c76d0e5136f61d686d69b4f15642c64d918c1e47526b7c699246134ce255806a935f14fc4d74c49a58e4c9a621cc0920020f0a61fcc3f188618846244c3f8c2e187461f4d1b988e313430a8c4a97972f2c7584cfb8b3e18842eb4cf98b5a0ad266cc609048251e430d93689993108c91a4cc38b364c4ca819260972f185c5cb91be87c718741f14c95ab0619a22afc55f0a29324e7d88fb29923035c1034c73825e0dc262ccf5b1e7205847574c09860609ca603c4571ffe17f25f5c59b07392f9e113918897b3045c6de4bb9865e209a5ccc035081e54e403e4aef8a8e426256dc0970bc92b6629d925e952315840e24a539ee23dcc1b48f349277294c9578c5512761b8c271859694d7072c0f9493b860e079c1f792af0db212dc7568dc11a6624ea529c55d255d195e32b86530dd927260b48adc833b059c0ce49ad8d220cfc19e89a9a31e48d24b7c6f7233524ae2119554923b46e40a5911c9233048408785aa921f0d5486348ff8c2e3dfa471c16916fa434c56e473b81c61cea022c1c1008a06fa464c04b008e070a441c0ef2675218e30d9365078521761d48e32907f35941258260905f44e42a948158dee4b02408c3a71c21202e35586ef22fe40ec427815b24791f766b285c68f8b12f432446718fee1e5433885ba8f7f181c37d901e8d3f048434f47b58c1208fc99b47a9a9d24fb46b2918f28cd1dfe90e835c8eef45942e3439d881a16e21adc5a52909046e199839d02360d6a3b7c04b0082063a3a3c3210c121e8a38ac66d0a191bfe11e95528d3f09246e645dfa51e177c2a28547173118d6ac795908bbf4a3c2ef8bea8c57135c81c45dfa51e150c5d145518aa224d448c8535124d176e0f081aa8b6b0ceca4545518aa24f9c48745518a824b72230c8ff1202150448543f388ae3a0c2aa43e38bce166c8c243b989ee55921c5c339021e37421c2c6d923060fba1c0c4212211098630685c8826f1a0c3428d9081cf1a143438b4901ce04dc130838116620e142b0853f1aa255ac28b438184c21a1409b80e716920e2c4d683810a7e354445b438b84c21a14343813701ce2d241c5909906ea2cc21c5c5610a7e354428a8419085224ac72b82a907920f0c0ca9072870b13c49ac4381a1321a1c1bac4f110bd04de07386bb026e2b64716812506e904de55c80e7026e2d24342825d1aa2158428b81251191039e0738b490d761af4343838517664e3c84c875d07022a421c2c2610d0e0e1429b853f121e025471893a0870b2d2484c8831201a04dc04a90a307b60a5c55c4381976642846034375879a2862073c6bb01ce20cc591869f0d920d9629b8b1281cf04dc5a48b1301ce0f6c13085370eb9098635d8b2281cf1aec09b80e716261f843e587f70d6a1a7c33b86870d0209841b289a117b213bc1c0837516e610342878be72552089c1a6835d14310dd6307837520510e063e5879501fa045c2878a190656209c2da834e86eb183c04685630386065437e8d2f09b21144721436596921a1c29b84ed21320d944d6885f12dd0d9629b87cb04b21f8409b8b4906ea14dc84c88310fa613b434f86870eba148c1b288270b3a217c604437589da2b6c5638373a5061544174c40b08a226c2130c0e71626)) (q (ReplayFast.packedGroup 6 0xd847c69393056e0c847d282e304be41741874189887609b41d0806f17ca4fbc190832503120e3a1f7c9e913da14844fc41898d7a0a5c84483ef02820e540c48115238d4e4e9db93b104da148414b929f879a2ad21c7c3a104da0e3c21f95349373079c058438d937211041c6517f8bd22d5a1c6c38d1373306c4dc4a91a02a113a1c6c9b90bda2cac1c689b90bda173c4fa89b90bda2a4429f88f8952310ec13686bd0bda2a446b48b390bda497c418898d16c92a462f688f9258a2c6a1c6d17f13722a4460d438984d209941c4838d0049306e2f48c1aa22f0e149c9452189da14ec35e85209ad3158434991c717d310a46b445218a421a4404b839507aa04acaae45218d421af42f286130a42445c9224a91aa6e2a442e789b90bda2b6c84c8831201a2fa4902861321822caa902c56104da1af42f290fb8d1e3b2c28b4be9937217b44fa89b90bda2b6c84c88330f962d1447c8b2b240a2c6a56dcadb17d214fc4994adb8a8e14ec4924a91937217b4a9b86c3074201bc9f7826d15b60a3c94f86bd299e10ec89b90351522478c14b8b1b213220c43e983a104da43ec1c7812b254e2caa548c119152154de4dc85ed16c948a656083cd13e926e65a79229088226e2a95c04f0519462e20c8e20a1ab1a9486a411b874201bca95811b2a6e462c012554d8742533caa4c4030049462e085918a8227044c01255478a7e14dc48854f189e20e441ca83d5025607ba56dc6bd05f20bec56d54cf867e533a4dcc9b9169e48a62f58b4a937326e48bf88f3164a1a9429f900b10622ccc86ac7d321a92b7e19d8adf078945fe1d0820104da1af421d806f032606449f78115021205048e385ab15e21794183843f153e02c4574d3750b1d26e64dc8b3e95bf4ffc1cc45cf8d7a22b41999229073609b41c8839508824dea291c32d0d4613b4291812b031203f473b87c9201a53c42e792448a4745fc29185cf106d26e65a795470bd64bbc37f955315be10ec4dc83cf052e2ba2aa3d54723a154e68cd8abaa3a354e455d50fb84da10ec03793ef21f60a3a8cdc3cf130143ee87d82f921124744193929f233644daaa3c5eb169655241d0826d0676551c1ea83c52aea11049ff55498bd62d2c9c383d52a8f11045a99357164955165a98aef11e554ee5a68e1916a554e61e689eeaa6f01bc08d952b027a009282fd05f26f954d60a080b0aa570994119828e8237090c08d53e591064f925d3c4fd174d3536418900d1066203447f8d4d1c3119269468648aa3f102c89655038df613742ad8596a9f304948bb92a2a9ef02342b181c08e1f04bc38754e9a2ee145a28dc2270a354e2e2b1938aa9cb157410081bf20d206327ebc6471fad529e016926ea52f3d1475a81611ec9448668b8c949eaf334414b451b88164482124c51b252e13ec27c8249046e0092793c1d702a93a862b0851709f64cea74ace951d423d5c0b28f269d433a54750533ba676070aa48c2372005522e09293ce8c9f193c728548784ce47fa0abc193031e07e40ab5485a77a54d2a22c12525dd45260ef944495b315846a88119040216448a481be8e2748143898ad8a8fb1a743df54678e4e07b2a2cc6a50a6e34d2a29cd91073d512e1139166a16b166c35790b4a88f0deca915417852a0c2c8c853698bda4da29f3c1171c7d4f2e337839ca7730d1c4135175881a3764335866d22ea16e29d0d3bf25c54e5e2a29368a72b08047ed538b811a26c40e18451282d4dfe1138810a6f3183c04682daa6db1c44ab8864a92df18244b74df588ae37d29b4d3bf263d4d8e0668326a6b3089c07e8dcc99ff069c8cd44078552158c046935907fa101c67f5359a8ba00941df94a6a677526c0e24383817e0e0a928c12124a1133e8058b66864702346f6831b0646158c71f81c325d6133c99bcb8301bd4cb637d938a84df09bc9bf532581d2054207ac0f502a14c162768bb8a52f4a5c1ae5301824a354c3498518a5bb04946a986930a2d4b06960835ca58f14e483352c18d264a8a95cc6211fd54abe85e868525454a6688087191a1d39262f58e48a52f1a4c28d528f847a354a93fc1252885392635186151c9149e63068b70a1af435c76b526b822e4f3a930c713264d497609285190d260d6292bc0fd264d491e25c8f36a487185432452418b36179c2dc523d8ab236da91dc53f213148de0269490a4631a541e09544976b108c5da4e09884e41f437186e51c1148ae35b894c9fab51f483e86830b8d17f630a85fd0c913e7e7f18fd50bf63e7a914c02125de2b7caa952278dce1b8432f4faf8c82191c7d7521ba36e0b5a7fbc6e10dd216327b7cf6f0aee3fda305c60b24953b7603880771db916d62da83c3035548662ac851ca4270f6c56045dfa8a649e22a8c5df0aa1482e2788b108827142401c8412a40308042ae81bea3ef183c315510f83962df245fc59703b6163238ac7cb0e2921a63638833101a392415c85fe840b1a8c30a937301ba21a47248839117e1c44063864881bb1a8c887406980d2081406e51e3a00e3094600853517a5473e1b483b705ca3b443c451cd859a55823a6c1650e993db60b28f6c92c314dc4b0446b896211aa86dc1d306d2436c86951bd817e486468945fd88ea17f26a0d3251a8251428cdc10903793fd625093049f533fd43218fa8a30b311c62685e71875272e1f594391c09) (ReplayFast.packedGroup 6 0x4ffc07481470b5e22e4a61817b037916be2728de1134d003e00489ad0c0a1ea401081970ea21b0c0c7855127da244c00c8189052e1fbc07e89210b5e22e4036828504fe2284a6182870b8a19a4341800f0732290403548b99d7a02a452095ff117116be0048189031e0a5c30293ed0f52008448989ad0fde03f400c8de10b5e068c00680fb298a1a3ca6d941a8b5f00244d686050f5200840cb87510d86063c2d7844d09ca0a5c9f689130aa21fbc1038f2f2b4524862b48fc6922749449774751801218143d493ed00321afc14b8751073613fc0a5818f135a52c448e81a320c203f43f748b9aac6023c00747efa14656a4ad1904913d638744aa4751935a18143d4814b1b92008400c910309fe4fb4a5a891c831f002430287a900de0e8409e8109031d16bea3b886d050a18142e1947710da1a0ca66438d848a554a1b2c5410a6e2dca0cbc0090c0a1ea400c93ed0d8606244d68699233e1af4a3c85a5087e09b4a1280950882112412291f30c2655f40cb954d0aa245f49d941978db6065c6f242798212477a138c6bd0c6209c42f2409181220d945914189935a18142119323199224ac26c86830f525694227828504f25374a96412b9a66062a08fc5af15590026095811f288a00241c68747299104ae004811f071a0624a22812b0d36149c27086fb1b4e48f464a86dd0bd223d459389f10a7e0f34a338abc82df1b64a33412b871a002408f8527288a17a434d86fb03121afc27b906b22d644b477a80fd02221d1c2708da7247a10642b281eb040606b46b491171cae3b646598265227a198c146861318aa01641cc812b02de270c1e88a3e82df491445c884b0ea205ba293c5590d361bec08c820115b2510c2cb9403105a071208fc38d001206243a38527023e2d4c5a58b1513022c94a64833328b22d34407884b207a1fba3d0d5472b022e6a2dac921173a14fc48945278a4e0e340c48009023e53442f486c3162e123447a8b05164e4b14206825913e21f3c1cd833306ae1e84113911516a9149e1c685270011047e2ae94d109c21d1c37d8db70a4e21d42c688bf0aca325412f8cb30dba09a4331811f26ca186c2da89831f4a0e6c9b04983a926570ca3849218a8a14dc490494389c21bec6c48a8d096612d44a148e593e20e261e68abc865b260c1e78abc823f16bc8044009823e2cfc08f8b531cbe0024196811f071a0e2459288f30a8e551441890d516650e2634d86bf11c900261d0832d0d36047c0c49085023601bc59289ef0a760024291833b023250246a8818f08521a1427d83891665148e1e68aba865b047c59f832d023e367c8b08aef11e62c54592871313de0e6c37f85232a711fbe1e78aba865b047c5a9832d023e367c8b08aef06760e843518b15164a01bc0f783d5078a065469d8b328a4713b435193cf01fa40bc73b41ef89da07bc72d8ae101fa04ac91c432d8742367c577811f16a62aec0488b15164a01bc19688ad13dd0cb627686a30a460cb40f5857b0fda1fbc41387d72285367e6cf8e5f15de1a8c08f8b15211227bc37f8296a11323cc99c8b329b3f397c0c48d9f07193ec649785411221397e08f8abb079a27bc37f919a95df047c0c48b4a823f06242f4811f16b5239627b86d91eae15843718dab10d62fa408884191cae3b6414b913f0442239208fc5e903122d0472f811f0bd2062447a8fb1162e4224593833b0bd206245778375166942260c485e9071a1afc844944513e142262f484f70d361b641e88f570ac2260c371851710d62fa419081110832395c76c822105ad3ec60c485e9023e23d472f85e903123ec44f894a316693ec635085e926722cd272fc5e903122af41e689f10dfe0f3c4c1411f823e17a40c48b5a823f0e340c48e5f1b3e17a408f8fb11cbd367e19d83a11b3e10f40a8905da3ea501a7d8c6a1067617a40c4838d16823ec459388ad20ba27c21c4c38929e1417635085e907a234d44c187ef10960c842bc93ab21813ec65a0806f074205146cf819107aa07ac570411f968214ec593411b823e046c20c91f89cbf17a40c48abd115a397a7d5c06f0742547421e89d491cb06c416d48b991ca0f3c45c4fa5a92a54c422749fd941628b495489fc9d6f01240e24e47826652426eac6fb1b4d2fb634d900325f52f96214844f007e14725d9c4d309ca02c256fcdd51091263620590668bc710ec28085e2926f44145d9492985520b5a375ceb71fce46f47d5415187ca0f9c058412786660dec0a880e906b1044e09381128b9f158487d4567a4a20712293c6fb0c0e13747638c952a05148637586e50cc1133e027946c831311040c4438f8ace391a0c4c38d087e062427094cb04bf15746ab8db68313062412f84cf071e23b45918b0f0a8e4814309917c871f133c0c4825f071e23c4589853f247620c421d826d0d7a35a44c68b30871f09b429d838e899f0624361825f071a2c7c5b088fd165e2d4c2678833101a4814309907f08a20664586845716790e3e84c88310fa64034350935721820f543099171071d0fbe1f78bed0a8e24a21f7c53b126d0e3eaba812b0a4d097e1c7825f073627a408289ec871f06247d8838d0d7a09b41f7852115be0f9c1f283d5071d148694f92c5079a23821f7c8fd258a2cba1c7d0110c26501c21f80b0831306241c6425f8b9e0e340c4826d07de3ec413685cd0c7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e642f186130caa4044503946312ae29fc544825914e1281e4f98a07204a28aa2f1ca010d8600241d783210c12198429086e1037e04242f14d9f834a28043da843b28811ed604487b49ad3113c21d84349a7740048e64cd9a4365582664ccc92021321690d828c93530c8430482dd05b208c4a5241a980420064a2d9441054e06a4058410b849a092c4d4810b06b92b963b885ee827f04fc96f4acd95c615045664937a71e24da567c541159d2b8e57185e915c9107e351841e940328043028971190929ce122926691af235c2a28a7293531a4419b8339135132165008bc78d321814a768952940328042b0800919b2138437d8dd5247a2f9445f94f912a62f1c0d6929d25452b4e09291771c4d28065008ad316a617a45ad4ad3940200243618c8519b2138437d855d15a611942c68db7117e325436e8d3b183e17a43d085651aae32cc331936506020c146a483c32abe55841d786930d0e0d0c1288291003a53ba69dcc1f0bd254e2569ccd9140234ec56981ed213220cc4068b4b169a2c0c9c6845716652b4e36c947d15a534ee5008cc90eb9336614b9539140217a419646358c6a17a45734c858012336440882431402417403783a7150634d404794d1052e4f6466483eb02b23ac47cc8c851dc534d630384d9082e2e0cad24cd9a9a22712664c00921ca17a4aa54c1f962e151447a4c11a746283a5e6c33520792b9eae08fb094032b9c5004bc79c0a1a4c8c59438940328042b089c5024a53a25cec3cf15712dce092925d06b22bbe214841924392a7684281191aa213ec0ab498ba5d2262a541ca9d048608cc5414a0194022b9e27094cb087e097a56cc95315a707b4a644acb8d8611042a883a717b12b1e225828c953b0d5c1af812124392a0e928921d06b128ee21d925094232b1c5658ae325522b9a500c9c5052e002450095b912fe262c9ab844112f5280614b8345079e270c55c8441020a2ad24f0c4410aa1277e52583cf12b9271614b8953ab52428c4a949c3938625e2470c8b1079e23824e1c3cf156526b61e78ab0934f0cd43968d450785268e4ae822914bd260e5d9866283332e0c0cc49758c0a25c6122926728361a44127441f8d4a1a9c541423b8ac2049420f92dd0a2e13ec11d4959848a20424abc0090cc22a7430986a10de1248614b88cf930e0f3c560460b848a182a466c1010a8a1b2433988330b6e1f2c91648b98b5617923a8c60d05ad16d605483268b5f28649938a0a84f327540e2419785260de41464147864a3afa007c245032d0026007944d00110516a058e20801f00241c6800f0bd6051c0a289f0801f00241c6800f028e27d20a2c145001e16bc00441478ea209e42f581450012051c2da85eb162d16d60ac85b513321b2441987cb07a248b495f840b13461fbe30692e6828f051c3a8c2790bd6051400780090ea216bc58b475184f205142f5800f001216bc4cc88f507422c9c29b8d3510964fcc30682410f52062409e94bb16aa0f5470c8b5a8b5f509435e826d096a3ab4832942f15e216ba13cc00f001209e43a887ef0a8a0f441e6892116ad1fbe0078b1a8ea309e40a3c159028a003c00486990b4a09b4a12809520ca12d40a3833b2b5109e600783d104f21d4458d4279801e002447c806f130e183410082790f511d46007814512ce00248038b650fde1834ab487a911f20e84037813d29722d1459583d503dd08d68c785c6828b003c00484410c66051411a8957117217ac46688cf0a8a1d441c689f3147e2804511861708ae2562467c0090882255c45c85eb071a283a466c38d119922e6004800f12ae08d40a284410c660e344f98a11148e233c98685450ea222e44acc58b1fdd255e0a2844112ae17ac47a8b3516b61a8499c8b1692af051400788f912ae151458d4957801e00240a2844107a22d5c47c86a3079a1b244198831101a40344908bd5179a2b4c4aac33b2079248635186c910624034419880d0f96040491686730816089c2e585c70c1a1a444e689c5207a25d211ac009001e110411a82450482255449085eb12ad255600482350482003c22087ef0bd6255211ac009088208d42f589592aa624ac4f98a01147e50a4511495792ae0f3c14b89de92b3002422082350bd6051431a89550c1a172c20588f5162e48b43de883b21322d6a4aac3d1079a0a5c4b84235801e051448995530012255430685cb0816003c0a28441046a1a8c36488330f962c6c9418b3892ab003c3f7892192b20a5c1e789e0922754345db8547122d22e650189f308ae289a3f7c3d1079a0a5c4ba423594762f1c6228c11267a25020a2c14507421afc00487ef048e08d44c9806f183e06444418533087a076c2b747ef874201bc14782691f551dde123823500490436801810c8ea32e0c76446738d9220cc3e587950ce60d3a2d7c5a50d7a1a642f2843f028d16a607794948963171c2e5868f2ad9065e2e387770b4e16a4089418f814e02bc27441478d7a537c75680f52ae9003e0048605001e1e8c270932d135a1bec8f081470d321bec8f784b1215637020a3c3250c0a1ea435e9479087e09b414081470161043608692a2828f051c1ca400f801218149f687a90032003c213900302221462007c00902f6003a0c4c06f07420a4a0bdc3210c0a4b9c2238663096a3362007c009032e18143d48021003206240c78751001e) (q (ReplayFast.packedGroup 6 0x3f4205840d0b6635cc501938b144d040ea048d510852106427d913706b503fe00b800d169d005e46685ed2992039c59f844113fe21fc5a6887d164a14ec92f883310761ee43e587d90fe62c545ed84ed20ce040c07f8d730b46168400b8775259610423f9d4d728122c0c599840b0fe527fe2f689f3143614ec92f883310761f2c3f087d914a628342769067264e102c07e8a2127164b2c4ff4a53a9ae27fc8b78a20919b039c2f68a8f159d1c4e0d882d481cf00340738a2b01ce05c62f585ed1695039e073800d0e2605c45a787538d4e27d458d88cd11f105c600680e70e26248400486a7088205c456586c9106227d45ae8b2b0656167438684f116711c4e07380090bda2b3c59f88f302e211044f78b250e262c521b8cf27135d05c64798b3f0a8e110435386c910761d4c418879910661e5436183af13de2c94195812f06e2420c12983d514a603f49a08171044e01641474a538ac25214779834d14a608fc118947e81cf1a74353800d15ce2b4c4898921047a2f8436c83351b9a03f448c86c910661f2c07384411599039e0738bb727061a525f0c00d15ce2b4c48986a7169e11045608b5d16562c6c802859d09da2ee44194ae78d4e00242f68acf047a222c57386c910661f2c2208bbf1b9a03f45edcb25264e2c525ecd15517b52efe35386c910621e6455d8ae3865e23cc59290e52105222e947930123320cdc214888a959f0a5ca9c4acd963639dc5954acb95b617b4218c43120f11c0630b90c089e71e64097908306e2082c1778a510ee61c042d084f30e192b1e1d3820117b120fe11c838b231e20fa550d2df209e4802544c06f0aba080496f8193150b413ca6c4a7b987217a46224a738d860ebc47c89af1655276646b800913b24b145424a71a5ae27ca516c691066e0ce48c794aa85a30b4473f4a2ba2fe2d3a50cc1532a4a13ec951496197e617a45fd46eb83221bacafe461b855208921adc61b2005091e123835a91af25845d085451249235646b85410a8e2352508c53717f1281e0048a990bd22a820fcc30503f128062a08537143127f65df853717e5278630b8c2e9353109c3f7482990da1d7627c8e208dd7064c07481908c370aa4a4345e3801229ec2f68a7483f312ac31c400d940200340fc836f8ac204941248429083208f480741f994020c840fc800d0c12002436187b506de19ca2d7c2e32a35148e0ef882883f32804006869b03f2148c4a290d9251d0c261848e568a47280436181f90642003430480090f6a33641b7c2312006389c088913706131064a8241f9940200343da85cf03f20aa41188267068208920fcc43b1cad0036500800d03f2136406f83212322198c9f0861a83f3003450084d91ca2105c00480df011a158c1908ded0cc64f84118913703f226a2006ca010a460dbc006860900120c843a3823d0f6a251433182dd14e60c2414a86131546186c36480ad106620a440685af19922d4c2f48f7f188116be95b81b11b99148e1b7800d14020024190823d128a400456344d3a2aa4c9c5f0436f80122804269836f001a1a7430483210e8e08f44a286690cc60b7486c86db06ba03f40db8acb0882184ca1a86c9106633543e5917d09d6360c2868ba489a70034500836f0c120c8411e844b19090dbe500800d047a25146e682a9147507e6010801928ba2bd40fc41bd809606f20fcc021003206a40d3834313960f240ec82cd0381003650080090d861ed409d800d09ca01b4a038d6923e904ee1908609012a0904339400d94021ed43a38321001a198c30981f902760c2631a836f1b1104ee0048aa30d9220c480683090bd204ea184d24516b507e6500800d0f6a1d1c36181f91ad201bc4f041f988820024361856903f20ebc7e341f980de35a209dd24516a500365008747001a04ec18481f909a617a41e68acf15c5134e1e68acc861330442f48a2d0a8228320fcca010e8e04ec00686350d86002430483210ce608c43da80910872515a09dc00d027607e44f785e913e107e629185e9071104ee09d8a010d8600243048321001a19cc11887b50e8e002455184b909a610e4a2e413b94021d1c0068009083e1b0c30483210ce6089c25c813b14021d1c0068009083e1b0c30483210ce612e40fc830909a70f54836875d16910c26304832109a602c415382d90ae21b641e383c3036a19fc37686550bc60c220fcc1a50156002420f86c910661f2c3ca86c3140218241908673044e134c25c87470c7a14840fc81d92292070407e8d3b2b260ca41a7906d0b5d07e60d280090d8606a41e38d3b038607040fc90c68ce7558480082d6801b1104500800d0e8e0242006c441001904ee364906d10661fdc50883cd13fa27ca006ca01064200343a384d3056e18fc09d80b10ae20b7c22584470dd504ee50086c3001218241908cd909a61d1c190844b001202ac3618673052210ec1d7913713aa042409d92de8ce715a42f1c2771f8d00362698a010bc6110400645e38642002436180b10c6209ac15391712ac210ec1e481a7226d00360048a01286a1ed419081a51b3e0f540ec85e3044e255cac98295059a00340e080fd0a42184c3649011106620345038673163d255e21d94388bc7367c50081d907aa069436c83210c120b5c1dd844b14020c8430482d7052a1b0c004956104a650d414986c9106620c43e5880d201a) (ReplayFast.packedGroup 6 0x222c2a840838dfe50d404a80ff001a1b1441887d301062cfc59288f314be0976a478b328107173411e86ff024e222c00694350d8a20cc40687f71062020c12e91bf22ce350c2ce822b00762acc52b88eb10e213d212ecabf11ee298c12e8b608107003437f94350d8a20cc3fb823d068a2ca45879167277e2bf43ee8209010508ae2ce8330824f08f46e683351232039c51d40ff801a03fc0938131072a08ac30543958d7a0ccc136839b213e0e441ca810f26f5182ea1a86c510661f2c2f195390b4a0914a55840b22f6182c1e78ab320ce2ad2305c97920ce25ea2f1d4350d8a20c441989df14664fec2ce840b044e4c042f183cf15660cc455a45e392f225ec9828968866313b497b8734826326141e78abe824f08ac09380ff001a0cc4098860b073e50d458a8b2511e6297c362812f10621f4c953413186620cd407f91771aa6049409887ff09a7069c9dd4331824e0cd407f800d29f207b426994350d8a20cc3e587e10bc6169412294ab1b9a102c07e93030661178e19a8b03162a2f6c07e8dcd0ffe0654a378b3289a70034a1a8b4d16322ca436285a5106652ac3e5898c824f0cd435e826d07364b0c1ca83e7024d03fe3a380fe84571b0ca7c848c81ff03fc37f823d012a0adc1a285cd29f2236c269887d0fba1fcc00f81530455134ea1a800d0d8a20c480685e30266134c30dcb1b27422c22269c61b2742134a30dcb1f0c36295a2f1c00d286a1b144188799120e178c9d08aeb15c62a5a099c133169d178e5e885e314f1241e5c7890716ee2b2412e8a6c8c5723dc29f8b2889a72c3430d8a5481ff1a7436c8727047a1bfc07f8dcd01fa0cd404a891901ce4944269850d8c1e023431544d3801a50d436388db10661f2c19a89150a1a246c26992f917b1246e5b68911173629d41118ba88a1b50d436388330f960cd49e9891b1a9a1434484915106ea2eb248dd4350d8e20c43e988330f96134c48d8a7f174a2dec5d8491590661f2c006891512ee134c97c93a116ed25de5e88b9f06ea2eaa4abc375166d18ae20b862a924b0c2c9234915986a2fc41ba8c0a91b3564c9eb48cd8886487243ec23d1c660cdc3eed3791bda0c6415a408388e60adc0468eef00663844041422ba86a0fac00688db0456102c3ee483f809a10d2115cf971fba3df47f4820b05de00ec115929114a11fce11e91b704f611623eec3eb001a3d2c7cb8fdd06d2439451991a68f7326b44bb477798062c7a3a9d30115de354a22fc3330d7a0e6c13683950d3a052c22f93ba8d93512c40845e38bc6245227ac32f177213ce27a84f28c93165c2a8461b8d4e1b1441c8711106620349fd859d25ea185c813955707b619222f1cad1173e0f6c74145a39632353458f435ba4162c3a09fcb290a6e2c62099d0e52a75044e21484190226400c95140179f5e3ea2006c017001a00243618133027e4bb49148241047255a404a8e2d0fde18343478691084e463c3398c431636069c77c83c905960d6c037810919fe4c6c147435ba5da0adc36183af11f20a3c2a2844d1eea3f0c7de8ee50066567a09fc133002e00242f5835b1b8a168c2d082392ad21fbc2cc840b231e04242f18201027e2a222f1c5e31682298458b8b350d4e0cac2a084ef22f1178e5078a2f13ae51cc51145a3812a254c4e2855d0402110454481090f521b8c8c1859109a2503c2b9435b8bd604cc00b800d00121b0c1d7835b0b42090411c87ef0c1a19cc18c827308920a3a2d0d3f313e10d6e04a824712a6255c04a85a128f610ec1ad45a1812a169420d835b0b424fdc0d3918e8b43099c145828f044a0bd4036832686b751543bb4133802e0034004823b12b20914516835d01fa04cc127810f0fba2c6c2058a432606151447c4133802e0914516835d01fa256411d85eb049e043c3ee840b0266307c2f5800915461b2441987cb0a222c5a099c017145a09141ae810f049e1f748c7840b1aca20fc07e8959047600242208267044a04cca1a88db0d9220cc3e5851106632c3c58f8375162104cea0092da82074a141e14017826600345158009001a04cc521835b25da48a400b8103163611042d08b2b14ca14dc36488330f961f841984017801a04cc1ad801711f211042d18b1b0b421d4c4ec45a38012299450c8a728b4300340998b4e86b7005c5638009002e53e400681330882290c46b8b4f06b607b411e8dcd0d9203f441987cb0a1a4c9c58d450d948624945d090a917b90d6e004800d02662d3c5218a6515822d7447c8b1b16560cbc2ce900b09da493a0b8d3af22a104ce2f585ed169605c409985ed002e0024a648441164a1a941ad810304022c5429b86c910661f2c99380fd15410d6e00485ed0266297c59280170d8623cc1d7835b162a4b244f7435b943226ba0b8c5ed23a204ce2f585ed169617b400b800d001204cc547823d29f211040b88dcd01fa0d6c46c85e318922a021adc5ed0f421a9c36488330f962f6a0b8c5ed0012297c2f687a100122efa099c5ed001254e419a8e310882297c2f6801729f21e8435386c9164a20c43e988f3162a04bc95340ff847a373419a8559026646641ad85150b56106408980e784ce186a00bc0170012003453280090bda297c00bc00d002e28ac0b8801781ce005c07f800d12421a9c547922902062d1458d85410d9220cc3e587e108820cc6198850d0a16))) (q (ReplayFast.packedGroup 6 0x41fc698898b0c42123a1ecc25d15b10d8e225866284bb084412e83d901fe2d2c00686a70d8a20c480688390f562d4c3108cfb22520d8c9b3928a87b3003435386c510661f2c47989ef02020d9e8aa8b3284bb097407f8211001a08f4353830f04af095c362430f8b3a1a9c36293a1106620e43fb880d0f5646fc205873516121894582425d801a084435386c510661fdc8b38227237e102c40687cb2742167439a89e511d204048aa8afe842308141088b1503da270a108c00d0a0e03fc102821084af20e411e8321128a182480092cf05160a34309844b1141084611e86a7162a2c5c2ce86c5106620e43fb880d0f561c448df825708161cd457d825d0bfa2c6a102c507184e003a041c4392439015e3618b17040a0cc458d400f80ae298c02b8b29061e0d9c0068083083e015c36288330f96003c1088b1886cf003c02b830f0106107c1b38b19001a1b144198b5516522d342cd84ed177207b455f4367801e015c1878083047a003420f86c510661f2c20f8b1916aa2ca45a6859b09da2ee455f8dcd01fa455459b430f801a015c365883313e6003c43e425ba7f616745198255844e093e2058734845b18342794211848a28b492b835c81bb2ecc33440a38c0a15b202bd435001a1b1441987cb001e015c52b88d314b2028c07f92bf13a1028e02b8a59001e295c2769435001a1b1441c87110f5629842cf928b045a299406e86151c92490c10885d7018e028c12d422d801a015c52c800f14ae13b4530928b065250d43628507045a297c1228605049e499a116c831045620ca02bc60b00ad05c60aa904f2a4a54ca02bd435001a1b1441c87ab061e015c5938b2b0b3e189202bc50706ce0c3ca1a800d0d8a20cc3e5800f00ae09141168b1702e223d2116c245125650d436288390e2220cc40687cb0b3e08b447588f911d217f4833422d848a16c41a294350d8a20e438887ab10661f2c12a822d1ef909561228b1b02e328b40b84057801a1b144198057162e2d2c276859d14664efc5dc840b160a2af426b8e51073d015e00686c510721c443d588330b3e178c22c80dd0c2a392492185d7018e095402b8b1509da2ee412dc2bb04b5015e36288390f56167c30a85d700ae1c449218e49018e037431188310f324fec10290bf07b23a0a22cc00d0d8a20cc58d8b4f09da28cc9df8bb908162c2456084d71ca207b21b3c30f286a003436288390e22141c1b38b2716462cac06e86151c920a5415d87c5061625ec57e823d08b10d9e0078507068a0c3ca1a800d0d8a20e438887ab10661f2c1b385b1048a3df4339822d162e17ec5a0422d8b3e095c06e86151c92490c1068869018e0c3492a822c8ce7091458d8b450bf739dc51693ae86cf50d400686c506ce17ec30a86331ff5189630a85d48bf700344188833163608ac5a745e38b3e003447588f911e613b431245d9918613d61e888b0861f00343618fc9075e25d418744f38ada10ac933436f87160932187c6c3001a003c7e483af286a1b1441987cb0fee0d9c187840b237e23cc59292c716290d9e4188833162e2d2c1158b26861f1b0c0068fe91f920ebca1a86c510721eac12b825d061e2c940f685e2861f00343618fc9075e3fa4a1a86c510721eac12b825d0b3e003ca9685d90baa3fb42fd8fa314463d2c097836711d613b4945425d868a18fc15b823d064225147be8fad200200ec1878f970f1209543b6400f84ba109c3f7800d0c16003a12ec25d0c16107c00686c510661fdc5308a6314be43dc8df840b24fe1b1441987f714be459c11391bf10721c4440686c313a2268c2058a610e6a29542fe8a6506631824190867284bb182c006825d084e08ec41487ef13890976305800d09ea294c12e82970662294c006860b09ea271412ec561083e1b1441987f710621b0c438836f075e29cc12e840b237e26bc479425d8d8a20c43e984f311e6097459f44f38ac21b144188833101a1fdc8b3859d237e350c01d84f31102508c9d34881918604bc7a144f393e223d444084f294e72c9c59289e90b3e46fc4d293a694a713d45298a6d852e04c2529cb2911ee1584361836f10e20ebc4d74a51881649fa27ac00d0d8653e427a400f9052003c4e24829884e20a425882851f9118965dc82048c47167c31185d484af167c31282569487400c15491fe945f25ec1e889e894570374a0b8e489447054c0aa801f01560aba48dc0b51235286e36c8f56941f15048ba4a0d8ac6514a08ec6a50239280e33f90d88b5b02d454545a98a2616a2137c5ad04dd27fe2ae939493b3036464f49d780e63b724d6c38721c51c1624f870493231b64984498d805244ba4bbc2e71fe9246e01a8c988e7705ac39d491585c649a2483c0c32bd106e606581b8829303640a4487d963223dca908b2890e35494a42481187a225723f9c1ed12a51cd69bc89911361182e07f8507801a1b0c27ac3af1f9113ce19584f31ae50e5637d940281ff003407f8395151e13d40988959115a38c408b88112a72277c3498329044e090c2ce86a71aa2459c4e187f50e1a141c28292f11e310e5607f800d072a13d40988959115a2044a9c89df044e1a9c9fd44f5a78203fa1caca8f01fd0cc6a22812522ee277c28c86a7081628cca9c824522f503fe2208083801a020c07f8131072a182c56988da81ff020c07f8296810703fc361823d0106) (q (ReplayFast.packedGroup 6 0x24a2082d219022608dc96040e7820a003c353800d0d8e20cc41887950f96203480680e704b21574100822b01fa045408b8109264e35944f483d1079a4d044bd8ab5044e18342e4924b08362cbc12b8b2684b304cc2ae82010456045c084824d1c2904ce2ae82011aa204640e281bf2886413c219842d0316400c11c94c281cf04142ae800f0402003435386c710661fdc3f0813301ce08ac35386c7106620343e587f701fa045c5ed93270b3a46fc8b3840d15fa095451740e7801a003c08286a70d8e20cc3fb87e102662c5435386c710661fdc8b3855d0402039c115c1bf209e4b7a073c227022a045c08489e71c2a0f3407341338aba08046a8811909d606fca218195081646fc2a98b32820b04cc12c8091020a2c4c59184ed001a1a9c36288330f96419c993840b01fa08ac1258507852e0e2e5ce897e845700344f689c506561834945919f168104160998105001a1a9c12c80910d8a20ec3ec800f04560e2c4ac89c487174cfc2be8e3e820b04cc12c810504b72564007424b84960e2c6e88691066e463c1304105801a1a9c04886c510661f2c4e2860d04b604144f4832b20e2142c945840b233e2c9a082c60d0d4e1b1441987cb20ce13b4205919f020a0cac283928b1609141e306919f0d4e1b1441d87d9065635cc9458599246a4b2c5ab425b90661f84ad3422b822e042412689c482670964099800d0d4e02443628833101a1fdc5898b23167e4e84276859d237e459c5808bb90816089c55c873503d904ce35382590266003404886c5106220cc12d8297138a2b3c4e1822b156a0f3c4bd425b8d8a20cc406825b011a183c58a8b2509da4d2a099c00d04b202440078133068a084458a81051649084635386c510661fdc3644133801a1a9c36288330fc204cc35386c510661f2c3fb859d22ce08441a68d730a0e0d6a073c0570876039a283c6c510661f2c9d0932715f9039e0128057156616aca1c80e684b31a9c007800d04b24c821ecd2e304b3502420587f70fc246fca6b8dc502672c0c592916f1665003e09988f70266003c2a28b1904b2158427b8515081604cc22092d116aa475c5a64259801e14fc594813384b204cc4694259801e151429f8133001a296452b844128562a8c205842727a6297a099c25911fa04cc458800d234220cc418880d201a23841e888c3066a40f407f88f484b3003c2a2825902662c7c4e186a7001a1b1c418900d1066203470a8335207a03fc58b42598266096445883d115a6230a12cc259001e151c29f813307b21564968897b07a22b4c4f443d98ac2178a12cc00f0a8e14fc099800d04b22b4c35386c710661fdc51783d9225909665918c27184504ce099800d04b22b4c47588fd0d4e4684419880d0a0e0dbc47945078b3a4f4c811840d0816089c39a88e884b31b0c007813315a612342a285471626157412c836f16290966353800d0d8e2c7c12c8ab322d2110488442598d3a0e542d18b1a826704cc461832b0d4e003412c88eb11de23f427791a1251620cc47a88270b3a025447942598266230c19586a7001e003412c89a90a0e23ca12cc56111e214ec47692d128564fc44794133801e151412c93491352096420f86a7001a17ec2fe86c70a0e20c48068132883f0cac20f45fd8f3e1a6c393933307d652b401b45fb84b2003c2a395868bc74b445914259801e151c2a2800d04b22c4c3a38b1b20422c7a12cc00f0a8e14fc4d486a7001a178c12c832b13de27a4a8f93d284b31b1c2838b25225a09645a945078d8e20cc2ce93d3104e102c28345e3967e2c8c9f8942a8baf0aa4a2d456d8d8a20cc3fb91bf0816459c113859d101a186c39a89868a0f13ac71044f3824604446b2448f9ca23c0406f425990624034419880d088210642148b4b04af50e481e421193d2279412c89e6840b193c6f6400f801e298c102850701fe003c0068739106240341088a64840b003c283820504ae277c283820504ae003c0f691dd14bd095e37d855d0d3a08f43938395064218246f683eb26690816007845904ae0814007850701fe003411e836f14ca29843518d41091e0a549bc4257801e1164007850701fe00341b78aa304ae297a247ca5d14ae297c6ec8a5488b30a5c4ef43d9881646fca64422d90222742108d42d14d1003e007821116ba003435386c51062403411693a901fe2d549898b60845b003c1088b5d0d4e141c116836f169908b607f8b55047a003436288330fee4904205927f16324e845838ded124a3942007c22d0422003c4ba8b4d03da04c2116c00f04224ea2007c00f08820844361822d169a0c8400686a70d8a20cc3fb8b550b360f6411e8ded160e4efc2dc8a5116310f663618be70661097657d84571621084612e82110a0e03fc122823b06de003435386c510624034419880d0f9611641ec83351b9a03f48aa8b35207a2cf222ccb1f12f22c6c58b9027057635021ecc8cf065a3504724898b057654244b4425d842218144b886c304222f1c116c241012a08b4198421184ba08441ec8981169e2b6407f8b4b1a820aec724441f865e27721ecc25d03da084400687f301fe1674353832d119e1b1441c87ab0c49084612e86a7001a0f6407f82110d8a20cc418880d201a2d2c5a98bcd2a710846108825d07b207b407f86a7001a1b149d088330fee20348df840b0f72181c26c95a508a2) (ReplayFast.packedGroup 6 0x396c62645dd8bce252a2e4c94b126a249c4a788cb023a48422dacaab025e30022d5d5b30afb346c7db456d815e16d225fc0ab014a0c9a22ccc1d1cb62fd2219ca7b0bd617b4617442d8c2a2782211d10d1295107e2068bd2877317741dc43df93760f3c57643dd89de1c321eccf0302ce058477d43b9a60e2e9c012434fa9e63a72198ca9b17ea088c60742c99f1a059479c42999ed63ae40b08f4a84bb0b341e4425b816e43a212cc2c928e9095e0158029000507de05e81f684ab12a42c84017802e3fec7d686451fe5092e5d1812f14f9084614c899a840b179c2cd84ae828b109c0a2413b95e63784574410b8ab2388437d84e1266622fc94e40e797ee14fc49f4057a0b616ac97d400f80ae298c09d8057045a042c073800f09ae4cfa007c10b012a015c007800d15461b1c419880d040a50da007c00f29a2039a102ca5508ae296a09dc25b0217003400780570216297c102859d26fe408a085c00d00ae042c09d8a5f045a178c102c6a114d104ee1168a5f0276295453486a1066104ee09d8833286a1b1a09dca5f0fee29544688a568217003c073908504ad039e0738057001e2a3c22c40e7821610cc073410b8216015c102813a8217042c073413b81ce015c00686cb106620343fb8a5f138a167412a91be8267089c39a40e78266096c07341338266015c09d820594ba150452b413b80ae29740068057138a039c365883b0fb21b0c52a92cb02762992099c42d01cf015c007800d14aa297c52e8a0f14ae421452c94350a760f6202bc13304b6015c5a680e7040a0e7c02b80e70261081602b813301ce003c2e48a6c8267015c07393a8822f1fdc3e585b90cde143a073c0570d4e003c00680e716ba04cc8428b19022e080410885fb1c7e27cc07e86c7065620cc41c87950f961c441a78b37044e13bc98e82048423015c5b080e716ba1a9c00682110d8e20c4806809526262d52108c057001e04cc8428b19160e2d34547840d00ae1a9c00689f30d8e20cc3fb8139a79653f208bc057001a039c5ae800f0266421458c8b430a821a9c362883b0fb24b2c583860f022d04ce02b86a7001e00345948139168608040998e3f01fa04643639261163104ce02b8b2902722d0c007800d042204cc58c8b6104b24be2108c057160e2ca409c8b430d4e003c0068b4d04ae2c6429b93a08273015c0738b5d0d4e003429d86c510761f649658b070c1e02347628b190217535c00740e7801e534402b800f01ce421458c86090d4e00345a185410d8a042c5838117811a35742778b3682171a9c02b86c3001a003c073908516322d0c2a093a1169a042c09d40e780ae003c59494d10c12015c353800f001a2d0c29d86c501ce2c1c04681171d8a2c6208bc6a7001a14ec362883b0fb2046471f81eb0af5039e02b800d1686221c442800f02b22d84353853b0d8a20ec3ec8831201a465486093d50af60f7c1ee9529097e43aa02bc0e7001e256402b40e780ae003c08b80e727820e9ca7240e781ce003c02b86a7001a1b1c41987f70d922b3a073c00f151e015e02b81390ad9015e073821100ae04e400683b90d4e1b1c12e86a70d8e20c41258a2b083e4c8c5ad424ba646092a12ecb1b083e2c7a02bc2110272003402b808d0d4e1b1c12e8b4f083e2d4a12ed3d3081647da02bc00f01ce084400686a70d8e20cc40687f700ae09741c5c59d27a6095612a916684bb183c59f934d1665015e8428057162904e609c8211001e15f44e241398272003c21182108273039c108800f001a1a9c842857d0c0e1b1c4198139167e2ccc9a68b1482731fdc09c91be8423003c108825d07161726100855d022e341c0df94c3031641a46e68047011e029c57a898e871709741c5856d8d4e00349d992ed083e1b1a1c5c21129a2003a12ec00f151e0844073800f001a09741c5441f90624034a40425d8d4e534404a86c7106209748068b0d29022c2212ed4d1106620c4406900d04ba107ca40824b93ea2ce41258b56883f2cf45b2919316b50e2e00782110bfa0adc353800d07162c0c4f28afb161a1b1c9e9859d065620cc4188827201a1414a68942d0ad90e2e108800f0bfa039c00686a729a20cc45a99021169d0cc687c88d100ad0c3e1f5803684230c3c10880e7001e0a5c84289c30a820e2a187c00f151e084400780e7210a1a9c00683310d8e0254418825d0a8227b420f8b4084bb20cc406908504ba0c3a198c6a72b7e1b1c2ce88330fee015c2a0839d1601015e2ce9023044e110402b424b8b3e13bc9d34211801e08444ac89c50422003c19881170495107e2cf93a709de2cc2198c6a7001a1b14419880d10620844073800f0662172420f861b09de1c342cf809511c9188e1e68ab08c374d144f545c981ce08442e4800e8c17356cab980b08b931fbc215841b0472515a198d08504ba0254187cb17271a2c7a108c00f061e08442e4830f938a039c00685fd061e2cfc58a8b03166634dc5a9430f8d4e1b0c9fd82270882015c198830e80af279c1e680568bfb003c84280e68bf708049f345e38b3a408c11393d308161b1c419880d0e6908460068211159d1726547800e8b472dac29d8b688afb0804a8144339c5a2712211c42309b23622216cdc5001d0d6e5008a090a76282a12cc0fd1511095e08c8a88846f41c41ad422b8b3a16e44d2870c8227008c19091370c12)))) (q (q (ReplayFast.packedGroup 6 0x6c49f285510ad23d247aa90bb01360f4a111c127066a1a741ed829729da1bec11186310c5e194432988d923ce351414682af20ea506403690628447049c14b86fb09c2501c21f94cb0162503c8f341e381560abcac9412781060ea40078b63024e020c1d481e306de088a11dc2a90495078e0418335024e091400783a916be2d9c30b81e316b2167c11d8b1d12562c2c15f83d5078a065480e8b3a857f4f6c152c4571675078e0938245012a105a093c0830752003c5b18127001e020c1d48d1b03c60facad9863307522d645a885e71fc5088e007824283c7003c04183a916c6020c1d4812703c6092c14a800f1a36088c2198c4b188e30ec557859f1efe1ac440787e90ba9088e04183a9024e003c68d8222849708f46e6833511b20f2418c871284470ec40078b5f16b22d442f39313109221343fb880d0e2246cca289243251a192a0f1c00f16c6124c0078b5916be0afc4c44153a77a38140f183c4824f020c1d4800f16ce049c1b3815304460cdc19c8a030aba10ec21f8025011246041ca85668447020c1d4812706ce08f41ae891902a6092c2ae83a71116003cad98441087610fc9288267044a0a541528d570445092e26b933682a7020c1d4812706ce08f41d3888b001e56cc1f584410d3a1bf42a88e3b1fba3ddc6f485c902a6549412583311e89054e0078083074e0ea41ae8f150672054c7a2834f02ba056c75a8f6500da0a1c520952f09d2537c00b424b950e154400795b307d603f4a9285e31e8a092c22c85b70a22299c3e4812f201a38645ff4127824e0d9a111c3d9150e0b0c2448feb0c2e2aac6008c19172222f41114489954e2f3c5ff84db18290f6649e8bc115362fd426d8c0e86cf003c04183a906ce12241f595b308820ea41d385cd06aa0a14140827727b22b4c24683d88913020c1b383510ffe10ec269436781060ea400784172b660fac1d38ad306ce099c13d906f14760d7419c844102a61234244436781060e9c1d48ad3001e105cad983eb0926164c1ae810f0882054c2d5828d06ce12ba2d5c35d123250041128a3a8b2745c42ca843b0d924874033828c895f193c7ee8f451f4e11347eb834e89134af42448f448927003c5a84417866a373414b8e0d07b6105c0368dcd12320cd421d843f089649442c7941920c5105e19a8dcd1c1a11041468359097e163c21f8572880b10140b681631d2d101675181651e550f6e135906f11b10f667ca8f151f4e3ad47cd802b2532456a1ebc8d711790f3e9de81be872b07ec72c435f896e15ca1acc0db199a520c19343539cb20a321a7c5b512950b0e4a482c31fd624f2198cc05129e04bc55742c39292252c30b894e85670f641a78e9084870acc4c441aba412317a051ca5507b62ac2041c69d014615741988083072a248c6db408381461a74198800f0df60fac04181ab0f7e1a0436895b30e3a0a0c42041ab810608f4051855d04860b0c1e781ab06b251c46838339293506ae198808304860b0c20080a30dae1b0434e800f2b6608cc1f5810f06a606ac14187a30dba55220d5c71d2a9104860d5933a8107028c34e833106be0d5c087868d0e4e37043df80831506138437d855d024207ec21b85730b1904862ae859326ea176c8d2408386ae0d7c09080828663028c34e82c307ae1b6419a872d279e2a0c71986d708021b048f8882b0ffe06c424983d7066a38cc39682c31c6e091405186d7001e23ec68d86330802522c7e68b81091a07b41988c32880310e454143df9f923d8c0b18f4287af0b0c05183eb001e18cc36b85aa879f0b4404794c30bf50d9e15988448357023c05281aa858710ec54142b3879e2b0a051c0a3066a38cc14b4211815e4d6a098c3671629028e5418401014608f41908945236e0a2a051c4010146209409840a38836028a098c3d70802008c15984050876003ca038211082e2bcc09883eb1f423ba4161898884230f5c200800f16e6101401182b3087634d41f583df02623f4c7d085fd04211016200800f104a56ca098c32d0262188456289ce88030f5c2008023095e10ec20283eb0caa3eda108cbcf04222b522bec673261e2f12202c401001e56cca8a8023095e10ec20244af847a1f72202d0e52a9656e449082bf026110061f583f9080a52ac21d8439095e100411e876d0af910061fc8405295654e41f5840507f252ac011843b08720f5c20084af056616ca2fec40d0f7112be007925d2b661ddc35386c50bfa552c92e90e5095e179c49046c58a724bcc03286871c6d12beaa586a70d5e1ddc27690e5095e03f41af8359044e0ca47374655919e04c430a832c8bfb1b1471945b38bfa16cc46745fd9f3e04c22fdc0a71db512be87287772a96166c25785e7119d12be25787b88b67179c19643d787d6100401b83d70ac62a0c1fc87950c0e492432a849087af2a0c20083f924ba1e54412802307ae2514007840507f20fac01b869d2b6610e421d94ab0d820f7c20185690bf63f844e183291fa221242d993cd081a17f44134795887618ca200c40115051db61ab86870da91ce605380a90c751b2617d83268d8b1a1c97946a7965e29641ed8ab48927135c249467397aa4bf45e8466f97a6185c5eb464f9eee3f3c2db8fdc8c4b4e945e945fda7d22e2c3588a6e8bf715a47ce8af9150e1bca2bec00f0c6615f2219c4332309178e5e98c251802) (q (ReplayFast.packedGroup 6 0x182215c40d0a1d092e004824a88031a4c710426186d2098208ec51f023904de09b8e0883df1aac0f743d3810655821cac08313e90d760418a4e85df4634918426987ee1c12130c2ef1da109368df92331881068e2ce91da82731fdc09c413da83215c2087c021021e1dfa09cc40d027103ee20685c080d3138c0344097812e025407d413b840204ec68340fb801e025ca3c947b04da50942ca84490d920a3204bc35d012e109c130409786ba1fbc12680fb012e0d743068269001e1b0c20d842b238e1ea4ab382390d1e1a248e4813d0aa20e5448e86fd034641840dd8d6e849b0d743f7835d001e03ec134824d003e0f6c1f38091072b1afc0a584ff296103ee1ae87ef06ba1b0c13480970dfa03ec00686cb10661f2c306800f081610acab38239080235948e481b5037644e424940fb86ba1fbc1ae8097001e0cec006840b049a007c0d383db07920f5414a95670d1e16641ca80fd01f60dec7e4409786ba1834134800f0d86506ca3b945f049a1a3c3488683012e0f4c224832119090f4e1ed81a707ce4a842a8814b2961025e134835d28be51dc306800f07a60c847b98c852656025c1808bc287a70034a3b83db07ce0f945d983210cc645cc7fc435d84d20a8a09ec3a1021204f422a81af03190a8e04189c484d30d7400786c3054609a41e98459091a1fbc306842b2ace08e4347891d1dea15942248e591909116613483d305461b0c007848d0fde183434c855d23aa10ac126801f034e13fc1ed891d087a05442c3899e87a70f4c151800f04d2264c2448083001a26643638831201a48a422c904884d3020c134895288b32544989942d142215f2134c3d30546003c041800d0d86117c22c848d06761a6435f85c70d1e44f477a81a71aca019c2278a9106b209a4146445f85461b0c22f848d0856003c19d86990d7e12bc3478d65034e44f2257c00f0d7e117c215841b06761b642ae80830d3226448049495292606943d482650dc6089415583bf047a47b480f839888bf003c041800d08b3264c4cc86c7067611649d942a385461fbc15183d3001a1b2c41987cb001e102c22f8493810618cc0068ffb1efa15f4941851120ce0d3450b445f885618342ae85752ace08e42008f7d0d1e359448e814b0b0e3d2c2248f6b294e3ae2151c3d9001e020c006845f0fde003c006808308be0adc2d8824d003e0f6c1f383e5202a112475c8fc91efa3fcc1bc82a31f2d12262ae8201049a0cec0d38109027a405c07d447f822a3ada22fc33b27661b2c22cc831201a20cc40693a9207a168212ac2550b2d107e34784f30a31025e8db95670472453404b44178ae2501425b866488031a642e286890dd90f6e215841b28b90f66041895284c3158413084f324e90f4e30286991b821a24a0d43a988fe204a1d3c1e101610e6e4318d5b0cc50e5636588330f962034288857d0bfe404c5e8438d8dda071410086fc85a302949e14121810a4cc2023c2d12676011c09043678d2a089480141e383c650fa1a7c6050f450a9658582a516bd0b464649470840b1acc10242c3808e0b42122c6090c15090e22b919c847b40542cb4127824e2dfa119d36f1781081641b948e83c7078c2a3853b1169078e45b853f1341049e29a8b788107020c1ca86d9066a049c1cd86bd04da4e7c84f955301d2117c456937c82a7158c8b240ffa67608f4a49408381fe4cbc07f83a902a60cd442e808282a703fc1d481270dfe4e641b386330caa15a47e540ff8486049c1c686ff02a603fc1cf8b50836747c424c415382a60e5419a8e330366020e0418367052d06ce0a98395066a2a0c36c869d010606cc35f84028367054c04180ff072a0cd4719872d048a4f3c08780fd046638c4a4586d90d3a248c3ff829703c60b0c0d9834f040a0f9427394670df619221cac1530106090c35c92f28487054c04186ff04850dbe2598ebc86cf1ae437c86d286c73bd480a435d884e12c21abc41f17210d3e5e08b8517ea24f46198c2d181e115c8a8859f0f9e1f243d887df0c064f14a374339a41e3a6219bc40d211d08161028b628663006c139432d9782150c60e420596a212345ac8b0b040a2c72121c24301ff03fc37f81268263009444180e90a6503fe07f838d001d03fe07f812702620ccc0a992ef021e10e498a4131824e054ca888131024e1b0c19683311286236a198c8ad0aa10cb6093800902a63f22098c12702a654440a98131065a100446d432f965e14dc58f432d915a049a161c3330e5a08cc0f189a704d22082098c12702a6544407f812725de03f4161800903da0cb441987cb02610cb68d591d3185d0b0e093833302a60d5c1138009263e1fdc467953923660cb215fcb1b0a6e2caa125ca990bd62a5211ec0490241054e1cd812781060ea40a9800f04860dbc093423b801e56ca093c153024e020c1d4800f048625148db8295047a2d7c1d388fb2b662d445338b6715861ab41978feb0e1e184c3108b2d0f6a2d6446686bb06ba043c45c4223ab622d220a9c22302a6049c4a29001047a182419082dd1b9a0cd40d88e05078a02b49b283630519088e09382970df6157434e94ed02a60cd411188630ca212dc2c64223824e0a5c2ae86fb09c2198c2c688bf096632ca0a9c083074e0cd40a986d90762049c1d4869d068a088c15b823d06421ed4304872704764a3c6e682dd1232) (ReplayFast.packedGroup 6 0x433c76b8361212a3d42066c51f000a02a405280a71a463b7c6408719223e033479c8ed71ea20ef48d140cd800a0e1c57a40698152029c7c280cd1dbe01a47ad80d1224a3e0c172852f03a6096a297ceaf005201c40598dfc80d33e147c6852b1d5e034c7c182e5039a033476f80d51f1615dc034816304b714c479c406980e2096c43c806910a114ae0e680cd1dbe03547c580291f1a15dc17681f78e3e1d9430f40cd81aa3e2c06480cb1d5e3d6c0e691071f19001606a8f8b1f1e210476f81f71f0e1b040028db11b66128424f8f931f1214ac297848723d100164208edf1f1a1cbc75780cb1eb605b406a8f8b0aee03347c18005105e422a002c0050d82147c4208edf01963d6c3978eaf1f1a3e3c05985311e72072c3a646c183ee3e1c7c6872f1d5e210476f80cb1eb605b406a8f8b019a3e0c7c783f9195617347c8864700c61c843858771100e17cc7c2800915e907de7c6872f1d5e210476f80cb1eb605b406a8f8b0aee03347c186c10e3e1c8c3b287790fe6027c0fb48418e5e3abc7c68f8f014a21040ac82c902d63c1c2989324908321740548f8f014e21047ad91251f061cbc757914b056e0b1c15e8f711a8a3e02434c49f1f1121767c780d51f1611cc23b847b1f1251a47c348418e5e3abc0148f8d1f1e03547c582ed0e3645644208f87105211cc23b882090831cbc7578f8d00520bb438d9159106f03546288f8a8e5f032476f80d51f1611247c3847b1f1a03447ad857701a63e0c0598c510e5e1de4264882f8c8e3e42414c0b300f92086a348f888caf128432b481197063e22405c4491d5d1fce06a87f31f1520262c58f888fe71e047c840db82da3e3206acf8d0166036c06a80cf1dbe03647ad8eaf00520bb43f9871b22b23e0c05385ad00f63e0415b8d448fe71c6c8ac8f83076a3dc23f7ccf519e61bb2174c59d011a26cc25c82e88fd3090404b469f8bca12d496a4397a38e0e5a12ec6d9265242c2124c561024a0922087c69f066a069ca06825d021d1f76154839e8f9f0cec8b147c58dca1b8c042957b2b8d1efea3586ec89970a9c16c408b8c1e132c045848e8f57132c06f479d8d621aa45574799810627ca2bfc03d05a615fa131c36f278d08d63ce823504c51d46873907309ae0dba131c08313e2020c129c9ef0bce27d211ac25307464004041827b04ee08d43a88952846b400410e8c430d220d0c11a425381061e7412987990b450876131821d11b11e7613b879d04f60e8c3f590012a4e1eaa3dcc6f70c0a37723d5c0830f5613844e247ab8e12198a3cec08304a627da3ccc79904a609ec13b8083273a176c30687ef05ae0f6c1bc90008f33020c11c939c8b47168c51b47958742003a129c08313f20034350808304a61b1c41c87ab0efe33ec4f9477f810627c23b6c6c300120eba3b1c07518f91c2686180232c011b4e05e91d92449195e32084c28a271d8c89a8ed70a3e15a21c1c0e10705133e0919002890713c465e436d8d5a0db43ce909288bb00349724409801a508214dc45d09f61a4c347868b0d0a1a6c85e8a410ac241f432a87310dc63a840e181a5040e32440538639052e40a414d82dc87971b4c46a8a7d0a862a4a158d4390795049e0938b6e81ef1a5410c80f72a0109c681684830811097e1719262838b20ac76c4113838a07040759530808f003400786bd008d03fe2b08e27288613ec07f40578db2015a023c00f0ac209b42e785e5008e14542e78083001e1a2c27c810b02262fb43da89c48227042c27d86130106271408989512091066614b82b0808f003c13681990b9e179425a827107f2133c34584fb0a2610a42248e5704be158434d8657051a08c414b8046899f003c13685cf0ac21a6c3b68043099e1c2432b476d87f24bec22487088e3b3b2c28c40418eda1c4c020804f2a261c723b6c6990c0a1c74a1e93d88e5b058c0b28ea88e3b0a5c9ec4713842a020c128447d8b3a406c60387e30fca1f9c3d385b90c8211f2387c67f07911c1629a84ed10151bfe114808313b51b4e46a88dc8da3354434286d48d93127c23a88088d8b031c189921f056e11cca6146c1805e01744e380bd1eb918ee520873925fe18ea35dce8f1de21aec75381691d251aee7788e871d11101620292968d13347c745816b02be3a5a327c1c50c9e070a339d44f0789195628c851d0d0a1b9483e46539dfe3a940ae8f2c8b571a142d54019803e0064128441f884e107c2e14651a11a4552327c1d51921175635f85d48bb7176c9a889e28b2f15642cb464b98aa2ff48234631a0f64552305c5791cc24c4a2efc5c30b8a013c2ef45fd8c3a30d209dd4d7027517ee277882e8bc7394406f840b08a24c2a174cb9705d24c5a2edc3cd13ed175619f94dc849b10cc12645c9835e0b622e3c5b3061116d62b08123246e14622d9c1231d0916ae347869320bd168e52285e71479165656f90c08b2728c49698a128acf2e542068bd68acb1ce436441a982a206a2288c1130049143e89b8a4289ff57147bc436586ca168a279c04b04a1139e350937680af0cec02b44978cb6125a26dc4b70cc5134e154955e89631a4c2ef4051811208fc03384290246014209dd40902324214214813a895f157485b449b95ea46c2249d5231f69022e0458425093512260d383c888c34d3ca4a935e88bf03a4a5744598d86446c23044558e36))) (q (q (ReplayFast.packedGroup 6 0x3e2c1fa8f8e816b067c7a881771eb6035475780c9016a15d402d800519021c6c38f91590eca07cc0e68f8f1f0a12a47678c6b1f0216b47c1419f82ee01e4064855d268505de06a8eaf005200d47c380c900b607dc7c5817587f20b24239847708de3e2206ac0f5006b00d405d80b5033e3e2a01ac40b019215746d88db301aa3ce401a8eaf006605dc8968a190b56145201ac03500b60b2448d84731011035601a80c90aea016c7c78175035a3d6c535876122b203520bacf51019200d42ba805b02ea01f4392872b01361d9485d8a6b1eb6080404192aa82eb00d423d8f8b0896161475795431eb5035603e847308f22022064c05b01aa05d47c380c9038a11cc2428edf006a067c164cc81016a325a0e2c58b019106ee1ad8592830301bc2a840c9819206040f28f8e8303035406484a720a63e3a064cf8d01aa060428f8f8f08963abc7c481751f0e032402d891b1dbe06dc0c888010aa1060606a844b1e723e2475781751f0e00bc02d891b1dbe06dc0d88f5b1ea2435c1764175888e03567c781811f0e3e2c0648db11b660e1c0ba8f390376112406a829082eb013407481750916199c09486bf066632bc29681c483773e3c1c382c90a3e06ea164c3871f1e076c0c08f871f16016c002844909663abc06080b105be44c416443879f1e03247ad838700660e5c79c43879d5e3e2c7ad8f8f03023e1c1fa83871dbd0fd6062805b0052320438d915900fa43442398820870f3abc177cf8d1f1606c47a881c9220d06067c7800505de3d6c0ed83870302081a1c3c2ef1eb63e2c1c38eae85df0bbc82a8f38806703a401f817700650bbe1778eaf072f01bc0e58f8d1f16032402d80832a6203ac5be85131ea10bbe7c58f8d0aee031402d89c705de1c7a1c3c05b036e326c76f42c9835a3d4210bc5771eb63e3c0ddc4b3207d032608c80c92a2e06ec10b82c9084e3e447c68f8b00b611041c3858b1f1211dc76f81b71eb615dc49789310bd224d21c3c903121617a448242c99f1a3e2c02d8f870b163e2423a89010aee3d6c7c781db096650ac2b542ad855a565449e42ad8bd217720ddc447055a3e240648f8707ee140c02d886b03763b7c01a8479081e1dd43918c81033d0ab610b84a508d2008c00e93f484b744c479c42178842157c27b80c8833f112c75740c98ad23e3a02dc0c91f16016c7ad81f7000a056402d8f5b033e3abc67382c883ef16147c7419f8192036e2258f8a8193032402d8f5b1f1a06dc783815f1e72036c7c784b3033d036e2988f8e8193036c0648f870592202a06dc0db02b2016c7ad81d727fe199c002884681b7016c7ad81d701923e1c0ac80db21be3c1c7c6816b101507d6108912681b7036c02d8f5b03ea10f489341f581923e1c0fa8f0707f20e5c7c6804302d63aba0fac0c91f0e01342ea80db00b63d6c0ac8db11b6607d401183fd07fe3ffc184949483eb01342ea86bf03ae00941cb82f9010606b42d4822118dd03d62248f8681db244c21140db81923e1c2248290819b02ec8dd807c81933b7c0668eaf0e96032438d40cd9dbe11ec01a80bb1f2203341418f710b6e036c7c986410cae1f0c3d687db082a17d42a28f8c81b73e440668edf05063dc423d80db0f5a4a4ca7d83f51ada3e2206dc72918a103562508f9329c63e3a066cf911dbe11ec05d8f830c8e035406684c281ab127c40840cd8f8203268ac8c5080b7016c12d406988f62e6202dc05b1e0e05a47c6405b81b63abc0ac8db11b6603a404195310ac2112428a942b0b565072019c083025100167c780331f0e001403481f71eb603b406a8f8b0166016c0648edf18a21cac3b281f50aee3e3202dc0331f0e001403481f71eb603b475782ad005e016a019cf8d019a3abc07a83f9006503d606a8f8b01ea07dc7ad800500d203b45be876122b215dc0668eaf01923b7c0698f830166316c03e821708ee0fec7c440ed839a072c7c289ad1e7100ce0648edf000a1a1c3498db11b6600cc0188f711e0e03b4a7740f583ee3d6c03480050d221a1c0528db11b6605640b180f51e7103360fb8f5b01aa3e2c02c82ad070e3ce40e580cd1f190e1e0028069135a3e140fb852b1eb50ab60fb8069000a1a4434380a51b6236cc0ac80f518b107de03480050d221a1c0528db11b66034475781f7070e3e1c05480a7224a3e0c0528d231dbe034475780d51f1614bc23b8f8907f6201410bc005014e0adc16382bd1ee23e0410b804f28720ab2297cc810e3645640148828870f02a405380a51a463b7c0688eaf01aa3e2c64d80a501a23abc03480050d221a1c6d88db303ef056407a82c880d303547c5851f00d23e1c0fb83871d5e271c38c871f223e1d942988f8d1e7214bc76b8f851ea2566c0e98f070c3e06b47ad461f8aee187a1c3c1f700d23e1c06a8f8b016603240688edf1eb614c47c68f390aee20dc39582ef8eca29aa0fbc1f701a23d6c298825b9f1a058c79c41f79d5e14c416440698a3e01a4050809f0a623e3479c84491d5e0b247c880050d221a1c34980d51f1602cc05480a5014e36c475781f71eb6348c8928edf1f0600a4323874d2a36039415b82bd1ea20bbc7c041f79d5e03547c580cd8aee07dc9128eae80d33e34034800508923abc066816d059205ac7ad838709163c1a066c0691d5e096c0668f5b0a5e414438f92248a5f03347ad851f000a) (ReplayFast.packedGroup 6 0x45c9ac85c083e300a416441cd839a07c2157d3890ea102ee05d90d085430cfc95041778d4605da14fc1af21fa1b6434690c50dba43848e4868129b509c6ae0832c84d30d841b8425f805a4a6412f425b80124682123c2410f71085e2cf915e80d31f2c3f0806883ef13dc2e341f38636132a081c15102050786004805d03c22d6408082ac83c300245e44147945228740a38a04819303244b241c59046523a0dcc33b06ea24b20d5c605083d067e860884b0fae53d20cec40d0b36179c38b41938c2e27ca0c6c55b1b21051e8b789f281eb4ff42e240c5818a1bec07a84e12369031607a86050df6020c9f6932d069e13843a38147096e0bec062863d28f24fac9c4824704ea0a0c140841b088206340f081e703ca192c158800f2b662f2c0d58f40831b4dd4932904681eb181437d80f50b0a325207ac6051d8e4f2413886050d321bec2c180f51a6643cc33041778d521abc60240f58d32181437d84dd09aa16243df40f18b024f2206dc2ab27c50356376867f0785032637f8a9a818b0abca1892e081170a9c04540c38c2e158c30782e8816f113476d40b59c5a1fa2053c9f3013f00349e9409387aa47f2034c4ef06e50076011801d04a101763c585a280b7156c94440398aa239ca01acb9b123e150c5f140319ede3fe2009c6a30f39001e05382fb0a9500167c780071eb600e423980311f0e111c7c58b831f1211dc76f8db307f2012402d80131d5e00d4783802b0182017438d90cb035e3d4407181070a0610d40dc87230ef23e4424f8f8d000a076c25985870162071482a82df0a6a096a01cc05b00263abc01a8f07005600c47c384471f16030402e87230ef22e0c7c4849f1f22001c7ad84c31f1e076c0344031806a3c1c0098eaf0056016c22a80351e0e3e34284805b00263abc5c18f8907ee00ac0038f5b0eb6432c20784791dbe06bc0bb8adc802711247c6844b1f162e0c7c480351e0e016c7c3803907ee11d4284840f0f5e1dac7c8800d0a9a15242ba851f042d002e1df914c800f2e0c7c48007093e3e2c00584471f0d002e7c78b831f12001c2518f931f1a00d4783800b1d5e00ac176871f0eca1c6c3ad809f093a001428483f7081e114c0ce8f5103c207cc058400b97063e24003849f01b5001e05a8f9300623e140e68f8d1f1e2e0c7c48077006a3c1c002800b1d5e00ac05e82ed01921c6c38f82e505d645643b28f8310b6001c0cf81e11dbe15dc7a882cb1f161cec4168f86801702d47c980311f0a3e347c78b831f1200d47838005016e002c00982e505d63e0c42d828303c23dc47a880e3012611347c88f870b6e0fdc4e484130eea1d02049c0351e0e3e3c05a8f93000a00c47c280b70016004c175885b03c23d4407181cd1f1a3e2c47180f480173e345c18f89006a3c1c005844b1f1611247c3850908ea024a05bcf8f096e3e340f580351e0e016c6d88db3018a02dc0618f8b1dbe3e0c01e80f90cb20b4c0f28f9105060634226857f1ee2172c7c391330b6e0e042848910802702d47c980311f0a3e340e68b831f1201dc8f291590f661d7c0038edf219a1eb402d81f116fa3e0c7c5844d1f2203547c34007839a00d4783805b0026210c0f882b7000e3e0a064c053019102d60188f8505e607347c68b831f1201dc01a8f07016a3abc029802b017a032688c82ec816b03d40188f8505e607347c68b831f1201dc01a8f070a1202d475780c90016024c23a80da81272e0c7c483f7006a3c1c01c805b081e1ebc049810681932e0c7c480771f1a00c47c281cd05e602d475780c9018a036a06acb831f120fdc01a8f070a1200e4209840f0b6e11cc1618f7081932e0c7c48077039a0bcc05a8eaf07ee00d478385090072016c86691e51a4e1cf43d6915d0ebe103c23984791dbe00f4a6182b703e22b747c1801122560a7c7c040b580a602f488c80c880633e347c781eb006a00140f380b5095242e47c080311f0e0354757819300a602f4064910b18aa3e4c3b181c903963d4479c906901e20544644417781c63d4206ac44b016900c605a8177006a3c1c0158f8f016a3e3417680d500623b7a06ac71b21961c6488880351e0e00ac0f38005095242e47c08b831f12016c4168c5518c60adc7c9918705be0a7c1508011102d02d67c68f8f17063e2401a8f0700b600147c58013018a15dc76f8c551f2607dc757802b01aa0bb48458f870e321c8c322804922221de47c180b5011e44ac16182b71f023dc4106829e83ef3e2c0628f8f000a31547c981e717063e2425980b121720be47c08f830c8a09a407a4175900e241c3c24069800a191c3208f83208a3e4a018c447002701a47578013006a3c1c7c5803100b605d2034c44900273e2c7c3805b006a3c1c7c68c510e521cf405d850915ba004c03441f380b60bec7c181f1818607c20e2c005098e1e043208f83098a3e4a0cfc05b03ca076c79c8a6b1eb503564e3924d0d91032601782ec806b032401a8edf038a016c06a8f87033e3e2c0db8f5b03623d440e48575018a07cc3b3877903ee162c26084751f1107de24f8808838b03540cf80351dbe06dc0648b831da5067e06a8f87006a3b7c0db8f5b03623d440e480c90aea016c2258eaf005e02f46bf40d5888e03520bbc44d1d5d035640580351dbe06dc1778f5a816b11cc2438869098100d601a8f8701aa3abc0bb8f5b016a)) (q (ReplayFast.packedGroup 6 0x209c2208236874f117458e431b961e279c1958b11038a167458c42df8636139c16f431b85be1a8c00491a128c1086656b854505a505d634d8219063613cc28c400b801605d21cbc00b0d890e5600596088713002c4bb4387801637f21c0c00b20750c4e0058312867b0cf47114377896e04d21b9d21316c90dc6108813486bb2e545bc8b6f1cb62dfa1adc0831c290d5601485ae86a7020ca63435182765172160c35105820b1c6e943519b0e0af46c5433d810e336a19cc1d72aa10cce1b082e8861f243c1aa87fc81e70ddc07986ce856b173412ec00d0be503b615680ed0c6a09c42f38b5884b70bdc80088d8836b12a41d340778f422fd203ac0690bc61fb46b04073865a058c0b68e9e801701cc444807700ea002c419880d111e1804443400b801606d4007800a80e7002c0078073018a21fc00588871a86203c41a81b584b6223a039c87b110e06d441987e1101a350c43f860500e601dc20f88731a5e21da0dac00b001a06d436588530a8202448428872836b002c2a3902b0d96002443240378222083a005c88d006e002a038c1011625002e005885501060f44430400b856a002c0da8b8300ee01c403a8ee113ae0a9c0d287aa836b002c03880770b16275c0d281b5061e15bc12e84a910de3bac25e8888861f412c84d41b58b1601dc0388eed0017002c89d808d00e601dc0da86f719a20ccc1878895112215543f287b11a86225a187c30f10fd0cce37b860900e601dc03a8b831ea60b346ee430f80ee01c41878899081a12043db87911a86227a187c07300ee01c42aa87e50f4e1ec42408d43081a226a15ac867079a020c430425d80e6224c45188a5114e0fcc44e400b80161bdc0dac08d10f621bc4448887061e223a005c1b50d2e002c19986ec806f0cf419c800b80ee01c403a86d92276002c653825d1969002e89d90e10db2023490a800b056a00dc057846c867b1be403b807100ea0ce489d918d194e377c0d783ed08e246d219cc083067109769aa825c8673215c5b843338106215a187c07700e201d46cb8d3e85b72ad4164c3cd057f020c4f44117881a283c4f6811715710a6604182b71389094e19c865283c711040f1422ba01a1e443788f7f189508868f582dc83c750ac04182210c12078c09f8429083213dc1158e2703ee04442ed94390552083c46c81b103e508ae09f800e844304fca15842703c6102c633800f16be2d645b18b0b16a22cec30a85e71be9078e041942b08521064213840b210a078c633813f09ee1a6c35b90e721360f8437186e51b56111c22481f7003e08c411082db036e06c410795a30456322491491d12092094c8e18389079a185c2f38ab71bea2ac2129c9ed13e2094c018422b87d6036c20290e52a96179c914420f804a50e4ab741e398ce04fc36c86df10d65044187413f827e08c40fb41b985020b6209fd42b083213dc2d992770222009413284f7285604fcad6843d08920d4a09fd42b027e1afc298839903ce10f42248e59032d05165af8b67054a4f4209fc33d03ed036e14c872d01b504ee2698296823b510c6c691ff099d046e66d8cdd0dd904660ed9042821b2a1c08e8c0482173c9ca9e8590820b12cc40140e7a952070206dce9d02da3cc204fc4b5256102460738105001e046c0488559021604ec04f904904023544a048ec1034a13e423f810d01b6405494e8df0813f041404f82410591027e0738105001e046c0488d510a4e50242058693001a1a94363809f13e6255c8e1409f801a1a94363809f204247441ba8c0c8217039c0828b2f0d422ca40858b2527be027a085cb2901220034062902116550416082853716320244082853701ce0034197902129a22c6a082cb29020a2c9404880e7065e53448528b2a820b0244062800d027e0afc810832e8123024407381190106271408583810fd20412085c10b001a2ca4a21840b09ce4f4a085c53b0d4a2d0ca21840b013d041659f853b1649039e46d810b03c6236c0a2810b01ce236c2ac800f04b61e7c0dc81250666041428b80ff166613ac42f41b984b62c948e8853f0371078e04186c30862512416483d10482078a085c62b021642941a84105824a0412085c59d11b600340858adb0ac2011c1f789992342117441988310fee08ac10783472891042e2ce88db001a156408589670d8e408c41988310fee08ac1a383948217236c085809f008e2662085c40b02150d4647e853f165d092e04189ec840b092c1a841c5a82607142a7820486a32d445ac82698bce2d8a125c2ad01060174080835101fa15846d5835d06b609a450385ed049509a62b08dab183609a44b085eb17dd09a62b08dab055a0024174826886bb0dc42f6835d140d0dc61b8824b025e2fba1b8c5e90bd6092c1aec12f12c10d6e07e82ad01060174080835100120d741ad80830eda3ca21adc2ad01060174080835101fa05a40ad816706b50d762b083ce86b70d741ad944286bb15846d581eb27fe06fa1adc4491d350d46312958917910ab6156894112720d3e2f68b58867f34ac0e0432d9d563db4799431b809e0d72179c6f70c124dc2177c9f3001a459a106c2e1041a4372176c37b21de511a175c7a309c21b5c9c4828706de4f22174c083075d0b7e00486c685a7020cad142c99b46025a161c6711065083e3a98b7324fe04941a8820e856314d431441178fee) (ReplayFast.packedGroup 6 0x56400780150cfe1a5c34e82592832176a12cc67f0d2e38f46438dc71b3a56cc016820b078a018482787191a4a4404869423b84b2076411d425980de005412c825a847719fc34b8e171c4a506411d425b9c2e19fc34b819103ba0f1411d425980de1baa0a6c2591a21052633d8677015e001a00ac4410029050e33b867f0d2e0be417a82fb07220f0cad98d1b1c89032634d8299116500560648015028604ce34b86330265050e0a4869701922d6400a86990cee19fc33e8433029a096c13d896d087a40c42098e59028614cca0c92ad214e36d42e98e4484b71a5c5ac867f051e4e6c70b95b304b600142e98e2b096a40c2147c697015a40c468d8e2a84b331c40b08d62829b096418c831f029219dc33f867d087a02c40a695ad255a35dc1cc42598d2e032434e939c8293032400a86990d2e19f40a4843304b20a3c77a82f70aca0b2a17bc31f06325192165c69d0d321a5c02e86770cfe270416582f905ee0e4461f82811b4a0bc61148b5085971ba4370903504790a3e06480150d2e0ba421e9031187e38aa12cc69701921a743a2843d1cb24e720a4c0c9002a1a5c21e90310267346c74040c98d36005434c869d001a18cc740857d0192096417a8da1026609cc007836105be38a441987f7101a2fac14789f3045209ec1438dcb19160bc4931877322b21fe40a48cbe851f166c14a86e90dce1a7431086150c0646fc5238b9308a2102c114849905962732139c2730c42185461c4133801a18cc740869902660a0e1418c288267003417a82950d3618cc740857d06161ba4373800f05be20cc3fb880d16aa46fc4688d31081604cc228849902930b2c9b140c9802a1a6c00686331d0215f418586990d3a37ac064814913e630a46208c3d07a21a848d08f37137a20cc25c8139170e4de428d8e5082931a640a48283885a30aa0a4c69b0afa003434e800f05be20cc3fb88d1026600342fc800f05be20cc3fb85bb044e46fc205880d0e6a0e7c4df83d1147104ce5c684091711032600686990d3a0324310859f0c2a30e4523800f05be20cc3fb880d07a246fc4688e7b139a102c0998b9281931a6413980c909de0522139c5fd1861052634e89f30d460034007859b05be20c438683472045032660b861d18250056064814901a60c7400a40c9829209cc143828f001e09cc0a48287051e0a0c34b8b5906421a6434b8d8f000a38a42e98e2b01920c9468883691c2e2aa471243258a3e1a6c019833c851f19dc33f936a829309cc33b867f0d2e0ffc0a48b5911f6107c113828f12da0c946458423015a0534694839902c2449c6be4423863a10c2192c3ff04e61a5c0a48b5911f6107c113828f12da0c741928c65084610c66598a9f096a489a211c6770cfe02b40a683991a0a449c0b08d58864b0ffc139869702922d6447d841f044e0a3c4b68325063a108c0a68015953e0052213c4b5191d108e34b814916b2174c13983ff064a23ec20f8227051e25b433b867f0732108c6478c55190d108e139867f0cee0ffc34b814916b223ec20f8227051e25b41cc8325084634b462a8d24884709cc33f867707fe1a5c0a48b5911f6107c113828f12da0e6418e86e10dce0584211865f1b02076454f442384e619fc33b83ff0d2e05245ac88fb083e089c147896d07320c9433e8c550a65107e19086770cfe0e3c20f896d050231846c285d31b4a12d4659814d1a020e640b081d91aa9107e28f86990d361a741478019218e0cf20a4c149001a0e3e6d082811c51052613983ff064a0c7433f867d044e0a3c4b683610012372c6458149002a489c1c795ac829339cc32c81491d0235f417880bd02da32e21ffc3ff06421a5c34e8415801e4e72209c69d0d2e4e721ffc2730cfe455a139c27d05ee09ec19283ff082609ca1ffc51f082a0ffc21e8cb2882b007c00d869b0d3a04a419e44138cfe19f421e80b12b5a05340f38dc887ff5664a5943fd8a8601d21fac80f07e713bca0f43ef8db22dc414b43ed8c2e0f3e407884b08cd02e605c82c706190ece04183a6875f561c8e880092692283c1d3c62313c90e6e04189ea86cb020ca6442478b360cac33a90b50f7a0d3473b412786ca049a120c8a909e6000a0d9c82b036508e652087588297031412382a28093052c0249419012a3dcc1908241054e08e426d839a847312a4122414b8d2255a2024c3a7075e1a6411c860d06761b642ef85a70d1e43b4190824105ba0124288814b23710ebe04a82471ee60c84120900107a50e9eab483a7096a0e9c253935c874f1a442d286830db21a64a5e435b85e60c6c58e8009163e254404b8b1b0c2e2c6218dd48905e72c7c179809716360d6c7168b1915f650a458842f3838a003c58e41c5838a2c5c9c486b5162a020c4a6844111d6295c18d8b12838b2c7c04b8b1b19862c5204bc35b012e089c0e282411629025e1798b1d074e2c544958096874f0e9c58f910916320bcc58e8b17001e17a49b98833106220348068f7f20260ecc4aa8ab285e70e9c58b8b1f0d520ebc589835b05e625bc25c86130dde213c3ec8579102a426c47586b70a7a2c3a0e2c3af079e003c58e83a7162e295c2cd8b130fd620540418b0f11d6279c19581c516210f3e1e7939916390f3e1d39189162d0ebe3a3835a874f020c58c8e15163e279c04a8b150b3a1cc458e83a70d4200341a386c71066))))) (q (q (q (ReplayFast.packedGroup 6 0x35620aecc751ace38bc68a802f2a85055696f81e519e105360a480d30d2e003431981fc824303e40a480d300f604840f3814d0d2e1a641d0869d00ba1ba44368021003a33c40068155059a0cfa0aac697000e1b9c16c81b10e1e4d420a6c1e700f603e434b814907421a7421c85310316012c4e5800d01d644dc9ce412180f603e406986770cfa0484299817919dd048603d80f90d320e8437486e10d3a21b42c884a72a5a00744d88af509d1034e03d815901f2001c33d86770876110413b85e501a605e40c1812118da34346af8dad017a49f46fb814d1c15048603d80f9087609dc069818302f219ec33b85e5088217340ac8121190605540a68c8682ab319462b86770cfe1a5c34d839918ea0da4848835b0a6e299a0a6c6e90dc20c1c0f3823d06ed048603d80f9087609dc0698179009619ec33b85e5088217340ac80bf00c61c6438f8721222244043b2870b024205340aa8215021200920aac0bf000e1b9c16c8da91a12033c93e8ddb18aa379a0a6c2b705c20c32090c0bf030605e402581590d321a5c34d869d04a21c4c10490571b8634146ac8da914d60b842ba81bb05765722069c67b0cee17942e68159000e314c66b8ce3199e344c38c871b220245648ad8cd31a8e001c66b82b7059a000c8a58d0b08e611ac672407b8242052407c80070d321a5c34d8c831c0e393405f802f1a261c6c8ac80d319da09dc487830f1b8603a415b8d2100f632ec17481b706c21fec6ba40d3805e1a6434b82050b9a11040a68d2102ba034a0a6c0071c0e1ba413b81711b860d840a04121829203e434b869b094e03940a68c790242314c28480870a7e2c72090c0070dd21a6433b867f0d2e1a6c3738277121e0c3c07480eb18ae04840b18c5d036e0b648d8839905d1053607280070d321a6c0b2815504ee243c18780e9056e343468282e302990556072816d02d6059434b869b19c63304663827701b20bb466781550aa21614677415583ae055434c867f0d2e1a6c34e844101da01744738b5909ae174c5c08cf7079a103419c83c315d905560048465088205520a6c14d0f12442c0318d1302ca34620a6c0bf0cee19fc34b83110c860ba4004839911f605940b68d2d1a6633f20a4c0f9000e1ba434c86e10d361b9c53b8c8b1c1e00bc05f81490fde09dc6e582e31a1e1c6438d872122b21c2c0a69271061d053688f814d000e383c0bc8d2904ee372c0c18d7d0ff60d8405f815924fa39040e582e300a6066c76b8d4f036234ac65f85ad1bd5066e28f952d1cf239745548d271d0105360038e0f02f234a413b8dcb030635f43fd8361017e056493e8e410cf619dc2f28aa91cf1052653b8e7301f21a6c284814907420bca0a4ce73191605ac53b850912b503e607c84471c35050e25583050c6d050617192811a1d03e607c80070dd21a64370869b0dce1a746f98c711c560b9c01782911c52084c321951b056e22a42798cad02360af42538dd71c460bf4284816b04f2245a07cc00703f20a42060c02f005a365200ac9370465001e0a080c1000e0a1c07c8015029231740a193ff0299050e00382870292030462e814101f20054aa78143029b315c0b18c8282930504060800701f200540a4814d028633f40b28d74829b1ba466381bf02ba4ffc67e41498282030400380f9002a1ba40b08167029206fc9ff8cc082930504060800701f205b40b080151a42050e374869b0d3a4ffc22f40f9850e0054072838f1afa322c01c8575005a49bc24a8d2903924ffc6a740e58d2e034e47d800912d9001e0608697028238a400380d3026631c46b186e90dc21a6c373869d029a059c0ee845f0235034e00a86e90dc21a5c34d844b0c92388a003c697028238a4060801501f2052407280d304fa00140cd8b590286001a0cdc00d1c5105260a08697026503e60608697028238a400a80f901ca04ce00688fa81f3052421f873e81cb358c37486e10dce31c40a68167264a046a060c0d701f238a4099800d000e10fc06b80f902821a5c0998e29001a001c24e80af16b2050c002827504fa363c63880e51766081c70f85752bbe0304926823a81cb005437486990dc21a5c373869d00ba081408d81b7035a199c6568d3d1a22073c07290970e32026c0cd41438ba612d471540078cf619dc65980b124f6001c0a1413383b6389207cc1410d2e09ec17480f901ae19dc33f8c91294208e40ec839881f307ec07c8149087e355a07cc69703be2d640a0827b03f615d41748361050e0a0409980f9051e096c12c8c650ba6109c6478cb32061096e6c285d304b6369212cc0c12bbe1c6439191010ef20962147cdbf0ba639b412dc2fb240503e634c869709a2138407c8e59059610ca12cc23b093a02842508cb32062498c6e7423b8d2e2d6434c84c70bce2d42099c38f191604cc016863f19660c745d9849d1cd203041f441df802a077a01cc6970d3600e20a0c0150282539c2598697087e12d40ef81fd9a3639f20efc091038f003473941418cee19fc0a0957710ea077c0e384bf199a49ec578800e838f077c0a0806f0dd21b8472c81fd2b1607943ca81908283050400a81df0ae2071c00741df8282396420941c7874238920a0c6770cfe071c1d081410726079c71241c7814a02ac0378159047609ec1408259224e328c0f381df038e35e46928c871a964894072897284b3) (q (ReplayFast.packedGroup 6 0x23441f406380ba00740038c7f1b7e380c6cc85bd01324b6202ec063003a1a6434b869d00f639a402e800d01ca0bc4003801d017216f403186990d2e01ec73480c101ca2934390870b04ee380c34d86e70d3a057416e82d72002065c1d081e11c6a33a41db81b71ae1030600e8e1f00f7001c05c80630dd219fc37086e7029a05540a182b700f640044558361032e0e841bf83c50182383c6d08e411a520b1c0e98cbf036206bc3f782b30705030600386990d2e1a6c34e800d03c20ab40608d0d19ae05840d68d5e80f7001c34b818b001a01ec0da8d8a80f7003403d418b800e383c6d082b91bd5050e0aa814d000e02e403186990d2e1a6c373869d028640040cb83a106fe062c006815d03c20ab416e819b036b191c5b1419b800e335c68681b702c2357a0c5c007003a16f40298e0f1b423904694802d05ca074c1c08e812566397424f83868287001c03186e7029a0b5c0ae81430171057634c8697001a27020a1c0071c1e36840a186331d0105560a680070172018c6f98d8f028618cc715407b8d321a5c34e807b16a1053600382771be609dc714800d0183191c34b8b62817302e413b8c708173018c645800d0d2e1a640038c6d003a31fc3238c37115e1a7402e80c70dce0a4c630814d1b5e08a416e82d7228e400463d819706fe127c63a8c5705ca074c18940638172018c00e80c10bc239a474081431b4209dc7144143805a191417382c52a3503060318c8a8173018c0038e0e80c702e4003806304ee37ca05cc0b9000e018c636801d1c0617346c595df0e4209b43b881428173001c031801d1c0619042f08e1280c7007403186430c8e178473640638172173400e826d00c60b9c06082770286001c2de877d0e4629342f08da48183018c17385e11c55018e2e680b9003a099c136869d13ea001c2de8699018203940318293056a1f6c3be87890e460c449369097056e00ac12040638d2e018c0a1c00f0be5018e3be872300c6056417440e59b3209dc70f40c1805a343ca8d872104522b9205cc01d18fe191c641801d0dd21b8434b869b088210fc1eb91e3117e55dc13580b0803b001c34c86970d36007405c8447018231b4641814d051a03942f08441191e190c4fe8c3681cb007400380b9088e0304636814d051a1a6434b800d186e190c0a18c8e818302e4223801d000e1a6434b80c11b1637ec2db800d16a1030600e8007051a007422380c1017e02e402f87210ee203942e685e1056a190c6d28e550b6e03e600685f081cb007422380c1017e02e402f87210e160c5405c800d0d2e1a6407c801d000e1a6c33e80e502aa0bf4800818901da0d8c1eb41558d2e1a6461b80070dce1a7416b8daf215a3692072c0b9003a1a5c0aa80e5028636920aac5e7069d039605c86970d321a7402e83cd0172007400386970d320a4c07c8447018202fc02f87192222129c33f869b041a055417e900100120de40c4837f15da03b407283c509c605940b692eb19f905560a18dee81f3007422380c1017e02e402f87210ee21c2c6cd8e4d0b6e03e40aa815d0c8642b473a415d8d321a5c61b862d001240046f141558b9a17842f786431ce9053663085b718f1052600382c11952327415c8ca481f3007409040b981f2322c05c801d000e111c7078da1018202fc02f87190e3644048ac92d91b960c0c6d080071c1e052406783b5197d05266318e7881f3007422380c11916001c70780bf00be1c6c3ab87192222173405c8da1000e383c0cb828d200230246f58209057203e2095c66f179d02e605c8e788243001c14640f9aa7e083205cc4a9003a001c22380c11ca6322c7078da1017e02e406c858509d211cc02f871b22b21d6c9108cbf1bf239741fb840f0dd21b843738e730a1203560db87ee8173001c7078c8b003a368405f8447018235f402f87210e160a340038e0f1c820b9433f92b5076e02e46f582b7197e0bf445580cf036a0f12060c0c118f200ec63040d3836e327203dc22913ed00762238149001a0524253807b01f20e8409080d3003a03f434b80d516b2538434b826881ab0f54374867b0cee19fc33c86e10d2e1b9c22085e52b6603541e28301209e55e2090c27701f1034e07c8277003a01ec0a480f901a6048447383a10256053428f8531010e39c20a6c86d004257f2095c14d1c5d0486374844107422a12069c01d00f6052406980fd1b7236d409088e70a12370a090c67b0cee0482069c01d00f605640a4800701a637dc63a8e2f00c61c64880812b11ce05362848e38825703f433d86770b9a17948ad8ddb03160c0406c81191c79034e00e80fd00f619ec33b80d3024304ac2f240d3803a01ec0a488e701fa1a5c0c584a701b201ac0068b590ba639d42848e54803b01ec0ac814901f2001c13b801d01b2060c0be8c5319ae333c66084a7017e018c93e871919be440403591b119ee1e94669401d81f21a5c0a4869901a609dc473869d00ba01ec0ac8227000e04840a6801d0a62147c21c81551bee31d46b38db51c7238bc68a80bf00c61fec28281cb06d61d3438c832b26820044880879320ae1744386415584ee062c02581590212066c0128c6518ae082486d401d8d3209dc34e8159000e21b4010801d056e05540bc815d033631b46328c5d239e315a0cdc007033634346af911d1b59066e05f80630e3e1d940e68cfd24fa) (ReplayFast.packedGroup 6 0x139437386e10cc201746fb802f00c21c6488f9101009636b4675801121a5010600a84b30002006427280070dce1b84330804100bb0c1c4dc40418056006422380390082012e00080070dce1b8414e866080830004270863f0cee19fc34b83990082372c6da82e5237a0adc02540418cfe19dc1cc802f000218fc2d7804102b205944b68d10808302fc0208d2924fa3902020c001056e19fc33b839909c21a5c020804b852e0034ad94041856e000426c8007051a556c65882bd0082376a01cc001000e1b9c370866109ca005431f8e4d1c0e348468980bf0e4231543858e39100e35d468b89d9060a056493e8dc280570004003881d004f005429881e50002001c37086e709c2105a00eccc518a5005600c8001088e0074727867d0cee14cc738869b09c2136434c8697002a049c2068096803b000400386e70dc20064330844709c213947128c870c7e1c1c7058e4f1c7a344c390870b100e35e40be8ce680330004003881c8003009c01580390306007437086970d360d6c0008ce91cc6038c04d84af168d000600e80270056000400385bd02b2488c390870b003201ec02e864707421a5c34e8dcb05c6231415b84148073009c015801d07420564000807b00ba003c00385bd08260adc91187210e160c3404e82e30da63562015c019000e007400085bd00f6017401c804b0056017c390870b0d3a018c3238d7d1b96059c17188c71185018e34b8d711cd2059c099404b8072009c00c801d000201ec02e86e90d321a6c34e8099009635c467490c7061e526407480eb059a3474387816105a5012e37486990dc21a6c373869d0c8e19146be87ef1b963a04863830f293203a40428d2924e6390462a8e788073009c000807b00ba007434b80391b7e018c674804b036e36644c68cb680c7018c00e80390d321a5c1028e6880c7007402e80391b7e009c000807b0b9a018c02580a119d1012e00385bd0d321a6c18781b7056e02ec65b4039804e0064000807b00ba001c374867b0cee1b8437386470102173422085e5087e00e41468dcb01421fbc101806b0095028634b802b06660502040c07b003219143238027000e007400085bd00ba1ba437086e71b963a040408719212e017c65f802b01a9020673c9101096e25b41b081e9256237aa025c6770cfe1a5c34d869d218e03a4a6d82e8804f001c02e82908033001c02e829100f6007402e80010032009c34b869d13ea1a6434d804b12da0d8412f8b6306b62d3c47c800905be0404161404b800e007400085bd00f6017400c802705c6012a013c0070b7a36fc6ac8081005e00a40138db9194205648a392231b8636ec3918577093e3232040c05f0e421c2c4038db51b8e02041d08aa924a6373a040c96d06f634140b088f8804f1a6434d869d004e00ac0178029005a333c6dc8ca11b0a04a40d8830f29ee1d0a00cc007003a00042de807b003202e4040805f0e421c2c18b4081805600a401680d31995006600c805d0d321a6c0408dcb01420adc060896d061e002442c8cce8183007402e8dbf0032001c00085bd0d321a5c34d869d02b2060c9118ccf1b86113c39180870c321de428f847323c615d426440a1803201740408dcb003a36fc00380010b7a01ec34c869b018205640c19223199e113c391802b009e0fe43bc951b086a028455240c192da002442c8ccf036e328405dc0291031020600c8007003a00042de807b05c602e418887892216454c911891502b2020205cc69d11750066003801d000216f403d805d05120014171801900970564ac6922280331a744fa86e90dc21b9c00c811b00560f442d740198d321a6c34e804b025200640db82b706aa32b2000c01d0002113a040c36112d901fe1cc896c8003007463f807b0002191c645400180f6026402780b9189e02ec02e8c6505c6007463f80c70d321a6c188878722b20204118800108e611dc3a1950118f5000600386e70172007463f807b018e0264627804f0176017463282e306221e1c8ac878f0ef2020416c90ff00fe118c24f8001191e31ec2e692b281031a7434c869b0c3211cc04040bb8d320adc15e871318d102e664580b9003a31fc8a38c7b093e026403d805d18ca0b8c34c869b0c8e43fc23983f92b3902e604c804f00f61a6415b8713057631a204cc05d024101f642d82d680f700740038e0318da16f403d871f0eca01f404c8df301721a5c47d869d000e37cc3b68e0e8173001c0bc81831c0e34348878d5e813300740038e0318da16f403e8099000e32a403d871b22b2326c0f880bb1bf611cc6ff94691c1502660038cd7003a380c63685bd013202e400e80071c0631b42de807d0dc212bc34b8b47000e37cc015807b0e36432c0608d0d01c2041c70380e38a6a021a060c00702fa381c2bb8d5e8173003c00383a11be5026603e869711f6001c66b802b00f61c6c86587192216014c04c8d0d01c2041c04d80071c0d026e29b80868133001c66b809927fe147c0438e068133001c6f98cd7013634e4aa780e30196075c1768df703a231dc1ca8e0b1ba6216c709407d80f61c6c8ac800700fa335c0b58e0680fb056400386990d361a749a78099195200a4628807d1bf611cc41f409982b21a6c34e8007293a06dc0748d5f02c2343203dc0070d321a6c34e874b1bf6293484b805f2446362c654802b02b2335c6f9830f269e))) (q (ReplayFast.packedGroup 6 0x21e0008a0c810300040b7407f80021c9a03ec0011d8501ee00092fa80ef00046f4406d80022ab2035c0012979018e000940280c3000494d405d8002087a02cc00108050156000865a809700042c1404180021bb201fc0010d2900f63598c728067154c3dd857a805f1e7c2108083138a054c0288023061100ae0419586803b000434784b0803305443e74015802a00643f58b39003a2ccc59e8353005600bc59a85e701862cda017c441003100ae00a801900562cc41a981e306361fac59c801d16662cf457f84bd081a0f8c95d402b802a439c00c401d810627ac9da8015003248ac477813706361adc85e8b310a862cf43f58b391c5a025457f8b35097a182a00cc015003204dc59e8b2106361aac00e8b310a6a067c00a814b16722cf430b8b36803b005400c813706362cf40a58b391642157437c9389217a2cd435c861d14b60074477810b0a7204bc3198f4c803b36f400a4019967a0054599801d27122cd400c88ef13fe534425c881b1671006600a801d0dae056400a801d16424e2437c855d16662cf41d18a5b021604bc01584e1117e00649c882ea803300641b7402b966a2ce430e85e70c663d3a00ec083003a15a4599801516422cc44f58a5b005623bc29e812f240e07142b081711e9100ae00a802b102a2ce2015c01516422cc452d83ad0e661b4459a831b046e091a013c2b10f8d0076a44801480330d7c4504015967a2cec007801507a20e6a00ac0830c3600544be804906762cec16f8831201a20cc4068b37207a2cd45998b3716760b7c419880d0fee00243508015008e0e2c1ad88d115fd005659d8353016a005400c80831441006659d8b3d0d42005400782df10721c44419880d001a006400e8083144e541c4fd401d802a1e6200ccb3b167a1a8400a8353001e0b7c419880d0fee00341c58798802b2ce459d8b3d0d42003c16f8835079a2ccc59b8ab70c2e0cec1e7401180020632003c44f1d7a10dc21a400381860e7a000c0010896000403780110dd21b8434b869b0006110421f80150c92355c2a840038002000c00386e10dce1994037802700221a6434b80191c2639547368e811c56191c2328285186e16dc6d2401980221a6c000806f0006001c37086e70cca1a5c68d857d08ca151470789471cd1004600180070dc21b9c33080110006000434c867b0cee1a5c34d8e7300de00cc7118ced04fe179410240118006001c37086e70cc239c40088d7503b6000406886971ce6016434c84490966112c058801511ce01bc10282ad1c4605cc142874f0eaa006438a883c802b000c33d867729d500460018e75000e381c73986431a4201541738001039611242258e4d1cc612841c4847b072e32ea001c001002a0a1400180110002001c37486990dc21a5c34d86e70d3a007401580870a3e112c2248da11ca614245098bc1045206044cd806d1fee22fc03e402b9ce6007600180110002112c22480190056001c37086e70cd21a5c34d8509003a2f4c6c586471b3100ae043851f000e1b8437386690022000434b869b1bf6392c3238181095e216200ec6990d2e1a6c28485b71781006600386e10dce19a434c86971c0e00646cd40038022000400386990dc21a5c37380031c0e366c739844b089219a400cce631c9a191c2db8c368007000400386e90d2e1a6c373869d0032007416e8003022601b40158551108a07ec0a4955110b63fda015c0010d3a1a6c036801504fe54c4074801f269e00fc33b867f0262315403f40038dce001c00e82dd0032004437486990dc21a5c34d87ef000626dc42287a30882270200ec6970022006447d80070d321a6c3738027005600bc00e8ccb0b6e2f0413885390f4601dc2208632803b000401e86e90cee1b8434b869b0d3a4d3c0db95310066007c00e81310b221542017c0010dd21b8434d86e70fde06dc0198d7d02c634a2015c0010d36338c0db80331ad6058c68c4003800e332c66b82c70005004600a802b005e010400a800100220a140c380070d2e1a6c37385510192566416e82d7096a0c0469140418002112c7fb402f8c2600bc01cc00d12a100be00386e7002a0004008828501a2076c42d82d7030e1a6c34e802f0eda062c4608545133900be00a802b800200440c3869d0eda39ca008c6e9002200ac07e802f003206fc00e93ff0a3e021c739402f802a0004004806f12d900ae00a8001005605fc0c292de8057004400080150dd21b8434d86e7003a25b400480330fdd007600a80010cee19fc49d90f512d9004600a801d00221a6c00086770d2e19f400c802f006614cc0c08e70802303f400e8011005639c434d85091cca2c4a017c6e90dc21b9c34e876d0fdd00ae34d81c71cca2c4c013809b19c5009e2248000803b1ba43708590802b0054000806f1c4638a400080070d321a5c34d85510882112c40e80ec803301bc00040159c52001c6f980111c3e191c43a8697001a2d8a008c44b0003001c0088c6d002a12cc000863f0cee19fc37086970d361b9c33486610f461394013805d1906315c63a804b18ca0e641b483cb02b20a441308789100e31740ed9551030600746344011802a12cc000863f000e1b84373802b003213942238661007201740088e2f1bf6346405f816524fa488c6dc8721060a1c2c89088071ad500460158019088e00e400380411a1a059400a84b30002) (q (ReplayFast.packedGroup 6 0x40cc301406983c601a2004c0090191030e00480c2829b00245a8414980120d720a3c00911f50436004810c828b00241154143801205120a0c009028d04e60048b58826700242ed41318012159a095c0091639048600482a4823f00241ab411b80122eba08bc0091a3504560048bde8227002490b410980124e72083c0090be9040e0048ba281ff002460040fb80122d1a07bc00916c503b60048b6e81c7002453740e18012281206bc00916f103560048b0a81a700245c840c780122dfa062c00913ed02d60048b5e814f0024533409980122d9a048c009189901ee0048b9480a30024602404780122aba01cc00917ad00ce0048a48803300245e9400f877e4d4a006c27305050026023800d1352020c00491d1002a003402389a9005e003c16f833b003200ca006c047016a003400488f3006600e4350805126720052028c0091629003602380b500720f34004800d15762d4c5a6800f067646841d0883310622034806903d16964e1c1ea9258808f0a8c0238051018a00e4041800d234220c480692ed285a4e12023d3b1007300e403d8083016a4eca01cc047010627d44f98617007101ee041800913dd011e0418009008e03142ae86fb00f6018c8e8407b8012011c0628364808f020c004804713dd014604180092991011e04180b5138900ce0048b52803320d4004837527ba428400c81e316ea115c5f84019977a115c5b64009801e0b7c41d87d910661f843fb8009014e011c00a84f709d603542b08033044e00640238693014e089c6a9807b13e5006600782df106620340538047002a1a4c347868b0d0a006406a859d229e0a54028809880f7011c34980a7001e0b7c00a84f700f500ce8b385c108160924177867101fa486404880328133400c132809880f7470c02d837516c100ce0198b42808f003c05385b3014e363400482df10661fdc20585b90b32020c8df89f323ae029c20c91c500f500660638019008e003c16f833b106a034c06b8b0c807f1c7401f40d380322c1a023c0a70032034c023800d161a2c148d08831201a543c58340d380322c22053c0a7001d031e00c83b2814f006406382df06b6029c41a8083074e0cec5838b0901a6035e35083ec814f0b7c41987f700120e7433580a681a7031c1ad800900322d945869369272e0cbc06988fc814f0b7c4198009081a04e404180a6818f002416f88330fee031c113801901ae03ec00482df10661fdc8b38b0681af002416f88330fee031c11391671631031e06a809b0e8e0d6c00c80830b620ebc1d880d7018e005206bc2df1066002409c8116818f0b7c41987cb08b245544f2810111d101ee03d8b548177107405d409b8642062200cc0d7001e0b7c419800901aa183c3618563011a006471f81c3018e089c14f809b09b23944205834a818f158c04681c30c1e0c8c04d90e12395006606a802f01c2003c16f8833079a023406b880d0f96002436180fd0212045433882270032031c03b80e30dfa023430784d70b1e1434826904081c7089c9bc82951bda02342b1860f09b2027424784510fba34c455f40198032016c993835a81af00bc0708345001e0b7c41987cb001203543078563011a038c06b80fd0ce2089c9bc82a701d247f41f3835b1ffa102ca5b801481d3158c0d3846081af0cec0178563011a0b7c41987e10c1e38fc0e18195034a005404580d706b6040c1038d2f099a237a045c1a5034e023430791910442022a072c10106b5038e00782df1066203400480d501c20f343fb80e30d420e2c55f40e381c2003c16f883301aa0f34169802f101a1fdc0048ad70432040438a838b15ed038600782df10661fdc04182ef044e20344f980d50b3a002412791be81ab020c007800d01aa4ecc3508e1512a60b7c41987f703da4ea41cf859d237e23448b389e50a0a4ee206ac083002a4ecc00691a1001a20cc3fb8963138a254c8968a2f08020dd2051c0a31619034e4af8019801e42140ff88ad01aa034c2a09349087a006206ac43d040222b40ff80192b0d034e00481eb247d03265558aa7285229ba063c6df0dba1b648e490e10381030e5e78b6f0256068a05cc0b92a610306092927f0ea6389c07f8aef1c8d02ee2178e5680b72ca403480bb00b62bf400a8457165e4f443988b2681772ca4595805b15fa0054a148b2e80b7016c4bd83d1057d016e02d8e2d1649016e594801500d2020c4f483d112f6183c1e68ab50db2016c59184bb16562cbc06191af0bce114459380df005e1ad425c835b129a02ec4764069965a01a441982df001d01a6596806911da031ca04840b01822c9400687f7237e2ca2063cb2d01822c94006808313d20d6c59784e707a246844bd88330fee203409c8afd07162ca2060c08313d2031c596406982b21b0c00780c9164a03041ad848d05b60b7c4198009277e2bf400a8069073d030606480c11649032604189e9018f0f4405a897a81831b0c04882bf16522cb4060800f05be20ec3ec8831201a20cc40687f700120a644bd8b230b3a46fc8b3840b044e0b2439a8ab515fa4b2c5958047164e255459740c1965a003c0068b2905be20cc3fb83d1237e459c4bd840b044e388490c8051099e0f341328a43156902ee2a181010ca1000600081b28173000408f40a1800203da02bc00100ad02760008496813700041c6409980020d9a04bc0010771) (ReplayFast.packedGroup 6 0xa5402c83a5101e024409887e72481004e01480130b6a007c023c0e1041d00ce19d83bb27360b5200fc01f0b8d004e00980090aba1b64019860f011a41dca7b80830096070c100934f207245b491b9495139612b40d4403387aa005436c800900fe01240a680330262047c028804701690146024814d081a0352023c0ed08ae46b49ed8051020500ce0048049002a1b6403f814d00660cec1e48295016a167402c880f0fce1f3488a8069296e0d6a019c009008e0804009802907aa38143438343029e14cc01940598bfe453c08a40478012004c72180090aba011400983d5139610e4019401380520f54004855d009205340fd83e7229201140239439041e0f2408880b5052a00cc04c801300a3110409c40478872008c2e38033802a044c08680090db201fc024814d016a16740198329104e212407b8e19013100ce024814d016a167400a8113021a002436c807f07920a5404180c5006617fc7f5880f00a2364c0234033824e02d2014c6d9001215743428693005207ec022901700b2083a014c69307920a541ea86d9001201fc0248029006613f427c843b016a053409c811702ee05147f587f502620932019c0150d26002401486d900fe02d41e482a9054e00cc0448085200602c421f8139022e050406a40338aba07040e182032362133c077843d0a0100a634983c9054e1574307808d080e42cc91b9038801300540a180cd013201240a686d9016a002401492b7006604cc95b80c5078e0a548fe859d1a62029c1fa835a801303dc31f807d013203340044069844e03f41a68dcd0189002605a8617009205342ce942900d2035c0f180ed09de002414a94c1074a024c07140098c7e0f1c1e483d506520ceca8586ad001101a6a14863f09e21aac0348849101a209c9d69556819b05240ca8099009205340a98083018a02d42ce807d016a0024356832b019a50a430b948121e2212406b87e103c6448c07640cd81a6115c65e80cd09de03fc0f1801882a7054c04c814901ee50a405a4153829206540a981e3005e035c0349197210d054e0a48195013201240a6815300fb1bf403e4153867603b489187e50fa21ec442780b501a6045447f90330de905260ca811b01aa00a404c8049029a1b6405a859d02921f8c3f287b1229e0a546a483c3018a00cc19d812b07e6029a0a4c4570aa9037603d8039026203720a1c07d02361bf2024c0950091049e07b86170131012600a8049016a38b404bc139022e03542cf80992b56025c09341418256025c04c413388ae0352093c35b03c6016a090c4ef0255046e5c1808d0c1e13648b6411581a6185c03d40fb84620a3416a8265200101ce039832d1e9a058475d40e18046171a06ec4ef08f903363558482819707ac27f40b9843602e200ec68b0039032629a85948173099410e409d8972114406f409b8b3a142c8bc87cd06520fb204bc59f0d52085c22b84ef101e534c98c93da806701fc0194077aaae40cc70c406981a601ec38080b4807f020c084402980521d1c0418032805300fc304938100d20f540148139016a026409093da805301a411380b50092053400a8029032a04ac06a84ef066d00a601f8029079201dc04481bc80f30d0c2444077802a02d4024814d0b3a089c034803f07aa1824194833b28720c8416c807900ee110c00a8113021a542a03bc59d00f604c41214069807e1b648c880770cba4cda01fc321010600fa009c013257100fe1df802929ee02d4024814d0b3a0eec1df82ff0e8e00a41ea860900d20b340e086e50ac2148406e86690c2602b41f384b910c6110401f40698f6a02d4024814d0b3a0eec15483bf052a1d1c36c802907aa182416e8079006601a41f383d31886025c00a811b021a026c30986630a4212e40df80fd0292115c1d4914e813716747f591db00f501a63a3860905ba02140198049029a0efc17f86d900520fc412280dd1306026c0cb86e518aa18bca1994af017203543a1837d025610347dc40298642027403487030051027603481d90192027406c8207070a01fa064c1d90df650ea034c17b029a076430480690106032c16c82dd016a00cc1df82270192051c10380d9266e19a406a86e5286603ec09580fd0a86189a064c02907420322065c0c907ca01a4014808302f607640428d23011202341038033030e2ecc21e80068193076430483f1060e0bfc18181f3232206bc1e49171028604e2014c029018f020c09940079ad2001a014c0e100520c1c331402981c203240ec8141018e081c0659059016a18fc5c180151f7e3f147598ee708b6115c01480cc818f0324070926b03b207fc4ea933702820f5405a80331706054c00a843d1f7e115c08a80ed018e01ec09381ee82a731544c1414183b20324078c06f2a5d038606481d901b2081c03780e106060a42070c1d91765032627080690df6076404ec609228901a636c86fb0c12018c02580f0807f0054086811b23b6031c093921100f500ce30485610066023409986d9170626c404e8221017500ce0f18033021a02d40d5814d0b3a0314053805b065600540908482806704cc0d580b5029a167403481e30db20cec00a8b830ad213c4019809901aa04840a186ab2b5645bc65e81390c261f8c1a383490d7a09bc3f385bf1e3a102c267803e8067005405a8141006603843f287d10d56115c3d8884f0de6)))) (q (q (ReplayFast.packedGroup 6 0x2a685e8000814f439c000409fa712000204ec7eb0001026679a8000812f0eac000409387c20002048c73700010216398800080fb426c000407ba06e0002034d07d0001017e37c800080a71b34000404f8d72000201dc6b7000100e635a8000806b1bdc000402d8daa0002005c00107c20dba003c0010042002c1428f0504fe3c241058f23000e1fac01a844908823c5c01d85b7045e1da4880925b005900d60058449000200d43bd877d0042002c003807d1e1a0a14782844105723c2c3f58f231e2e027c2db8f250c86041a01ac0010042002c13f800700fa3c341428f0508820ae478587eb1e123c8c92d809f1e49002e003807d1e1a01ec227800b009e00e401a82b70e260aec78540398002001c78f843d00fa3c3474680bf21ce00841d6922300be059403482571dee075ca508d22806b000403e8f0d0042002c13b8f0905c6001c22087eb1d1a02fc79187210e160c44321802d8c663c92005c007088201f47868e8d017e3c8c782828d005a017c38c91110125001e7918001000e00841d6800b050a112478286551e2e3f542db8f1f006a00fc479400b80023a34029800700fa3c3401083a3075a00e475e849d096a29041088f251dfe3c4c321800a8073000421f85cd00fa3c3474680bf00420e8c1d68f1f010a1cc477b816524461c843b8825d0c863c943848f0924fa3ab478940078002001c9c4802104fe3c241428f0504163c8ca9684491e363c5c2db83f7007600e43b9875b0eae104411784732a320adca6140398002001c9c4802104fe3c241428f0504163c8c03e83a3075a496c79295ff096a3b5477b90d31e260c1c8e0896a800f000403e8f0d00420e8c1d692af055e4e240488ebd0072001c057833080fb0004010828700fa1be4873873704c501f600080211e4609ec78482811e0a082c14383a3012e1c6488f910124b63c9404c851f096a01f477b90d31e26449c1298ed70a463bf204cc00100420e8c1d68085000200841d180970e323bdc13d8f0905023c14105910121a63c4c10881351e41025e04b8021050e3a341408a4d1e09025e000802104f63c241408f0504160a1c74683ad016602f477f92cd1482528467092eb1dee3c4c77e81a102ca3c7a049c001004209dc78283a3046a40041e6820d1e1502467918e8d017e16c478f844f0836021477b816524461c843b880f9020e173432195ff1e490216a9e8f2080f701ec03ec5311e4101ee7868e8d017e3bdc00086b70a3e00841d68e8d1e3e41f40b286e324461ea438c911f1dae3bf40d382d280e70eb40004071800206541ea85750422274c00a92ad2126399c4248a090fc21adc29984eb0aa501a60b6816b1dfd017600088252a2e0004399894d00de1a0c2278ebd2a5a0fe405780a91db60c9cab480df0e8620fc0ab405980de2a7202bd4890001008600086d72a2e0082028c6d70001012e1d18000809301c44f640478ba647ec5dd825c808b142478740418ac25494a0e8516807f14f429c8b128073001ca95844e806714f47b440299eb2032c7bd4001807e000406340218ad23f1200fc0ab2139007629c8631203100660ee81d50321004e041801303c60422009c0131b561b941f040138d6e25343f581e3010604dc35b801309ee0f8487384410db61b9421e817510d611240fb914100ba0a3425f939b2062324486f955f00320b4c06d8073080a3a54006954b0bce08a45384019ab72101416940138106522409f81088013164412a8572800302d4009801d001e0f5400a81a5032a01240a6800127364644004801903c6043406a84570132185c70c90c920fd00662ce80288013002436c807f01ed0006009801d077a002400781a7002a1b6403f83e50042078c35f800100660064277801e80031574307808d26f2000489b40338042078c024814d0b3a004c00a81950053037430b80d508ae534c095402180b600741ea8013002a06547338098803b005400e81e30066007401083c32abe1a4c2e340218012078c0098015034a065436c807f0092053414a80b50b3a008402c88130f621f44426901b01ae01ec38080d280430aa4153860f011a42cc05d9038803b005400e83c3016a0a9c090801f809205342ce8013002a06940ca80090db201fc0958127180e534c06a84512166037a00ec0150242002400983c1002a065436c807f003a02d440f87e3203603548c8830b01ee049c2ab809d0c9900760248335018a0cec0a680b50b3a0264a0f80a6802700242ae86d900fe01240a6801500260f1c95b91fd078a0a54154869306520d0c05a859d003a016440787cd004200e40f18029003e06fa01cc10d0fe200ce278805a805307ec100814f0652157409481c3059e01042c38995022604343f840218aba02242da81c3003f03f409584ef008900762ae860f011a53dc02581c3040240e424793f92929004e0048013003a00442c394f6803b0024009803303ce007c34983c91c0a0aa400e90ae803f00240098033009205342ae80b50b3a1b6403f81e707aa00540148021021e01e400f89cb018a0a541508059028e203c3d887cd109a011c33684ef0de600e2023c0c30202011621580d48067079c2ae80891192011401982031c0a12cc0a840298db2002403f80490026079c1ea8015029a083c0238029042215cc2218097016900a605a859d0676015c1e48139022e) (q (ReplayFast.packedGroup 6 0x188430e86a901420da45ae808b104e1f5429480af813a016a050c0a11092424a050c0890b360cac310861d0d52209c5ae808b813a016c2788014807b0cac1b6808907a2166c19583610c421874354861323522d7401e835b0ac202d44c2403d813a016c27688270f3600f405d806f116102261e886210c3a184c0448b4f01762602044c0d716b901ee0038739060218ec08c8d0300be4f1a039c057222501262a1804880db01bc022c0450832004c0038445018a2902022c4190026001c0228445088e32ac05e8a40800b08d4002405d9142001202cc27f0009014e0298004809b0a1c002404b850a0012022c1830009006602e8952800f0014039803900d2017c52094a1008a1b9404280070b9e006428b80cd09f2022472b82672a81006601c806900be001c0db8a410b9e528402286db0dc6021431c843b0031001e0028045010600e4034805f00ae01e452094a10db61b8c0428007036e06b4a6a934f0c72006434886732c2206e48e44019800a00e403685e5226e09ec16e4007807201a402f94a11482011402b807900f6012c02687c525d61b9410381db012a070c044843b086a0d4404180850882001c00c80a4800f001c7f28ff11fb214243bb404d800a0254142823f1ad1012e02f94a10dca1b6c01c808d1ca2037c1fd804b0c9e070c6f6919103aa022c94a8cf90141012e041805f0db6013402c804b26f101ee002803900d2017c02b80791482528402286e50db61b8c042941501b200bc04692eb0386020ca6a934f00b20b749bc827b009610944d8908122e25842025d34f00be1b6c01c804b025101660028039050208fc89b919100970d4467c806c808b0014025807b00b204940224059807201a403d86e5005e0162022c08500f601bc01c806900be01e452086e5005e50545f28309008a254a052c05f2b0d01ee0418e15007201a402f806f00ae020c052807a810f017c3728086814b176411680791482254c002854303d6025c1e280f3088240fc917805a812f06542fd801480f700e4034805f0a0d01be0398004801b14d40064059a886145ca4981af0199014625e9496805b1aac276920c8043166c01a805b11e20d6c276948d104e1034512860711d1006600c84bd11d212f44f28a5500b6481c1ad401993ea299402d835b240e23e2006d08d20cd00160028fc700a2032c2b44005801a0164016868700a2032c002802100de0064254813d05a5006604180af0196016400c800d0a06001401084a7088a4d3c7dc85091e2101be281803f0a862c8a00cc005088e0082006c057019600340378c5f000a0084063805105a202940558057001a02bc03780191db653dc193405986b600b4342807b0dca00140108023888e145200fc05f0b21001606580570972003401180c700a2016404b80b3000a23c400f8b3f0bce2d1200fc49307bd001606380570972025c059801f001a02bc0188f67042225ac05b80050ba63f2a05bc3eb0172302200fc05709720164a9e80c7015e014400f8371012e00347d98f5f19263ed479f8fb702c6190449940b3812e01ec37280c700a2015c25c8059015e2d5c0b880b306e2007c7da86411f6d02ce06380af16ae02cc3198fca8167015c25c805900a2003405780c7016619041ef40b38972250449886410061025e028800d015e15a404b8b411f8e15dc7b0409780a215a402b84b9001a008c0598097044643942f38030812f025c1ea802d0d0e015c05780c7016d02ce04b83d5005a1a1c02b84b900b2014405780c7016602de1e1900108922a3414893110ad902ce2b48b2b00ca088c29e8fc6812f031c02b84b900b201ec37186e5015e54b4248802d0c661a1428a8051001a008c2b48fc70166025c7dd8fcd1f8200c4610878c81673ee4484803f00b5025e2b486411f95007e00f8e00811f13ec27c850f052d021e245948480f32bd467040458276557c1558d56801b02bc063808300f6014406586e500f2025ca508a41001a0364a0a92eb005e02340e1934f088900360578051019601ec0168097148240fc02b80c70c76023c371868700f2021c01180831d7a54b406f80e1089211147dc934f1f9600342be840d014601147d94097805a025c047c05100ae01ec371802d0d0e01e404380af078a0f0c0ea900101e24c42043c3eb15ea08448d881f50b9219ca03cc05700a201e414b83ea80f301e4016868700ae032c01180af018e0f641e183c52002413c0ea8087051615b494340878ede1c4a03cc051148202bca508057018e40d4041802d0d0e3b6c0688ce125d60f144a94023815e031c02b807b005a0144371868327da55a42e180f500462ed420d918f010e01640478a4128ba126c03c408f80ae031c0578051005a1a0cab4807b0dc6170c5da808700b2513407a85c50dca020c0598af5011e5262059c02d00f6008c34186e30b864fb41ed4087831e509c05b4023805a1a0cab483d88037265c4fc40018046006c2eb80010276184426f80b280bb021ca64405980b20172071c4b301c315840098445151a13e428a40dd9fe2058c7a3400f8ac2070400782d5052d036e2a1835a80030fbc00040d78296000206ad0290001034e0828000819b0a6c00040cbaa2e0002063c825000103169578000818749e400040bf9faa000205ececd000102ee4b78000816b28d400040b39fb60002057c7330001) (ReplayFast.packedGroup 6 0x179c47a80071c7e03a4a7b400d800a0024000835b11fa23cc474840d001e23c425e83e3001a23d4220805a801f00041ad819d013e23d2004c8f9000b020c000800501ca003a002c009000a004402b802f0036003c1ea80a713da150c07e815901261b94a428097078a26d44ca4009800a029c4f68057005e150c0ac800f01fa07ac0ad801513ea27e44e886ad01261b944d59485032a3d2c89187e129fd0016002802f13ea016c4f689f903261c12002c01d00220f5400780fd02b20d8400d855d02e2009400b8a1f025e027c51f800902b202a43438f4b0786001403d8f3b0ba63d32004c55d00be06fc0d28008802f00441b0801b07aa016c05480390d0e1dfc1e28015007a06548784011802e0044012c001004a0d6a008c01d002e27d41b08011000e00a410881f512d605641b08f270056008c7a5402b82b20d84793802b025e27a2015cf3d0c863d32014c159002200741b080171e4e008c7a240178022001c0ac801d06c2003c07e80a7012601e431d80870d1210e4225804d00960164033835100523f7400b8fdf1eee011c7ca4029805227b2008c00102b200741b0800f01fa0044053809313da1b94015804902d2057c50a89ab290a01c4795402b8022024c053801d001e11044fc815901fa0d843729485135627b43568ae102b627c47a2803d0a463d32008c00f005627b40088001009200fc504401180020d6c4fc801100b500ae00e8361001e03f40ac805f0aba00ac08586ba8057017c2ae8782803b015c4e84011aaba056c735400f803a029c0418057001e27e4008802e803b003c015801c805f00041ad402b810627cc00089ed01b627d44fc801500020d6c4f6942900ea2792014c0010a864d22012c53900b5008e041805713a204bc02d401d8106007405389c4803b00049d98057001e0d6c008c9d100b6007400a400f80ae00040118025014e016c355835b0a7213b402f800f068a29941e6822d14961b640088a630186295452f840d0135009600780250052015c5328057002a00041ad854307fa194425e8a548053003c1a2805704590096007805714b9008e007801f80ae29a2007c00106b6003c02d812f0d6613b429c8013aa421f54292400f80020d6c00780a71692150c00a915509de1f2422094bf274e2d6a007c0010d5a0d6c1958345001e1e4c3e49341044e454402d803b014e004c2a18069168a308c3718b430c2e0054a5b84ef081602fc59f859d0b6e4db43a440138002008c1ad400f80021ab41ad87d30026003c053805b025e4a92007c345138a007c009832b00024034356835b0dde003c5ae80151af617dc1ee400f80020d6ca40931316aa02545a6801507fa003c583401f80262d145a18001079a2ae41a2900d0d5a0d6c70c83d5003e089c9a087970f7a008e8aa8014803f308c3c887df003e0a54aab88ff0b32559c59f401f80020d6c9bc8015078e527c580401380021ab41ad8345065614e42a1805b014e024c5a286e32b0e308c0098b3f1686167438684ef0029004e3c8900d0f5255a41a1859900ee2d0a007c40d00a1000601480910002004c00780010ab201146db80a90d0e00a412a801f0062008ca0c8e5906b1004e0158e21083200bc2ac8be9018a01140188023036200dc6f0400f800215640228db7005e5134018802b1c4211340118029025a171c07d8610800300040228023005204b40098043061201a41a0813b009e1a0c0268af50422012c02c9063044a003c05582cf0331004e0158d8c800300ac011802900261584034851517d2013c20c8001004a3af2000c02b0ac2145420c802900d2013c5f48023000200961088350800300042b0802900d2013c0128023006602ac03186870db223643ff805500e500ce014802300d21a1c0278e04804b00a40348687009e00bc01182d11c09000601585610a2a10640148069009e145c5f4802f289a011401180eb004a00cc2748af5000100ce0148a1b004500ae014805c8047015c0158575004601bc520800701c1008e01180290122038a011c02b07d6004c01181590082014c7b380330809014e009802302b20104015802f0d4e14f47a4812f149629a406083cd132d008e01583eb00a6008c7b340338ac200a4226803280a701bc03240458ac200a4036803380ba1452011c561005201a43428022805700cc0158559008a014c00f405d8d0a01a2029c029088e1d740694045800e129c0704033806600ac00385590052038c2c640338062092c9a380318b2e00a602b8053006201bc014804500260104041802f00be15a401a80a507d63d9c03286a70146006c01983cd01ba292c25e837280a700a420c842900ae1b9436d805300ba0844070806b0a2e50e4088806080d7015c02e821101c200a420c8429006a1a3c27d802501723ab406a405d80521064214805f06a100c622380298dca147409186e50a2a017c02e844f00b2023c372805d089e016428a804b023a004c349868f0db6014c01a8029015a1a7c035402980ae020c037805d089e017c02582d307d6004c2b4944d2a5e00a47b39586805315a4353822321ca14f401880290b6e3f9a02ec6e500de145427c84fb00be00940178057006a0b440c79415094e02c41f880cf0276039a005c035265a13849c8805d001500f601e861d0c26015c0418a65017608b201ec6210f3200f4044859b0656))) (q (q (ReplayFast.packedGroup 3 0x16c1ad800d8d6213b4097801280170094479400980ae001452f800106b6000c01a8057001224341164009800e0f44004801f081a000c01e80350126015c4ae805b0e8e032452e400980ae2952003c00713da27e402f800513de01bc4618057013e024c0018023004a002c27093c901022aa4a9e89971e89001e000800513de01bc461835b000e10344f280030132027430989f90e0a016a003c00300de230c4fc809d00020d6c2a1805b004600b2002c0d7000701bc001800511fa23e400388f71c5a23a4a148014800f001404185d88007001404185d9000a0b4c0008009000a23cc006860f011a23f404188f70006) (ReplayFast.packedGroup 2 0x1c04f8b5700fa1a0403f85a08017000c00380851695002601a8002800f000c0578009000e000c037802f0a7214d400788f08013002c0048007001a0004001803501261ac4195806f11fa0084007c74709e90036001803501260024003802f001a016a005c0010012000c01a800500de001c049800b11e6)) (q (ReplayFast.packedGroup 1 0x24001800102360062000c0010c7e000a000c0030002002404e805b001600341ad8007001e18240088b051682009c5ad401180120242007c9c5001b) (ReplayFast.packedGroup 0 0x83000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43754 : (runProg 6 (evenMask 217) (s43754,get4 s43754 0) p43754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h47 h64 h69 h78 h84 h96 h99 h100 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s43754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3787,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u78 Z797 78),Z5368,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5814,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6512,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4449 u32 32) u96 96),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u84 Z1007 84),Z5475,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6012,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),(R Z6710 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z456,Z4852,Z456,Z456⟩,⟨(R u71 Z1171 71),(R (R Z5601 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2131 u109 109),Z6178,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3319,(R Z7078 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z583,(R (R Z5241 u32 32) u96 96),Z583,Z583⟩,⟨Z1376,Z5738,Z1376,Z1376⟩,⟨Z2484,Z6346,Z2484,Z2484⟩,⟨Z3521,(R Z7568 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z5391 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1749 100),Z5844,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2836,(R Z6552 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z316 7),(R Z4639 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1047,Z5500,Z1047,Z1047⟩,⟨(R u7 Z1987 7),Z6050,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),Z6779,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z483 78),Z4871,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u84 Z1221 84),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2210 u35 35) u47 47),(R Z6218 u108 108),(R (R Z2210 u35 35) u47 47),(R (R Z2210 u35 35) u47 47)⟩,⟨Z3357,(R Z7164 u47 47),Z3357,Z3357⟩⟩,⟨⟨Z625,Z5278,Z625,Z625⟩,⟨(R u84 Z1428 84),Z5758,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2524 57),(R Z6394 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3598,Z7659,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z903 84),(R Z5412 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 (R u99 Z1799 99) 100),(R (R Z5865 u117 117) u127 127),(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,⟨Z2884,(R Z6594 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z341 7),(R Z4783 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1082,(R (R Z5518 u32 32) u96 96),Z1082,Z1082⟩,⟨(R Z2052 u36 36),Z6102,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z3069 u127 127),Z6886,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z525,Z4895,Z525,Z525⟩,⟨(R u121 Z1279 121),(R (R Z5633 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,Z6260,Z2254,Z2254⟩,⟨Z3420,(R (R Z7253 u28 28) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5305,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1490,Z5777,Z1490,Z1490⟩,⟨(R (R Z2586 u54 54) u58 58),Z6432,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3690,(R (R Z7757 u28 28) u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4263 u32 32) u96 96),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z943,(R (R Z5438 u32 32) u96 96),Z943,Z943⟩,⟨Z1894,Z5974,Z1894,Z1894⟩,⟨(R Z2926 u116 116),Z6672,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4813 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),(R (R Z5565 u109 109) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2073 100),Z6136,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 Z3200 126),Z6976,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z551,(R Z5214 u109 109),Z551,Z551⟩,⟨Z1341,(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),Z1341,Z1341⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6308,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3470,(R (R Z7450 u28 28) u47 47),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z746 71),Z5337,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1574 u32 32),(R (R Z5795 u109 109) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u99 Z2658 99),Z6476,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3735,(R (R Z7794 u47 47) u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3800,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,Z5373,Z811,Z811⟩,⟨(R u65 Z1704 65),(R (R Z5819 u109 109) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2813 126),(R Z6520 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4459 u32 32) u96 96),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1017 84),(R Z5480 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1962,(R Z6020 u47 47),Z1962,Z1962⟩,⟨(R u121 Z2958 121),Z6733,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4856,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1177,(R (R Z5605 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2151,Z6186,Z2151,Z2151⟩,⟨Z3325,Z7102,Z3325,Z3325⟩⟩,⟨⟨Z593,(R (R Z5245 u32 32) u96 96),Z593,Z593⟩,⟨Z1381,Z5744,Z1381,Z1381⟩,⟨Z2495,Z6356,Z2495,Z2495⟩,⟨Z3547,(R Z7591 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3837,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,(R Z5395 u109 109),Z882,Z882⟩,⟨(R u100 Z1753 100),(R Z5853 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2840,(R (R Z6562 u28 28) u116 116),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z322 71),Z4683,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1054,(R (R Z5505 u117 117) u127 127),Z1054,Z1054⟩,⟨(R u71 Z2012 71),Z6058,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3029 57),(R Z6791 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z490,(R Z4875 u127 127),Z490,Z490⟩,⟨Z1235,(R (R (R Z5621 u32 32) u96 96) u117 117),Z1235,Z1235⟩,⟨(R (R Z2215 u35 35) u47 47),(R Z6226 u116 116),(R (R Z2215 u35 35) u47 47),(R (R Z2215 u35 35) u47 47)⟩,⟨Z3375,(R Z7192 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z637,Z5283,Z637,Z637⟩,⟨(R u84 Z1435 84),(R Z5762 u109 109),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2542 121),Z6402,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R Z7723 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z907,(R Z5417 u127 127),Z907,Z907⟩,⟨(R u100 (R u99 Z1848 99) 100),(R Z5869 u117 117),(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6608,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4792,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1103,(R Z5538 u117 117),Z1103,Z1103⟩,⟨(R Z2056 u36 36),Z6112,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6890,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z532,(R Z4899 u117 117),Z532,Z532⟩,⟨(R u30 Z1294 30),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2266 u36 36),(R Z6280 u108 108),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3427,(R (R Z7287 u47 47) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5309 u117 117) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1498 u94 94),Z5781,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2611,(R Z6440 u47 47),Z2611,Z2611⟩,⟨Z3707,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4377,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z948 84),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1919 u69 69) u109 109),Z5982,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R Z2930 u116 116),(R Z6682 u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4827 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1141 7),Z5572,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2080,Z6150,Z2080,Z2080⟩,⟨(R u126 Z3205 126),Z7008,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z559,(R (R Z5222 u32 32) u96 96),Z559,Z559⟩,⟨Z1358,Z5708,Z1358,Z1358⟩,⟨(R (R Z2448 u109 109) u127 127),Z6316,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3488,(R (R Z7483 u47 47) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z754,(R (R Z5343 u32 32) u96 96),Z754,Z754⟩,⟨(R Z1600 u96 96),Z5799,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2668,(R Z6484 u47 47),Z2668,Z2668⟩,⟨Z3756,(R (R Z7813 u108 108) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z828 1),Z5379,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1735 u36 36),(R Z5829 u109 109),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2821 u117 117),(R Z6528 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4523 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5488,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1971,Z6028,Z1971,Z1971⟩,⟨(R u121 Z2962 121),(R Z6746 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4862,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1205 u20 20),(R (R (R Z5609 u32 32) u96 96) u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6194 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3335,(R (R Z7134 u28 28) u47 47),Z3335,Z3335⟩⟩,⟨⟨(R Z597 u108 108),Z5266,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1389,Z5750,Z1389,Z1389⟩,⟨(R Z2503 u108 108),(R Z6364 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3560,(R (R Z7595 u28 28) u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),Z5401,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1757,(R Z5857 u117 117),Z1757,Z1757⟩,⟨Z2858,Z6572,Z2858,Z2858⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4771 u32 32) u96 96),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5510 u32 32) u96 96),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u71 Z2019 71),Z6066,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R Z6839 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z514,Z4884,Z514,Z514⟩,⟨Z1256,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1256,Z1256⟩,⟨(R u99 Z2233 99),Z6236,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3382,(R Z7200 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z683 78),(R Z5289 u109 109),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1447,(R (R Z5767 u109 109) u127 127),Z1447,Z1447⟩,⟨Z2560,(R Z6410 u28 28),Z2560,Z2560⟩,⟨Z3641,(R Z7736 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3997 u32 32) u96 96),Z87,Z87⟩,⟨Z915,(R Z5427 u117 117),Z915,Z915⟩,⟨Z1871,Z5956,Z1871,Z1871⟩,⟨Z2907,(R Z6620 u47 47),Z2907,Z2907⟩⟩,⟨⟨(R u71 Z365 71),Z4797,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1114,(R Z5547 u117 117),Z1114,Z1114⟩,⟨(R u100 Z2061 100),Z6120,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z3119 u116 116),Z6895,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z541 u67 67),Z5193,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1316,(R (R Z5641 u32 32) u96 96),Z1316,Z1316⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6288 u116 116),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3434,(R Z7322 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5314 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5785 u117 117) u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2617,Z6448,Z2617,Z2617⟩,⟨Z3713,(R Z7773 u47 47),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4429 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z961,(R Z5463 u127 127),Z961,Z961⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z5990 u28 28),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z2946 57),(R (R Z6690 u47 47) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4831 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),Z5578,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),(R Z6160 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7038,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z570 u28 28),Z5230,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1365 u28 28),(R Z5717 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2452 u127 127),Z6330,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3498,(R Z7491 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z5347 u32 32) u96 96),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5803 u117 117),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6492,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3762,(R (R Z7843 u47 47) u108 108),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z5383,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1740 100),(R Z5835 u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2828,(R Z6536 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z310 7),(R Z4559 u109 109),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1032,Z5496,Z1032,Z1032⟩,⟨Z1975,Z6040,Z1975,Z1975⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6759,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z479 78),Z4866,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u84 Z1209 84),(R (R (R Z5613 u32 32) u96 96) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2186 u108 108),Z6202,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3351,(R Z7150 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z618,Z5274,Z618,Z618⟩,⟨Z1393,Z5754,Z1393,Z1393⟩,⟨Z2507,Z6382,Z2507,Z2507⟩,⟨Z3572,(R Z7643 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z897,(R Z5408 u117 117),Z897,Z897⟩,⟨(R u100 (R u99 Z1793 99) 100),(R Z5861 u127 127),(R u100 (R u99 Z1793 99) 100),(R u100 (R u99 Z1793 99) 100)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6586 u108 108),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4779,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1077,(R (R Z5514 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2030,Z6084,Z2030,Z2030⟩,⟨(R u121 Z3048 121),(R (R Z6879 u108 108) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z519,Z4889,Z519,Z519⟩,⟨(R u121 Z1271 121),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2246,Z6250,Z2246,Z2246⟩,⟨Z3388,(R Z7217 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z693 78),Z5298,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1461,Z5772,Z1461,Z1461⟩,⟨(R (R Z2581 u54 54) u58 58),Z6418,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3672,(R (R Z7745 u28 28) u47 47),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z141,Z4231,Z141,Z141⟩,⟨(R Z938 u20 20),(R (R Z5434 u32 32) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1883,Z5964,Z1883,Z1883⟩,⟨Z2914,(R Z6660 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z369 71),Z4807,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1126 u94 94),Z5552,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2068 100),Z6128,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6899 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z546,Z5205,Z546,Z546⟩,⟨(R Z1337 u94 94),(R (R Z5645 u32 32) u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2386 126),Z6298,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,(R Z7408 u47 47),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z739 71),Z5324,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1565,(R Z5789 u109 109),Z1565,Z1565⟩,⟨(R Z2637 u35 35),(R Z6456 u28 28),(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3722,(R Z7788 u47 47),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4441 u32 32) u96 96),Z247,Z247⟩,⟨(R u84 Z999 84),(R Z5469 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1931,Z5998,Z1931,Z1931⟩,⟨(R u121 Z2950 121),(R (R Z6702 u47 47) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4835 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1163 71),(R Z5586 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z6168,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3302 126),(R Z7049 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z575,(R (R Z5237 u32 32) u96 96),Z575,Z575⟩,⟨Z1372,Z5723,Z1372,Z1372⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6338 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3505,(R Z7558 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z785 78),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5807 u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2732,Z6500,Z2732,Z2732⟩,⟨Z3778,(R (R (R Z7849 u47 47) u108 108) u116 116),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u78 Z799 78),Z5370,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5815 u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6514,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4451 u32 32) u96 96),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u84 Z1008 84),Z5476,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1951,(R Z6014 u108 108),Z1951,Z1951⟩,⟨(R u121 Z2955 121),(R Z6712 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z460,Z4853,Z460,Z460⟩,⟨(R u71 Z1172 71),(R (R Z5602 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z6180,Z2136,Z2136⟩,⟨Z3320,(R Z7080 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z584,(R (R Z5242 u32 32) u96 96),Z584,Z584⟩,⟨Z1377,Z5740,Z1377,Z1377⟩,⟨Z2488,Z6348,Z2488,Z2488⟩,⟨Z3524,(R Z7578 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R Z5392 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1750 100),(R Z5846 u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2837,(R (R Z6554 u28 28) u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z317 7),(R Z4659 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1049,(R Z5502 u127 127),Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z6052,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z6784,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4872 u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1224,(R (R Z5618 u32 32) u96 96),Z1224,Z1224⟩,⟨(R Z2212 u47 47),(R Z6220 u108 108),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3359,(R Z7165 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z626 78),Z5280,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u84 Z1429 84),Z5759,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2525 57),(R Z6396 u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3609,(R (R Z7683 u108 108) u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),(R Z5413 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 Z1805 99),Z5866,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2885,(R Z6596 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4786 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1084 30),(R (R Z5519 u32 32) u96 96),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2053 u36 36),Z6104,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3071,Z6887,Z3071,Z3071⟩⟩,⟨⟨Z526,Z4896,Z526,Z526⟩,⟨(R u121 Z1280 121),(R (R (R Z5634 u32 32) u96 96) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2255,Z6264,Z2255,Z2255⟩,⟨Z3422,(R (R Z7255 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5306 u127 127),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1495 u94 94),(R Z5778 u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2607 u116 116),(R Z6434 u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3691,(R (R Z7759 u28 28) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4313,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z944 84),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1895,Z5976,Z1895,Z1895⟩,⟨(R Z2927 u116 116),(R Z6674 u108 108),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4819,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1135 7),Z5566,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2074 100),Z6138,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3201 126),(R Z6992 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z553,Z5219,Z553,Z553⟩,⟨Z1352,(R (R Z5650 u32 32) u96 96),Z1352,Z1352⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6310 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3471,(R (R Z7451 u28 28) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z748 71),Z5338,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1577 u32 32),Z5796,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u99 Z2659 99),(R Z6478 u108 108),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3737,(R Z7796 u116 116),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3801,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),Z5375,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R (R Z5824 u109 109) u117 117),Z1712,Z1712⟩,⟨(R u126 Z2815 126),(R Z6522 u47 47),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4461 u32 32) u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5483 u109 109),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1963,(R Z6022 u116 116),Z1963,Z1963⟩,⟨(R u121 Z2959 121),Z6739,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z469,Z4857,Z469,Z469⟩,⟨Z1182,(R (R Z5606 u32 32) u96 96),Z1182,Z1182⟩,⟨(R (R Z2157 u46 46) u58 58),Z6188,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3326,Z7113,Z3326,Z3326⟩⟩,⟨⟨(R Z594 u108 108),(R (R (R Z5246 u32 32) u96 96) u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1384,Z5745,Z1384,Z1384⟩,⟨Z2500,Z6358,Z2500,Z2500⟩,⟨Z3548,(R Z7592 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3839,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),(R (R Z5396 u109 109) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1754 100),Z5854,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2847,(R Z6566 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u71 Z330 71),(R Z4691 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1060,Z5506,Z1060,Z1060⟩,⟨(R u71 Z2013 71),Z6060,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3030 57),Z6792,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z493,(R Z4876 u109 109),Z493,Z493⟩,⟨(R u57 Z1239 57),(R (R Z5622 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u99 Z2226 99),(R Z6228 u116 116),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3376,Z7193,Z3376,Z3376⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z5284 u127 127),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1436,(R (R Z5764 u109 109) u117 117),Z1436,Z1436⟩,⟨(R u121 Z2547 121),Z6404,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,(R (R Z7727 u47 47) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z908,(R (R Z5418 u32 32) u96 96),Z908,Z908⟩,⟨(R u100 (R u99 Z1851 99) 100),(R (R Z5871 u117 117) u127 127),(R u100 (R u99 Z1851 99) 100),(R u100 (R u99 Z1851 99) 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6610,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4793,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1105,Z5544,Z1105,Z1105⟩,⟨(R u100 Z2057 100),Z6114,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6891 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z535,Z4901,Z535,Z535⟩,⟨Z1296,(R (R Z5638 u32 32) u96 96),Z1296,Z1296⟩,⟨(R Z2267 u36 36),(R Z6282 u47 47),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3428,(R (R Z7288 u108 108) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),Z5310,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1499,(R Z5782 u127 127),Z1499,Z1499⟩,⟨(R Z2612 u116 116),(R Z6442 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3708,(R (R Z7767 u28 28) u47 47),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4389 u109 109),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z950 84),Z5459,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5984,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u57 Z2939 57),(R Z6684 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4828 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1143 7),(R Z5573 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z6152,Z2083,Z2083⟩,⟨(R u126 Z3207 126),Z7022,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z561,Z5224,Z561,Z561⟩,⟨Z1361,Z5710,Z1361,Z1361⟩,⟨(R Z2449 u109 109),Z6318,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3489,(R (R Z7484 u108 108) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z758,(R (R (R Z5344 u32 32) u96 96) u109 109),Z758,Z758⟩,⟨(R (R Z1601 u96 96) u127 127),Z5800,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2671,(R Z6486 u116 116),Z2671,Z2671⟩,⟨Z3758,(R Z7816 u47 47),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3808,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),Z5380,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1736 u36 36),(R (R Z5832 u109 109) u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2825,Z6530,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),Z4527,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5492,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1972,Z6030,Z1972,Z1972⟩,⟨(R u121 Z2963 121),Z6749,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z476,Z4863,Z476,Z476⟩,⟨(R Z1206 u32 32),(R (R Z5610 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2171,(R Z6196 u28 28),Z2171,Z2171⟩,⟨Z3337,Z7140,Z3337,Z3337⟩⟩,⟨⟨(R Z598 u108 108),Z5268,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1390,(R Z5751 u127 127),Z1390,Z1390⟩,⟨Z2504,Z6368,Z2504,Z2504⟩,⟨Z3563,(R Z7596 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z5403,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1758,(R Z5858 u117 117),Z1758,Z1758⟩,⟨(R (R Z2872 u117 117) u127 127),Z6580,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z334,Z4774,Z334,Z334⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5511 u32 32) u96 96),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6068,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3034 57),(R (R Z6845 u28 28) u47 47),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z515,Z4886,Z515,Z515⟩,⟨(R u121 Z1265 121),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2238 u108 108),Z6240,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3384,Z7201,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z685 78),(R Z5290 u109 109),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u30 Z1449 30),Z5768,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2563,(R Z6412 u28 28),Z2563,Z2563⟩,⟨Z3661,(R (R Z7737 u28 28) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3999 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R Z5430 u127 127),Z917,Z917⟩,⟨Z1873,Z5958,Z1873,Z1873⟩,⟨Z2908,(R Z6622 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4800 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1118,Z5548,Z1118,Z1118⟩,⟨(R u100 Z2062 100),Z6122,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z3120 u108 108),Z6896,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z5195 u32 32) u96 96),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1322,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1322,Z1322⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6292,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3437,Z7337,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z722 7),Z5317,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u30 (R Z1521 u14 14) 30) u32 32),Z5786,(R (R u30 (R Z1521 u14 14) 30) u32 32),(R (R u30 (R Z1521 u14 14) 30) u32 32)⟩,⟨Z2620,Z6450,Z2620,Z2620⟩,⟨Z3716,Z7775,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4431 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z969 u67 67),Z5466,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1924,(R Z5992 u28 28),Z1924,Z1924⟩,⟨(R u57 Z2947 57),(R (R Z6694 u108 108) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4832 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1149 7),(R Z5580 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2097 57),(R Z6162 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7043 u28 28),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z572 u28 28),(R Z5231 u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1368,Z5718,Z1368,Z1368⟩,⟨(R (R Z2453 u109 109) u127 127),Z6332,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3500,(R Z7522 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z5348 u32 32) u96 96) u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1605 u127 127),Z5804,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6494 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3763,(R (R Z7844 u108 108) u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z5384,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1741 100),Z5840,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2829,(R Z6538 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z311 7),(R Z4575 u117 117),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1038,Z5497,Z1038,Z1038⟩,⟨Z1976,Z6044,Z1976,Z1976⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6760 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z480,(R Z4867 u127 127),Z480,Z480⟩,⟨Z1212,(R (R Z5614 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2187,Z6212,Z2187,Z2187⟩,⟨Z3352,Z7158,Z3352,Z3352⟩⟩,⟨⟨(R Z620 u14 14),Z5275,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1422 84),Z5755,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2509 57),(R Z6386 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,(R Z7656 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z899,Z5409,Z899,Z899⟩,⟨(R u100 (R u99 Z1794 99) 100),(R Z5862 u127 127),(R u100 (R u99 Z1794 99) 100),(R u100 (R u99 Z1794 99) 100)⟩,⟨(R Z2876 u127 127),(R Z6588 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4780 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u30 Z1078 30),(R (R Z5515 u32 32) u96 96),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2038,(R Z6086 u108 108),Z2038,Z2038⟩,⟨(R u121 Z3058 121),(R Z6880 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z520,Z4891,Z520,Z520⟩,⟨(R u121 Z1274 121),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,Z6252,Z2248,Z2248⟩,⟨Z3413,(R Z7223 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z696 78),Z5301,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1484,Z5774,Z1484,Z1484⟩,⟨(R (R Z2582 u54 54) u58 58),Z6426,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3675,(R (R Z7746 u28 28) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4239 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),(R (R (R Z5435 u32 32) u96 96) u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1885,Z5968,Z1885,Z1885⟩,⟨Z2920,(R Z6664 u47 47),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z370 71),Z4810,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1127 u94 94),(R Z5559 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2069 100),(R Z6130 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z3195 126),Z6900,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z547,(R Z5207 u127 127),Z547,Z547⟩,⟨Z1338,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1338,Z1338⟩,⟨(R u126 Z2388 126),Z6300,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,(R Z7413 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z740 71),Z5325,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1566,(R Z5790 u109 109),Z1566,Z1566⟩,⟨(R u99 Z2651 99),Z6458,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3729,(R (R Z7791 u47 47) u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4443 u32 32) u96 96),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1001 84),Z5470,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1937,Z6006,Z1937,Z1937⟩,⟨(R u121 Z2951 121),(R (R Z6704 u47 47) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,(R (R Z4836 u32 32) u96 96),Z436,Z436⟩,⟨(R u71 Z1165 71),(R (R Z5598 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z6172,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3304 126),(R Z7051 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z577,(R (R Z5238 u32 32) u96 96),Z577,Z577⟩,⟨Z1373,(R (R Z5731 u109 109) u127 127),Z1373,Z1373⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6340 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3506,(R (R Z7561 u47 47) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u78 Z788 78),(R Z5365 u109 109),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1692 65),Z5808,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,Z6502,Z2735,Z2735⟩,⟨Z3780,(R (R Z7851 u108 108) u116 116),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3795,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z802,Z5371,Z802,Z802⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5816 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u126 Z2809 126),Z6516,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R Z4453 u32 32) u96 96) u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1010 84),Z5478,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1954,(R Z6016 u108 108),Z1954,Z1954⟩,⟨(R u121 Z2956 121),Z6713,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4854,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u71 Z1174 71),(R (R Z5603 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2138,Z6182,Z2138,Z2138⟩,⟨Z3322,Z7090,Z3322,Z3322⟩⟩,⟨⟨Z586,(R (R (R Z5243 u32 32) u96 96) u117 117),Z586,Z586⟩,⟨Z1378,Z5741,Z1378,Z1378⟩,⟨Z2489,Z6350,Z2489,Z2489⟩,⟨Z3545,(R Z7588 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3833,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z859,(R (R Z5393 u109 109) u117 117),Z859,Z859⟩,⟨(R u100 Z1751 100),Z5850,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2838,(R (R Z6558 u28 28) u47 47),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z320 71),Z4663,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1050,(R Z5503 u117 117),Z1050,Z1050⟩,⟨(R u71 Z2007 71),Z6054,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),Z6788,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z485 78),Z4873,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u84 Z1227 84),(R (R Z5619 u32 32) u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2213 u35 35),(R Z6222 u47 47),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3372,Z7166,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z628 78),(R Z5281 u117 117),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1430,(R Z5760 u127 127),Z1430,Z1430⟩,⟨(R u121 Z2535 121),Z6398,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,(R (R Z7693 u28 28) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),Z5415,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5867 u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2888,Z6598,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z343 7),Z4789,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u30 Z1087 30),(R (R (R Z5520 u32 32) u96 96) u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2054,Z6108,Z2054,Z2054⟩,⟨(R (R Z3092 u58 58) u64 64),Z6888,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z529,(R Z4897 u127 127),Z529,Z529⟩,⟨Z1288,(R (R Z5635 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2258,Z6272,Z2258,Z2258⟩,⟨Z3424,(R Z7261 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5307 u117 117),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1496 u94 94),(R Z5779 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2608 u116 116),(R Z6436 u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3694,(R (R Z7760 u28 28) u47 47),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4319 u32 32) u96 96),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u84 Z945 84),(R (R Z5440 u32 32) u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1897,Z5978,Z1897,Z1897⟩,⟨Z2928,(R Z6678 u47 47),Z2928,Z2928⟩⟩,⟨⟨(R u1 Z398 1),Z4821,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1137 7),Z5567,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2075 100),Z6146,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 Z3202 126),(R (R Z6997 u28 28) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z555,Z5220,Z555,Z555⟩,⟨Z1353,(R (R (R Z5651 u32 32) u96 96) u127 127),Z1353,Z1353⟩,⟨Z2432,(R Z6312 u28 28),Z2432,Z2432⟩,⟨Z3472,(R Z7457 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5341 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1590,Z5797,Z1590,Z1590⟩,⟨(R Z2661 u116 116),(R Z6480 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3738,(R Z7809 u47 47),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3803,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z5376,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R Z5825 u109 109),Z1729,Z1729⟩,⟨(R u126 Z2816 126),(R Z6524 u47 47),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4463 u32 32) u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5484 u109 109) u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1966,(R Z6024 u116 116),Z1966,Z1966⟩,⟨(R u121 Z2960 121),Z6743,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z470,Z4859,Z470,Z470⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R (R Z5607 u32 32) u96 96) u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6190,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3327,Z7123,Z3327,Z3327⟩⟩,⟨⟨(R Z595 u108 108),Z5259,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1387,(R Z5746 u127 127),Z1387,Z1387⟩,⟨(R Z2501 u108 108),Z6360,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3550,(R (R Z7593 u28 28) u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3840,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z886 u20 20),Z5397,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1755,Z5855,Z1755,Z1755⟩,⟨Z2848,(R Z6568 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z331 71),(R Z4711 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1070 u69 69),(R Z5507 u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6062 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3031 57),(R Z6802 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z499,(R Z4877 u109 109),Z499,Z499⟩,⟨(R u57 Z1242 57),(R (R Z5623 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2228,Z6230,Z2228,Z2228⟩,⟨Z3378,Z7197,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z679 78),(R Z5285 u109 109),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u84 Z1440 84),(R Z5765 u109 109),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2548 121),Z6406,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,(R (R Z7728 u108 108) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,Z5420,Z909,Z909⟩,⟨(R u100 Z1857 100),(R Z5872 u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6614 u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4794,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1108,Z5545,Z1108,Z1108⟩,⟨Z2058,Z6116,Z2058,Z2058⟩,⟨Z3104,Z6892,Z3104,Z3104⟩⟩,⟨⟨Z538,(R Z4902 u127 127),Z538,Z538⟩,⟨(R u30 Z1305 30),(R (R (R Z5639 u32 32) u96 96) u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2268 u36 36),(R Z6284 u47 47),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3430,(R Z7289 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z713 7),(R Z5311 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5783 u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2613,(R Z6444 u116 116),Z2613,Z2613⟩,⟨Z3710,(R (R Z7768 u28 28) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4405 u117 117),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z952 84),(R Z5460 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z5986,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z2940 57),Z6686,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4829 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1145 7),Z5575,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R Z6154 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7024 u47 47),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z564,(R Z5227 u109 109),Z564,Z564⟩,⟨(R Z1363 u28 28),Z5711,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6320,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3491,(R Z7485 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z765,(R (R Z5345 u32 32) u96 96),Z765,Z765⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5801 u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2677,(R Z6488 u116 116),Z2677,Z2677⟩,⟨Z3759,(R (R Z7838 u108 108) u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3821,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z5381 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1738 u36 36),(R (R Z5833 u109 109) u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2826,Z6532,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z306 7),Z4531,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1023,Z5494,Z1023,Z1023⟩,⟨Z1973,Z6032,Z1973,Z1973⟩,⟨(R u121 Z2964 121),Z6750,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4864 u117 117),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5611 u32 32) u96 96),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2183 u108 108),Z6198,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3339,(R Z7141 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z599,Z5270,Z599,Z599⟩,⟨Z1391,(R Z5752 u127 127),Z1391,Z1391⟩,⟨(R Z2505 u108 108),Z6370,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3564,(R Z7601 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),Z5405,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1763,(R (R Z5859 u117 117) u127 127),Z1763,Z1763⟩,⟨(R (R Z2873 u117 117) u127 127),Z6582,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4775,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5512 u32 32) u96 96),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6080,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z3046 121),(R Z6852 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z517,Z4887,Z517,Z517⟩,⟨(R u121 Z1268 121),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2243,Z6244,Z2243,Z2243⟩,⟨Z3385,(R Z7205 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z5291 u109 109) u127 127),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u30 Z1450 30),Z5769,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2570,Z6414,Z2570,Z2570⟩,⟨Z3663,(R (R Z7739 u28 28) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4203 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z932,(R (R Z5432 u32 32) u96 96),Z932,Z932⟩,⟨Z1876,Z5960,Z1876,Z1876⟩,⟨Z2912,Z6626,Z2912,Z2912⟩⟩,⟨⟨(R u71 Z367 71),Z4803,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1123 u94 94),Z5549,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2064,Z6124,Z2064,Z2064⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6897 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z544 u67 67),Z5198,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1328,(R (R (R Z5643 u32 32) u96 96) u117 117),Z1328,Z1328⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6294,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3439,(R (R Z7392 u47 47) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z733 71),Z5318,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,(R Z5787 u127 127),Z1553,Z1553⟩,⟨(R Z2634 u35 35),Z6452,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3718,(R Z7785 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z997 84),Z5467,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1925,Z5994,Z1925,Z1925⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6698 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4833 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),(R Z5581 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2099 57),(R Z6164 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7044,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z573,Z5232,Z573,Z573⟩,⟨Z1369,Z5719,Z1369,Z1369⟩,⟨Z2454,(R Z6334 u108 108),Z2454,Z2454⟩,⟨Z3501,(R (R Z7527 u28 28) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z5349 u32 32) u96 96),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1659,Z5805,Z1659,Z1659⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z6496 u28 28),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨Z3775,(R Z7845 u108 108),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z5388,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,Z5841,Z1743,Z1743⟩,⟨Z2830,(R Z6548 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z314 7),(R Z4623 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1044,(R Z5498 u127 127),Z1044,Z1044⟩,⟨Z1977,Z6046,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6762 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z481,Z4869,Z481,Z481⟩,⟨(R u84 Z1215 84),(R (R Z5615 u32 32) u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2188 u108 108),Z6214,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3353,(R Z7160 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R Z621 u14 14),(R Z5276 u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1423,Z5756,Z1423,Z1423⟩,⟨(R u57 Z2512 57),(R Z6390 u47 47),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,(R Z7657 u47 47),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z901 84),Z5410,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 (R u99 Z1796 99) 100),(R Z5863 u117 117),(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6590 u47 47),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4781,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1079,(R (R Z5516 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2044,(R Z6092 u47 47),Z2044,Z2044⟩,⟨(R u121 Z3059 121),Z6884,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z522,Z4892,Z522,Z522⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2249,(R Z6254 u28 28),Z2249,Z2249⟩,⟨Z3415,(R Z7244 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5303 u117 117),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1485,(R Z5775 u117 117),Z1485,Z1485⟩,⟨(R Z2584 u58 58),Z6428,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3677,(R (R Z7755 u28 28) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4243,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z941 u20 20),(R (R Z5436 u32 32) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1888,Z5970,Z1888,Z1888⟩,⟨Z2924,(R Z6666 u116 116),Z2924,Z2924⟩⟩,⟨⟨Z386,Z4811,Z386,Z386⟩,⟨(R Z1128 u94 94),(R (R Z5562 u109 109) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2070,(R Z6132 u28 28),Z2070,Z2070⟩,⟨(R u126 Z3197 126),Z6926,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z548,(R (R Z5209 u32 32) u96 96),Z548,Z548⟩,⟨(R Z1339 u94 94),(R (R (R Z5647 u32 32) u96 96) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6304,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3447,Z7418,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5327 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1571,(R Z5793 u109 109),Z1571,Z1571⟩,⟨(R u99 Z2655 99),Z6460,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3730,(R (R Z7792 u108 108) u116 116),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4445 u32 32) u96 96),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1002 84),Z5471,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6008,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),(R Z6706 u47 47),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,(R (R (R Z4837 u32 32) u96 96) u127 127),Z440,Z440⟩,⟨(R u71 Z1167 71),(R (R Z5599 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z6174,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3315 u96 96) u127 127),Z7063,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z578,(R (R (R Z5239 u32 32) u96 96) u109 109),Z578,Z578⟩,⟨Z1374,(R Z5734 u117 117),Z1374,Z1374⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6342 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3517,(R (R Z7562 u108 108) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z791,Z5366,Z791,Z791⟩,⟨(R u65 Z1694 65),(R Z5810 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6504,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3782,(R (R Z7852 u47 47) u116 116),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z809 u96 96),(R Z5372 u127 127),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1703 65),(R Z5817 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2812 126),(R Z6518 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R Z4455 u32 32) u96 96) u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z1013 84),Z5479,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1957,(R Z6018 u47 47),Z1957,Z1957⟩,⟨(R u121 Z2957 121),Z6731,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4855 u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u71 Z1175 71),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2140,Z6184,Z2140,Z2140⟩,⟨Z3324,(R Z7097 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z589,(R (R Z5244 u32 32) u96 96),Z589,Z589⟩,⟨Z1379,(R Z5743 u117 117),Z1379,Z1379⟩,⟨Z2490,Z6354,Z2490,Z2490⟩,⟨Z3546,(R Z7589 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3835,Z35,Z35⟩,⟨Z864,(R Z5394 u109 109),Z864,Z864⟩,⟨(R u100 Z1752 100),(R Z5851 u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2839,(R (R Z6560 u28 28) u47 47),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z321 71),(R Z4671 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1051,(R Z5504 u117 117),Z1051,Z1051⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6056,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z3022 57),(R Z6789 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z486,Z4874,Z486,Z486⟩,⟨(R Z1232 u96 96),(R (R Z5620 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2214 u35 35) u47 47),(R Z6224 u47 47),(R (R Z2214 u35 35) u47 47),(R (R Z2214 u35 35) u47 47)⟩,⟨Z3373,Z7188,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z631 78),Z5282,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u84 Z1434 84),(R Z5761 u109 109),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2541 121),Z6400,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,(R Z7701 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),(R Z5416 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 (R u99 Z1845 99) 100),(R Z5868 u127 127),(R u100 (R u99 Z1845 99) 100),(R u100 (R u99 Z1845 99) 100)⟩,⟨Z2897,Z6600,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z344 7),Z4790,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1088,Z5535,Z1088,Z1088⟩,⟨(R Z2055 u36 36),Z6110,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6889,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z531,(R Z4898 u117 117),Z531,Z531⟩,⟨(R u30 Z1293 30),(R (R Z5636 u32 32) u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2261,Z6276,Z2261,Z2261⟩,⟨Z3425,(R Z7284 u47 47),Z3425,Z3425⟩⟩,⟨⟨Z705,(R Z5308 u117 117),Z705,Z705⟩,⟨(R Z1497 u94 94),Z5780,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2610 u116 116),(R Z6438 u47 47),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3696,(R (R (R Z7763 u28 28) u47 47) u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4371 u32 32) u96 96),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z947 84),(R (R Z5441 u32 32) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1898,Z5980,Z1898,Z1898⟩,⟨(R Z2929 u116 116),(R Z6680 u47 47),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u1 Z404 1),Z4824,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1139 7),(R Z5568 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2076,Z6148,Z2076,Z2076⟩,⟨(R u126 Z3204 126),(R (R Z6998 u28 28) u47 47),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z557,(R Z5221 u127 127),Z557,Z557⟩,⟨Z1355,(R (R (R Z5652 u32 32) u96 96) u127 127),Z1355,Z1355⟩,⟨Z2434,Z6314,Z2434,Z2434⟩,⟨Z3475,(R Z7458 u47 47),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5342 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1591,(R Z5798 u117 117),Z1591,Z1591⟩,⟨Z2667,(R Z6482 u47 47),Z2667,Z2667⟩,⟨Z3739,(R (R Z7812 u47 47) u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3805,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z5377,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u36 36),(R Z5826 u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2818 126),(R Z6526 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z4467 u32 32) u96 96) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5487 u109 109) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1969,Z6026,Z1969,Z1969⟩,⟨(R u121 Z2961 121),(R Z6744 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4861,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z5608 u32 32) u96 96),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6192,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3333,(R Z7128 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z596 u108 108),Z5265,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1388,(R (R Z5749 u117 117) u127 127),Z1388,Z1388⟩,⟨(R Z2502 u108 108),(R Z6362 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3551,(R (R Z7594 u28 28) u47 47),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),Z5398,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1756,(R Z5856 u127 127),Z1756,Z1756⟩,⟨Z2857,Z6570,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z332 71),Z4721,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5508 u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u71 Z2018 71),(R Z6064 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),(R Z6808 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z503,Z4883,Z503,Z503⟩,⟨(R u57 Z1248 57),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u99 Z2232 99),Z6232,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3380,(R Z7198 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5288 u109 109) u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1443 u96 96),(R Z5766 u109 109),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2556 u117 117),Z6408,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3637,(R Z7729 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z910,(R Z5423 u109 109),Z910,Z910⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z5954,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6618 u47 47),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4796,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1112,Z5546,Z1112,Z1112⟩,⟨Z2059,Z6118,Z2059,Z2059⟩,⟨(R (R Z3118 u108 108) u116 116),Z6893,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R Z540 u67 67),(R Z4903 u127 127),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5640 u32 32) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2313,(R Z6286 u116 116),Z2313,Z2313⟩,⟨Z3433,(R Z7292 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z716 7),(R Z5312 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5784 u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2614,Z6446,Z2614,Z2614⟩,⟨Z3712,(R Z7772 u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z4427 u32 32) u96 96),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z958,Z5462,Z958,Z958⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5988,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z2945 57),Z6688,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4830 u32 32) u96 96) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),(R Z5577 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z6158 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7032 u108 108) u116 116),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z567 u28 28),Z5228,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R Z1364 u28 28),Z5715,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6328,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3495,(R (R Z7486 u47 47) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z776,(R (R Z5346 u32 32) u96 96),Z776,Z776⟩,⟨(R (R Z1603 u96 96) u127 127),Z5802,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6490,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3760,(R Z7839 u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z5382 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1739 100),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2827,(R Z6534 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z308 7),(R Z4539 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1027,(R Z5495 u117 117),Z1027,Z1027⟩,⟨Z1974,Z6036,Z1974,Z1974⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6755,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z478 78),Z4865,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5612 u32 32) u96 96),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z2185 u108 108),Z6200,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3341,Z7147,Z3341,Z3341⟩⟩,⟨⟨Z615,(R Z5273 u117 117),Z615,Z615⟩,⟨Z1392,(R Z5753 u109 109),Z1392,Z1392⟩,⟨(R Z2506 u108 108),Z6380,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3569,(R (R Z7628 u108 108) u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z895,Z5406,Z895,Z895⟩,⟨(R u100 (R u99 Z1792 99) 100),Z5860,(R u100 (R u99 Z1792 99) 100),(R u100 (R u99 Z1792 99) 100)⟩,⟨(R Z2874 u117 117),Z6584,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z336 7),Z4777,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1076,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z6082,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3047 121),(R (R Z6878 u47 47) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z518,(R Z4888 u127 127),Z518,Z518⟩,⟨(R u121 Z1270 121),(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,Z6248,Z2245,Z2245⟩,⟨Z3386,(R Z7211 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z689 78),Z5296,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u30 Z1455 30),Z5771,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2576,Z6416,Z2576,Z2576⟩,⟨Z3671,(R Z7740 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4223 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,(R (R Z5433 u32 32) u96 96),Z935,Z935⟩,⟨Z1879,Z5962,Z1879,Z1879⟩,⟨Z2913,Z6656,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z368 71),Z4806,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1124 u94 94),(R Z5550 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2067 100),Z6126,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6898 u47 47),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z545 u67 67),Z5203,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1336 u94 94),(R (R Z5644 u32 32) u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6296,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3441,(R Z7407 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z736 71),Z5322,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1564,(R Z5788 u127 127),Z1564,Z1564⟩,⟨Z2635,(R Z6454 u28 28),Z2635,Z2635⟩,⟨Z3719,(R Z7787 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z998 84),Z5468,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1928,Z5996,Z1928,Z1928⟩,⟨(R u121 Z2949 121),(R Z6700 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4834 u32 32) u96 96) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),(R (R Z5583 u117 117) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2112 121),Z6166,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3301 126),Z7048,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z574,(R (R Z5236 u32 32) u96 96),Z574,Z574⟩,⟨Z1370,(R Z5721 u117 117),Z1370,Z1370⟩,⟨Z2472,(R Z6336 u108 108),Z2472,Z2472⟩,⟨Z3503,(R Z7535 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z5350 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u1 Z1666 1),(R Z5806 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2731,Z6498,Z2731,Z2731⟩,⟨Z3776,(R (R Z7846 u47 47) u116 116),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R Z5389 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,(R Z5842 u127 127),Z1746,Z1746⟩,⟨Z2833,(R Z6550 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4635 u109 109) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1046,(R Z5499 u117 117),Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z6048,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,Z6763,Z3018,Z3018⟩⟩,⟨⟨Z482,Z4870,Z482,Z482⟩,⟨(R u84 Z1220 84),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2189,Z6216,Z2189,Z2189⟩,⟨Z3355,(R Z7163 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z623 u14 14),(R Z5277 u109 109),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1424,(R Z5757 u117 117),Z1424,Z1424⟩,⟨(R u57 Z2518 57),(R Z6392 u47 47),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,(R Z7658 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z902 84),(R Z5411 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 (R u99 Z1797 99) 100),(R Z5864 u117 117),(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,⟨Z2878,(R Z6592 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z340 7),Z4782,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1081 30),(R (R (R Z5517 u32 32) u96 96) u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2045,(R Z6094 u116 116),Z2045,Z2045⟩,⟨(R u121 Z3060 121),Z6885,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z523,(R Z4893 u127 127),Z523,Z523⟩,⟨(R u121 Z1277 121),(R (R Z5632 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2252,(R Z6256 u28 28),Z2252,Z2252⟩,⟨Z3417,(R Z7248 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5304,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1487,Z5776,Z1487,Z1487⟩,⟨(R (R Z2585 u54 54) u58 58),Z6430,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3689,(R (R Z7756 u28 28) u47 47),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4261 u32 32) u96 96),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z942 u20 20),(R (R Z5437 u32 32) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1893,Z5972,Z1893,Z1893⟩,⟨(R Z2925 u116 116),(R Z6668 u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z387,(R Z4812 u127 127),Z387,Z387⟩,⟨Z1129,(R Z5563 u109 109),Z1129,Z1129⟩,⟨Z2071,Z6134,Z2071,Z2071⟩,⟨(R u126 Z3198 126),(R Z6961 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z550,Z5212,Z550,Z550⟩,⟨(R Z1340 u94 94),(R (R (R Z5648 u32 32) u96 96) u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2391 126),Z6306,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,(R Z7444 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z745 71),Z5335,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1572,(R Z5794 u109 109),Z1572,Z1572⟩,⟨(R u99 Z2656 99),Z6472,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3733,(R Z7793 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4447 u32 32) u96 96),Z270,Z270⟩,⟨(R u84 Z1004 84),(R Z5472 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6010,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),(R Z6708 u47 47),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z450,Z4849,Z450,Z450⟩,⟨(R u71 Z1169 71),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),Z6176,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,Z7077,Z3318,Z3318⟩⟩,⟨⟨Z580,(R (R Z5240 u32 32) u96 96),Z580,Z580⟩,⟨Z1375,Z5736,Z1375,Z1375⟩,⟨Z2482,(R Z6344 u116 116),Z2482,Z2482⟩,⟨Z3519,(R Z7565 u47 47),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z795 78),Z5367,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u65 Z1695 65),(R Z5812 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6510,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43754 ok43754)
