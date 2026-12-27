import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s32072 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12214919294) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 1026913082473742376) (lf 125906229469349) (lf 125906229469349)) (node (lf 5167996941) (lf 112163071557696) (lf 5167996941) (lf 5167996941)) (node (lf 9224480056518695862450) (lf 1130493676758532122) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 352267) (lf 117656804900950) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 9150620983040286703660) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973385299) (lf 868424) (lf 5973385299) (lf 5973385299)) (node (lf 3227927) (lf 1130534361642156102) (lf 3227927) (lf 3227927))) (node (node (lf 1812111379) (lf 1116992773615976476) (lf 1812111379) (lf 1812111379)) (node (lf 3557187605) (lf 8486511179185817124916) (lf 3557187605) (lf 3557187605)) (node (lf 123710025162911) (lf 1008922873220038740) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490145) (lf 6494001601647080685604) (lf 3490145) (lf 3490145))) (node (node (lf 10537361557) (lf 7084360464600666636328) (lf 10537361557) (lf 10537361557)) (node (lf 15235342531) (lf 1080981570527821910) (lf 15235342531) (lf 15235342531)) (node (lf 136355549855912) (lf 123153758896224) (lf 136355549855912) (lf 136355549855912)) (lf 837761898996252712))) (node (node (node (lf 1204359) (lf 963875882702389312) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 9150395803058917769260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6376005711) (lf 117660629778496) (lf 6376005711) (lf 6376005711)) (node (lf 16577781943) (lf 1130512369127571492) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293049477) (lf 1026943869403299936) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 864790089333997620) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 8456585288) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3522861) (lf 7305649318299359805448) (lf 3522861) (lf 3522861))) (node (node (lf 12147990677) (lf 8265060165114212745244) (lf 12147990677) (lf 12147990677)) (node (lf 4362510377) (lf 954865387798429754) (lf 4362510377) (lf 4362510377)) (node (lf 1859683) (lf 126458199326806) (lf 1859683) (lf 1859683)) (node (lf 3244399) (lf 7674737338654227218470) (lf 3244399) (lf 3244399))) (node (node (lf 10671579287) (lf 954863187835650088) (lf 10671579287) (lf 10671579287)) (node (lf 954875284410613892) (lf 125356540248164) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826572574823) (lf 1130485978969063432) (lf 69826572574823) (lf 69826572574823)) (lf 92368305897512))) (node (node (node (lf 2483134469) (lf 123154362794056) (lf 2483134469) (lf 2483134469)) (node (lf 3288670245) (lf 8265006130714777223212) (lf 3288670245) (lf 3288670245)) (node (lf 16040714439) (lf 8486511185782886891584) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 1130507971483648042) (lf 3187075) (lf 3187075))) (node (node (lf 385055) (lf 136348770959466) (lf 385055) (lf 385055)) (node (lf 91882494649641645491191848) (lf 1026919677798449204) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 53332287348809) (lf 13691076684) (lf 53332287348809) (lf 53332287348809)) (node (lf 3375425) (lf 7674701293364533772296) (lf 3375425) (lf 3375425))) (node (node (lf 12282224791) (lf 123155772080156) (lf 12282224791) (lf 12282224791)) (node (lf 1126002723126591642) (lf 105565331112000) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15369789637) (lf 1117010363788755030) (lf 15369789637) (lf 15369789637)) (node (lf 3473785) (lf 7674728344649111994430) (lf 3473785) (lf 3473785))) (node (node (lf 15101075613) (lf 8265006128515753967656) (lf 15101075613) (lf 15101075613)) (node (lf 1035945575865442438) (lf 1035930175722291258) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 62129856716849) (lf 1130493675819008012) (lf 62129856716849) (lf 62129856716849)) (lf 98965106786356))) (node (node (node (lf 581639) (lf 1008922874092453972) (lf 581639) (lf 581639)) (node (lf 32438747504683) (lf 963864885371519020) (lf 32438747504683) (lf 32438747504683)) (node (lf 132506252353743) (lf 112158642372680) (lf 132506252353743) (lf 132506252353743)) (node (lf 3293449) (lf 1130512370872401982) (lf 3293449) (lf 3293449))) (node (node (lf 3288473613) (lf 7822230220953321111580) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564863632) (lf 9150539922645040398388) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711950553) (lf 963886875604074580) (lf 16711950553) (lf 16711950553)) (node (lf 3244363) (lf 7969786150348663422988) (lf 3244363) (lf 3244363))) (node (node (lf 32437673631771) (lf 1080949679992946716) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015844192414) (lf 1117004869988712524) (lf 105015844192414) (lf 105015844192414)) (node (lf 15503777959) (lf 16107044970) (lf 15503777959) (lf 15503777959)) (node (lf 918820095219302428) (lf 8781623064364780814404) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 15235113123) (lf 8265096200508301541416) (lf 15235113123) (lf 15235113123)) (node (lf 12175202411205714526218) (lf 9150620990736868098106) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1666396739890462770) (lf 1130507970007253012) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1116991672963498036)))) (node (node (node (node (lf 548871) (lf 102261695397895) (lf 548871) (lf 548871)) (node (lf 125906229436549) (lf 9150666016837537234984) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713566560397) (lf 918839884214009920) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007221) (lf 1130507970409906202) (lf 2007221) (lf 2007221))) (node (node (lf 1400971) (lf 15301959780) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 94566456573996) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098997070630109380) (lf 1026943867054456904) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195163) (lf 1130534361910591562) (lf 3195163) (lf 3195163))) (node (node (lf 10403094675) (lf 7527136358968959959068) (lf 10403094675) (lf 10403094675)) (node (lf 134152566751396) (lf 8486529193584326639668) (lf 134152566751396) (lf 134152566751396)) (node (lf 123160269275294) (lf 9150611997831264501844) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424613) (lf 7969786163542802956324) (lf 3424613) (lf 3424613))) (node (node (lf 86321998758028) (lf 7896017203845363302440) (lf 86321998758028) (lf 86321998758028)) (node (lf 1613893) (lf 15302312036) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098538) (lf 9150621013826612281444) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 954855489039663144))) (node (node (node (lf 1335435) (lf 1008911878976176192) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 100067101442092) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731147) (lf 963875880487796800) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161176) (lf 1130534359360454692) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6346382602072256233604) (lf 1117015861950873696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 105565196386356) (lf 4228243499) (lf 4228243499)) (node (lf 119311441649815) (lf 8412670172889455689804) (lf 119311441649815) (lf 119311441649815)) (node (lf 3309873) (lf 6494001586253917896712) (lf 3309873) (lf 3309873))) (node (node (lf 14295670933) (lf 8855355975473992138780) (lf 14295670933) (lf 14295670933)) (node (lf 171528109326376) (lf 1080966177365033018) (lf 171528109326376) (lf 171528109326376)) (node (lf 6913024035) (lf 14362329174) (lf 6913024035) (lf 6913024035)) (node (lf 3408241) (lf 7969786166841337839658) (lf 3408241) (lf 3408241))) (node (node (lf 14966579351) (lf 1026920781873709096) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 126456052039782) (lf 1630279) (lf 1630279)) (node (lf 69826438291503) (lf 1130496974085505032) (lf 69826438291503) (lf 69826438291503)) (lf 11543085063))) (node (node (node (lf 13221568645) (lf 136348502523976) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824421) (lf 954857684640268332) (lf 97318121824421) (lf 97318121824421)) (node (lf 62127843434569) (lf 8486529200181396406336) (lf 62127843434569) (lf 62127843434569)) (node (lf 3252619) (lf 1130522265135022122) (lf 3252619) (lf 3252619))) (node (node (lf 1187979) (lf 7084306414808068325404) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645356941328) (lf 112162266251316) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 66526963769429) (lf 8412724216084984234060) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 7969876220142187741192) (lf 3547567) (lf 3547567))) (node (node (lf 7896026205551422750854) (lf 131951865233436) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823216705583) (lf 1491016) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 131956428636256) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3416479) (lf 8781541996272953114686) (lf 3416479) (lf 3416479))) (node (node (lf 15101075601) (lf 8855301938875533361192) (lf 15101075601) (lf 15101075601)) (node (lf 48933703852103) (lf 117660227125306) (lf 48933703852103) (lf 48933703852103)) (node (lf 202317723467824) (lf 1130507969470382092) (lf 202317723467824) (lf 202317723467824)) (lf 954862086377865268))) (node (node (node (lf 1630343) (lf 1080980467862077524) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 126455380754476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069898670284) (lf 1026937269984591944) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3244301) (lf 1130525565012131902) (lf 3244301) (lf 3244301))) (node (node (lf 5436219409) (lf 9150395794262824747036) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 8412679166894570913844) (lf 3557187619) (lf 3557187619)) (node (lf 794653) (lf 123159530176596) (lf 794653) (lf 794653)) (node (lf 3178833) (lf 7969885229540465754124) (lf 3178833) (lf 3178833))) (node (node (lf 10404224881745549475850) (lf 819749701456068648) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12953575601) (lf 1008922876978135124) (lf 12953575601) (lf 12953575601)) (node (lf 16711999717) (lf 16107159664) (lf 16711999717) (lf 16711999717)) (node (lf 10470121500) (lf 8191327255104513048646) (lf 10470121500) (lf 10470121500))) (node (node (lf 55528357437477) (lf 8412679160297501147176) (lf 55528357437477) (lf 55528357437477)) (node (lf 113813212455107) (lf 102263037968442) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007251) (lf 1130488178931875862) (lf 2007251) (lf 2007251)) (lf 12214919240)))) (node (node (node (node (lf 548899) (lf 1116994971498381370) (lf 548899) (lf 548899)) (node (lf 8412526037914533249156) (lf 7084360466799689891884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1062963875027697860) (lf 116561118134336) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121147479) (lf 1130517866014703642) (lf 8121147479) (lf 8121147479))) (node (node (lf 24740957888517) (lf 868359) (lf 24740957888517) (lf 24740957888517)) (node (lf 97318390243469) (lf 864791196093382708) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098997070629994644) (lf 1117015860944044104) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3211559) (lf 1130525566756962392) (lf 3211559) (lf 3211559))) (node (node (lf 1220629) (lf 8412580074508629049372) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 8855473082258443518004) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338129) (lf 1035944470984310868) (lf 6510338129) (lf 6510338129)) (node (lf 3359079) (lf 7969885242734605287460) (lf 3359079) (lf 3359079))) (node (node (lf 6375596059) (lf 8486313014205142695976) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 16644489336) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177901) (lf 1080990361923174502) (lf 16175177901) (lf 16175177901)) (lf 1026913083077722152))) (node (node (node (lf 1597603) (lf 1035933476740448320) (lf 1597603) (lf 1597603)) (node (lf 1035927981128999046) (lf 100067101720620) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027448523) (lf 123158187999296) (lf 14027448523) (lf 14027448523)) (node (lf 2056429) (lf 1130511269750145062) (lf 2056429) (lf 2056429))) (node (node (lf 139275) (lf 125353654567012) (lf 139275) (lf 139275)) (node (lf 7449600047) (lf 864790091615698996) (lf 7449600047) (lf 7449600047)) (node (lf 9076798002144061571222) (lf 954875279644983372) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178809) (lf 8191102041038283653128) (lf 3178809) (lf 3178809))) (node (node (lf 117110136283269) (lf 8265096193911231774748) (lf 117110136283269) (lf 117110136283269)) (node (lf 32439015923739) (lf 918839889314283584) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007363) (lf 8855446079352376918102) (lf 15504007363) (lf 15504007363)) (node (lf 3359091) (lf 8781587021274110623786) (lf 3359091) (lf 3359091))) (node (node (lf 15100797085) (lf 8486340035802906968104) (lf 15100797085) (lf 15100797085)) (node (lf 98531217785703672605851654) (lf 131953610178672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192058063) (lf 1130514566271811592) (lf 132507192058063) (lf 132507192058063)) (lf 94567328989228))) (node (node (node (lf 11074183301) (lf 13691314252) (lf 11074183301) (lf 11074183301)) (node (lf 11879653543) (lf 94566456295468) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192777) (lf 1035933474525855808) (lf 62128917192777) (lf 62128917192777)) (node (lf 3416479) (lf 1130511270421233712) (lf 3416479) (lf 3416479))) (node (node (lf 1302667) (lf 8264898035527627112476) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 9150503893848021368884) (lf 106114751766673) (lf 106114751766673)) (node (lf 136903762043093) (lf 9150593979034708475980) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227975) (lf 8191246156226359771144) (lf 3227975) (lf 3227975))) (node (node (lf 1237129) (lf 8486511165991677591580) (lf 1237129) (lf 1237129)) (node (lf 11732696719620923834398) (lf 131953610063944) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 65428391780391) (lf 15301689444) (lf 65428391780391) (lf 65428391780391)) (node (lf 3441023) (lf 8191327250706466537534) (lf 3441023) (lf 3441023))) (node (node (lf 2885984291) (lf 963862685005971496) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 12483117114) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507191877809) (lf 1103500665357533196) (lf 132507191877809) (lf 132507191877809)) (lf 1008905281637974068))) (node (node (node (lf 9740205138888510980100) (lf 14362402902) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 94569476931722) (lf 11543756844) (lf 94569476931722) (lf 94569476931722)) (node (lf 1728595) (lf 116556688949320) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 1130517868833275972) (lf 3211535) (lf 3211535))) (node (node (lf 14026940557) (lf 954863187030343708) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 123157382692916) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 131955623329876) (lf 1826911) (lf 1826911)) (node (lf 3490133) (lf 8781505944386189901844) (lf 3490133) (lf 3490133))) (node (node (lf 711654513434574986) (lf 8264916056523206393896) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033730115) (lf 1080980471016194132) (lf 5033730115) (lf 5033730115)) (node (lf 16711999657) (lf 9150612004428334268512) (lf 16711999657) (lf 16711999657)) (node (lf 85771235967004) (lf 8781650096957661364312) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 99517145063587) (lf 131952670539816) (lf 99517145063587) (lf 99517145063587)) (node (lf 112163810721930) (lf 963875879145504832) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023635) (lf 1130500273559961622) (lf 2023635) (lf 2023635)) (lf 1491079)))) (node (node (node (node (lf 1204357) (lf 918839886428602432) (lf 1204357) (lf 1204357)) (node (lf 10846892702916925472774) (lf 98967589650476) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1062963875027648652) (lf 954868681233039424) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16712130791) (lf 1130494776941264932) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017446539126980612) (lf 16644104312) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 1026920782679015476) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775720983) (lf 1080990361923141704) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162411) (lf 7305577260705321746440) (lf 3162411) (lf 3162411))) (node (node (lf 14295408787) (lf 10469572636) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974220161174) (lf 1080962875072053300) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101321433) (lf 9150666041026793046100) (lf 15101321433) (lf 15101321433)) (node (lf 3359083) (lf 8191147093527231856678) (lf 3359083) (lf 3359083))) (node (node (lf 1302683) (lf 837769597523804200) (lf 1302683) (lf 1302683)) (node (lf 117111747289221) (lf 123157516992608) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080994217999302828) (lf 1117019159881777254) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1035920282600914984))) (node (node (node (lf 1409359877) (lf 1116998270033264704) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 837764095804915756) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198023) (lf 131954281152576) (lf 13893198023) (lf 13893198023)) (node (lf 1720444884563640382) (lf 1130522264866586662) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 647185) (lf 1117019160485757030) (lf 647185) (lf 647185)) (node (lf 62126769446957) (lf 954862082686779444) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777753) (lf 9150548943038434689100) (lf 1777753) (lf 1777753)) (node (lf 3391803) (lf 7969786148149640167432) (lf 3391803) (lf 3391803))) (node (node (lf 10256777031044682629126) (lf 9150539909450900865052) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911276715) (lf 1008911881861857344) (lf 105015911276715) (lf 105015911276715)) (node (lf 195719848542244) (lf 9150621006130030886998) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375481) (lf 7674737344151785357360) (lf 3375481) (lf 3375481))) (node (node (lf 1581213) (lf 7527136365566029725736) (lf 1581213) (lf 1581213)) (node (lf 127008023109831) (lf 8265006138411358617658) (lf 127008023109831) (lf 127008023109831)) (node (lf 16108085454) (lf 1130525561388253192) (lf 16108085454) (lf 16108085454)) (lf 94567329153068))) (node (node (node (lf 1105927) (lf 1117004867103031372) (lf 1105927) (lf 1105927)) (node (lf 11342749833) (lf 8265096202707324796972) (lf 11342749833) (lf 11342749833)) (node (lf 101553901283135817486237712) (lf 9150666030031676768320) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3178761) (lf 1130522265537675312) (lf 3178761) (lf 3178761))) (node (node (lf 1695903) (lf 94568469331996) (lf 1695903) (lf 1695903)) (node (lf 132503030800529) (lf 8412670159695316156468) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711885015) (lf 9150611993433217990732) (lf 16711885015) (lf 16711885015)) (node (lf 3408201) (lf 8781650052977196253192) (lf 3408201) (lf 3408201))) (node (node (lf 1777813) (lf 1008892086894460956) (lf 1777813) (lf 1777813)) (node (lf 106115691372703) (lf 963882482657837132) (lf 106115691372703) (lf 106115691372703)) (node (lf 13208400238163494748198) (lf 15435907174) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 756690508365234204) (lf 7969885260326791331908) (lf 756690508365234204) (lf 756690508365234204))) (node (node (lf 11476983971) (lf 112161460944936) (lf 11476983971) (lf 11476983971)) (node (lf 12101424440460528091144) (lf 8412724206189379584058) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1085498367919390896) (lf 1130488178797658132) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1035926879402246196))) (node (node (node (lf 11342520453) (lf 1026938372113596502) (lf 11342520453) (lf 11342520453)) (node (lf 1417261) (lf 1008900882987483180) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 1117010363385823304) (lf 14295916691) (lf 14295916691)) (node (lf 3326223) (lf 1130514570432561222) (lf 3326223) (lf 3326223))) (node (node (lf 1450129) (lf 1026920781068402716) (lf 1450129) (lf 1450129)) (node (lf 12550824099) (lf 131953475846196) (lf 12550824099) (lf 12550824099)) (node (lf 69825364418591) (lf 8486511196778003169364) (lf 69825364418591) (lf 69825364418591)) (node (lf 3490135) (lf 8191327228716233981974) (lf 3490135) (lf 3490135))) (node (node (lf 1286173) (lf 9150359772062875484200) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 1008923976489762902) (lf 14161584323) (lf 14161584323)) (node (lf 16712081577) (lf 9150621011627589025888) (lf 16712081577) (lf 16712081577)) (lf 85771236130844)) (node (node (lf 99517413531813) (lf 8855446054063609479208) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436448843) (lf 1035933474257174592) (lf 5436448843) (lf 5436448843)) (node (lf 2056371) (lf 1130514567211335702) (lf 2056371) (lf 2056371)) (lf 125356540485732))))) (node (node (node (node (node (lf 286725) (lf 12214952062) (lf 286725) (lf 286725)) (node (lf 125905424130181) (lf 8855473075661373751336) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912724082885) (lf 8265060184905422045248) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040053) (lf 1130494776270176282) (lf 2040053) (lf 2040053))) (node (node (lf 614411) (lf 117657073336406) (lf 614411) (lf 614411)) (node (lf 1351106279510458404) (lf 1035922480751755308) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5704818709) (lf 16107044936) (lf 5704818709) (lf 5704818709)) (node (lf 3277079) (lf 1130517869235929162) (lf 3277079) (lf 3277079))) (node (node (lf 1812127763) (lf 100066028142620) (lf 1812127763) (lf 1812127763)) (node (lf 3557072917) (lf 8855446060660679245876) (lf 3557072917) (lf 3557072917)) (node (lf 123160269340878) (lf 8486529211176512684116) (lf 123160269340878) (lf 123160269340878)) (node (lf 3514795) (lf 7674593222366639472676) (lf 3514795) (lf 3514795))) (node (node (lf 10537361549) (lf 810740296735686696) (lf 10537361549) (lf 10537361549)) (node (lf 14161633475) (lf 1117010367546851414) (lf 14161633475) (lf 14161633475)) (node (lf 136355549839528) (lf 9150666047623862812768) (lf 136355549839528) (lf 136355549839528)) (lf 864783496760524840))) (node (node (node (lf 1335431) (lf 1008911876090232839) (lf 1335431) (lf 1335431)) (node (lf 100616656707747) (lf 810742499382820908) (lf 100616656707747) (lf 100616656707747)) (node (lf 7449747535) (lf 8265105220901695832128) (lf 7449747535) (lf 7449747535)) (node (lf 16577650871) (lf 1130514568150859812) (lf 16577650871) (lf 16577650871))) (node (node (lf 112710479093893) (lf 1026943869671735392) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 7527136372163099492404) (lf 4228259887) (lf 4228259887)) (node (lf 103367511405016791359471638) (lf 131949851967560) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178801) (lf 7674584199774221926408) (lf 3178801) (lf 3178801))) (node (node (lf 14295474325) (lf 8412634117704157593628) (lf 14295474325) (lf 14295474325)) (node (lf 8120705077) (lf 12483739706) (lf 8120705077) (lf 8120705077)) (node (lf 6913040483) (lf 14362165334) (lf 6913040483) (lf 6913040483)) (node (lf 3285391) (lf 8191246172719034187814) (lf 3285391) (lf 3285391))) (node (node (lf 12819095707) (lf 963870387090407464) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878448541828) (lf 1080989267109216356) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826438324327) (lf 1130488177992351752) (lf 69826438324327) (lf 69826438324327)) (lf 810742500255236140))) (node (node (node (lf 4630618117) (lf 125353654517832) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 864785693569187884) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040845519) (lf 1008911876761583680) (lf 16040845519) (lf 16040845519)) (node (lf 3195139) (lf 1130512369530224682) (lf 3195139) (lf 3195139))) (node (node (lf 647199) (lf 1117024658312331376) (lf 647199) (lf 647199)) (node (lf 91882494582086001678942224) (lf 1035926877187407924) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526963769431) (lf 131955086458956) (lf 66526963769431) (lf 66526963769431)) (node (lf 3408193) (lf 8781505937789120135176) (lf 3408193) (lf 3408193))) (node (node (lf 14429905047) (lf 125354795368476) (lf 14429905047) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 112162400469064) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676933) (lf 125359358771296) (lf 15906676933) (lf 15906676933)) (node (lf 3506553) (lf 7969876249829001691198) (lf 3506553) (lf 3506553))) (node (node (lf 1581201) (lf 8412580081105698816040) (lf 1581201) (lf 1581201)) (node (lf 44535120453701) (lf 102263037689914) (lf 44535120453701) (lf 44535120453701)) (node (lf 202317723713616) (lf 1130494775330652172) (lf 202317723713616) (lf 202317723713616)) (lf 98965375221812))) (node (node (node (lf 1122439) (lf 1026937272333533268) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 963864886713696300) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353741) (lf 963886874261880904) (lf 132506252353741) (lf 132506252353741)) (node (lf 3326217) (lf 1130514569895690302) (lf 3326217) (lf 3326217))) (node (node (lf 5435957261) (lf 98966515908636) (lf 5435957261) (lf 5435957261)) (node (lf 1080969475564830864) (lf 954862085505450036) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1117015867454570708) (lf 8855401042256591503444) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260747) (lf 7969849200743446724620) (lf 3260747) (lf 3260747))) (node (node (lf 85231410240267290920763402) (lf 1116978477548781596) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 112162400878668) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 16643981418) (lf 131407143297191) (lf 131407143297191)) (node (lf 954848891969896476) (lf 7674755370644922777670) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 8338730055520019054755) (lf 8412670153098246389800) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 1035930177333149754) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 1130514567077117972) (lf 2023669) (lf 2023669)) (lf 98965107228724)))) (node (node (node (node (lf 286731) (lf 102261695397899) (lf 286731) (lf 286731)) (node (lf 6641602578041397330052) (lf 1080956278002286632) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130306155323589) (lf 9150503900445091135552) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023543) (lf 1130511268944838682) (lf 2023543) (lf 2023543))) (node (node (lf 1663115) (lf 15436144742) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 9150666019036560490540) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098997070630109332) (lf 1035951066443415624) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3244315) (lf 1130522267685158992) (lf 3244315) (lf 3244315))) (node (node (lf 14161191059) (lf 7822284264148849655836) (lf 14161191059) (lf 14161191059)) (node (lf 134152566751380) (lf 8855464075059188760628) (lf 134152566751380) (lf 134152566751380)) (node (lf 1008928926440472734) (lf 1026937271729553492) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457381) (lf 7305793448880598712356) (lf 3457381) (lf 3457381))) (node (node (lf 1302559) (lf 98967321215016) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 15436529766) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545428901930) (lf 1117018059967381604) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 963862688294420520))) (node (node (node (lf 1597579) (lf 1026926277217255488) (lf 1597579) (lf 1597579)) (node (lf 819747502366670982) (lf 954863188104085548) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6375989319) (lf 8855401031261475225664) (lf 6375989319) (lf 6375989319)) (node (lf 16712130777) (lf 1130496976098770982) (lf 16712130777) (lf 16712130777))) (node (node (lf 7526974222789667537028) (lf 1117015862219309152) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 8265006135112823734324) (lf 7449468971) (lf 7449468971)) (node (lf 122609976533143) (lf 954875278302806092) (lf 122609976533143) (lf 122609976533143)) (node (lf 3391797) (lf 7305658325498614562824) (lf 3391797) (lf 3391797))) (node (node (lf 99516339626117) (lf 9150503880653881835548) (lf 99516339626117) (lf 99516339626117)) (node (lf 171531867521064) (lf 1116994974384062522) (lf 171531867521064) (lf 171531867521064)) (node (lf 15504023779) (lf 8412724221582542372950) (lf 15504023779) (lf 15504023779)) (node (lf 3441009) (lf 7231979454286396899370) (lf 3441009) (lf 3441009))) (node (node (lf 14966841503) (lf 1116992774421282856) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 131953610063978) (lf 56630687899719) (lf 56630687899719)) (node (lf 110620845065368920025317422) (lf 1130500272620437512) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 11543830572))) (node (node (node (lf 10000375941) (lf 136348770959432) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 11543314476) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750395977) (lf 8855464081656258527296) (lf 53331750395977) (lf 53331750395977)) (node (lf 3285391) (lf 1130525563669954602) (lf 3285391) (lf 3285391))) (node (node (lf 1187975) (lf 7527028272577902870556) (lf 1187975) (lf 1187975)) (node (lf 106114751766697) (lf 8265060178308352278580) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526426865737) (lf 8486511192379956658252) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227973) (lf 8191237149027105013768) (lf 3227973) (lf 3227973))) (node (node (lf 1237141) (lf 136349911810076) (lf 1237141) (lf 1237141)) (node (lf 69823216705567) (lf 123157516910664) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892455) (lf 136354475212896) (lf 1892455) (lf 1892455)) (node (lf 3359103) (lf 7969903271426765963326) (lf 3359103) (lf 3359103))) (node (node (lf 1008911880251736208) (lf 9150449844055423057960) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 44535120453641) (lf 963872583295090746) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194349) (lf 1130512367516958732) (lf 16175194349) (lf 16175194349)) (lf 963869285364187188))) (node (node (node (lf 1122313) (lf 1117009264881107028) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 11543593004) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080978823360118928) (lf 116555346772040) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3293453) (lf 1130534361105285182) (lf 3293453) (lf 3293453))) (node (node (lf 9731940489) (lf 837769596718497820) (lf 9731940489) (lf 9731940489)) (node (lf 12282405043) (lf 8486466143189543338036) (lf 12282405043) (lf 12282405043)) (node (lf 696397) (lf 125358553464916) (lf 696397) (lf 696397)) (node (lf 3211601) (lf 8191327223218675843084) (lf 3211601) (lf 3211601))) (node (node (lf 10404224882845061103626) (lf 7084324435803647606824) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953567408) (lf 1026937275487649876) (lf 12953567408) (lf 12953567408)) (node (lf 15504023721) (lf 16644030584) (lf 15504023721) (lf 15504023721)) (node (lf 1008892087766876188) (lf 8781650087062056714310) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 55528894308389) (lf 123156577386536) (lf 55528894308389) (lf 55528894308389)) (node (lf 927853687049044106) (lf 1080966173606936634) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007219) (lf 1130493676490096662) (lf 2007219) (lf 2007219)) (lf 116560447463508)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263910547514) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 810742495758942252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 936861435992506508) (lf 8265096213702441074752) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523800679) (lf 1130522264061280282) (lf 8523800679) (lf 8523800679))) (node (node (lf 42334217805837) (lf 1106026) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 918834391621926964) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 123153758814280) (lf 1761367) (lf 1761367)) (node (lf 3227943) (lf 1130534362850115672) (lf 3227943) (lf 3227943))) (node (node (lf 46732801187861) (lf 9150449837458353291292) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 9150620987438333214772) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690018385) (lf 1080980466318524500) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408231) (lf 8781541981979301953572) (lf 3408231) (lf 3408231))) (node (node (lf 4228112407) (lf 810740299017388072) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 1491070) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676941) (lf 1117019159479009382) (lf 15906676941) (lf 15906676941)) (lf 1026913083346157608))) (node (node (node (lf 7158066364012550996100) (lf 105562176831552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 1080963977670688812) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448519) (lf 125357211287616) (lf 14027448519) (lf 14027448519)) (node (lf 16779215084) (lf 1130512369261789222) (lf 16779215084) (lf 16779215084))) (node (node (lf 139271) (lf 1080989264223535204) (lf 139271) (lf 139271)) (node (lf 1450033) (lf 8855301945472603127860) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 117661435084876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277113) (lf 7231916385199915925512) (lf 3277113) (lf 3277113))) (node (node (lf 7822230220957683957892) (lf 8412670146501176623132) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371814629418) (lf 954868686333313088) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007331) (lf 9150593984532266614870) (lf 15504007331) (lf 15504007331)) (node (lf 3391859) (lf 8191327239711350259754) (lf 3391859) (lf 3391859))) (node (node (lf 1581215) (lf 8855274917277769089064) (lf 1581215) (lf 1581215)) (node (lf 98531217821735768226848774) (lf 136351656689784) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131957436235982) (lf 1130517864806744072) (lf 131957436235982) (lf 131957436235982)) (lf 1080958477897957420))) (node (node (node (lf 13221666949) (lf 13691347020) (lf 13221666949) (lf 13221666949)) (node (lf 11342766217) (lf 112161729380396) (lf 11342766217) (lf 11342766217)) (node (lf 53331750363153) (lf 9150620994035402981440) (lf 53331750363153) (lf 53331750363153)) (node (lf 3449251) (lf 1130512369932877872) (lf 3449251) (lf 3449251))) (node (node (lf 1695883) (lf 8412471988117571960860) (lf 1695883) (lf 1695883)) (node (lf 132504104607917) (lf 7896161325630509187124) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564384981) (lf 1008918475173527628) (lf 14564384981) (lf 14564384981)) (node (lf 3260743) (lf 7969930263337716285448) (lf 3260743) (lf 3260743))) (node (node (lf 1777815) (lf 1008892085552283676) (lf 1777815) (lf 1777815)) (node (lf 11732696719070832476190) (lf 136351656640584) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 61029808136231) (lf 131956697071716) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473791) (lf 8781623061066245931070) (lf 3473791) (lf 3473791))) (node (node (lf 2886000675) (lf 11274879016) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 131953878499386) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177937) (lf 1130525561656688652) (lf 16175177937) (lf 16175177937)) (lf 1008905281906409524))) (node (node (node (lf 79791760605864921497911300) (lf 14362435670) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102266125508746) (lf 8412724198492798189612) (lf 102266125508746) (lf 102266125508746)) (node (lf 5839167571) (lf 14362001480) (lf 5839167571) (lf 5839167571)) (node (lf 3244303) (lf 1130522266879852612) (lf 3244303) (lf 3244303))) (node (node (lf 1187977) (lf 963870386285101084) (lf 1187977) (lf 1187977)) (node (lf 12550856883) (lf 125356405981236) (lf 12550856883) (lf 12550856883)) (node (lf 69825498701911) (lf 136353669906516) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359063) (lf 7305793440084505690132) (lf 3359063) (lf 3359063))) (node (node (lf 837756402579759242) (lf 8486276985408123666472) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 5033746499) (lf 1117009268035223636) (lf 5033746499) (lf 5033746499)) (node (lf 16712081637) (lf 1026943868799320160) (lf 16712081637) (lf 16712081637)) (lf 1116978478555529244)) (node (node (lf 125905424130211) (lf 136350717116456) (lf 125905424130211) (lf 125905424130211)) (node (lf 113263322349706) (lf 12885491776) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023603) (lf 1130507970141470742) (lf 2023603) (lf 2023603)) (lf 1491083)))) (node (node (node (node (lf 1335429) (lf 954868683179196480) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 8264952087519248678956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 8855392024062220468288) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 1130496975964553252) (lf 16712130775) (lf 16712130775))) (node (node (lf 81000834017453136398098442) (lf 16644137080) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062944631225090188) (lf 100067638591540) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 126452293746760) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195179) (lf 8191029983444245594120) (lf 3195179) (lf 3195179))) (node (node (lf 99516339626131) (lf 1008892084880998428) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107986125593821334) (lf 1116991672091082804) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101321425) (lf 1080980467258097748) (lf 15101321425) (lf 15101321425)) (node (lf 3391851) (lf 8781442903887011250214) (lf 3391851) (lf 3391851))) (node (node (lf 1302679) (lf 864791195288076328) (lf 1302679) (lf 1302679)) (node (lf 125907840311429) (lf 1080987068085960800) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 1117024657037197418) (lf 1957999) (lf 1957999)) (lf 92368305733672))) (node (node (node (lf 2483101701) (lf 105562176995392) (lf 2483101701) (lf 2483101701)) (node (lf 3288670247) (lf 864785691287486508) (lf 3288670247) (lf 3288670247)) (node (lf 14966972619) (lf 136352327729216) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563509310) (lf 1130525563401519142) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 253963) (lf 1117019160754192486) (lf 253963) (lf 253963)) (node (lf 62125695672337) (lf 963869282075738164) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287348821) (lf 123158993305676) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244351) (lf 8781442887394336833544) (lf 3244351) (lf 3244351))) (node (node (lf 1252047977422446598) (lf 954848891365916700) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1126004372998078634) (lf 1026926280371372096) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1603336999258325028) (lf 1035945570495938646) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408249) (lf 8191327243009885143088) (lf 3408249) (lf 3408249))) (node (node (lf 1843357) (lf 7822284270745919422504) (lf 1843357) (lf 1843357)) (node (lf 963883583311200390) (lf 864793390150582330) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131957436235982) (lf 1130534357481406472) (lf 131957436235982) (lf 131957436235982)) (lf 100067638829108))) (node (node (node (lf 73735) (lf 963886877550231636) (lf 73735) (lf 73735)) (node (lf 11879653513) (lf 8412670155297269645356) (lf 11879653513) (lf 11879653513)) (node (lf 101553901350691461298454544) (lf 1116998269160849472) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3211529) (lf 1130525564072607792) (lf 3211529) (lf 3211529))) (node (node (lf 927828394321723526) (lf 8264916049926136627228) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 864788446778294416) (lf 8486457135990288580660) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 136904298930389) (lf 117661971955796) (lf 136904298930389) (lf 136904298930389)) (node (lf 3457353) (lf 6272631652368769122316) (lf 3457353) (lf 3457353))) (node (node (lf 1777801) (lf 9150611967044938924060) (lf 1777801) (lf 1777801)) (node (lf 105565935583414) (lf 13691699276) (lf 105565935583414) (lf 105565935583414)) (node (lf 13208400242012120989734) (lf 131956831289446) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 100066028216348) (lf 7969930296323065118788) (lf 100066028216348) (lf 100066028216348))) (node (node (lf 12013854883) (lf 9150503887250951602216) (lf 12013854883) (lf 12013854883)) (node (lf 12101460473106039095304) (lf 8855446063959214129210) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 974947) (lf 1130494775867523092) (lf 974947) (lf 974947)) (lf 1035926879670681652))) (node (node (node (lf 756683911430455428) (lf 1035945568885194763) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941055131685) (lf 1026915281496997932) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 117656200593480) (lf 14430134467) (lf 14430134467)) (node (lf 3227925) (lf 1130517868967493702) (lf 3227925) (lf 3227925))) (node (node (lf 1712273) (lf 1035927980323160092) (lf 1712273) (lf 1712273)) (node (lf 12550824083) (lf 136351522422836) (lf 12550824083) (lf 12550824083)) (node (lf 12913288357932668928030) (lf 1008922871877861460) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244383) (lf 8781650060673777647638) (lf 3244383) (lf 3244383))) (node (node (lf 15944730714125) (lf 774711503340535848) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 1026938374999277654) (lf 15235326147) (lf 15235326147)) (node (lf 136355549855972) (lf 1035951068054077536) (lf 136355549855972) (lf 136355549855972)) (lf 774711504212951080)) (node (node (lf 95119098552453) (lf 9150593959243499175976) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535388921869) (lf 105560230395968) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 1130517865746268182) (lf 1859795) (lf 1859795)) (lf 126456052113510))))) (node (node (node (node (node (lf 548869) (lf 12483354682) (lf 548869) (lf 548869)) (node (lf 99517413499013) (lf 1080956277062713384) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724082829) (lf 8412634137495366893632) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 1130496975293464602) (lf 2007269) (lf 2007269))) (node (node (lf 1155211) (lf 15033491552) (lf 1155211) (lf 1155211)) (node (lf 1351104630041640972) (lf 1080958476085968940) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12544182333624451366932) (lf 16643981384) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293463) (lf 1130522267282505802) (lf 3293463) (lf 3293463))) (node (node (lf 3422773267) (lf 102265050841116) (lf 3422773267) (lf 3422773267)) (node (lf 1387137825643986964) (lf 9150593965840568942644) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008928926440472734) (lf 1026937270387376212) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375461) (lf 8191102056431446442020) (lf 3375461) (lf 3375461))) (node (node (lf 86322065875085) (lf 7527082322370501181480) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 117659959017558) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 1080987064327864416) (lf 61030076604459) (lf 61030076604459)) (lf 92368037019688))) (node (node (node (lf 1597575) (lf 1008911878707740736) (lf 1597575) (lf 1597575)) (node (lf 127004935774371) (lf 837769597792239660) (lf 127004935774371) (lf 127004935774371)) (node (lf 5302214727) (lf 8412679173491640680512) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 1130517866685792292) (lf 2039929) (lf 2039929))) (node (node (lf 112711552835717) (lf 1035951068658057312) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 7822284277342989189172) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215052822) (lf 116561923440716) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211569) (lf 7969732104954111623176) (lf 3211569) (lf 3211569))) (node (node (lf 12147925125) (lf 8486421093999130017820) (lf 12147925125) (lf 12147925125)) (node (lf 8120606761) (lf 1026922981836488762) (lf 8120606761) (lf 8120606761)) (node (lf 7181475939) (lf 131955757547606) (lf 7181475939) (lf 7181475939)) (node (lf 3309935) (lf 8191291208715307974694) (lf 3309935) (lf 3309935))) (node (node (lf 14966579355) (lf 12215189544) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276495052932) (lf 125356540412004) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438324303) (lf 1130493675550572552) (lf 69826438324303) (lf 69826438324303)) (lf 864785695783780396))) (node (node (node (lf 9463472261) (lf 126452897726536) (lf 9463472261) (lf 9463472261)) (node (lf 2751766537) (lf 9150449846254446313516) (lf 2751766537) (lf 2751766537)) (node (lf 8781650092566125297862) (lf 9150593972437638709312) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3219847) (lf 1130514568553513002) (lf 3219847) (lf 3219847))) (node (node (lf 647215) (lf 136348502573176) (lf 647215) (lf 647215)) (node (lf 91882494649641645491191824) (lf 1116991671688036404) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882121) (lf 136353133035596) (lf 66526426882121) (lf 66526426882121)) (node (lf 3440961) (lf 7305793433487435923464) (lf 3440961) (lf 3440961))) (node (node (lf 118209782145171) (lf 126454307012636) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 116560447045704) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 126458870415456) (lf 15906676901) (lf 15906676901)) (node (lf 3187075) (lf 8781532989073698357310) (lf 3187075) (lf 3187075))) (node (node (lf 1843345) (lf 8486367057400671240232) (lf 1843345) (lf 1843345)) (node (lf 48933166964805) (lf 116560715481146) (lf 48933166964805) (lf 48933166964805)) (node (lf 202317723713584) (lf 1130496974353940492) (lf 202317723713584) (lf 202317723713584)) (lf 918833289358835764))) (node (node (node (lf 1237127) (lf 1026937272601968724) (lf 1237127) (lf 1237127)) (node (lf 58827831894059) (lf 123156845821996) (lf 58827831894059) (lf 58827831894059)) (node (lf 132505178579089) (lf 14227767368) (lf 132505178579089) (lf 132505178579089)) (node (lf 3178765) (lf 1130517868430622782) (lf 3178765) (lf 3178765))) (node (node (lf 3288473609) (lf 8264952078723155656732) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 117659824472116) (lf 1466419) (lf 1466419)) (node (lf 794709) (lf 9150548947436481200212) (lf 794709) (lf 794709)) (node (lf 3293515) (lf 8781532961585907662860) (lf 3293515) (lf 3293515))) (node (node (lf 10404098780955983101962) (lf 85770363551772) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4362592305) (lf 963886880704348244) (lf 4362592305) (lf 4362592305)) (node (lf 9076870067985174806694) (lf 1032298) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 954848892238331932) (lf 7969930297422576746566) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 1351717) (lf 8855392010868080934952) (lf 1351717) (lf 1351717)) (node (lf 12175328513094859710474) (lf 1080966172667363386) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 2056437) (lf 1130517865612050452) (lf 2056437) (lf 2056437)) (lf 105565331185728)))) (node (node (node (node (lf 286739) (lf 102263910383674) (lf 286739) (lf 286739)) (node (lf 8412526040113757855906) (lf 1116985075021316136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912724033677) (lf 918839885556187200) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523817079) (lf 1130512368456482842) (lf 8523817079) (lf 8523817079))) (node (node (lf 1155085) (lf 15435874315) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 1080958477025542188) (lf 130304007577771) (lf 130304007577771)) (node (lf 9002984002601856041108) (lf 123152416637000) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277083) (lf 1130525566220091472) (lf 3277083) (lf 3277083))) (node (node (lf 10403111059) (lf 105563585773596) (lf 10403111059) (lf 10403111059)) (node (lf 1098977826827436180) (lf 9150611980239078457396) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122609909481630) (lf 1035944469642133588) (lf 122609909481630) (lf 122609909481630)) (node (lf 3506533) (lf 8191237164420267802660) (lf 3506533) (lf 3506533))) (node (node (lf 2080595991) (lf 8264952085320225423400) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 1491050) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177957) (lf 9150666049822886068324) (lf 16175177957) (lf 16175177957)) (lf 1008898684568207400))) (node (node (node (lf 1335443) (lf 1026926277485690944) (lf 1335443) (lf 1335443)) (node (lf 1035920284480454790) (lf 12215222316) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7449731143) (lf 9150548936441364922432) (lf 7449731143) (lf 7449731143)) (node (lf 136905708437720) (lf 1130500274633703462) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7527046280383705464964) (lf 1035953267681312868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 8412580087702768582708) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061571270) (lf 8855392030659290234956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3473717) (lf 7674593206973476683784) (lf 3473717) (lf 3473717))) (node (node (lf 117108525670533) (lf 918820094346887196) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 102266796228666) (lf 1531963) (lf 1531963)) (node (lf 15369789635) (lf 8486511197877514797142) (lf 15369789635) (lf 15369789635)) (node (lf 3457393) (lf 7969849217236121141290) (lf 3457393) (lf 3457393))) (node (node (lf 1302685) (lf 100066833449000) (lf 1302685) (lf 1302685)) (node (lf 56630687883331) (lf 136351656640618) (lf 56630687883331) (lf 56630687883331)) (node (lf 110621361578709332299202606) (lf 1130507969201946632) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 11543863340))) (node (node (node (lf 11074117765) (lf 9060728904) (lf 11074117765) (lf 11074117765)) (node (lf 11342766245) (lf 1008900880974020652) (lf 11342766245) (lf 11342766245)) (node (lf 62127843418185) (lf 9150611986836148224064) (lf 62127843418185) (lf 62127843418185)) (node (lf 3318163) (lf 1130534359763107882) (lf 3318163) (lf 3318163))) (node (node (lf 1302673) (lf 7822176177757792567324) (lf 1302673) (lf 1302673)) (node (lf 97318390276241) (lf 8412634130898297126964) (lf 97318390276241) (lf 97318390276241)) (node (lf 66526963769417) (lf 1008918473831350348) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162439) (lf 7674737322161552801800) (lf 3162439) (lf 3162439))) (node (node (lf 10134659209) (lf 10470015004) (lf 10134659209) (lf 10134659209)) (node (lf 11732417495893935505438) (lf 125356540198984) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 61029808365639) (lf 15033417824) (lf 61029808365639) (lf 61029808365639)) (node (lf 3383707) (lf 7969930293024530235454) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 864783495888109608) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 123157785346106) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194321) (lf 1130514566540247052) (lf 16175194321) (lf 16175194321)) (lf 963869285632622644))) (node (node (node (lf 40134926016521) (lf 1117009265149542484) (lf 40134926016521) (lf 40134926016521)) (node (lf 102815948431523) (lf 131952938975276) (lf 102815948431523) (lf 102815948431523)) (node (lf 1080987069898670224) (lf 1080980466318344264) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3326221) (lf 1130512371275055172) (lf 3326221) (lf 3326221))) (node (node (lf 1187981) (lf 864791194482769948) (lf 1187981) (lf 1187981)) (node (lf 12550840499) (lf 8855401024664405458996) (lf 12550840499) (lf 12550840499)) (node (lf 696349) (lf 126458065109076) (lf 696349) (lf 696349)) (node (lf 3293521) (lf 7305658332095684329492) (lf 3293521) (lf 3293521))) (node (node (lf 102815008792731) (lf 774711499716657192) (lf 102815008792731) (lf 102815008792731)) (node (lf 1597507) (lf 1035944474742407252) (lf 1597507) (lf 1597507)) (node (lf 16712081639) (lf 8486529217773582450784) (lf 16712081639) (lf 16712081639)) (node (lf 1026906486007955484) (lf 8191327260602071187536) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 55528894341157) (lf 126455112319016) (lf 55528894341157) (lf 55528894341157)) (node (lf 927853687049044106) (lf 1116994970625966138) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056439) (lf 1130494776001740822) (lf 2056439) (lf 2056439)) (lf 117659959091286)))) (node (node (node (node (lf 1106053) (lf 105562176553024) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855876) (lf 7822230229749414133804) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1062963875027697804) (lf 8412670166292385923136) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523800663) (lf 1130525562596212762) (lf 8523800663) (lf 8523800663))) (node (node (lf 80999653353768227677749252) (lf 1138794) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 12215287860) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775721043) (lf 1117018059967332424) (lf 52232775721043) (lf 52232775721043)) (node (lf 3260711) (lf 1130534363252768862) (lf 3260711) (lf 3260711))) (node (node (lf 10182836931262867980292) (lf 918820090991411228) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 855784546461073558) (lf 1116991671688314932) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1585320401457315920) (lf 1117009263874359380) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424615) (lf 7969930278730879074340) (lf 3424615) (lf 3424615))) (node (node (lf 6375596055) (lf 8855247895680004816936) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 1026943872557416544) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676909) (lf 9150666050922397696102) (lf 15906676909) (lf 15906676909)) (lf 1035920282332479528))) (node (node (node (lf 1089541) (lf 1080969472745799744) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 100067101884460) (lf 1384489) (lf 1384489)) (node (lf 14966989007) (lf 126456722931776) (lf 14966989007) (lf 14966989007)) (node (lf 69826438225983) (lf 1130514568285077542) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 253969) (lf 1117018061242564708) (lf 253969) (lf 253969)) (node (lf 35737416605737) (lf 9150449850652492824628) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002144061472918) (lf 8265105227498765598796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3309881) (lf 7305703361494888349704) (lf 3309881) (lf 3309881))) (node (node (lf 1237015) (lf 954848890023739420) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629402) (lf 963875885588070464) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1876069) (lf 1008923972731666518) (lf 1876069) (lf 1876069)) (node (lf 3506547) (lf 7305793455477668479024) (lf 3506547) (lf 3506547))) (node (node (lf 15101075615) (lf 837761898123837480) (lf 15101075615) (lf 15101075615)) (node (lf 98531217821735768159698950) (lf 7822284280641524072506) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16108085478) (lf 1103500665089097736) (lf 16108085478) (lf 16108085478)) (lf 1116987274916986924))) (node (node (node (lf 13221798021) (lf 1008918476045942860) (lf 13221798021) (lf 13221798021)) (node (lf 97318121808009) (lf 7896161321232462676012) (lf 97318121808009) (lf 97318121808009)) (node (lf 62127843385361) (lf 1116998268758081600) (lf 62127843385361) (lf 62127843385361)) (node (lf 3482023) (lf 1130514568956166192) (lf 3482023) (lf 3482023))) (node (node (lf 1302663) (lf 9150341751067296202780) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 116560312827956) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930391) (lf 1026932872340865100) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293511) (lf 8191291192222633558024) (lf 3293511) (lf 3293511))) (node (node (lf 14563860617) (lf 8855446047466539712540) (lf 14563860617) (lf 14563860617)) (node (lf 106115691405495) (lf 12214845512) (lf 106115691405495) (lf 106115691405495)) (node (lf 13208400242012121219142) (lf 136354743648356) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539327) (lf 8781650082664010203198) (lf 3539327) (lf 3539327))) (node (node (lf 11208532131) (lf 1116985074618269736) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 136351925076026) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177905) (lf 1130534357749841932) (lf 16175177905) (lf 16175177905)) (lf 1026919680147488820))) (node (node (node (lf 9740205152082650513412) (lf 1008923973335646294) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 837764100167843978) (lf 8855446056262632734764) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14430150867) (lf 1008923970718318664) (lf 14430150867) (lf 14430150867)) (node (lf 3260687) (lf 1130525565414785092) (lf 3260687) (lf 3260687))) (node (node (lf 11879456905) (lf 12215091228) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 126455917625396) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701855) (lf 14228111444) (lf 69825498701855) (lf 69825498701855)) (node (lf 3424599) (lf 8191102048734865047574) (lf 3424599) (lf 3424599))) (node (node (lf 837755303000948874) (lf 774711501998358568) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 13356277955) (lf 116560447389780) (lf 13356277955) (lf 13356277955)) (node (lf 16175112361) (lf 1035951066711900256) (lf 16175112361) (lf 16175112361)) (lf 1116978478823964700)) (node (node (lf 125905692565667) (lf 11275321384) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 1008911876090298432) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 1130511268676403222) (lf 2056419) (lf 2056419)) (lf 123157517230176)))) (node (node (node (node (lf 1597573) (lf 954868683447631936) (lf 1597573) (lf 1597573)) (node (lf 10847144904496058220550) (lf 8486313016404165951532) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436465227) (lf 9150539929242110165056) (lf 5436465227) (lf 5436465227)) (node (lf 16712130743) (lf 1130500274499485732) (lf 16712130743) (lf 16712130743))) (node (node (lf 95118293082253) (lf 1106046) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 1116992775226589236) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641372183) (lf 131948912394312) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391789) (lf 6125057697579801018376) (lf 3391789) (lf 3391789))) (node (node (lf 117108525670547) (lf 7822338307344378200092) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974220062870) (lf 864793395250855994) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272273) (lf 123159664394326) (lf 15101272273) (lf 15101272273)) (node (lf 3441003) (lf 7305793449980110340134) (lf 3441003) (lf 3441003))) (node (node (lf 1564831) (lf 100066833006632) (lf 1564831) (lf 1564831)) (node (lf 125908377182341) (lf 1117015865104990304) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856929895) (lf 1130480481410842632) (lf 62129856929895) (lf 62129856929895)) (lf 1080956278874701864))) (node (node (node (lf 4630585349) (lf 116557292929096) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 7822284272944942678060) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 12885934144) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884026638398) (lf 1130534359494672422) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 385035) (lf 126452897923174) (lf 385035) (lf 385035)) (node (lf 62126769446953) (lf 12080185396) (lf 62126769446953) (lf 62126769446953)) (node (lf 48934106603593) (lf 125358016593996) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277119) (lf 7231979435594699227144) (lf 3277119) (lf 3277119))) (node (node (lf 10256777031044682629126) (lf 117658213859356) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1126004372998078618) (lf 105565330948160) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1603336999258325028) (lf 1117010363385987158) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424633) (lf 8781650074967428808752) (lf 3424633) (lf 3424633))) (node (node (lf 12953297041) (lf 7896071247040891846696) (lf 12953297041) (lf 12953297041)) (node (lf 1035941177349128326) (lf 9150449853951027707962) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040902862) (lf 1130485979237498892) (lf 16040902862) (lf 16040902862)) (lf 864790093561856052))) (node (node (node (lf 188423) (lf 14228217940) (lf 188423) (lf 188423)) (node (lf 792726454291169416) (lf 954857687458938924) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 123709085573325) (lf 13690830920) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227913) (lf 1130534360165761072) (lf 3227913) (lf 3227913))) (node (node (lf 1187857) (lf 819754098697338908) (lf 1187857) (lf 1187857)) (node (lf 1080969475564863656) (lf 954862084163272756) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101272277) (lf 8265105231896812109908) (lf 15101272277) (lf 15101272277)) (node (lf 3490121) (lf 7969732107153134878732) (lf 3490121) (lf 3490121))) (node (node (lf 118757323341960) (lf 1026906485403975708) (lf 118757323341960) (lf 118757323341960)) (node (lf 105565935583390) (lf 1008918478931624012) (lf 105565935583390) (lf 105565935583390)) (node (lf 16040911047) (lf 136354877866086) (lf 16040911047) (lf 16040911047)) (node (lf 100066028249116) (lf 8191291225207982391364) (lf 100066028249116) (lf 100066028249116))) (node (node (lf 15235080355) (lf 7896161319033439420456) (lf 15235080355) (lf 15235080355)) (node (lf 12101460473106039078920) (lf 1035930175990972474) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 811091) (lf 1130496974890811412) (lf 811091) (lf 811091)) (lf 1080962875676033076))) (node (node (node (lf 106507) (lf 1117010364392734806) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 1035922479409578028) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 15033172040) (lf 14430134419) (lf 14430134419)) (node (lf 3162391) (lf 1130522267014070342) (lf 3162391) (lf 3162391))) (node (node (lf 14027202705) (lf 100066027978780) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 12080627764) (lf 1482805) (lf 1482805)) (node (lf 12913288357382309134366) (lf 8855446078252865290324) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3277151) (lf 7969849208440028119066) (lf 3277151) (lf 3277151))) (node (node (lf 1946378261) (lf 819754099502645288) (lf 1946378261) (lf 1946378261)) (node (lf 13624729795) (lf 1035945574254035030) (lf 13624729795) (lf 13624729795)) (node (lf 131956832239784) (lf 1080987063388291168) (lf 131956832239784) (lf 131956832239784)) (lf 810740301231980584)) (node (node (lf 125905692598437) (lf 1026913081131565096) (lf 125905692598437) (lf 125905692598437)) (node (lf 5167996997) (lf 1116998268757803072) (lf 5167996997) (lf 5167996997)) (node (lf 1859763) (lf 1130525562327777302) (lf 1859763) (lf 1859763)) (lf 131953610252400))))) (node (node (node (node (node (lf 286727) (lf 12483387450) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 1116985074618548264) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886871749) (lf 8486421113790339317824) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007253) (lf 1130500273828397082) (lf 2007253) (lf 2007253))) (node (node (lf 1269899) (lf 15033524320) (lf 1269899) (lf 1269899)) (node (lf 1351106279510409228) (lf 1116987273641803820) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119311307530437) (lf 1032264) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326231) (lf 1130525565817438282) (lf 3326231) (lf 3326231))) (node (node (lf 5570256915) (lf 864776895194464284) (lf 5570256915) (lf 5570256915)) (node (lf 99517816152213) (lf 1008905281033994292) (lf 99517816152213) (lf 99517816152213)) (node (lf 123160269340830) (lf 8855464092651374805076) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391845) (lf 7969759141945038684196) (lf 3391845) (lf 3391845))) (node (node (lf 10537312397) (lf 7822230227550390878248) (lf 10537312397) (lf 10537312397)) (node (lf 8338874188302428700867) (lf 15033876576) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098570) (lf 1117015861346893920) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 92368305455144))) (node (node (node (lf 1204363) (lf 1008911876090232843) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 864791195556511788) (lf 127005875314855) (lf 127005875314855)) (node (lf 6375989323) (lf 8486466149786613104704) (lf 6375989323) (lf 6375989323)) (node (lf 8121147481) (lf 1130525563267301412) (lf 8121147481) (lf 8121147481))) (node (node (lf 112711552966797) (lf 1080987064931844192) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 7896071253637961613364) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881943) (lf 8265096220299510841420) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244337) (lf 8191093033839028895752) (lf 3244337) (lf 3244337))) (node (node (lf 14295408773) (lf 918820093004709916) (lf 14295408773) (lf 14295408773)) (node (lf 8120705065) (lf 102266796064826) (lf 8120705065) (lf 8120705065)) (node (lf 7181492323) (lf 136353804124246) (lf 7181492323) (lf 7181492323)) (node (lf 3375473) (lf 8191327237512327004198) (lf 3375473) (lf 3375473))) (node (node (lf 12819095703) (lf 1008906383364194344) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276964839556) (lf 1080990366620844134) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 69826438291535) (lf 1130494775062216712) (lf 69826438291535) (lf 69826438291535)) (lf 954857688062918700))) (node (node (node (lf 11074084997) (lf 131950455947336) (lf 11074084997) (lf 11074084997)) (node (lf 3288670217) (lf 864785694911365164) (lf 3288670217) (lf 3288670217)) (node (lf 1712209) (lf 1008911878103760960) (lf 1712209) (lf 1712209)) (node (lf 3227907) (lf 1130517867088445482) (lf 3227907) (lf 3227907))) (node (node (lf 81605370723245044590002182) (lf 819747501627473948) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494649641645491159056) (lf 7822338320538517733428) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53332287332425) (lf 13691240524) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522881) (lf 7674728314962298044424) (lf 3522881) (lf 3522881))) (node (node (lf 118209782210711) (lf 10469851164) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823350956091) (lf 117659958689864) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369543845) (lf 15033253984) (lf 15369543845) (lf 15369543845)) (node (lf 3219847) (lf 7674737351848366751806) (lf 3219847) (lf 3219847))) (node (node (lf 1843393) (lf 864783494545932328) (lf 1843393) (lf 1843393)) (node (lf 40136939708425) (lf 8412670162993851039802) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657386792661942320) (lf 1130500272888872972) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 954862086109429812))) (node (node (node (lf 1368199) (lf 1035944471588290644) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 125355869110316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132506252353681) (lf 1008922871206674504) (lf 132506252353681) (lf 132506252353681)) (node (lf 3195149) (lf 1130522266477199422) (lf 3195149) (lf 3195149))) (node (node (lf 5435957257) (lf 8412526031313100505116) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 8265105214304626065460) (lf 3959857203) (lf 3959857203)) (node (lf 794701) (lf 963886876946251860) (lf 794701) (lf 794701)) (node (lf 3342667) (lf 7674737324360576057356) (lf 3342667) (lf 3342667))) (node (node (lf 10404224882845128286218) (lf 6641602578033813061672) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 175926223028272) (lf 14228570196) (lf 175926223028272) (lf 175926223028272)) (node (lf 16175128805) (lf 136355548954736) (lf 16175128805) (lf 16175128805)) (node (lf 963856091224653852) (lf 8191291226307494019142) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 29140078370853) (lf 9150539916047970631720) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175328513094792527882) (lf 1116994970223198266) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007267) (lf 1130534358286712852) (lf 2007267) (lf 2007267)) (lf 105565331218496)))) (node (node (node (node (lf 548883) (lf 1116994971229945914) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 819754099771080748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130305886822541) (lf 7896161332227578953792) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 1130514567479771162) (lf 8121147495) (lf 8121147495))) (node (node (lf 24740957921293) (lf 15436177510) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119232770189) (lf 1116987274044571692) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098995421161226388) (lf 1080987063388209224) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162407) (lf 1130534362313244752) (lf 3162407) (lf 3162407))) (node (node (lf 7748434236364146507923) (lf 8265006121918684200988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152566636692) (lf 1026919679543509044) (lf 134152566636692) (lf 134152566636692)) (node (lf 1843297) (lf 8855473099850629562452) (lf 1843297) (lf 1843297)) (node (lf 3539301) (lf 7674737337554715590692) (lf 3539301) (lf 3539301))) (node (node (lf 4228112411) (lf 8412526037910170271784) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 16107618416) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175177933) (lf 1117018060370149476) (lf 16175177933) (lf 16175177933)) (lf 1008898684836642856))) (node (node (node (lf 1597587) (lf 1035933476472012864) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 1026920782142144556) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7449862223) (lf 963875881829974080) (lf 7449862223) (lf 7449862223)) (node (lf 2056379) (lf 1130507971215212582) (lf 2056379) (lf 2056379))) (node (node (lf 7527046286980976582794) (lf 1035953267949748324) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 8486367063997741006900) (lf 7449468967) (lf 7449468967)) (node (lf 8191327264458147414166) (lf 9150539935839179931724) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3522869) (lf 7969741112153366380552) (lf 3522869) (lf 3522869))) (node (node (lf 117110136348821) (lf 116558702215196) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 105565330669632) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 1008923971389489238) (lf 15369789603) (lf 15369789603)) (node (lf 3482023) (lf 8781505956480817807402) (lf 3482023) (lf 3482023))) (node (node (lf 12953313437) (lf 102265856147496) (lf 12953313437) (lf 12953313437)) (node (lf 98530627489893313900199942) (lf 12214845546) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110621361574202983892762670) (lf 1130512367248523272) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1035922481624170540))) (node (node (node (lf 13221601413) (lf 954875280517398604) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824393) (lf 1116987273641525292) (lf 97318121824393) (lf 97318121824393)) (node (lf 62128917192781) (lf 1026926276613275712) (lf 62128917192781) (lf 62128917192781)) (node (lf 3350935) (lf 1130507971886301232) (lf 3350935) (lf 3350935))) (node (node (lf 1695889) (lf 92369446043676) (lf 1695889) (lf 1695889)) (node (lf 132503030833321) (lf 8486421107193269551156) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709622509781) (lf 8855446073854818779212) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211591) (lf 7969885227341442498568) (lf 3211591) (lf 3211591))) (node (node (lf 14563860629) (lf 8412724189696705167388) (lf 14563860629) (lf 14563860629)) (node (lf 96114251527134608856825886) (lf 126456051843144) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61029808365607) (lf 126459138850916) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408255) (lf 8781587032269226901566) (lf 3408255) (lf 3408255))) (node (node (lf 2617548835) (lf 954855485617012776) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 126456320278586) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194289) (lf 1130517865075179532) (lf 16175194289) (lf 16175194289)) (lf 12080701492))) (node (node (node (lf 9740061023700435124228) (lf 116557293273172) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 837764100167843978) (lf 136350985551916) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1080987069898653840) (lf 1117009263874179144) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3162383) (lf 1130514570298343492) (lf 3162383) (lf 3162383))) (node (node (lf 11879456909) (lf 918834390011314204) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 963869284760207412) (lf 12148170915) (lf 12148170915)) (node (lf 630813) (lf 14227947604) (lf 630813) (lf 630813)) (node (lf 3391829) (lf 7969849205141493235732) (lf 3391829) (lf 3391829))) (node (node (lf 102814874558611) (lf 94569274638376) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 116560447225940) (lf 4765294659) (lf 4765294659)) (node (lf 16175128745) (lf 8855464099248444571744) (lf 16175128745) (lf 16175128745)) (node (lf 1035913685262712860) (lf 8781650092559614853200) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 95119098552483) (lf 11275157544) (lf 95119098552483) (lf 95119098552483)) (node (lf 113263389532298) (lf 954868679756546112) (lf 113263389532298) (lf 113263389532298)) (node (lf 2023651) (lf 1130496975025029142) (lf 2023651) (lf 2023651)) (lf 117659959124054)))) (node (node (node (node (lf 1138821) (lf 105562444988480) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 7896017206044386557996) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 8486457142587358347328) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986798679) (lf 1130534358689366042) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000833945388945089052676) (lf 16107266160) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 1008906384169500724) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775721031) (lf 126450951569480) (lf 52232775721031) (lf 52232775721031)) (node (lf 3309863) (lf 7231790284410349322248) (lf 3309863) (lf 3309863))) (node (node (lf 12147925139) (lf 954848888547246108) (lf 12147925139) (lf 12147925139)) (node (lf 1107989974220161190) (lf 9150666023434607001652) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123710025179345) (lf 116556689129556) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457383) (lf 7969786164642314584102) (lf 3457383) (lf 3457383))) (node (node (lf 6375858207) (lf 810740300359565352) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 1035951071812173920) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906480301) (lf 1080990362862747750) (lf 15906480301) (lf 15906480301)) (lf 1035920280117379083))) (node (node (node (lf 872488965) (lf 1116998269764829248) (lf 872488965) (lf 872488965)) (node (lf 2751782949) (lf 102266124582956) (lf 2751782949) (lf 2751782949)) (node (lf 16040730831) (lf 12885770304) (lf 16040730831) (lf 16040730831)) (node (lf 1720444884563640414) (lf 1130517866820010022) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 385041) (lf 125353654730852) (lf 385041) (lf 385041)) (node (lf 62125695672361) (lf 864790092957876276) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798001593970114710) (lf 8486466156383682871372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3359035) (lf 7674638242969750470664) (lf 3359035) (lf 3359035))) (node (node (lf 1252017190627065862) (lf 8855392004271011168284) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1414162721943142426) (lf 12886392896) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 195719848542276) (lf 9150611998930776129622) (lf 195719848542276) (lf 195719848542276)) (node (lf 3252619) (lf 7674728336952530599984) (lf 3252619) (lf 3252619))) (node (node (lf 1286289) (lf 864783492264230952) (lf 1286289) (lf 1286289)) (node (lf 127008023044291) (lf 105565599039546) (lf 127008023044291) (lf 127008023044291)) (node (lf 131957436235982) (lf 1130522262853320712) (lf 131957436235982) (lf 131957436235982)) (lf 94567060717612))) (node (node (node (lf 7231862348606289805445) (lf 1026932874555457612) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879653541) (lf 116559775957036) (lf 11879653541) (lf 11879653541)) (node (lf 101553310987325458780586000) (lf 105561572851776) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3383707) (lf 1130517867491098672) (lf 3383707) (lf 3383707))) (node (node (lf 1695879) (lf 7527046286976412385308) (lf 1695879) (lf 1695879)) (node (lf 132504104607913) (lf 8265096207105371308084) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101272279) (lf 8855464088253328293964) (lf 15101272279) (lf 15101272279)) (node (lf 3342663) (lf 8191327221019652587528) (lf 3342663) (lf 3342663))) (node (node (lf 1220745) (lf 9150593952646429409308) (lf 1220745) (lf 1220745)) (node (lf 106115691405471) (lf 954875283403079756) (lf 106115691405471) (lf 106115691405471)) (node (lf 13208400242012121219110) (lf 15301853284) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 116557292929035) (lf 7674737355146901635140) (lf 116557292929035) (lf 116557292929035))) (node (node (lf 11476967587) (lf 7822338313941447966760) (lf 11476967587) (lf 11476967587)) (node (lf 12101460473106039095364) (lf 12483280954) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16174948529) (lf 1130485979774369812) (lf 16174948529) (lf 16174948529)) (lf 1026919680415924276))) (node (node (node (lf 9740205152083120300038) (lf 1008923973604081750) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 102266058326154) (lf 9150593961442522431532) (lf 102266058326154) (lf 102266058326154)) (node (lf 14295916739) (lf 117654858416200) (lf 14295916739) (lf 14295916739)) (node (lf 3293455) (lf 1130534361507938372) (lf 3293455) (lf 3293455))) (node (node (lf 14026940553) (lf 1008906382558887964) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 12080463924) (lf 12282388627) (lf 12282388627)) (node (lf 69825364418639) (lf 8412724220483030745172) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473751) (lf 8191246163922941165590) (lf 3473751) (lf 3473751))) (node (node (lf 837756402512576650) (lf 8855211866882985787432) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13624713411) (lf 14362787926) (lf 13624713411) (lf 13624713411)) (node (lf 16711983273) (lf 8855473106447699329120) (lf 16711983273) (lf 16711983273)) (lf 85770967695388)) (node (node (lf 125906229436579) (lf 8412724196293774934056) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388921925) (lf 1026926274868215872) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056403) (lf 1130512368188047382) (lf 2056403) (lf 2056403)) (lf 123157517262944)))) (node (node (node (node (lf 1138823) (lf 963875882433953856) (lf 1138823) (lf 1138823)) (node (lf 10847144907794660253702) (lf 810742498040643628) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5436465223) (lf 954868682575216704) (lf 5436465223) (lf 5436465223)) (node (lf 16577781975) (lf 1130507971080994852) (lf 16577781975) (lf 16577781975))) (node (node (lf 112711552868493) (lf 1138814) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 9150422829054728552500) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 136347495776328) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3440941) (lf 6493992579054663139336) (lf 3440941) (lf 3440941))) (node (node (lf 117110136283283) (lf 112160655638556) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 102266795786298) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958062288) (lf 125358687682646) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457387) (lf 7674728331454972461094) (lf 3457387) (lf 3457387))) (node (node (lf 1826975) (lf 918834390816620584) (lf 1826975) (lf 1826975)) (node (lf 1026937276964839618) (lf 123157517156448) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826572574827) (lf 1130484879457419272) (lf 69826572574827) (lf 69826572574827)) (lf 1116985075893731368))) (node (node (node (lf 1409392645) (lf 117656804573256) (lf 1409392645) (lf 1409392645)) (node (lf 2751782921) (lf 105564659515436) (lf 2751782921) (lf 2751782921)) (node (lf 14966972615) (lf 8412724209487914467392) (lf 14966972615) (lf 14966972615)) (node (lf 3162371) (lf 1130500274902138922) (lf 3162371) (lf 3162371))) (node (node (lf 253959) (lf 126452293746699) (lf 253959) (lf 253959)) (node (lf 91880723694654925561987088) (lf 1008905279020531764) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882133) (lf 126457528238156) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 7305766411889671651336) (lf 3350935) (lf 3350935))) (node (node (lf 12282159251) (lf 9150548916650155622428) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998013082) (lf 1116998272918945856) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 195719848296484) (lf 1080981566769725526) (lf 195719848296484) (lf 195719848296484)) (node (lf 3449251) (lf 7305793463174249873470) (lf 3449251) (lf 3449251))) (node (node (lf 15100780689) (lf 105564391079976) (lf 15100780689) (lf 15100780689)) (node (lf 1035945575395639430) (lf 12482838586) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974385) (lf 1130488178260787212) (lf 1974385) (lf 1974385)) (lf 864790093830291508))) (node (node (node (lf 319495) (lf 1008922873824018516) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 117659287601196) (lf 1400875) (lf 1400875)) (node (lf 132505178595533) (lf 1008918473160097864) (lf 132505178595533) (lf 132505178595533)) (node (lf 3260681) (lf 1130511271360757822) (lf 3260681) (lf 3260681))) (node (node (lf 1140957193) (lf 7527082315773431414812) (lf 1140957193) (lf 1140957193)) (node (lf 1080961228892078224) (lf 8855392017465150701620) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16711885013) (lf 8412679184486756958292) (lf 16711885013) (lf 16711885013)) (node (lf 3195211) (lf 7969759128750899150860) (lf 3195211) (lf 3195211))) (node (node (lf 1269787) (lf 1035913683316555804) (lf 1269787) (lf 1269787)) (node (lf 105565935550622) (lf 112162400714828) (lf 105565935550622) (lf 105565935550622)) (node (lf 16040911015) (lf 15436071014) (lf 16040911015) (lf 16040911015)) (node (lf 85770967253020) (lf 8191327254005001420868) (lf 85770967253020) (lf 85770967253020))) (node (node (lf 12013887651) (lf 116559507521576) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 8855473085556978401338) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 1130500273425743892) (lf 811059) (lf 811059)) (lf 1116991672695062580))) (node (node (node (lf 221195) (lf 1117010364661170262) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 8855473077860397006892) (lf 24741897609229) (lf 24741897609229)) (node (lf 963886882651390098) (lf 15435874376) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3211543) (lf 1130525565549002822) (lf 3211543) (lf 3211543))) (node (node (lf 1204243) (lf 1080963976596946972) (lf 1204243) (lf 1204243)) (node (lf 3557187621) (lf 8412724202890844700724) (lf 3557187621) (lf 3557187621)) (node (lf 123710025162959) (lf 9150593983432754987092) (lf 123710025162959) (lf 123710025162959)) (node (lf 3318163) (lf 8191327230915257237530) (lf 3318163) (lf 3318163))) (node (node (lf 1946378253) (lf 6862999535715749363752) (lf 1946378253) (lf 1946378253)) (node (lf 14161600707) (lf 117659958853718) (lf 14161600707) (lf 14161600707)) (node (lf 136354878750888) (lf 1117015860944126048) (lf 136354878750888) (lf 136354878750888)) (lf 100066833522728)) (node (node (lf 99517145063557) (lf 9150611973642008690728) (lf 99517145063557) (lf 99517145063557)) (node (lf 42336231399437) (lf 7822338327135587500096) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 1130534358420930582) (lf 1728691) (lf 1728691)) (lf 136351656763512))))))
set_option maxRecDepth 524288 in
private def p32072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a2434686450c9619c437180c700120f82800c3f51f16103474a8e77149e064480840b3a02e02cc8008dfea02f0674317836906b902ce05a80b3033a401c72680811fba405609b90138cfe19143448164a0230dc40b283e10d1a1c8c3714ff59fea19da807c04500f54036317808702e5402e317836092db17e42f6806500ce0c6c4b6500383463f827fec137043228de34187230d291eae07287a9826e01bc1eec67d0e8a196205dcffd017608d41ee87a9041a38a412083691cb91ea60ce80bb046a0f7431785f90bda1794184830b00a2083c0ea8e3d06c20c6c11f814d1b7502ee317819d06ba02ec80390031c9902ee6ff8363200e39343178a3714d609943d587ad0f5202ec04085f70bda0da472e8a811d1e3e2c07d8e9501b610cc74084b7093a297a804c74d0e61401e3179005811209ca801c3630c5e0d841898e3d00be074c15382190d1e190435183691cba0afc800ce5d01ca05446dd4fff880a0fba7fec19d0cf53f7607f81031fb93fee7c58e8e9f3f022c7cf4ff980ba04da7fbc68503a63fd610c8ff38c9a1a5a7f6c74f0e371d2438d4fe98d2e031c32686768cf718bc1ae426f8c5e3fa210ac62f04e504560dd8508817f3e2c74a40bb8c5e02fc060818b0176385c0c68dff022a3fcc1b0835d0d460c4c1b486411c7a397434782191fe23fb40e68e4d0ef609ba08ac0bb1c2e06346ff83dd14ce052c11a85f90bca0454185820d841a006c10a41158bf21794714830d03d6286205dc18b017602d41ee8a670c5e021c0b98177030205e40c18019005a03fc6f38dd5007e025433386690c8a1924352867b1fe608d41078e2903d604527f9c18b018202d4317835d06c60da415f8e5c9fdb18bc0c5823506ba0d8c1b080c1017602d415f86a30d4a1904322868f0d9a199c7f680d304e63fac7268e95086a10ec7478e891fe238f41898dff031a385c0b981810306379c6ea83fb007e02627f8c0c1017e3fbe0e982189fdb062c06180c1017e3fb470b818d032237fc74a83130a1a3e2c71e8493094e12ac74782191d263a0400883c9075d3fb60c580871fda3fac2848e949fdb18bc0e081729fd718bc0ca81911bfe385c7f4c10d02ed3f9e0dc80a89f230afc547c0c70d462a1e3a2866e950303a415f86a30c8219bc063841d083e292a1eec3dd0c5e29e60ce836094a3012c0544a4f8856109c525ce811f5a3a224b6c62f01aa0d823dbc7b700f51cb60ea822a88df11bc31c43dd94960f742bb8a7907ba0d142b985690e5a25dc4b6897b12e629444ba472d847e091471e8e290cab019c0ea822c8ca7195439643dd87ba2a3c5438a4b068a293c0ad8dbb1f2225e47f385671502149c3098fe90e2a194c3a886389fd315547f485569fcf25e41238e5d01f20b7a7c8c5750ad62a2c5408a518a4e184c31c874b0ea2195c32987270e2a170c1e5855487bb292c25c83451fb20f7430786111506298c2b3856b12f6294453cc15b1b7529465468a510bee17b426b814314f211447478f91096e158411f8e3c8f6f18c42fa85e5008e01242a443dd868a292c25c8fd914a22a243db86310c521ce43a086570caa1c4436d8fe7151a15d42b3897b1506149c2aa85571fd236ec1ee84470786176473b80f5009201ea1eecdbb0c6217d42f28e8f07ba03dc1c4807b008e15227f4c3cb047a3a3c2eb8e5c9fcf292c25c86290e7a194c39587390cae0d147ec8a510b8a170c2288a791fce2a0c2b5897b02b636ec1e5823d1d02158471e4fe78e22294454485270aaa0eac26b8a629fb3183431c8f7d9efa18a2525cfd914953f9600e803104153f8e0248f8c9497292c5374fdd9fc2385a525cfdd02863a4c52584c514bd3f863178fdf810e05da7eecfdb1d2617dc2f683131bfe3f742598e810936297a7eec0670c6217d42f285611fba00c41ba822d049a15227eec5f70bda0ef41df843f09613f6e2fc85ed06353f662f685e50c59077631785bd01b20d720edc1db03ba18027ebc4df1f793f5630386329fa7050c18d4fd18c1e18a27e7c60d0c751aae3a486aa9f9b04847e5c6091f95127e30b83ab093d3f2e175830a9f9306ac1ae4fc78c3a3ef27e2c61b0c0613643164fc38242180c176830a9f83181c23a84d30246122a7dfc60705da04a41854fbd8c0618b27ddc4351f7303ec06d46f38e9a1bca7dbc62f067a0cfc17c82708b97172c3194fb58b260e5c2084fb38c6e11be2e1874b0e9a1c9a234c469019e11ba7d8c3411f5f02240eb82709f5b022c21c837d07e53eae30483089f530b0c282c68f0e8a1a8a1a0c62f068106a621f81a9095614127d3c7230d053e9617683089f47034c06b80329f4301a421c83ba9f3f10ec1f94f9d8886036a7cdc5ef0bf612c27ccc0cb01aa072a5f4c62f17d13e5e03180f504aa01ea7cac06304b201ea7c9c6cd096b1d1437444af896a17c42574f91886a11b4066850887d7022c1bb83ea9f1f10cc283c06906ea0ef2281c50701b2140a7c6c06301ee01ea7c5c19f0a3610d428443eb880610c41f54f89841207dc0194f878e763e163a487068bd317dc2f48f838b2e18ca7c0c5ff0be2089c18d4f7f8bfe17c40d081a306313df639c8f7b8e9a1d2a7bcc47708f200ca7bbc2b90b912de65bc84c3098a2fd25bccbf1099a308a5a3cf77168e13345bc4f77898613145a54f7585720a0a7b9c3ab07ad) (ReplayFast.packedGroup 6 0x36741238a0504c626ca82cc0f312ed3e367c58dd3085e065482b8d9d008e3e3282bc05d01ca091c063866f0ce6190432486590d02414e0378001026d414602e836305560204818904d1b9e03ec829824720a23672829c77b12ea036c2c284311b9941461208dc11f2b011c7ca504d81d2108c82842c5858a031a818c18d202636fa3d6c27d0f5a25bc7ddc067208a09040798deb12ef011c03d47ad81c209f41b1808100ce01747dd815f031a25dc12387ad01f603cc82984231b651eb6070827d0556020481887ad01b540c6081818d00ba106c8194fbb81c2019c8098977048e40c46d18e0101e6011c826497786c618c43bd897512f6167c2d28977000e17647dd9042a04f03840209027012a0afc82ac66720971d1c3524ff98012192c3178dc7033a0d741b083131ff237c402e82ab01023e2c72b80e30846404c703903f020640ca7fccdf10556020472d842f1ff2381c809c1b920193fe60ca805d02063fe434090130c9205ec3398ddf018e037c0ab8daa9ff306547fc464b833a192a819ca1f018d3e9e34087370ce5287e33a87ab9f4e04da325c0ed0f56075402680851ffa019c004862f06ba0d8406d83630626106c0c18a1f04f240448198235045a152c825904d20aa38fc6f882ab00ba040c2b0807b1ca636ac09b86810d06192432586730da6031c073806d1cae0ec421883731ca9415611a80670ac201ec822824700ba106c2fb85ed1b5e36a48298431086a36c425b8db90b0a12746915053854a367c6d99051818e1704162c677058a413e32686a8a09b08d4703824700f6368a825c235207e01ec822818d2093091c6d15045848e3682819c631206640f481f90431f1610ec2ec9045031a37ec6fc85c1208f16146b050459c22383c2e08585049a2812821d03b1c2a06546f4503b831a06446fe5033a066381c71f8df1020640ec7d68e550b0a09344f7503b849a40ea820c005076140ee729805d03aa019c03d8dab026e19f432086590d620ca417e82110a8e394401e83c700e940ce808841b000e03948198f951b5140ce12680e500ce01ec6cf84311b6216144f74007854a0afc7c886a3000e017403086411bde37dc34c8fad04d216146fc501180fe02047024d9f81d203946d94a1f83aa01342fc85e514a20c2c126820a8f5702147fe8067001218c431785f90bca0a5c808819d06ba0d841b18313061203b406d8183205229443d59033143e0c0c2fc85f7021e377c6eb8dd9054a06346cf4a1f92ce288c50f82270b4628726cfc07f083601740818f9101d2039481b80850bee17d46cf8de5008a10c421980ad1f4610341c350339c0240ec81947ab8f5640ec81e827b207f381c0c68df0a07b38140c68deea07737ac0c68e008f5718c414b8a5106c640e43d58e01206701fc81950399c0e38746f88ddf020640da528c085030e294281bc05d06060ca409b902b0d611eae042827b1c0a37bc02e8103037202a401a80450f5636a2819c41b0c620a5c04285f90bee38746f58e011c3601740819033015a02a41fa8187021e3e8c1b683e9026e388c33f85850c8a40d636f83e2a067017401a80450f563692815c7450cf940a68158045205140c61208e06a05f01bc0638a87950e1962816c49d027940ae31880851ffa0a5c317835d1fcf03b47f35029a04e38741238da4a04f09041228daaa023006c31880851ffa0a5c31780ed0152404406c902583720d72808c08500ce26d60ce80da936318bc13189b50b4626c27fec62f20490026318862f001240440428ffd05a2405c14b902583b209da168cffd1c5238f411b8ffd1c5238f40e7805f001209e431782d1016a03040c590171cba0d74810c3632031407628282be85a30b4480b8e5c9fbb0b2c03d42d19ffa38a471e81cf2022021400486310c5e0acc150829704ee00b48018e1700fe0b447fa80e51b7606747ee42d18c5e4044042827700460b4420d8a4f01b606ac74a4ff58542017c7fa80c6a0171a4c10c4ffd833a402a540ca811f223a3c52780be9fbb017c0a88dff1fba06347fe500ba02200241488e5d203a36ec12390110306385c805901d1b76016c00482911cba0a3c726829f2042190433e868f1fde38f41898dff1fba408e0c68136a043404400482911cba40746dd80e5051e393414f82790c5e1a8c15f836306b9060e0c1900ca03f00e4037501d8c5e0d8480e85f90bda054418d501da022013403182d12037092c03d5019857e141410c50158e8a1a3a808c0092003405c3714feb8e8e1a22371c6310c5e1a3614c829d0177022405d42d1801218c431780c9019a0d7416880ed053206a614e80bb83ae09da004d0071c9a02ec80b8e5d04fa375407690071c9a405c72e80bb04fa3754042827b1c52013405481831c2e05e405d90071c9a405c72e827d1baa021413d8e29009a02a40c38de7010204040048dff00ba063480a40b39d2a10747fd4009816602ec8038e4d202e397413e8dd5010a09ec714804d015202b40ce800882d31d1436640099cba09f46ea81871bce040414f808100123a247d684051d023a3c030841f02d23a540c88165018e1a243a3867082d310ec08a40099cba09f46ea81871bce04041fa829f010a020431890011d1e176420e80091fd63a540d486e30c961a340b482631ac206e415c8c36835302041f083731d0206ec0d4400982ca)) (q (ReplayFast.packedGroup 6 0x9f413d8279010236447d6826f054a37347078e351c463a1c02f8519009a10bc0c886910d26191432486890ce61c8406385ab01d2098c5e08e829b2310fc34c4bc1810a3eb41378e0f01e210cc054869902f23a1c0c88163020229446f14a61801202c400386310c5e17d42f6856520c22984042903104f209ec81b8d910bb203c47ff8d590b0a098c73c8e231782013412c80ad1b6210341e38e6ea06f41a41318d589b2318bc81b8d90a06318c48308081000e41342f685f50aca002405882a5046a40c42ec8d5b0b8238dc0e985190d22191434d8a8304d140c68308a610102001c82685ed0bea159400480b1054a08d47ff90311c6a074c28c86910c8a1a6c1348a8302a229f2541c59f1abd29f671a8db10a3203947d44a618162002453e8a61084610bc2168e7b1f1639fa53ec0e501c229f2530c6e320c2001c2f685f50aca069c13780b1046a002431890710bb2413c530827d1b96373c1e58a7d82a23672530ca7d1506167c5305071a09a069c13782a51f16419413e8a68a0cb02046e18dbf1ba6419428c5061800e413400480b1054a08d40a8905f1c56390c6d4842d01ca41846e29067079a054c724506f8cde1d14332506182a24182836c04f0159417e317808904e6417c371506b810a011405450698c5e2f8c2cf8bdca0cf00dc32680730436196400886410d9a0ec27ffc4311ffd4106214842d1cf119e636b80c70c9e19e2326c68f0d2e190432686590daa4102830c00720be021482685ed0bea159400480b1054a08d47158e431b5210b4072906101e2069c1378e052022019406d8435043e392c832c69303221924831c673018d418631885d9204d417e042862f04e60a3c12e5027a04e391a82ec0c70cde19cc32086490cb21b44820d04100e5416e1478272a09f020482685ed0bea159415286310bb22a1482785190d1e1a4c32086490d4619cc82d85c11cf63844746842d0322031a82dc62f1b222f7c13182c2a09f0204152862f1c6e380c71d84230b8206446c88bdf018e098c33b904f0585413602f80611c652a161528a85204f17046ad4a859c6e39ec28c842d0d2e193436a83b107660dcc2498e83087614323d6c1cd04ed14660e9821a8163001c0048519150a41340a88e2d034e409c71f81d301ba02c404282af046a36ac0738e571f16097472d804d0f5a191434887ae8f5b021453f869b0dbe1eb47ff8e550b0a09a41f2827907ea02b27ffc0851ffd40e681c8218a09b001c71680090a3206748138e3f03a637c454280b5055e017c11a81830432381c81cc69502061eaa81bc26317bd3f6e1b9849d07692a1628c8085001229fc0038e2d055e017c11a8fdb0316068c703807f15093f6e0038e2d001214648138e3f03a602147ed8a7f055e017c11a862f0bf217d42f6836112da03b418d821901b609bc3498e070c9219cc06381911cb610fc21d85651ca639542a990318b0a3562813c0850c5e17e42f68273051e0d8418d8ff982a209727edc62f00fe02047038e3f1fc22a360168276950b031c33986490d261ebe02f862f04323fbc0e682771c7d1466317851914f11a66255850c8a33001c004819d0a32395c71686e3200e38fc0e982af046a017c10c86930c9219cc2fc85ed0d321ebc18d4a7f885210b43dcce551f5a394a3d7cdc700fa3e2c72d842f018e037c0a88daa8f5b10bc21884331caa394c352c58506e60f9a34ccfdb04de381c0c88f8b1cb5146671686e3200e38fc0e982af046a017c10c86930c9219cc6e3807d01c6108c063818b1fb609bc70381910a32396a137c08704dd146602f807d08460abc34986490ce6038c063818b0d2e193436a86910c8a1b7c28c843b087e3954729858507f6192e1b983e28a33108c02f85090a1a146424984ab1cb2394c1e485530765001e004862f0c961b8c3d68ff9000e062c1ae83610626089c34c9013207d1a661b1818b016a0aac040823500ce1ee413e87af057e1a8c35286410c8a1a643338a7f1f1603ec82180db201a06042188179012a000c01f82690b0a378a53fc18b0c62176453085c11bf6063412682531c2238948068179204d298653f8a8d15091ee60c590311b79001e0048ff9055602043d682350c961b8c80380670c5e06741ae836106c60c4c1139037000e36f43dc827b1b82092c6ce9057084610bc6e78f8b1ba51ee66de805d055602042fb85ed0f5e41346e78f8b01f6374c06d8431086637346e584b70b0a1274530400786c609f4003841b084610bc3d780db01f607242848e8c8f5f1ee43d885a30f5d40de1558081046a371c6f890371f16395c211905b04a636aa546c5a3151940de6f882ab010208d472d842f20b636ac12590391c3a3f84806818101fe40dc6ef505b80ba00dc06f902ea07308d412581572071001e040827d01c2001a828cfad1cfd3fe63d6864b0dc6401c0048e3f1b8a4144070807d054a08d4317819d1ff20d741b08363062637bc0039057050236a41258e1aa0a3192c37190070c5e062c1ae83610626416a3d6c64b0dc6401c004862f0f5a38fc6e282a500fa03840ce835d06c20c4c6f789b31ff2414482dd0132079414602e90329ff3108c2178e471f1b3e2c72549b381fe040c8018e048f5b3fe400482ab0102192c371900700ce18c4317819d06ba0d8418987ad1b7a414413d8dc11f1a17646e785c120b2) (ReplayFast.packedGroup 6 0x25b42fc85ed0c5e0c6c0d3835d06c61aa46cfc4410f6715742de46a984de40443768235209a1aa406e80b901c203a43d9907f01a610f421b8d9f1c6e373c7418e7b1fde011405683730d2e0fd437f86e507c141fe2de856f0b711ece6e28e47010a10dc06d46ed853e0a8471546a984de054411a82bf0d4e1cdc349865d209a4044354821f1fde08642a58da91c86000c2da80730b9a0f2c72346a9857e1aa437f86ed209a380c7198da70f6616fc2dc841b08863e440c88e3a8f6741fc71b80fb0b9a10dc3d980daa0ff107c1e5864f08b606442878e3b20fb110c28442c1856602c411a862f20f60d8c0ce8361044e0c4c2da85bd0b7e17342208443049a094c6cf82c105921a9c39b86470d0226cc14f907c936701747258e4313660654816507d80ba16f42218441087a02047379043032a400c73f8db91c4e3a1c07f81d1007636861b980128583367c6f7829f058237ec6fb86a71bd636841e580610e6e00ec32e8072a0f718bc1ad822703b91b9e21584270dcd41ae1218e189feb03ac8354fa98212400a737c5b50b7a16fc20d82c48f570a8402f81d31fea106c2de85b90a9616fc7d485188b4f1eac02f86750d2a031c2d382208b5f39bc2d78dc4a0f339147d68e42a0ef02243178277039a3fd283ac1d30aa60882838c05f1fde087c2a98e42a0ab1cdc3495009826e37ba737c28104fa386a718c7370cb92f0602f823d203d2a3e2c28e34912310a421686e79c6a3eb471946b780ba198e0638fa70279195e249849d0a1a38ea328c74d0d6d19161bb8418880b022c7d683ef1b96101473d43db83a6017c1ed46418932348a2d7c27b1b8102c6058800709eb18bc2fc85ed033a0c6c1b040b1800e2f0405843319c6a154c73c40b189ea069c137800901620a9411a80070c62404432083310b5e38d404586510c8a16742d18d690bb23ffc21883eb1b860fbc718827d00860fd416190550131193e54782c28c8b001c05880090c8a193a328c0e901c238dc7ff8dc28c9f001c05886310c9e29ac6b086e31ffe1762327cfad1c6618c413d827d1c32370c12c8fff1b4e176471b83cb193919162e085a11c6e3ffc3718dc304fa2a222d7c009000e069c13784f50662190480880b1046a16bc004855303a6017c05882a5046a39e432283db001216742d1864f1ffe1b8c538464f8c6217646b446458012154c05886310c5e09f46e58fff0bb239ec2e08d610b46098c5f543e39c06383c2a98fad1c190cc632081a704de404427a854b016208d400380090c6210a42c283311c06017c2a98e0d0c8a09e413d827d1c0236fc12c804d1b46039432883e30bb235821f1c08500ca03c42198f8f077a0f040568e0b06da12a41fa803d1c260f8c1e986e700e6193c3314651810a09e42df85c10b420ae47088c5701e210cc737846c8c8b074c02f86508a9b05446d14331801219040d384f50162001c1a2833104de40442c286451c763644719854d0b0a18c480481e504f60a5c53546458852152c03282a50c6217dc2f281911aca16846b085d90aea354464086451c6610cc7c783c11c6212a41c690748c8b22441b983e70dbe191433880c701ca153e0a88da6866300243208585034e09bc80884f501620d142a783310cae09ec804cd650b4235842bc85751ac6354429c8fcf0e0f3dec38246d99cf63644746465783a6017c2c28651854a08d41ed45518d3619143488fee890314e41ecc5e120121c12198c4f50012154c2a785510c82074c02f85850852069c137901101620a9411a86310c5e06446b28bd10b420cc46b085d90aea111c6a88c8120e203941ec83db84d21a6c322869104310f662fb85e504f614e438287070cae194439886d90bc20f641ed8481071212e483ac48919dd41c602f80c720c319cc324c6490d263fba320c1a704de404427a800901620a9411a80071c56381402f85531c863eb46c890611c8a392c2148191018e19c433986450c921a2436f86930c8241c410c50738b4216746b2507184f2154c7218fad1c8a10a4318800d0022073c0b283e707c2386c0bc859d0b46024c6b4889f1b8a1764832c0f114c30134054464180be10a415280c70ce2191436f866f0c821a8c7fa82c3002216741f344f5834e09bc00480b1054a08d40038a611f5a364427a8bc11c56392c7028e45085e413e0d38d911c960644041805f209e031c830c0e520bf05446d4504f80be40de33986490d26087a5e0c15120bd13d60d38a611b2209bc00480b1054a08d400384f50b5e161481b8e03178238ea81bc08100be074c28c8269206b1a44818c7470d352f060048007046a02c453081a709ea16bc2c2842904be02041528631032222446ac8a6b0ae20a5c0fc8d6304b22bdc5e083231f212f0644a81a700ca03746cf87218866036a2d7c081034e36447d6826f1c1e38d4743819103a610bc7fa80e50b5705446d844f5810236447d6826f054a08d413c827b04fa16ac2df85c105720aec27a8e0f1c6a3a1c0c8805f0a3210bc7f444f58b0a224411a84290b0a2f040409065010a13d432486930a3238dc70c80f1086601342368e6f186d13d604286730e42031c2d7819109ea38047088d47186e01340788e6f838202a25e0c0811ba6389c71d8e8d010a013402f80f1015a14641fa840d0d2239d43228371206916ae11a85ab0b0a35842b78d588b57))) (q (q (ReplayFast.packedGroup 6 0x420a85bc05b047200ec03750b5865e0d32859c0d10c5e07340e986a8a163124c2878502a15f152c2de50ad9c9a0a2471450ab85520a7c72750a981b210942148e7f1d2a158e2b185bca14f16147434175806e00e46e181751bb542961588e4ca147152c11650a181b2414e2af85bc8f53016c82986ff0d2e086400680030f51414e02d86610d0a414a84fc42f149d425e3178b93068e2c8a84ac0c706a219d439186bca1270d8c13c82da9b7b0a2c6de4bbb884e10ac6fc8fad1bed095e12b8bba8b9f173c2da4e1d8c5e387405d8e3ea123424470b428983ae0a22848c32f1c991b2e39b86ca8d7f1afc36b508d8b9e0b8a145c0850c5e0a2c13950838b9e16e2840d06f018d41ee026828f03ae082a824ce3f065e393a805c0891ff9400e07782da851318bc044828904e9400602d80df012a01c47f3ce310cd13ea608181369bb302041334249971a258c124826f0bf217b40cc818320020c62124cfa91bb2258c1378b8d049217e42f68319202e091c70e4fa992c6021c1248235171a17942fc862f1f523f9c84b820a9fcf09bc2fc85ed005a0754801831e9f53021c3178019033205da6ecc24504912fa6318862f04ee0a6a35cc7490d71258e5f48e0712c6376412481572091375e07a807a97d3405c5c685f90bda0c644b1814b1bb12f762fc85ed062d19b635f866c8cd71bfc3354bad8ac20f024b1cb8d04922eb4190832517ba258a530c08501de0a445304bdd8bf217b40ad81531b460c6412386e492c704442f285ed0bee122c3168d1518aa044c0dc8962975b04442fc85e506162bda54dc5e50bf20c2a544cdfd0c6a37fa543c5ed0bee12dc0a984ac94870f2c51cc0c7150e01c2518c5d10b71202e0ce90170bca17e47d4900303060c2c01680190dc6082a124c24913dd1cf639f873c8ddf38241378df28aa337a47d48dd687b71d24377426185ce0cd2124c24902e609842a883da8f6318bc13b45518aa209bc317819902ee060c01682770bf217b43188299063228c2354c2771c81095e1b1862f04ae2c9a1edc26102e6092435483db1c051aa670485510c5e3ff43548a3915120d1c1b58a428d5318c4126829687b705cc130821706d60f6a2a8c6310112021414c87b087b705cc70382611c1218bc83d82611c1217e42f6831704ad0b0602f862f1fde08643d68e0484c318bc84281730492420c70382611c060a8402f86a90dc60214058862f06c625b4076819d01b610f421b8e0f1c22020c07483db057e381435382770e6e073480542618d521b8c0428ffd058105ce124901704c217e42f681731c121544165909304ad202611383168aa317e42f690931461095e5d78347167905ce13780870c5e05cc2fc85ed06322cf42fc85ed0632095c2f285f90bda0c2454d8323175a18b426f84e116de13945cc42618c5e28e416782cb211a18bc5f28be906b60d7406c81a70b72002484885a1044e2f72124c5f90bda18bc1308be91fce09242a8826f211e068c1ae831b05ae089c5f28bdd0b6a42022a8c279200e3f9c31782611016202470282511c060a9c0e9855104d542462fc85ed0c5e0c6c59342499fce098484882790c5e20341398e050bf217b4593909504920c5a846c5f90bda18bc8498b269fcf09847f3908d212309bc2fc85ed0c5e0c64593508d84c23f9c3178e091c0e0dac83dc365177540962df85b49fcf09e480390251c0a381c13d827d1c0236fc02680b10bf217b43178fe706b60d7483d9059834e0c6a7f3c62f101a3f9a812c62f101a4092130c2790bf217b4846900704c209bc84790290636094482c8e3f04fe093470e426184f242348038e0504c209ec372d0171c0d192e30a84f30c75098613c908d200e3814130862f1c0242440d3836106ba0c4c701805f1fde1a5c37f86e506d209e480390111c0a25b40588e0704fa36fc042804d01da02b406d83f5083610f42208e0f0c963832848c5f90bda18bc0ce8361049a0c6a846d08d1c1209bc84885f90bda427618f8b8ca12309e410a8e4104a2393c13e9090a137398c2148e6a842b021c10a50918332060c6e4508f8c5e068c1b0508da11e0d142fc85ed212209bc8465099839a09d284bc30b033204240bb509184f218bc8028e04a11f0d148479091068e425412b90950bf217b41b58b3d049a0c5a84ac2790bca17e42f68e0104f609fc7038dbf0612424c54d83031f9e3762848c345175e4244700827b1c0e17e42f6909384a20c5a848c3450bf217b418b82491c0e0dac1b28c5682e706640dc8172a11f0d1413785f90bda423618c8b8ca11709bc18c508984fe09f470f82551c9d09be0d0826e82eb021c3178174a10f021c3178037007237246f08175821206140ba5085833a0d72841c62f010e40960d1902502e542062d08008a0b3068c0c18dc6a053068c13785f90bda18bc1b0831b030609342d74fcf81da29426e0c4370b9a16e23a5c74d0e963f3a2a7c6a90a9e25ba53cce050b0a383a2a7c2b30a9e001c354896d047609041238e1920b2369a2a7c5f90bda18bc0ce836114f20c6c6e0823b048e153a7ddc23b1c693706354896e94f318bc0ce83610d5225b480383130abe16d42de822d0b7e106c21b8443005a07548019011208625bc317836106260acc1ae83631f7640a402e82411c363704712829f01c60b12354c62f14f2401c16082b30162) (ReplayFast.packedGroup 6 0x5940b38103065e37ca87ac00500e143ce6f98df920ba4352853c635214d43c68058e430ac643aa877d0ef05520aac73085631cd543be8058e411c86158c85246478e6e191a875d07908523932873d0a521d542a606c90e7213e39fc85490c8a1cf16e42b185d11cfe108473d50d38b0a398a85ec1031bdd37d685e90d320a20ea40d7900b0bda17dc0ce819f1bea390473590e71be612dc24e90ed9cc6161469150eb9c820aac73550bda1a642f48288199035e402c808818b00b6069c7208e6b0556031c33887470dbe439c874c6a51cc5439e0cc81af2016404485e818b00b6434c8288e6b1c820aac06380d901aa0344851c3f321460ddc72f50d3a17a41440cc81af201640440c5805b214a031c33886750e8e1c8c34486fd21ce066c0cf8a89a02218bc8698bd702d6040c54450d3a1220cbc86950e7a17a41440d7819901b2035406890dd07e6428c1bb8e0aa1cb0fd41f750e3807601c2867c3cb00e1424e02d80c70cea1c8c35e86730e6e1b4433887470d3619bc3a28659007a0f1c1b783b100e6152c11a822d039a099c1a6d093069900d602d801b006a433a870c62f17ad437e24e8df8a1bb06bc805819921b7092486cca791c2d435e6e68dd521ab16141f350d39bde392c24e90d18c6a13f2852c2a92149428e33987370da219bc3a2865906da00c402d803d078e01cc1d882352145433e03982350459432e705803d078e01c285ed051085a10ac0cf8e94a16b124c850c103027137d60cf819d1cd110be0d7842f1bea393c85080069beb06bc805842f1c7e0664703832f01b218bc6fa8e531f5a39542b181b51cb94176197800f02d537d60cc842f1c0e06bc8058e3f065e428472e83a90bda18bc2fb819b033e37c425b8e5b1797127431a8bca885f06bc850842e949f016c82e442f833206bc80590110316016c00390391bea42f40d7900b000e40e452790b5085210ba85ac19f035e001c8059039217a293c0cc90110316016c06386750e461af486586350dce42d472550cb833206bc8059011000e40e40c5805b018e19d439186bd217a0d42527c199035e402c808818b00b642440cf8e95149e031c33a87230d7a0d3285ec05b033206bc003900b20720d9485e442f885e432a866c6350206059427484faa19710b40cf8bbaa1933eb474350bda01640440c58df5833e38247358e411cd2066c6fa8df3018e040c33887470d121b7c85e858502ca431e27783e4a17b062c6fa8e631f5a3984859c49d0d6d41068208e81084a3a2284ac3190455414685081aea07342ac1518e40835f066c0d74ff7a02238140e98a809fd315747294fa9a172381a6fac4270856398c7d68e609b7b36f415782b11c5d36f671e82ad1cd52eee8288e86965b175c23649999c821aee31a8d5e836b16145e841af833e06bc0cc818b01a2016c3178de91bda37f403f81b517761aec6f782770062075c6f58239133237fc1578b2d1502039406f8dbd1be12cb606c80d50a96154c1de8df6933306bc0cc8de9033e37f406880d90c5e1aec6f782771bda075c6f58239177606d403f818b00b616f42dc854b165a2a04156899895033fa410d46bb835e067c6fe8bbb1bda06d40cc8de900fe062c06c805b054e1aec6ff85bd0b72152c540821b0d2e1bfc33b80c7165b03940738df10ba237ea540c23d217237c235dc1af1bda0a9c0cf8dfd17761aec6fc85851aca18d44ccc4f51be51aee0da80d901a2016c7d683f31bee0db41bb85531bea0f1c1d886d50dfe1a5c162c23f043506d6068862f039a074c13b8dee835f17e42f68135058a42cc81c8345063e08fc86389991502037c0cf82ad0316016c0d78e5b1ba60a2c7d48ff71c9506be08182ad01b2034402d862f21860cbc0da821f0432152c0e681cf0b7a09dc70e8e1b1c9a371431a8a61035e2d020dac18b0d2e1a4c37f87370d0a1aec09e835109e62cdc0da8b86950308fc156818b0f51266616290b3207204d42fc85ed068a0c7c11f90c7055a016c07290c91502067c74a807f055a18bc84a8e4b065e2cb459390bd133142560c580d901a218bc13b8273006209e41f98f9108523a1a540c05b055a08fc07290c9218e01fc0cc818b01a2430c5408635085e4252540c62f1502424413c8272a19303642de85b90a9616fc860d0c1043d431e15681990316036406886e705821a3c34987450e6e1a8c35d83510c6a385c2dc85bf2172381c07282c6a18718bc5915039858a08fc0cc90c31c120b1409a85f90bda40e2862c5851c81430628282c6a16704d40cc90c1216613d470450b3858a08fc09a90c1058a17e42f690c320730c7c81c47338e921ccc2f05039a166062c02d903901b20344318862f05420a9c1578e4f1c8239ac13b8273051616e40188dc90ba20b3c1f98e65082a398c1fd899ea18704d427a50c1826a17e42f68345063e425a85fc0e50f5142f60c580d9217a087c34b86ff0cee031c2d2907f1d2942f606c854b0b4616f474a466b812a19ac34b50bb83a60cbc13c82668dcf067c70a42c5826a17e42f684f5063e38bc84b819f1c761b9c09a84f51c5e17e42f6831f0332380c03f818b01b2034402d862f217638f42dc85bf217a38ac1398279166e0b4c71680e505460b1285ec13509ea38bc0cc8e030c5e0cbc0d98bb6a177067c71d813509ea38bc31a85f90bda0c7c5c950b981b2)) (q (ReplayFast.packedGroup 6 0x145c749512f886a110c74750b180b60f2c1d790b108ad44b67f3809897cb062c1ef9079085a107c7268e311c8d0d46805805b06e62f9421a83511c8e38fc2e083cb08b642c41d74be58316016c286850909260ebc1e683cb17c90d461b9900b0562016c06784351c8e0f2c88183af0926140c128850f08b616fc2d082e306c60d4285ac18b00b638cc6c8843f1bda42d4286413b80b604ec6f850dd80fe016c06390dd225238b2895ce390a2e38da894c0890cde1d1432c805b0c5e09dc0eb8e190076090c03750dd86e6022402d80c70ce61cdc368818b0c5e154c88183b50926143421a82771cae073486e5127887e449607c80daa247016c2a9823915014486158807f031e016c06386730e6e1b440c58e451c56448c7218d91087e44846f751238316016c1b98553076a440c2498e47086a1432890c50d0206124c35b505b8316416c1e683cb1d263a3c88fc4350a2e142282dc08900b618bc03980370076375482d8e28a23b19bc3a286591c9a02247fe8e3d216e42b25f5c44320a6110c5e18e7517d6446e3d991188f5308f43d45119a18e39e420e8dc11cf5431e212841f1b823a0a73ac2a3055a38b25f5cbc30886063c03f805b018e19cc39b86d10d262fac73a90afa15e389a73ac4430f65389e02d862f1c66390c729808904ee08f40e6821a97d7062c221850d0926016c27e8373215e0ed25f2ce470a2e392227ecdc109f92f0e221908286df040c35b435386de01fc0c7832f06a50dbe06f80e7218d0d4e74a82ab22323eb473f842d0116016c063866f0ce61d1439b86650cb21b4488d83531cb60dbc5e18e8d1ffe10c48898dd2978718c431784470b8217645f585a317c90dbe02d80c70ce61cdc36886710e8e1a6c52783b1046a090c008836f1c4e099c73a81d50a8e015413c820e86a73eb488c8e951cfe10b4155805b018e19bc3a286590ce61cdc368911b00ce19d439186bd0ce21d1c34d86e9031644347468bc3220a152c128822d039a09ac2d1835297870aac045836d00220fc413583f51786167c22c511b9d2a39fc216805b1c76154c87a83b0a2333eb473f83c7079639d41f58e8ca22f062c02d862f01123ff48038e3b04ee0d7413c82af039a075c1b18e270472086434787450d460afc80b8e5aa22709f488951158b3a3282889d0e521a54436045910ca2230ddc887c0ef0831443621880fd20a341441f94e6b801239aa885c693055e08fc838510980b638f47408e5d1cee08f401e83c700e52f0e3178bc2a1a700dc04c4be381ca434a1a7c6750e461af474482ab03220cbc31a834f06c62f8c1b28e5497c710cc5f180cf0bae09441714be39d1217d42f6862f0aca0cc45f1510780b608fc7f74e31811610f41f980251c6216e2282c23d058e14147f75103883a016c1b99102a20b016c881c3cb076144067f7868f0c9a42a63a2854b0d4642a42da506d84f241b2217c05b0c5e3ff413b8e3b03ae0ab42178e26a1ff039406f8dc6835f06bc06350fd8dd2116287dc1d321bb08f454050d3a02e39525d6c62f011209dc0118bac9c63022c71883ee975b18c4317808904e609dc06d81d7175942a62df82c6803f008c00f8276a0a3009406d4da184f6153a321c29f20ad174603f818b0c6218bc1978e4b01123ff4139868b04ee38ec74381cd03ae0ab471382390076190c74684370ba1190e02d80e7083a2a04063854b0ce216f43a384410c86368473f4e3188ca036a2e8c5b901b617445d6c0f105391a2e317808904ee00c421e83f289fb016c3178e451d0602247fe80e704ee0f2c71a81d7055a388c217c0c7047200ec0d7c6731c6201ca0c5c0d9033210bc07280df01ce062c7038dbf1c223ffc51890dc831710bc07380df01ca06bc06c862f033a067c8288405217a13f40c58e691d0e3a54320c32f0369062e27e842f01be039c06c9051080a0674317864117a22f5c0c5863521a5062e317864117ae03640d7842f01ca039c82890bd033637fc747818b179212642798e930a3a2f320c5c18b033206bc80590110336067427e80d9085e03940739051217a43e434587370d0237fc081805b0df7124c09c464189fa03640d7842f01ca039c82890bd01be10140cf819d033617b42fb832f1be639ac73185850df612c43208e668df7067406c81af085e039407384fd065e399480590a9209113f606c81af20a2402c06a8e43175a03640d7842f01ca039c82890bd201639340ce8e41033e392c31a819b1bde040c05c818b00b6124c27e86fb0e6e1a0409c50bd8b72158c72985d11cf542a6066851d165941460cf819d033610bc07380df035e402c2f6862f0bee0ea425b905121c243b41978bd117922f5c87b85850c6a42a485e8dfca1ef3a5424e8dfea1db17dc2f683a9096e39a46f98e6b1cca372424e8fff21d943862fb85ed075212dc7208def1c96393424e86351a5142f685e8bcb218f374c7ff8e8c979718bc5e550bd9baa3ffc74750a99d123a1c31a90e09beb09444f7442f835e066406c8df5085e38347d6856321b910be6fa842f033206bc80590110316036402d819b033a067c87790a9018e19c433a87470e461a2436f86fd21f6158c863816521ee42f2863d0fb1f5a43f487c90f3020605ac1978e630b0a431a87ccdff21f239aa87ece411bde392c8668e4ca1f737dc7218e6121f3040c197816aa1ef) (ReplayFast.packedGroup 6 0x62c8418dbd22de01a42258e3b1c7a3a4631a889f2249112e7d6807f031e016c06386710e8e1b7c3178e9107aa455c225832f17ae45a40c7807f0ce21d1c34490f902a63a4a225c6750e461bf433887470dbe063c03f844b2239455e034807f031e016c06386730e6e1a4c1b6801121770ef42a582209d2319c43a386890cde1d1432c818f00fe016c8ab8e91065e05ac00090baa2d343548b54e919f5a19c43a386df00fe44748b48e90a2df17d42f6862f1cfe3a042b286351abe2f5c6b2889d0b3a0cbc6b490511c8545b602d80c70cde1d1432c807300062a02828c62f011209cc16a80da858b0eb403f805b01a6106c1628e691cc206447d684411cc636f473580c70cde19c43a287470cca1b7c530800520a239048b2c58507f20f92828c62f051609cc6e4827907f60262530d0d507c239041fd828b1b9119b67d68e6300fe016c318836d000a003c1b8807302ca397c11c81791c3e151c02a8a61082a0e8a162c41b075a01fc02d862f031e41446de80c70ce219d43a387230d121b7c37e8e211f5a19b48b29167058a112c19790d517ae45ae31a8e868897111c3188e910c6a13ec22583e1198e41e414584149d233a1c72583e105160fec6e942c5875a016c828841b00fe063c6de80c722ce388433887470d1219d439186fd0cda45941ea86730e6e1a4c06b836d00223a4424983bf0a960b12748c18f08360dbc8688dfd02a63a428b3c6710e8e1a240c7807f223a41748b3466d831e106c03f8e3b1c7a18d427d8513219a19b28b2cfad0ce21d1c36f915722ce45948b4c635190d45960c7841b01a601fc8b251678ce21d1c36f8689031e106c06780d300fe292c88e83e1065e0fd41fb83fb02ce39dc6ea8179009e02aa8b2c42f1d0e435472551578cde1d1432c805b000a42ee11f80729c43034c2fa85ed0c5e39fc7198e810aca18d45eb8d651abe0cbc2ce8e431ad20a2413982cf1c4208e44fa5051831e106c069807f0c5e10f42208e791c660ab4063866f0ce21d143a386650d121a6c36f8a8907c2001482e8e399c860a2c1398dcb04f20262544c2ad019e034c03f83f507ee0fec7368dcb0516013c72190bb015913f60c7807f00b6001482e80731c8608e41448e20875b01fc02d85f50bda0ea420f83cb09fa420c6de8565075a39a47178e6b0322154c0638d5f1ab219bc339859f0e8a1cdc37486d108b613cc1d943ad89fa420c6de83cb083e01fc0c5805b031e031c33987370da20ecc07c83ad011641421d6c6730e6e1b4433887470dbe17b41d485f50aca107c03f83ad220a2a24198855307c237ae86a83fb1bb738ac1458dc295130f2c317911d0daf0cbc5df43ad86e60eb474386bb1d110ece1d483af07660db41b9912b06623a2227ec3cb083e0ea403f805b0bea17b427e8e691c5e064436b8e6b1b7a15942a980c71abe356433786730b3e1d1439b86e90da2116c27983b28daf107c03f805b087a398c1b986d722c2440a36bc6cf0da21d1c39b86df0ce60f8406383fb054e17466e4828b1c8113f61e5841f00fe016c0c784fd1b7a031c33786730e8a1cdc32c86d10ba21b5c0a58071000a00e48828de70aa6376a36bc07f031e016c06386750e461bf433887470d12034c0af862f151243dc217828904ee12746f581cd224637b22e8c6730e6e1b4433787450cb20f2c20f805b22ad13f60c7841f00fe016c27e85d1018e0ab471d849d092e19b66f681531c71174627e843d031e035c1e5841f00b618bc33786710ce61d143a387370cb21ba434486d122be44142a585b50b7e116c0388001177e321c27985d089fb10f40c780d30796107c03f805b0c5e458c06382a9055a13f47158373051609cc1d78dc304f21b5c1fd866d21a5458e02d86710ce61d1c39b86890da2457c1d751618a96173a8afc18f00fe003c1b9816b065e13f28aec7b31cc1456e26b84b29407111c31885d90bea17b47198e530aca08f42e08a02a2b339846c88df30206063433150c18316016c317835d0b7216f41b185bf0a9615747f48e33047a43028abc071000a0eba8aacf8b1cc9454e1898360a2a3107c2dc85bd0b7e28162a58a04a26f3e2c89b4f93885a0ea40c5850d0926142402d8f9306da0dcc89583311d0a0eca895c08b07e525b64b680da9f2710b40c5850d0926142402d83af076a0f342a9912a940b0ecc7c9845a9407280c50285a3141544de80b8e64950b062c02d8e551c6a0cc411e8a84a0d319cc39b86d10cde1d1437483cb00b60dcc88183af0aa6124c71685030b8244da5efc62f20d22f7a86ec2a500fe016c86e8e551c6a08f42e0864e854b0a941578e2ca04f38fc7158553204d1bae01b837307f6025c33486670e6e1d1c36886eb2161453e21a843f1cf5453603380daa2973e2c72b51499f16451e6e7828b1c8d4516726828b1ba9450e2119053149539c6045843b07e60ddc8418f8b1ce139ce1e683c71ce539c6154805b1c6e395c738823d007a0f1c03986590e8a1a3c7f7510f81160fcc1bb802507de18c4886910f01b545067c58e7aa277062c89c850d0926016c850913aa27f1b646fd513d80b6152c540823d1fd144ee7408d911bfd0dbe0c7807f06dd44e621f84431d013a161e683cb1d0a145c74151378a1e116a89ac44320a544ce1e68e92a263062c02d912f0a1a142424983af076a0f342a585bd1d1e)))) (q (q (q (ReplayFast.packedGroup 6 0x3a1a851c3cb000a402c86290a31cd143161e5818b00b6143428484930a1e4542851c62f0daf1b5c7254e91869a0014805806700fe016c74890e7018e19c43a386df214e390473586a51cc6022c85150a7869a0014805806702be062c31780f901b6201c44f863521213a461a68447000a019c0c586311d2203e406d80850116372420a8e631ff70fec4294e91800a0d342de854b00ce01fc0c5805b0c5e03e406d808b100e227c73e8349018d0d3680b834c827b0ebc0078373027a37e235ec62f17ae2f342798bc8869b0d3435e818f206e10fc73046bd869a00148058ffb21ce01fc02d80c70ce21d1c36f86bd14c339047308e6b1f5a459473146bd800a402c7fd90e700fe016c06386750e461bf433887470d120d3431791670a261af41978bd117ae16142d18bcf0ac239fc21d8e788d7b392c21f8e428a27402c03f862f0c6a2f5c27d832f0a2643347488e48869b3fec002900b00fe016c31783cb069a063c81b8e411cd610ec73183730b0a29845e886e102c21cdc37589470cba37240c38de1007201c21a6c00520163fec873807f00b6031c85386710e8e1b7c1a68e691cd610ec731837314c10d36002900b1ff6439c03f805b018e19d439186bd0ce21d1c34d86890cde1d1432c90a70796033c858832f02d60004006807304ce08d41a650b1a016392c21d83518cea1c8c35e86730e6e1b4433787450dd2402c88e83511c89429e1e58ffb000a019c03f805b018e19bc3a28659214e42c42a58251045a07548718e1ea163016c06386730e6e1b4433787450cb20f2c87a9104a14f01fc02d80c7079618bc36b86750e461bf488e86350a23144427d5037831e06447344ffb800a173e2af85ce9d23054c6f74e8b8c5e458c19784f317ad39f633987370da219c43a38689220644148af8e62800b405c0024517a22e392a1d9d037018d05fe1538fee800b00140bf8e6501fa062c1d98a311cd6145c73080691f5a388e73180db111f022486288948a2f39ac71785f50bda0ea42a985651116223c06d43b3800a05fc7328e2f0bea17b421984371cc2159473582c58aa635646af859f0bae356a0bfc005031617e42f6817f08360b1484183b32282364418f8ffb172616945c643b383160ea42169041221a3a3a162c41b058a427c74a842d085243248b742c58836420a0bfc17f000a0b140c7807f00b6062c8418dbd018e19cc39b86d10d020ecc7c9850d092613c41b78f8b227d0ece0c5850d0926142402d8e8f2276145c89983b2858b17d42f6862f01a610d421f8443087644bc8a78e371d0615942a98d59179e357c2c283470b3e448461a8d5b05a609ca0bfc00503160b14841817f1c7638dc71e863501fa22743d6c89f01b505fe0c7807f00b6001416290831b7a031c317817f07523eb43d68e23065e2f448538bd69c4701a40c58e231c733a3472580fd149d388e034818b1d211eb60c7807f00b6031c33887470dbe1a6c344862f1d1e447452580fd065e074c82e83e1100e059c13383f5012605e413c80af1ba905fe6de818b0bea17b4317856522de05fc2a9888b1ab22f3c6af832f0c6a167c72590511ab505fe33887470d361a240c7807f223a0cbc0e9816702d6099c08082791bce05fc7e78dd4858b063c002807f00b618bc1628dbd018e19bc3a286590f5a38842198e8d1c6e3a3c31a8bd7065e391c14490b71c491eb60c7807f00b6031c33a87230dfa17d42f683a90aca1eb471d8e3d0c6a43446af83ab190d1eb60c7807f00b6031c33987370d26034c3178e230aa62f3c6af832f0c6a392c3d682209c47063c03f805b018e19c43a386df0d123a54747911d08620d3c6f5c32f20ba2a260b384fd89de0f82162c18f000a01fc02d843d086e11047418e8d1c6e39ec1b982ad018e19cc39b86d122c23f6c1d88dfb079a054c745400589fa001471782c500fe062c02d8a890a1a142484184930a1e36f473591590bea17b41d483cb075a154c2b286cd1abe35643a2859f0dd2116a544c07f087e110c21d8e611cd6398c2a983732206298436787470dbd001600284fd8836107c211841d2106292a002c18f058a01fc0c5805b000a143424990831b7a031c33886730e8e1cdc34486df0da21a041d684fd227601a47d68d9106de43cc89080f9149f022406d44fd83161434249908300fe063c02d80c70ce61cdc36883ad0ce21d1c36f86890cde1d1437486590a12143c7198e8106de37dc2538e7d07aa115c1fa84fd1cf219b604583ee89fb01fc27e83fb21aa372c1458e42875b016c1e583b2800b063c162807f00b610fc221843b1b7a031c33786710ce61d143a387370dd21b7c36880051c6638d471e83731bd642c2002c07f031e016c06386710e8e1b7c34d866f0e8a199421d843f01a618bc1d683cb227239e454483e507c216140028e38875b01fc0c7805b018e19c43a386df0d361a2433787450cb2110c21f843b075a39e454484fd07c10eb603f818f00b6031c33887470d1219bc3a28659075a0cbc225c16b000201c21d6c07f031e016c06386730e6e1b4488e91210aa60a2452791030472388a162c44700fe016c1d682c521f2112c7348e2f1cc206440348fad1cc6420c6de8e6b018e19bc33886730e8a1d1c39b86590d121b7c3408a6106da003c33683d50776399c24984a9027237ca87cc421083a2eea225c2c5075a) (ReplayFast.packedGroup 6 0x4f41a682c920ae37f2164c2c921bd0d3672d849d1be1090e1d48e4b1c8a37bc1b989b3093a1a1c35f83ae806b10f42218161019e035c06983cb000a01fc02d82432156031c33786711cfa1d143a3854b0cb21ba434485b5006a16fc22d845907ea0d347438e6907f60cbc6e9816702f202aa1a6c6730e6e1b441e5805b1d16398c1b98895075d090e21e844302c2402c1e5800500fe016c7208e4b1c7e0a8c528416187960ea422380050bea17b431881610bb215941528243031e0644735842f0b8238b472d834d0aa610ec6ac8585150910be6b48d610b46356a1a6c05b1c5a38741a6855304721932121c00502c20a9422386310bb201fc02d80c7048619cc39b8693085e0b4405890751c5a18fe2e0824713e110be0028161054a090c12f807f00b6031c1d485ed0bea159422386310bb20f2c31f865d085e38ec7178e3d08760cbc834833117bd19761d485ed0bea15943178e2d209239742a98bce8c7f097c00282a507ce10bc7178a891c7910be03f805b018e19c43a386890cde1d1432c815f047a45b40398553000239ac848816a87cf393c5448e5c854b36f415282d0848718c400280d30c5e111c0b083e704e609dc0eb829d04f200c41d4807f00b6031c33787450cb21ba4121842f088a437471e823d20b510be1e583a907e20fd420484590b8244221f3c3a90bda17d42b286310bb2409c72642439c5a387472e81cf224505861e580050316016c317844302c203040c890371c76396c1ae823d06c606bc8808e4a835f034c317827704e6073413c901882c3110c002807f00b605840d78e3b1cb608f415080c720c210ba0d7c005035e097c12186ed054e38b2121c1af031618bc0b0835d06c610f4002807f00b6031c33987370d26090c16491071c690b2603f805b018e19cc39b86d10ce21d1c36f866f0e8a1ba41e5837322060f9c1d7854b092616d473785bf04c6116c28786bc8487034c716823f0f5d06be317818b02c20d741b1843d01a60f2c002807f00b606bc13b8273039a075c13c842f0c7e0a8471a8e190076090c03986590cba1d1439b86cd0d4e440c164854b204918fe002807f00b638b472a8e1d06e600ec11c80730cb21d14366863f075e004c24e8497020237c472c814f1bbd10be069862f0796062c1ae8363035e09cc13c843d00b6031c33987370da21a4c1a68e6f1f22152c11e91031c690d360698e2d1c3a08e43d741af80b638fc71582a1047a031c8b690a90cdd058622180d3079601fc31781611cd210bc36b4161887a034c1e5800500fe016c317834d02c209dc0eb906d1c5e393c70f82a1047a00ec0d7506d8796001403f805b1cea2946063866f1cfa458c3a2854b0dd216d42df845b112b13cc643434d887a033c06983cb000a01fc02d90ab018e19bc73e87450a961ba42da85bf08b6116474583f51c5e398c72783fb07ee08f43278dc920da397a0b0c0cf000a01fc02d8e3f1c8238ac151823d018e45b4337854b0e8a16d432c86a30b7e01cc1618037007209e46e28a511bb900160c582b3000a019c805816108360d3485390f1217a4314735842909fa03f406d889f0b4a2252862d09f031618bc851832f2282201c89350a7869a106c1d4842509fa4434518904089fb443c741434d8836107c211841d1496158c8878e7882c305841a6818f202e44dc81b434da02e0d340b080052016019c159807f0316016c84990bd21de031c33987370d02388c85384fd2161388e7328e6b01fa443471144fd8c5e13f2858ce4d1c82391c31a80fd0f59424e8a7835107d629847488a8921453a4673284331cc12a26317832f0c6a2f5a530c3511d1e10cc74043eb9c8e10cc7214351886e110473d434da02e0584002900b00fe062c02d834d2106439c06386710ce61d1c39b86df0da20fac53090c506a6142488783511d0a0dcc352913094c301fc02d8005201605841a6908321ce031c033818b0c5e298427ec32f17ae201c31a80db01fa3a3a1a6c161000a402c03f805b069a0d3c87380c709fa399421a8e6889fb19c43a386df02c20d3c002900b00fe42c41a98435087644bc3528e82869f110c21b8e8c869b0584002900b00fe062c02d834d21ce031c33887470dbe0d3c1f5ce411cca39ac88690e8869f01fc02d80c70ce21d1c36f8689019e058400280670c5e29841978bd7212605ac0b386351cee003c74783eb09fa0d3a530c6750e461bf433887470dbe0584002900b00fe062c88e8e470c6a443427d8e4506e6139c1f0434d80fe10f421b8e831cca391c1b982a9065e031c33887470d121b7c5444161800a019c03f818b0c5e0d34530818f031a405c07c90371be6036c28684ab010a022c4038e611b92398c0b086ea94c3405c1a6800500ce01fc0c5805b1d2243bc06386730e6e1a045309053214e39ac7348e611f5a449c4478e62a14f402c033818b0c5e428c286913b221e42841978bd1100e16148938e78a143124c02d8e43095642846f750a38c5e39fc7258e951f5a0cbc0da8e8694c301fc02d834d000a3a4487780c70ce21d1c36f900b2146429c53050a3869a420a748c34d000a402c03f818b00b60f2c74890a321ce031c33887470dbe43147208e6b0d4a443c73150c58ce61cdc36886710e8e1b7c3448005201601fc0c5805b06a61434249910f075e41741a8435380fe3a5472583530d4a)) (q (ReplayFast.packedGroup 6 0x402c71f813d07ce0f341a9911f1cb1041e72e8e570dae10d47c94105800a00d46e08e56806b00140c585f90bda18bc01a841b018a107c211841d21f2292c8a190c1020e3eb46c88e63020a2faa083c423083e1074525841b0c5e398473c808b07e61a2c5f28377065e39b41e88bbe820b0c7c1978b22806b111c0028631020a1764083800705a202c431f8035000a0414083800705a202c450182a5088e18c42ec807f02be062c02d8e2d02c2031c0c8903f1b22396a0b0c05b0c5e19c433987470e6e1b7c34981611c7e022413b8e1d039a08e410c41619f5a395403f858507ca35842268c80820f111c0028631020a176401a807f0316016c317826502c2041c80590e70a26063c06386730e6e1a0416485c108962f4c851832f21421432164c105020e402c873807f00b600d422380050c6217641328513031e031c33887470dbe1a6c344866f0e8a19640af862f0591041e0b08265088e001431881050bb200d40c583f908b6063c0c68107206d116e0828dbd04ca111c00286310bb200d403f805b0c5e116c7358e2f0a261704376823d0112152c3278a8104f2426222dc1051b7a01fc02d80c70ce61cdc340866f0e8a1a8c1328447000a18c42ec80350c5e116c2e0844b1ad22f4c1a382c7047a42d471d445b820a36f403f805b018e19bc3a28659006a111c00286310bb209941fc806902c238f411e845b00e60f541e88e931cee0dd41dd849309520dbc6ff445b800613ea0b0c265088e001431881050bb200d40b0900b21ce144c0c7845a8a2739ac7308e410b823eb432e445b80fe016c06386750e461bf433887470dbe1a6c344866f0e8a19648058447000a18c408285d9006a057c31785ad087e428c28982c994963934848905d08b60b222d6c62f1d02390c2e0832f17a505861328447000a18c408285d9006a0fe421f9037006a041422380050c62176413283f91f5a36f4069807f00b618bc0b08e6b1c5e398c2e0823d1ac2193c2c2827904e639020b0c035020a111c00286310bb20fe421f80d30c5e058413b81cd09f638f42258e3a89f701fc02d80c70ce61cdc349823d0431058603f805b018e19c43a386df0d12111c0028631020a176401a815f0c5e428c2258a4b1c9a424482e816108b72f4c22683e08897170431a8d6887f317d42f68e810aca1bb2132c447000a18c408285d9006a01fc02d8e4f1ca63974132818f0562031c33987370d02112c09d8e5b0c6a0fe422d413b8316143425584930275116e0c7807f00b60ac406386770dfe1c9433a87230dfa18d427d85ad08a2321a225c00501123ff4716825f0562063c03f805b0c5e10fc13b8e1d1cb6073411c863515020fe66b2859d1ad1041601a800500fe057c0c5862f020a0d8422583f92016414c18984430882410c6fb86431c850fe6002844b07f2430415087b31c650fe603f805b088611047198e7f047a0a840c89077018e41847214105806a001403f805b08b6041480590532072110c21e8441206e39e47308e43018e19c43a386890dbe41741fc83e0820b00d422d818b0d0e04140c7818d206e3984083c6991be5041601a845b0d0e457401a845b0b36001403f805b0c5e0a8c06386710e8e1a243d7832f17a22f5c0b5800d020e041444a8bcf0a4e184c399c5550e661c4a44ac55d227a38ca3d7c00500fe016c01a845b0546031c33987370d261a1c3d990ae8d0f001403f805b0c5e034c2218441206e38cc73082ad047a031c33987370d261a1c2a585b50b7e193c13c82731fde390a343ce3300b61464713445b800a112e6cf8e52806b111c00285f50bda18c41d486870bb200d400382d10aca1bb42178e2d0aa60eb65418d58806b111c00286310d0e176401a83cb0316016c1d6900b04ca112c0c790371cd6143428485c10dda124c2878a0488971a1c1d6900b21ce001422386310bb2099401a83cb00fe016c063866f0ce21d143a386e90dbe112c7358e410b821a9444b845921ca398a225c687075a402c873807f00b6031c33887470d361a2433787450dd2196400284470c62176413280350796062c225832f0591112e72685c11ad2116c31a850f0a12392a1d6c447000a18c434385d9006a0ea403f805b0bea17b46de8565075a031c0c78e6b0dda393a1d6c3a90bda17d42b284470c6217641e5818b0cde19cc3a287370cb21b441d684930a1a1b5c22586ed8b8210ba225c05b089638f236bc3a90bda17d42b28e4f1c5a397472d86bf8c6a154c6af4687806a0f2c002905320fe274c123823f1c59112e11e807682c318bc5df413d80fe016c00290ab018e19c43a386890cde1d1432c825f2092112a01ac447000a18c40b0900b006a001c2ec8265027a063c81b8e6b1c8210ec2e0865da08e398a09ec00502c2402c01a8007088e18c42ec826521ce0f2c03f805b018e19bc33886730e8a1d1c39b86590dd21a2434d86d1027a0b241978e6b0b82116c2738458859301fc02d862f02d62f4c000800d00e60adc13342658c5e412472e8bd117ae090e2cf8bd2827b111c31885d91c8238fc72685c11ad2358431a85a31c96440c21d8e44806b05840c5862f088600d481b9153207500d621e844302c2402c1e583a9000a062c02d85ed0c5e17dc01a835d06c20d8c18984b7048604f414f834d1a4609945e4413d8796001403f805b018e19cc39b86d10d02) (ReplayFast.packedGroup 6 0x4f42168891175a43ac11e8100801b3704006401180b61412006c005006a000405f800d083616e42de80c300fe18bc72b90531c6e15bc11e87ab135e098c4f7400d8836062c0078011001a38c472284271f1902fe000862f020a059484f813d03220cbc5e88bd70b4a02fa0c8c00102ca427c01a909b1cd639a47d6842d228105966e0816482d72f740b3c36b02c105960828001083600d40c585f90bda18bc7329053065e059473d8fad1d06109c36c831f16450596000841b20a600d4212842b1d0639c47464161a12e2cda082c001020a427c09e80bf085a10a47c58bba827b000484f80351d1e3a34216842922823eb4741410794fe3972082c00100223904082907907be109c5f58e4a820b2f94863401188361a2c88d400f827a395a000c005020a00040078009000e02c41528011048e040602d806b0bea17b431789af13ea27bc2d182630b0a167c4f68a7d1f5a1592008c0050002003c00382a501620024082803500fe057c0c5805b0bea17b40068011175a38ac11e89f513de168c4f68565075241e4827903d0765004601a810500020034002800f000e0a94004807f00b610d400880c70322145a008c18b000218bc1ae8363006a04140068433000a003c00382a5001219cc39b8011225202be02d823d035d00468858e2a801f00040828035031618bc1b0800f053e00446e0807f1c6e0c4c8298dfb06a20d3c081818d21650046082800f053e062c000862f06ba0d8c01a807f00b608f47f786970d1e1bfc3a286770d46031c16381910b7e0d3c2dc400f8002041401a8dc1001b062c317835d06c6016c72380891ffa401c13b8e3704f2073411e82a1203100060828035000a01fc0c5805b04ca00048059039018e19c43a386890d361b7c083816105a200347328e6b1cc23eb4731888f0b0a43541f2800f00220fd40b2826902f209e413e8dc901e202ba006d0932072099403f862f065e2f44403816b02ce090c0068101020605e4133827904fa09ec202842321e62a242c290a31b2239e2168c161020e00d4132807f00b604140028001201640e406386710e8e1b7c33787450cca0b447328e6b0d4a398c0458fff0862444c6e442d182c2041c01a826500fe016c08280050002402c81c80c70ce61cdc36886710e8e1b7c34d8689031618bc1978bd117ae201c0b58167001e0034080817904ce09e413e827b04860b442118a890b460d4c1da84930a19108e6f38dd51c52014421142d18c5e0cbc4038bd700fe033c21a843106a6435c31a80a91bce014471442438c5e2f5c5e886310bb2090c7474161820e00d4132807f00b604140028001201640e4063866f0e8a1a8c7268e4120720dac1b28247186e30f42cf82c6820f00d4132807f00b604140028001201640e406386710e8e1a6c344816105a2041c73242d1806a01fc317832f100e05ac0b3800d020205e4133827904fa09ec6e08de51b9e38948298051019e02a20b0d00b1c8e041e21b9052800300d4132810500fe016c0b08dbd018e19bc33886730e8a1d1c39b86590d121a6c36f869305a2041c0008e651cc238bc7358fad047a398c28c90d50a960dc47c78e5e800300d412f90931b7a099403f862f065e2f440b5800d04ce09f42028001075b2a3c71e4001806a099403f832f02d6000402d823d00dd041e1688035000a062c0838e651d222eb4720410785a200d4002818b020e38cc7158e3708662eb2083c03504ca01fc02d81611b7a0414002823d075a041c1688161006a062c72690791c86424c1ef80692242428c31a889f1f710eb631885d91d1e0ecc2a59073085d041e04481050c5e041a168c03504ca01fc02d81611b7a031c33987370d2619c43a3869b0d1219bc3a28659020a00141d482d1075a116c1978e2f1cd608f42a9851888b717b42fa8565000a01fc3178bd117ae201c0b58167179e003408081790b46099c6f3910904f209f40298dd5084703c405443ad8bda05842fa83a90aca36f401a8265020a01fc02d862f075a38bc7208e6b047a02242a98d591502357c0e6859f07f309d413c864e875b00d40b0826500fe016c6de80c7020a0eb48948e2a875b001401a816105a2099403f805b1b7a031c33987370d2604140c5823d075a2eb41d490711c990eb6002803502c20b442f685f507521594132807f00b636f406386710e8e1b7c082862f01a610d41d68107820e09da1d6ce4d06a6154c4cc42d18bda17d41d485650c6238dc2ec8e8f0aa60eb46ad4161806a0584132c18f22aa40da0b0c16104ca0014855810500fe016c31780c70ce21d1c344869b05a238bc197880702d6059c006817904ce09e413e827b1b86419470c42d18ce61cdc349843700b608f428c854b059317342d94265800a00d42fc85ed0c5e3994197831706d6425c5db41619b82041401a862f1c6e391c73282ad011209dc0c78107839a13ea082c035000a062c72b8107020a397400380b11c5a04ec72987b908662eb471f8585047e27ba09dc0071c5a02c472e85f50bda18c431783a90aa615946ac8bcf13da08e470e825f0b0a098c72a8a691ffe0a62083c035000a395c03f805b1c9e063c0828e5d0562031c33987370d02041c72984331c9e063c0c5813b1cb60f9c09ecbad1c7d041e0028e4f031e01fc02d81051cba0ac406386730e6e1b4433887470dbe00d472b818b020e))) (q (q (ReplayFast.packedGroup 6 0x9bc31a8dfb096e127469d41078002003c0828dbd01a609240c585f90bda18bc083826f02ee0c7c01680ff04ee0d4c06f8191058a16140c18dcc832317b42fa83a90aca392c1328190820f106c0698001049218bc70b8e031c1e29e40418289051609dc7008dbf039a037c89140b98836035c06981050002062c02d862f01ce041c05c800f07ca402c852834f04de05dc01680ff035e0eb4223856108890f9600081070172003c0828dbd07c902e606b80d3000209240c59139224e10ec05c85851cf10f96073841b01a6062c02d862f069e09bc0bb802d01fe09dc1a983ad87be3eb483c8df7010240ca1a9c41b0002092402d83510102031c33987370d020a942c281371bf10a9602d82a486a3106c069805b00da020c0638fa720110d3e073841b01a60004124805b0c5e383470b8fad14f2383c144828b04e6020c7008dbf04f2031c01d83fb20de0262133c3cb01ce106c069805b000a01b46f18081007228e2083c5f90bda0414083826f0136035c31780d3031605dc016825184a2425204dc62f01a6062c0bb802d04ee03fc1378001049217e42f6831f013610ec13382d1832637fc6fc82b18b0a37ba133d0a501ce106c000824900b6099c1328081018e19cc39b8681075a016c2a982a5826e37fa133c3a90bda17d42b280e70836034c02d80051d1238d40368df903a60204133409b84de17e42f6831f075217d42b2862f01a6062c0bb802d04ee429407f802f201a05e41e580e7088e106c000824900b617dc0078445096e0fc41fa82a521c20204063866f0e8a1994374845908ae143c35e826301360ac42ce82c583063752158cd5f09e63482152c001001e0ea42f685f50aca429402d8e951c9638ec6fe80810aa6074c133c5a71751099672685531c55064672686351751041e073841b0002092402d8e170562041c805901114f210ec0078e15018e18d433a87230dfa1442083c0011c2e0ac41e583a901ce106c12485f50bda15947018553020e29e421d86bb1c29041e000805b05120a2c7008dbf0472419a082c001031618bc05f813b020e3824732808702ee008489280010dde3824843805b083610f422184411cc639a473083730209041e083908282cb18c40438085011636fc20a8ffb1c1d041e05f813b0002062c2f6862f0bee034c20d843d088611040078165020e38441a78e8304de05dc0418dfb096e03fc24e8d2917920d2435b41658002110c00784410836034c05f813b0316016c31780b91c1a0204154826f02ee031c6fb80ff143d041e0008443001e10f420d80d3017e04ec0c5862f02ca01b47078e8701020aa408341658322402c0008443001e106c06b80d3017e04ec0c5805b0c5e05941378177005a03fc0d7854b2206001436982a90e46392c6f78683205906be2fc85ed063208ca0b2c19120160004221800f083602fc09d8e05055205920c8c0010886003c21e841b01a602fc09d818b0c5e064471a806d1c1e3a1c1568081020d06460008443001e106c069818b0c5e06440bb802d04ee06bc1548243855a38aa0d7c0bf027605920c8c0010886003c20d80bf0276380c1568165a2c2001209ec08702ee0084892413b8002062c06f80e71b9e060c708410784de05dc6fc80ff216504161e5849d00e204061d781690cb102fe21b8a30806b00040c5862f1c1239040438034817300040c5862f1c1a00d4721406d8002062c3178e0f1c8a00d65468176801f064c0cb8dfd04de3852006c0830796016c00280c70a9619bc2da87450b7e43f2002c05b010619e488140018316000406e80e501ce001400690ff1cae02147ff8be3001e0024058813b1ca610cc5d68e3f0b0a04044f7400f886e25b2006d017000b000407380e5001e02fc002914b07ce396a002c0bf0316000407280df01ce003c01a8005221a00347358e630b0a37d403f8001017202fc007800d1cd6039c0c5800500ce388c74880e501be00d48868e630d4a1b8439b86d122aa43b41b98e6900b601b41d78153092e399a006c0bf065e0014317800c800b02fc0c5800101ca037c073800f006a03740028dc91cd602147ff8e630b0a224c39080c4820301b464040c59c5e39ac2fa85ed0aca39842a98d58800b02fc1978004817f062c00080e501be039c0078035017e43fc8a58e4f1cba38fc0428e5b1ffa18d436b8d65113a394c219810113ea03147c78d5f1ca216746b485750782321c6ab83d3071a39642698cf4818b000407280bf1c9e003c72e80e72296396c31a818b01be00d487f80851c7e3ff436b8e53020227d421980dd0ade11b42358c870a3a103472c83d31ca102fe0c5800101ca037c073800f006a45148a485d1017e019c8058e4b216218d4219909321c2392c54381531a52125c72440bf8002037c6ed80e72292003c8a2818b01ba02fc062916f00d238e431a87ac820300040368c86818b17d42f683a90aa615944458d5f0c6a38e205fc18b0002039406f80e7001e00d42fa85ed086615941628e20806b18bc72b8e651d1e451c1978a8917a23a342c28e83087613f2007c18b006a10dc518800101ce03940078e4f065e18bc06e90ff010a201406d40358002039c06f80e50c5e395c7329147065e0014006c00d04a226ba006c0010c5e01b45df40058bf217b43178317164500060c580050002106c06280bf001a002400380b1020e) (ReplayFast.packedGroup 6 0x199432c8681054a04f40c88175012a370c037828f20d50646041805b018e19cc39b86930cde1d1435182790002092411e82c30b3a087a09ec05b026e37c209dc62f010e062c0bb80ff005e008413783ad07610376000818b1c2e041c7038e0f1c1a380c041842901ba064c0078d911bd1037611e80e501120004124805b0c5e031c33987370d260ecc10c859d039a0fe2038c0050172000412480dd2016041c13781af05a2041c3178087031605dc08490a50752410402d813b027a39146f180810072031c33787450cb201c41e58e850322142209ec62f010e062c0bb80ff04de4294000824900b6020c15880c70ce61cdc340813d0df6143209ed0a500b6020c063866f0e8a196400082490c5e021c0c58177021240340bc8435032204f43758585058904ee083862f010e062c0bb80ff04de0ea482080010492016c09d8083018e19cc39b868105620d442c290f702710d4602d902d1c950ac61588dfe8277016c7228df91d0e020424e8662820b395471f85851cb903761d48005017200046de810504de037400782510136064206ec0b9000a36f4082862f010e062c0bb80ff005a17b413781af075217dc1a5813b000a36f405c8105010e09bc0d7862f031605dc01680ff06960ea4820805b076a031c33987370d02037400280b91b7a041413783b50c5e021c0c5817701fe06bc1d4904106a60d421dac5f70bda0ea425b85f50aca020c7448df91d0e0cc424e887a86a708f402d83e50aa60eca1a8ce551be20d3404186b6869718bc13b8352820b0ea42f685f50aca410400086311c2e381c7078e030aa604140078f8b0bb238445ef85c10696365a082c55301060004703823d01ca016c1d9400d8112000402d862f04ee0734540821b001e19341e58190800b00348298005001a02e4082826f035e39d42de855d1fd238cc128834f8f5237da082c0010f663832002c00d20a60034082826f017217e42f6831f0009099e71a87a91bf10946000818b0bda17dc09d800e835f062c0c190fe81bb37b432b8138800b18bc043818b02ee0084016826f075217b42fb85bd0b7241fc06d82770a9603742e68005027714348ad8508800b39d41d480010bda17dc00784b7000a395471a8df91d0e08f424e89a2800b016c0418425000a391c71b90fb1cad041600690530172000470380011c0608f400085b920fe173470883cb13a5003605c80010316016c31780d3083610dc22184410276003c082826f02ee00b407f82770472003473c8df7010640ca006c0b90c5e034c0c5810502ee00b413780d7001a157c0d74239a15640e471f413d8276016c6ee8e470072433a006c62f01a6062c05c810502ee00b413b810901fe09bc0008443001e10dc09d841b00b639d41a88081018e19bc3a28659027a003472a8e351782378a09ec13b1c6e37945e08e56801b0dcc20d80b91cea0004221800f086e04ec02d862f01a6062c0828177005a09dc13780ff02120d4404080c70ce61cdc36885f90bda0c7c2fb8441096e403412483cb04ce00341d7854b212e05841fd834d1cde098c0c181c10d7a374a082c0010886003c21b813b0882106c06780d300b6381c7078e111c1a0a8c041800d000a0fd41fb83fb0a96382c6df804f015a09e41b28e6e81730004124818b00b618bc08280b91c121bbc735808702ee421c017813d01020aac2c28e631f5a0fcc730841b086210ec09d8e651cd20f2c0ca8a38827b00d405cc105031618c405c8239201604f41a78107088e022c1f783f32222453211cc0b90002062c31782510472022c7d683f31c1a00bc0bb423984a204146de80b9031604f411c43b180b637fc7268e3d1d02064c0e982a50d061c8c34a90ba875b18bc043818b02ee03fc13780010492016c04184290b0a37bc09b86830e4619d406380df059b060c6e24239800209240c5805b0c5e383470b8e031c1e041c034808308520224144828b04e641448938e011b7e036c0078e15039e08e406f82cd0c6a2a042ce8a0a84a304146de80b90002062c02d862f04a2143424983ad07be022c1f98031005e0db47f08e171c060f8c21683b50daa1bfc34b82770002016c83a8e04875b02e40c582510a1a124c28483a9020a36f42f685f7075a09bc8ad43ad87524104000805b1c2e380c70781070aa60dcc14483b51c021b540e782390dfe1a5c10d42518bda04142fa83a90aca36f405c80010316016c007825107be022c1f9802f06da0ddc7f08e0b1c2e38541f183c7085a18d41d888bf0da21cdc33980c701be04ec7ff8dbe84a3041405c818b04a204f41d643e58c5e021c0c5817701fe09bc000800f1bfe43dc35b80df05890eb62f685f507521594000818b1c22385c7018e15020e03f431a8553011222f406d4251820a00040078dbd0172062c09e80e7075241040008e171c06383c2a98004827b18bc09e41078002436a05cc0b9020e035c082900b069e09bc31780d3031605dc01685f90bda09421a7c0010492062c7088e17221a29e2083c0010172064400780d3020a09240c5862f1b7a041c530834f04de05dc01680ff04ee0fac2c283ad1f5a443473d43ad86a604ec2198e78869f38442198e0c8323034c0008249031618bc21a912f0876384474181770b0a00b413b8e46820f17b408285f50752159405c8001031617dc083910d1d1e384471b8e8d0aa6)) (q (ReplayFast.packedGroup 6 0x482f4005800a0aa41538e2e800b090c7204001800a405c0048001001a0012004c0050002062c80580090016060c37180110a9e40a440585ae80230004002800b000e062c004808700ce4034317835d06c206f406d8443062600d46f881951cb500260028001031618bc1b08313201600d48219135020d000600280b30076022c0058035016a03040028001031618bc7018e07001238141ae827706c600c405783f28013002c0008e071c0608f401d8fad1c1a0f7c01a80c3016a0304002824900b617d42f68011001202c42b283e3136225cc28c86e30c9a3ffc1e58e10802300d405a80c1000a062c317843d06ba16e41b185bf002100ee04d800b006a02d406080050002062c02d862f1c06381c11e803b0112401c13b827906ba0734810403b847a00047078035016a0304002818b0c5e041c702835d06c600447f885bf0d2e16e42da86ff086e11042a586d51c22440c7064035800a00d401d806b001600360068006807700ec002406b813600d40358fad000a000402d85f50bda380c7068e07047a0a8403880090162159421685531fee1e5c83b406b9f5a022c00280010316016c2fc85ed0c5e0d84886831b04de380c7068e11047e0f2c03b86590e8a1a3c16082a7055e38143458e16806b001401a803b8076405c0d74035800a00d40c5862f06ba402c0359013000a0004702829f0dc901ae0028035031618bc1ae806700b602e4043900d02ee03fc00581bd01b6106c03580c70102020c036406b80b619bc33987450e6e19643408137000a062c31783610626000402d806b0aa237c4822901e8173001401a818b0c5e0d84189900b0002383c08390111bd2002c7039057083610942b18e0c806b00142fc85ed006a00ec137831b211d00ee072800500021b9201ac005031617e42f6862f006a0d8401d826f063500ee05e80011c1e380c15082a7055e381c7028e1705120a2c80380bf1c0236fc13c8e11007642dc1fd912c816709bc27a4035806a026e13784f5000900d600580011c0e383c7018035084e107470a8f8b1c2100d611e80011c1e020c02d80c720ee19cc3248e048017405c002c0010316016c31780b9000a382472786ef010e09bc0bb81af005a00bc07f800b1cc63eb41f983f11cc2106c21e843108760fd401a827721ce39ac7348081032a04f4063400b800200143778e090c5e021c0c5817701fe02e40d782490106002c717900b1c8208e42c28e6b012e026c0ca91351cd1026e02d8115018d025e20d84250ac63982005c083000200143778e090c5e021c0c58177021237848068179017206bc8438e4f1782196c3a38667001606547349155030637241fd8096801702e40028e4f00021bbc704862f010e062c0bb81091bc206bc5e086590e8a19f433782a1010603fc02d80c70272106c21384930a1a39a2002c0b90002062c02d800501163eb4005900b0472003404d80b50186003c21d850d0a1244ac1f7825109260db41bb83f504de129c7038e0d1c2e39cc28d83af1c221b3425a813a81373eb404583df0002062c318862f0136292c3dc8e0d02ee00bc1f98431087639ec2ec844b1775026e7d6808b0316016c2f6862f0bee02cc04d900d02ee06bc01780ff02120fcc1f8841b086210ec1fa84b701ba040409e80c7010201f4166413d80b619bc33987450e6e1ba4340813b1bf640b4746413b8796170422c410180b639346f38e8f010200e452140dd82f200041248e5b1be20d346ef8e3f1cba395c31a8bcb007202041e582632002298c0538dc6813700040c5805b1c0e37a48088e1701ca10b406386730e6e1b4404d912b06da0ddc70583c7075e124c24e850d1c2902ce000805b04de381c8088e1701ca10b4063866f0e8a196404d912b06ee432a04dc0011c2e381c3188431087638442ec844b1c29003621e9052801700147d680b90002062c02d800b016a030c007843b0a1a44ac128849306da0ddc13784a71c16381c7068e031ce600f411e810100e5002e05c8e75000a3eb41ef800100161ee47068e3301ca09bc1a7400b8172001473a80711f5a022c0c585f90bda18bc2fb800b04de05dc18f802f07e6026c218843b1bf63a3c74684b70c6a12745c2400b9cea01c41ef800100b6385c7038e0307c610b4072823d1fee003489583771c160f1c8b6864d0016086a006c0011c2e10b41ef83e31c063eb42f685f50aca223400640719f5a00040c5805b087a1a2c895802f06ee3f847058e071c1a380c8088e05007a0f1c072823d00e619643a2866f0d1e031c28c841f0a960b2470840058002092400280dd2016041c13782d1000a037480581070c5e021c0c5817701fe02e40d7826f214a01c402d80b31bf239140408115018e106c8a1909f1d063e2c743411580b6287a059c00501ba402c083862f010e062c0bb80ff005e02e40d7826f214a01c402d8083022a02cc06341158002092480582b100b619cc39b8681022a161480441158ce61cdc340806700b63a0409c84930ac20efa06ec071000a02e4000818b1b7a0374137900d0276064c0078df7087e045209dc0b9000a01c46de80dd035e09bc09d82670f7104ee0028dbd017201c406e808704de06bc317818b02ee00b407f834b027604f4059c427085202ca09ec21504f2020c3178087031605dc07f900d02f206bc137805b018e19bc33987450e6e) (q (ReplayFast.packedGroup 6 0x140cc81830076372480681811bc200fc0af86ef00ba004c727862f010e05dc0168179010638bc11d86a9054203847f7827d0cd501c6317806d944e28941a38a34807700142fc85ed04de0c640b38013800a057c009806d046a05cc127803a80db004c033800504de021c2fc85ed0c5e06640bb802d212900ee009900b000236c46d485cf0b0a36ea009c00504de021c00085e50bf217b4317831f0332060c8068177030200b43d8803b002636b46e48de11c820954844830b1c3e2fa41818a0e807700140cc900d01f209bc2fc85ed063e2e340098e631c8216140dc908d1cd5004e0cc900d03720582005c06300f500260238f96800b000400280091b46002c1298e070002368c70480670bf217b41b5815106ca0c64115899b03aa0904700400b8012001480585cf007500260028001001236b4129800a802328645378323147d002e00480050016393c8058e411cc600046d685f90bda18c40a88319002239ac2c280131c3e0a5c13d824112e9004e0008dad01e6019c4bb401180ce026a005c0011b5a01c4127806701e618c4805800b201e0a6a004c0050012094c03b400980da0cbc0098005201617e42f680770132054418c80af002218bc00440af80ce17e42f683190137157c118409980260daa03bc06d065e004c000862f1b560dac1b28bb680db001480580011b52094c0008005201636a40098e3f0bca17e42f6836b06ca054418c815b02ae18b41858b3f13360c945484013800a019c03b900b0026026412780710c62002c14d80451bad002e12780f900ce17e42f682df0016006c036822a81330cbc000862f1b6206d46dd4013800a402c00085e50bf217b46d480711c3605440ab83090632004c6ee400b849e03e403385f90bda054418c800b046101de2e7800480e3093c03385f90bda1cb4036c151063101ae0908a9a8083075410740358882158a002c005000236b407985e50bf217b418b8f9502ae387c1848de100270c0c54a40118c5e04148248256801f017c110400d811218c431781a904e5002e2b7807a80130d9458e400582d600042fc85ed0bee00140048e091b46002c70b86e709e218d40cd815b063e37a470984b109322e12005c2b31f51002600280d1000218bc0048dad00160034720400b8012002c73580051cc617e42f6858503364272006c01104ed0026002819f0bf217b4004831f00160014068862f001a09dc00880011b7601b46dc400d80d601c4726400ba1720012004c19b000b00043178005011209dc00480111b4500263178005011209dc0008009002236b2004c07f001218bc002808904ee008c139827905160a240c7800d001e002c008c0f50046006c03b400b8002002c6d8400f81fa1c82005c0011b7610a46d3805f001500360c7807f001218bc002808904ee008c2fc85f50bda1594006831f001e01040088e8906622e2a008c63105161054044862f04e609e413b85ed0bea159482681cd04be0044145825f171600d46ed80131c6d00d62a98e7b1b96004e1fd8b5f0b462d8a008c07f1bfe3a3c8a290ad1d02040c008400f8c5e0014044827700460a24145827304f2002403f818f001e03d42f685f50aca00d406d400fa08241340008db100160104009400d80124104826862f000a022413b802304e609e41458289001a01040a8800e808303f421a80da801b00243178005011209dc00680138bda17d42b280011b4e36ec6d786bf1b7100263178005011209dc14580010bf217b431885f7017e105400984430882002470a8e0d1c1e368c7088dbf001a0fec18f8de9096e12745ac4009800a004c22084430c620a2c05f84150c5e022413b825f000217b42fb80091b5a398c73285d11cd2398400683fb1be612dc24e8cb2802718bc0448277004641442dc400980fe002405f8005011218bc139827904ee0a2c144904d17864464007800d0bda17e418f9083019e18bc04482770046006c1398fdd02c100461b9804107f6038c04c80130c8e19a2007c001001636c2006c02d004617e42f685f7062e00340a4400b8002369c6d98da51b3a0ab402083fb01c6420404c4005800a002401d818f031a40dc7318e411cd637cc6c88585018900260048e091786003a004cbc3206d00162fc85ed00120c7c005803b000a00447318e6b0b0a2e32008c32f0bf217b418f90c2800b002c01d85f90bda002418f80051c8239146f78e4d08520044038843f0a1a124c1b78f8b000236a407a80631c8e038c6e2804500ef096c03d40719c9601b631a8b92802317d42f68e430aca09945c5400b8bf217b4004831f000202fc0088da31c22018c07a800b0882059406d400b9bd217b42fb8bc31c1a12dc0058e14802300240088d9f0bf217b418f85f7178612dc0358e611cd2002c6f9406b865e430a008c5f90bda0c7c0008da900c603d400884410fe6036a008cdef0bda17dc5e18e43096e392c005c49d16ed0026004800b002200ee86c8962802305440084035888a096c2eb87b70af90046000862f1b5a36c43208dba8017420c000854d08860004008800b02a236e2008c0010b55002e220904d08360024002901100221d1c33886cf018e0544220904d0886106c05f80010c5e36b46d98daf065e0dcc5eb800b179a054c28f400b89e6002a008c41b02a21b7c34480011bd636b2006c1550959002e22983ae8013) (ReplayFast.packedGroup 6 0x16941c682110fb207ac78645ab89be15222d3c595040e0ef61de8faa8b4b019c03282eb0635162e27287ea8ac71e2c1d587848a9b019c2a68247048a3c022a6c06700c63aa41208e9c87af009400a83a500c615341eb8867115a1e541c6823b047e3aca1ebc06307ae154c1d5878b0476154611f8eba87af15443c587890f2211cc1c6849f07ae073437b455180d2018c11d823f1d69153603480630f0a211411d823f1d76154c75a4549907a1394420451d89ca216a0cac617032a127a28dc78d09ca1e22240c5690aee1e5220ec063004a00543f487ed0fd6107424083ab0ff615c42b4877f0ff20e9411f838d1d8d12063f587e900d2018c01280151d9a08fc3bf85770ff20e942404519875612061c68f56883b1fa4034806700c6009400a8f211d5a0eac1e387fb1e3e15a41d243f781ae032c240438f8bf617fc0f14255883a0fdc12a838f0d961b8228bcfa302790a9e06785bc83b7076c0c7400f854e003a289c1d902cd14463048f828a0f0c8c576450584520c5a27ec06702e600a406d44fb8c5e18ca26ac475096b188c30044a9871a129e2928536893b1674293858689331654319449784861caa248c08501121654103829a891f1bcc250427581160214015801704ea104a246c4e510d9122e22685c28913221c279889e89031734236446b89c23ef222dc4d50769115e22b81c7110d11667bd863888af06e427487688873163c21c445389de214a225c1bd0d5910ce042808905a610ca222c4cf06e510e6045808508c6105221bc5250a7110d601b806e8867164414c442f90060d1c3f3417b9dde05ec77141a983521982216c46d082910ae2c68632815b013c05641e1828611d408a84b1096610fc28341df83be07843004429824a0402213c6130c7103e607c89b4884b067c06d44238e961ce220dc5250a7910362e284058ca61d021fdc05500650fe629883f38c42180215fc0cf0b7100fe14f82bf007e37621f8c43f018d0efe21c83be87df098c2cf8f2e87db0d5417980e487d7148c29c43e78aae0f960d7870487c7148c24043e1824204121eec12902090f062cf8638877f0df409e43a784861c721cfc39f003a0e9a1dec5fd02750eee1c68536876b186c7de43b385da0d021d8c6250af50ebe1768190875b0bb40824381872e041a1bdc1430c4612da1a8c2eb06a10de6311831886e711d40a4436f8c1a18a21b0c2eb03210d4e1cb813a86a3188c0a18318869f1824319434d8b3e162a1a5c5eb0c650d0e1c48114867f188c0a184d309610cf60fc82b080e3181403841bf825a041a041c52f0a5a00ca040c0830102162a0d8c1bf0362036a19dc12f03210cde091814886671814319433185da0392197c2d30bb10c7e1738336863b04bc08043158e7a1c72189c04f01550c3e336864522550ab607d82ac861b182430282108617011405542c38b2e105a07ac0f500920b0a184c20d041e0bbc08242d18bc618ca166c38106fe1802164c43302790b1623a81148587096c00542c1888204f2158c2eb1f550ab628d81ca85530d7c1798340854b0d5c06d428b8b1e18ca144c0470015087e02e8a37043d09de173833284eb0e942c9841484e7174c319427180620e8a137c6030c6508b60bf8a3700b90656116819484d703ac005426981e21034056426786f60de4300416380de0f7402e407d862a17cc18e406180c241d2039c07d21a5016e02d807280df016c037407580b601d203fc07f02c5086602f821884cb0204134425780c20eba10ec05f0439087e02f821e84ab020c1f04251810209aa127c73f0e29092639f86f484871cfc384423d8e921a7211cc6c90d8d08ce36486ae84631b24350422f8e061c02116c7030df108ae38186f084431c0c36e421b8e5e1c7a10ac72f0e2d073639786da837b1cbc38541938e9a064a0dac74d0e3106be3a6871083531bfc35a419b8e461aca0cac7350bc1064e39885e082ff017c0bf405d8206017481140ad810a02b20c8c6090619063e033822a8317022c1f6418381160fc20bbc067046505d6033822e82e7019c116417180ce08c20b5c08904ed059e044827082cb022413a41618c5e0cf20a4c607091504f603483bc8157021405540a9810a02a209dc6050a9104e63038490826f181c24641158c0e1222083c607091d0416304830a8203182418740ff8c5e0d0a07ec62f067d0396317833a81c7021c0b840dd80d20efa063c0690781031603483ba801b0f7c00640c381121ec2060c6091f4902fe1be8fa0817b00046dd40b9800236e205ac0011b6d02ce0008db0815f00046d7409b800236aa04cc0011b51025e0008da6812b00046d2407b8002367203bc0011b5901c62c98632807f412c34d403b833e143201ac23d217d004e2798a5e801b405c002c0010bf217b4318862f000a09bc009836b06322e3401a8db11cc639540318365163a00348058e4504c601c414c8297008a03ac80d400d8bf217b4002826f0632004c1b5862f006a37e472a8e6306ca2c7402e82a3171a38d47dd819903063734070803b001a391201dcfef04c6407201ac00502be17e42f6826f06322e340098087000218bc0418199030640340bb8179030200b4010803b0dde36b47278dc91bc2017407980e1007e01dc8058e410b0a09f47358095006a025c33480db0466398439b84430a961b447ed8e6880ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4740194315862a127236cd12b08621062341c68318a91b5e2798d1e837f0e640df46d58e3a090c25346d3899a131469746778f7619dc3f246d198b20c8450446cf864e261a366c325137d1b2e191832513991b261918c3c8d8f0c8c59d46bf864630ca201c02508051af623d8032854b0c8c627416d82da0b4c152867d004a44aa35dc1ad01b505b6317808b087a44ac012837700ea119406d863302da17ac0ce81608807035c89543338c5e0cca152c0a701160b4c197867d08061194152816d01b51ade1918c10895b186c25646b5846e155a359cbe90c651abe1918c368d5b16847ec41a1863204360d0810d01c51aa61918c1681f703ec23646a5887a16e2351c32318951a8622885c28d3b0b2c0fe829c8d37184c2d086368d33344c2d08d0c8d2f167c2d18c988d2b167c2d18d768d27167c2d18d0e8d1f13cc66d468b89861334631468988fa1802343c5a30ab91a0e1908323140d1a061918c1886af118c187409f81160b4c33e912b004a00bc1bb8681013e0a963178633083217ac23282a502c1027e169867d0c5e022c04f80db0c660d5c2f581608d030664071467d88be19e621e85d88cef0c8c3ff46758b3a3442339c3ab0aa919c62cf855c8cdf075c09d466b86de18a43088aee8b9f173c64e44a1826a1282334c59f1fb1199e25e8c9e8ccb0c8c612465d8cba313a331c3231851198610d87530c71197e1918d8c8cbb0c8c6c7465b864e265232cc5a1084d195e0cc80da8c9f35fc326c323188519261918c3e869b0d3418ac3151fa1191e19289c68b670b4c1b541d983b205aa2a4c4c7099212ec63c44d58e7a18a21b8c4c709922b12150c6130a9109561b8825483c3134c0f04035854200d2155c60709a901861558060834b06942d942ad833e0ab2039c0df00e51206032802501ae44ac03384f5000909ae2688480808b01141354645809a084a321c2f3062d190639485c48c7f07540ba462d8bfe0c6a0e7c1cf046e0862007c1d3001d18ae02881328bcb13b4275891e82f705ec77e45e18c2e184430a8d988ba3173c88a8c9a8b9f16842cf8c968957188c255831a861714fc24b85c481d703ac18545c18c02099c2dec533006515763068f7d0c6d0b062ae82c08b6710ec28443e78a460fac2d083e68b5f013c05445ab8b56217c261885a8b57132425f8874895f019403484af01ae035428445638bf6041a2a4c5a10aa9078631181e08a37368404c400d801a02ca20ec5fb0bde12ca1ebc5830b0214ac09d4381819617542c1859505bd095e2918536833711d41c041958c1a18da03ac597014e1062037cf85007307b429f400180de01d400085790072044e20e87f480730f5c26c84df000215dc2b8806f0c5612e4033806506360b9401c885f10ea22844528473022500e61eb84df00ea01bc00085790071000603783d7000201d40348025002a008c26f84d90a36065441287e51036207c228854b106a15cc2b683a5105608442b1882f071a0eac785419587ae136426f806f00ea01a40338063004a005419081950fea1fac3f684510ffa15b42b987fb0ff20e941d5838d0b663b120cac3d709b2137c037862b097201d403380650a960c6c3e887c70f960b9422884730fba15cc2b687d50fb2044e291819480df16ac1eb400187ae137c000815907ad000600083d700ea009400a85490b5e0e942bb85690ae61364037803988a200e4434406f80d2019c03188750f1a22941d58eed047e3a6201cc4e5114d00061b18075022600e42a4800100ea180c034806707960f4412b8f1c807300e40738625047e01bc32f819b065516ce11f8f1c822716cc41e81b90ebe044c3e0854b0fd116ce1eb84d90b66035c06a806900ce018c01280150a163b447588ecb074a15dc2b485730a8e16ec7538ed9046e154c3ca45b380ea035c06a806900c60f0c2858ed08b5f01a42d783cb07a23bca2d7c06900c63a641e18e96883b11443fe4257883a18ca0b4c65902d2095a20ec025002a150c1d243f7893208421ebc3f700ea01a403183d71dae3da41e58fc70fd10fde034806507ee10743c683d7095e1e2c2608784883b01d41eb8fbd00ca01a425780d70c3218742bc85bb0fda06a420e83d5108e21142d0884c8b5b05740908f988a9718742d243f780ea01a4033806507ae12bc2d6854b1e460fdc77a45ad80ca01a42578063047e3b440d483c9107d158e3de81eb1055120630d84808a9701a4033806307920f54755449b8fca0af43fe448180d2019423a84b2835301a403280631dae3a6c24d8ed080eb01d4034806500c60f5c25781a91dae3a6c768849b1f8e1fb20d4c07503523ef220ec06900ca3dc47b5849b1df50fde24d883e835301d41eb86190c3a0fdc3bf857903521fea1fbc0d70196019c11f82471e4a2cb478c43d781ae03541da850a80eb136403a80d701aa01a403380630a1606a42bc83d71e4a3ac479185d71e32091c2b143d780ea035406b850b035215cc2bc854b097210741fb85d709be0f5a20ec06900c63b547b3823f0ac506a62a580d7019601a4033846d0b763c947b385531edd01d6315862501ae0354065806900ce01940318025002a137c26c850b0b5a11b476a8f251ece107411f807d0636120417983a506ba3d741b1803d078e0cac0d480748b5b009400a80230af215b42b987950ff6211443388ad074a) (ReplayFast.packedGroup 6 0x144c08385f10c850e160b682a912450e0e2c984fa8553164c36f416d8c9a05b430382a9080e13ea154c2a922560e0c083811517320fb41aa814f0a2601f2154c0d90552041c5cc81610232048c07142a98be217fc5cc83ed06aa1eb20b6c1830062059c1f68b988097012c054409f813e235c0b68af710f6060c1c2838302da0aa44918d7f0cde2e62154c87b0cda10f421882a9106a05b4326816d12450aa643d816d030600c40b382a907da248c5cc42a990f6027c154818306ee0e0c453492389ce3302490c4e9128d2476091813880df01bc39d47e789d2139c493471d999a13bc4a942ab8986133463b41c98c5e0aaa0b6c09f02da1c7426d81c90a3d1c7604f816d10ea060c1c18573070a3eb42b6866f095a0f7c3f3818f123a351468e871d18f91f9e5d28d430dae1f9c6a7491d89ce32cc62e871d197d24262738cbc91cb07b40f58970895b134425648db89e61f9a0b6c09f02da235e0e4884c82db05b443d88d59a96139c66245df8bbe0c1245fc72f01c922f631085330c0122b66a5885f89d2252a0b6c87b0cda027c42f809f02da21ec0c1838306ee229c38a48a5864e2622445c16706811ef657884e911c505b604f88a5038e21d40c183770706229c0b6418f9a9a139c663416d90ea05b43368431087a20d40c1803102ce0e1401780d91f5a0f7c0718161068217cc0c787f30e32222c3de48a78246041a452c87b0cda027c42f887b11430c8c44bcc31112b139c600489397e622462668539111f3e1c314488d83da25ba155c2f30555222e2748b868553060c018866d02ce00bc06c82a890f7027c43ac6070b1e13ea38fc389020d1c7630a85250b461c7c1d5871d049e15523dec87509ce236c3de895090eb249446b87bd83da1ef438f486d89d21dca434c1270065217e218884d89ba147a423c3890222041a422c8451256139c4ab484589de13a466847f38fe6139c27489229083210460184ef121d210627384e912111fce66484ef129d1c6638c8cd309de256238cc4e709d224b238ac715159613bc472471589ce13a446f46818d022b720d8c58d0e29027e0d8858f0e32027a213c5a30e3e3fb421341b1813e060c1c183850cde06c45b3466f8c0618bc179861d0c010cbe337816682db16343368183086210f41978714813f1fcc420858f013e06c427d85e30e7e2d9a04fc58f013e163c0b648418fe606c43368183086210f4018883502ce0fb45b348358b220cba415cce909d224ba3f9c1b10fe630441918cf281ff0bcc07f4825859e0a72401cca509ce33a23f9c1b115a91f9e38f8fed10351ece2c7826e8df7164427d43338b1a0cca2f2c1ed03d625aa1d3c4ed074d06c60d886fb0bca163c33684310f6517963f381b10b1e179437d47e78362163c40546fb8362163c3ec418f8aca15bc0c741b18e3213b40d886fb15ee358c4a381c10d5d19be297866e8df706c433ec4e51a8d0e9e272894083631c6419987e7039213b437d81b10fe50726218867c83630f7c2f2851f036212e40678679104a07245378d5512960e9c0e085a305b615bc6ae41c986de1cec7c283230392070440141c983922432401cbf3095230ca2f2c4eb0bca33140e088028fe71f9c27687f28363100c045912b061e007407681b101511fce0dd88e28df71f9c27683df10561bec3f984630a3e20d42cd843d061e029c4a185250b0e1c7412184a9123120d625c832f0bb20b3c402836f0e763e141918c33137e14940f585388fe719b4218843d065e13ac40187f28df720ac3f384ed09d62bcc57d88e31592029c23184190a3e0e2425c86fb094d20ae3f384ed15fa20966b5894d03821b2240dc5a30c2618da401c32318011f9e40187e709ca13ec2f1873f170d1c5e1aa82270e2d202e2758ac8900713b43f382d30cf219b4272816d12811f9e3f38803100f13946a5480598760c844f9480389ca1fd61918c308fe713ac66247e789ca2bc23eec32713151f6627584e519751f562728d4c8fa30c8c62347c7864e265a3e0c03102cd19f6231866c8393022c0e484fb01b219f42f583691f6e0394071802d02cd0d5e19189c2839344ac00e8357039202a2154c0e3055203f23dec71d04860faa3dcc4eb12551ede27589268f67138428f47b183d625ea3d7c2f307da0d5430e87ad8a260c5a3d5c4f30c6d0e9e29281ed0b0e0e9c21b47a989ca23da3cbc32312011e563a082150aa91e4629385a30ce51e361aa878b85ae0daa3c2c4e915ad1d362668ab88e970bcc3a4c62106351d1e27289568e8b1394472473f87da0d5439747378c46050c258473585ae1762398c4630a3d1bf637e8ab68e5f144c321472d89de2b1a392c4eb12111c8e19189108e430c8c52047158062007438a471f8a4e168c2c347198c0613ea0b0c2f306aa058238bc6210c851c561c28377027615d410543a1874204ea388c7110e2a247427389308e2b13a42778ca68e2313ac27284ed12411c2e02680aa8e1324e42778cae8e072ffc277890a8e030c944e046e786461b9a37fc1fd052d1bf62d18aae8df73e1c1b746f98c2230ba323c3230c8d1bde19089da8deb0c8c60346f1864a26e2377c327130919e621886788ddb0d541b546eb86463012374c4bf099631da373c32113f50aa607182a88dcb0c8446a46e18bb20b3c2bf46df8c0e13ea36ec08b1ef204540a483770db7)) (q (ReplayFast.packedGroup 6 0x1ecc11c82550926190c4e34255847209547e089ec84ab3f0c154830b04720ae47e084e515aa33bc2cf85c513761ca2021c04304a90aa61858239186e167c1b382a917e60e243508497094d0d9e2728c10861708e47e08972847318bc3d9806f0472354c11c806f1aae30cc03786d714ce354468f82b90b3e18545c486370e3a1d541a289cc847318bc3d98fc306ce27bc11c8fc314da2be46b08d2503da14945c7871d068a192c4e3874f0d863e141c4853c847308e40098a5f14d61854292859f0c6e1d3c7c284e514ae1b0c1c4853684730ae47e1806f09ca0c2c34782390c2a2b9466d869f14051a3e7e1862f0f662bdc35781ed0d86276c1c485ff135d0c2e27987e70d1e348c0f686c30b3e0e241854a039406348c5bb859f0e3a0d1431e4a038c2a192c31b83450b3e1c745c649b1811a0e241ef89b093df30e451f840109ca304461b89ef15521a7e361874f03da0e247c2841a86cf18bc3d98c3d14e235a47e184e515fa33d46b281ed0d86276c29283890bfe1a7c29e42398b3e18dc3a987550ca608e42e3845106ce0d1438e8b4893f713cc69249ef984230dc30a859f0c6d27b62728a5693b7048c26f81488cc319842c4c5250b11274e2728c68939b08e41b3428583da00e414282310e1d271e2728cf09383139467549bb9f0a07b421b86ae9373139463249b389ca2b524d8c447082526be6a88a6b1ac214fc34fc2430d3d26ae0f683ea8b331664319499b896212cc21f8508933311ec7c4498985da0f824c3c47b0c0125ee1ef8389082125de279869a92eb013c0c4497389ca33d24b8c1af0e4d25be68084eb19a525b62758cce92c716746bd406f80de0e0c3ec4803864227aa202c40509ca139c657440599fe13ac66841ab835610147e847d98fb2200a4acc80b15a90fce302852b07e5255e4be83271521254e3078b6c92a314bc0f9813a92632e742638b528e9b24c4609437186e22b1458284c715c10dc64a883710e99254655f84cb15ad24c62668bee925f2da42658b4a924b1394618491d86460c944cd468b86460c944dd442d810a022c06480d30859152649285490d162472492c931125e2492498ccdd19fe1314633492f897e132c63a492b80ca018c0ae4927810e00a44454925992212f4699491d99ca130463748db8246137c218c4310291235e0db80ad031122fe57d88a189862b92428c5270b3a1622037c06f05da202609781048fcf1f1c57e406f870601bc3e047c789e62b923e0c6dd15e11cf63e38ab68dbb139c56446db89ce302a36cc6c1006605bc44546c185f20bec0194641810e02140c445c188a23dda24ec4e716b5121e4d58321167d10ae36c841687fb1814215416d8b3e0652037c06f1f82140a037c3fd093a0e5c03786410d820ccc23484e702d90cbe7e08d2682db0e741ca83970c0a18bc6628cc310a2214c62e816d0b3e114465984f309823dbc7b685b5090e14ac30c832f0b811b0624e8397124601ba321cfc11a491276320806f06660e0c24e89230b3e190c27986150c6e1d4c32984e70b86114462e464391aa0aa42738cb28c8301bc1998383124612742cf864109ce157426186388c8313cc27386399f8232ca24ec4e71985109e2d08fb2880313cc610406f80de0ff61c1818e869b1884404406f8c5e0ccc6a38d490b3e01bc1cb8cbb18fa11341a684271a950d362e1872b0e7a0dbc2628fc11a3901be03786c31a95061653282b91a3a185438e83450c721d4c32985c7089a31f2037c06f066629946a4859f093a0c8c44b8cbb170e35242cf816107da097c28985430be2188408a81070b6a351425c8185069a10041fe8ee48a870d54321449d910a221c2c98fb5082e111c04680a3093a0d4c0f285c30e5208f414382850572097c61883ed170d12762fd852f0a5a1b6c08344278a8609ba0b6c39d072a1814317847502da13441b9811d084e186c01982f90c01109e297852b0a2d100e15c85c4865f0bec30042a988ea134408a41ab8b42170a0d2cb9d06462ce2037c08b00de10ec0d2850903563eda037c2fd080601bc15481830062007426f86dc80df01bc008832f145901be3608fad00de0f7c213816d055215a40c784e71966236c65f4427813e01bc360842717262e3c7e0859f17222ddc27984c30ab9109e19787c10e3a0d14352856907be109c61e8d691abe0ae42ce849d0e361902213cfad0ad205b41ef84271a4230d46ad84f30b3e0ae479e857705b91f06197862f0fcd1b0604f806f0d822e1c197c3ed065e1f040c1432f872e164c19783ec8d8329943178d490fce1b04618487b85e622fa362c59f0c2a18e2360c6c1170d1b0e26f891c8d83187417988bf05720f7c1a2856906ce1b0c360871b1ef612746bd859f0b0e176c31c469f85721a7c3628f7504be03941a283668fcf1814319859311422352397c35507da188c39747ad8f5a139427489348f5b33ec276895280df01bc326c6af0c990e0e30283828e3b0bcc30e88be8d5f1394677464d8cfa33ea2e0c62f00660be42e044ad87560a8221ec4510c2616842798fb2880f1f9c38e406f80de248c6a3406f887a101c037862f04de358a21ec06f087a045426f8d62887b17c47eb8d62886317c47eb438586ee060a0b6c475095901be0b6838508620e245358d511aca3204266806f06dd10c60b686af12422e341f683550246) (ReplayFast.packedGroup 6 0xe1c0ee80050bb2001c230831b0286031a401c0a70fb105be2c6860502dd1bf61b7855d0e721bf47bd8647064a206c4e2409d8646027419389930b462642336c6790cd905be2fc8632821f200c08e816f02a6043a4d8cb45169613245a9401f8666159c00f47d18c421f42027cf891246013a4d7c6210c7a18023fac7f5167d25fe1a38b1e813b02741a38fd892c70c844ea49578646260a452c4e50d151b3e4528aa7064a26f2345c68b0d9e2a920c7c973031d24c6066835c82372a7c1318b14809f046c082401f803e400c02749278c461a22204c967064625aa056c11b0065013e00f804f06ee102405680cf2255248e17782f10065013e00f858d0c0a077402785d88c7b0bd431e491d80ce1eba0eec1dd0c6509a615385d8809f013c134401f8a8e007a31ec2f7006507760ee8004870b18dc31e861317c20d1c629401f814e0e1400f48a58646229239ec0b50c651aee2798d26803f163400f8297008a181406cc00d0c65007e2c68605003e036439e409d86460c9c4bf401f810a027400f86ba8dfb1bf455847c797ce168c5f046e78dce1f1a484c4e509ce32c239ec35d000a18ca365c73d0d9628341908c5a90073de4019811d02911d360c481ad1fbd131e3a6837106460dc43a688030dce0c8426389d4917f200c60e4895814e1052449c14300f922460908100911b17fc18b487b86f6138a43ac93116e51d363a68bfd183a131c622474d8e9a132c2648bf4901333f469884bd191d200e4f3832115c11fd61a38b2a836f06dc35d47d582b2062239ec73d16351f4618b905906b91c0619289c88dcf1b9c3808c448f8f2c144c6832715551ece1a386588f5f019406a875586ba01f2397c60f1a75121e397848715391cfe3aa8c1e8e5f24744ab47218b3e3eca38ec3231425116622c8c1a8dd3105418783e91f3d1b762658c828db31ba463584c519c11b5e5f784c5181d1b2636484cb097e31ca364ccdb098a3192363c36f0c520c8c37c46878c1a184469f468384460e3a339c6131a7119c63418b148b0f17cc7de454386ea037226ac5250b0d11661918ade881b1ec47d542fb88e6308211cc59f081a0dba0dfc59d0ce501be2d885d8808706ec009c01308b2004c0378d51037e004c0378b890e5e004c11c806f121221d46a980431a3e355c26186d70ce106fe021801300de06fc021801300de08e4619880906462bca11cc01300de27020dfc2f305da1b1c54c40438026010c0378d54802706e40df801305e60bb434a41bf8086004c11c85ff05f60be446a889b113206fc0198391114d004e0dc84d50026010c32785431f821a1c26a80130e421a1c26a86c903da0c8c5bc860d0b8d1b2634384d500261f4235bc61f0c0216f629885bc8d0f010c0098d4a8a8706e411c84d500261fd2289c8bd006513561f0801315e10fb657384c5157d0cbe1c88106854701541d18031041d04d609a807c8027004c7e084d500260a8c3978b8c85471354009872f065e25cc30683e107da144c51640e9854603a47c845138a4a07b44488b4887db2b542648af706de1cec7c284a91579004e26a832f07c2010c34386b70d92004c25c84c3024605245bb85f10e7d004e36c83ed0a26150c310801314d635640f685231fa23e1c29c46d9971a183438e8a2c8d930cbc364804307c20cbc34386b714e2359469481ed0c22171a35bc8bf15ee2bf43f3867115f221d436e468789aa0cbc1f0897313661adc1f685130a86188435786d90027183438e80130d0e29a238ec1ed0b8d1ade5c68a2d0c1a14940f688911371135626a8fc1065e0f8435b89b289ab0f8402184d500211b2626184cd18e5135626a81ed0d920cbc3068323186e149444946b789ca1ada36cc4c30992336a364c4d50d920cba26ac71d065e0f8449380430c5e1ecc3ea86070f9e22fc57b87c715ca1b7426a81bf0cd61ce47bd881b15ea0fe445e86d889ab18342f884d50ea21ebc325448f891e1ce23eac3e113651ece1f08afc8e3b0cbc1f08694865f08e4021871d09260cba38ec7b30faa010c1f08afb14de358c69381ed09e6185412a8d630c76206c1a2871d1ab91f560218d6a8f67010c5c847b183e207fc01947af868a21ea3aac32315c51c76310887a8d8b188c7e9423984721b1236ac58f08311b160218cf28c93192457f46c386462b62350cd710d3f13946844695966e0c8c54a468f8daa1622321c25f0505171e3148f87086d08e60218806830b07b411c4043830a010c22cc06f1a85106e22c8726830b010c0c2867d11b633ea0c2cfc5008606143d78b86831f1f5468041858836010c7e185c715e2063c44b8cbb030a35242bc8802830b010c2cf81848b8f010c5c3441b80863f0c31787b3170e1c741a28c3115e229946a48d4d0c8607b415c859f0a4a1d3c3a98f85047a1c6c329841b050e161c4d885c68c8734746a486c51a9918e634a89631b0914f62728d0a8087236c02184e50f5e2d9a1b3c1eb11190c2e2728d1684ab1c1c21b42398f62288a021c06f0472242412a8043047222542738ac9198615e419089d8855307940c8425585da08e440487d8808708e4021849309ce18e43ec404384723f0c44a818f09ce139449186dd1966294c292859f03da185427982b90c6e1d3c3a98f85047a1c6c329841b050e161c2e386a1008508e612a806f04723f044e042558c5e))) (q (q (ReplayFast.packedGroup 6 0x8400a8003026622140bf87cb006a003c18f4035800221f4007c3230372207a001c8710656000406b80d50a1622643e781a9110a0354034806700ca00842618f691e4e3be42a9800f02f2038c77f805d0d0a3fcc192821f043a02dc0018162801f221426180671e4e019477c80691ed2154c3e781a901aa008401181230eb6038c77f818d0206017433f86851fd63fcc03f800f065a3ccc192803502ca1ebc3ac82cb1e750c7e7de831e82ff05fc30d8001110a1874401417f82fe3e64397882b0be2132425c83370b551326442872f105613243118fc10fd520ae0bf8f990e5e17c443a84b9066e12ea397c82b0e5e000444c482b8e5e221441588750c3a186c401487590fa188c3ff482b8e5e2214249831f110a13cc30e88008fe3221441b80010c3620aa397c17f0fe21cbc442880f1057207c279883a901f188c3f247f186461cbc44287bb0c46203c3e5472f82fe019c032872f06461eec03e882b0fc51cbe03380650fca01f4415883a82ff1cbc43a817f113a1fc441588a48e5f22140bf872f0986133441f48a580ce019403e487b89ca13a43b148758e5e0caa424c4e510dd20ae1a284228fbf019c0328423068a01f43dd45538aa615720bfc72f110a05fc3ef87cb0002203e27987e286570cac442417f8e5e22140bf832b913a13cc438431f918a13cc43e417f81ae035428588850002231443e884902fe0eac45c86210ffd05fe279836300d2019c03280631dee3b4479187ff047e01f4195834506aa1ac4325880f205640543a7805d02fe1ae418f48038fda13cc400472f8e5e188c4428fc10e7b13a43ad472f910a188c2c546fd89e2108a37bc06700ca1bc62fe85ef06351ace39d83890d651b362c481e504be0a5a055c0ab0539169631085a48d830acc1b544bb892616ac43584bb115108467e5821087cf184c1f342c3814e0b0a1d3c3a710550d4e2c983528d77187423546b39f0a14fa346c1f91f5519de47e84ed16dd19ce0f2853e8baf13740a444c783f20302211c42306dd00262ba8008877f02140458416828b051425980c709610de60a2831a866718f44934281827e0c6a0d2c1430e6e17fc1bc4183923a19da06ccc0109d6304205ec4eb10a502660d28a9680d705041ae40618c1a018200fc6c101b1003605e88748013007c2c6806b0012081c0608fab05de0a3a004c01f001200341cb80990bee229a04cc39701310036004801f0666048c0068189020e06b423c8fde801b01ac004801f072a0032087c1230c8100362c686050a8e0a7431980f50306003206ccf79021e00ca004c567037606e400480d9090e131c00f81b900d624742c686050d1a175c31985e9112a01d404583bf0ce603d443d80b481b30e0c004c06b003e16340048299053a075c19986cc801306e4243806b003e16343028333123a0a040dd81f500120364263848701160efc33986b309c61cf20ccc1991fbd1ace1bd85ff02e519ce21d81b68a831aec6a542818ce6163414d80890c0a150414086b28db711ec1c346d785e61b12366c16b053119ce2c6829b027614bc0b545e18c46261a1dec5e10e5d0a3e0b5829a80d701ac1de812f020204142ff828e877b01ac00f858d077a0e5c20b81b10b1a0e5c21543bd837606e41de86e70db6139c34443bd813a06ec373409d813a0c9c19184e71309027627384b480d7159c03581b9013a06ec263413d827a0c9c4ab413d95420c944db409d8372007c09e809d0b1a118c20a841907260ef4895409d8c0a163427d81b9013a22fc3668672813b1b2c345809d09d612d2366c4eb0d131bdc568467389d6302a25ac6f1154504f60dc86e7096a04f2336c80515f518d6105854f83aa1b1228dc6cd155112d60dc8461914a1b9a21fc2eb07f1100636b84bf09962fc204cc58d0c0a09cc20c407b8136026403d43bd859219e21d0c39508ee041a16dc61f0d110a7e043808906810a062c6829e84ff0b6c7a1427d921225ba04ac0951e523b8413f8f08812b025413d82811dbd025676e827d1e0d013e04d8005009e025216dcf5f0c6a3d820c5c1b103150b2606782da8133401c2a7827d01310a7e00d8031074101ae2c6860500d618ca147c547020d007e0dc801e809f401428d404da256001200fc01f009e0134132c12f020e07762ff8104809b0ccc02641d389ba04e20b7c5fb02750136027801f0b1a013409d85fb114d0136027801f0246041c2ff804d090e2474027801f010a041c09c85f11ef207540a9c153063502f649784cd136102be30289271331013e19981bb009d01862f08672809f007c02280850b1a02bc03084b9098e0ef4026804f00ca04840ae4061815e007c042858d0c0a01841de804d009e12043194061890e018400f85670b1a05bc09d85fd0a5e059405e817382e61b120b7c487123a02bc0308567010a0134105907b0c7a075436280bd8d961b9c271850302de100437e8f33148a02f4338416f8dce1b2c04e813d89ca22fa063c43f027902f61318bbc81670bac25a40af8062018400e858d003e14b409d820b07c217e41a740979d6e3cdc1e38f3880c3007c2b380450b1a181413c80a7018e18cc2fa813b03060a3c14881dd0166001404c85d9013602f4003829f0592161404b80af03a6018481a8264818f029c00f85670b1a1814296813b040e0a440b788030c6617dc2f684870cda) (ReplayFast.packedGroup 6 0x17e42ff81de8c5b18345c245f589de25022a0c5411ad517be08c88688aaf184c2ab45e78c2a1eaa06ec5e701b902be28780ae80f71b8c03d442185a610822d5c4d30b550ef631283bc8a4b11d429243859cc23eb40024195832a0e12147c591051d061617e8184809f18bc02740b38c1202ca1dec60d07790f4e17a88bc86ff0dd41bf8106862731cc64384f318f903b60768312879f1a545c843cd8be218b21e2c3cf10aa0f341e483c51d8d0f3e2f785f507a60f3c76645f59eae0f5476245ef90e63d6206ec5ef0bfa17d406e490b82520dca009c4fb0025128623884a11189241611481e28a17111c285448f891e18a219bc4dd066d227e2cb8fd489f7165c27d489d8c323ef21ddc523077521ce4398f648dff165416586fe8ce311447b9444b8a72112c17346478ce2191c4c98327156121b64368d950b46366a436c59f0b42364a2abc5270b46155a31ac5230d3605fc150421d8b420872173c2e70609068e0d1835e8b0f161c7d541a5868a13c40d2404782863f94023863d0c6901067e582b1024a01022efc1ed1f0a1aac2ef8538904b0d1c325441f9a3213946c14169859a031202dc05b083e05a23cac0c901a2072a35ec26310a1042e08586bc8a2713141d587951fa1087e09481490bfe11dc23c87b103210426175821f0a25038e08480e281bb0b3406e477b86462c1a39bc77b15cd0596018816489ff16440fd882484230e6408340f985d604940c840af8c22183c306860b113a35346948b931abe227c0578afd0286135c19289f5044e3e0439b84b30d8a01f427f83b70c7a01e402380f904b902be306860b113a18446948b930c1e357c44f80af00a3050c26b8909044e08a4158805108f60edc25940518422011e028804702b908460198117042102be306889f0c1e357c5c986111a522274305852b120a2bf40a184d7015e0edc158820910d902be17584b30bee02bc158490985d61b12482c60d064a27d4306860f0ad6357a47ec59705391096045843b0849239669084f31a89237e6a489fb1ad123162f885ff063112663028498912b0eac2ad487390aa0f44767421d8a460872073c06701cd21b60fb831e90c311d431b437389a60dca339c3890ce521762f983e08f9721b444247478e8e13b43e5480780663de4197443f900e33ca078c0f101510fee2cb8894858317f42f7831681cf0754073405b8796016a0efc1df02d5099e1608441087d039e13383fa80b7039c02d485590aa3b241e58f5a90ab0f0c1e38ed28cbb197458747f596760d1c59244b18fea2eca0a3c1470c4612c21abc357131d04ce02981328bc7178c2f5831a90a70124005484f86ee0e92414c3410346039240ec4e509d2233240cc9810bca270a3bec3230ef91f261ae88928f8b1f1419188188ecb1d943e447c3825e19023d2c1210c811e8e3d183230f491da619187c288a7114c3b44781864620a23b5c76b10c2139c427476b89ca13ac42a4489891221ca3b2c32310390efe2c983be8ec31d8427684ef09d2213c21c88608ec31d9427584e50ec210e43b543bf872e0efa34ec5950d3903fe42984e7110d02f605e885c81fb0344044808701fe0d7c07e40ff8112021c3c080fe9173164c21648398f3e1f8419088388f0303441ae829f85e60a7a1d9c089010e0eca01bc79b006e098c3c048a983f22242447c59104dd158e1cb856306a52236308887c9103304c274890a90fb223c25343118b3e1834314823906221d023a3c747127121d627484e5126521c648284ed178921265e684e9120920ae4a684e91a99200e48684e9186107d629781f506a51f7e4908d468f9b237c27588e080e73f9c03947cb89d233fa3d7c5650af51dee576845115751dde4c68aff03d2286a397c8e514e6079c4fb43d987b214da383cab906462fba0bbc17704b91b3619187cc8d8306e41d346858996274212ac25507810c46159807e83b715940ed83110c0119fe75183cd1e1d09c600d82708ca30bbc7d54637872e0452199c333006516ae23a85538c46050c259433f88ea0cfa2a7c4a90996223a292c445099e014c08a451d82860572285c5a10c263eca264c5f1111910fe01580da84f709ec54c81e7145d09ee0f581e9141d074601583a2807f074413d803e8843164414b433596620c8c549432d80aa084a18fc9230066045c082417385d6153c0b942958c1e168c31b421f8c1210fa10ec5c3092e14da10dc129020106a61c684cb031b223c29f418782520e9a0a8c15100f903a6210819701d1060e1a28217062d05fe10a875282f30d14360416384020ac2081c6590e0e0faa03fc525037a086c366853880bb194419a40378112021414a877a80431394442400f80ce01940104003806e003c00184b902fe2214033806502c60c8c03f888500ce01940bc807d020606e402e4103868a040c442418189d21d620bcc1b90e79058e3f184f30fbd040e25c80b789e6108a03fc7e5004300843d7405d89d21dda01bc00f0006220425c806700ca1fb403e83450656108a007c00f10fa221400184df0a3900d62798000801f05fc442800f006a06e4436403580ce01943ff818300430bcc18d400f8006221400084df09e62122001c06500c6057444e80d701aa142c4428021002a000c099800f09e606a400084bb00ca3be40338f27047e06040c38eff1dd6037c01b8162801f)) (q (ReplayFast.packedGroup 6 0x3172032c0010819018e1c881148047000409580ac800700042c880a70536009416a81890cae117c1fd843b00060a3c1d7809e800700b413681988003000c7e280910656000200ac527037d003e24b83ea80070244011827f00c6008c00a800f037222140018181001e0404100830880c7008c13f80230252000a011c00f0372024443d8884802b08d424080150046018c065830d0c66151406b858280c7018c11a84810ffe0e0406a4063812209ac03184bb110a13943f588a5068a02dc437406384d6003c033806509c6023c03187ed048e08fc45283691e2d019613588850b160c94034806700ca229448483cd06f60d143f183710df909ae135809104fe000c0948fcb0fd909fe26984ae84d702444428493001e000c0dc81291f961cf20e5c12f13020cea06bc481002a008c06b83dd041d044e122823f1e09018e03180671d5e003c11d8eb90fda0da445240d7802a008c06b820a81ab035431940d789020054011830d07ed035603380650bc5032e359823f0a9902ce131868e8123071c00740598b3a100a01ac4730909009605388fc80431654137400f8042003c01a809101ae1fa4193877f01661fe41c4838d00b21faa010c091004a01643f5802109da1d6a010c1bb0041016602c80d701aa032c26e84570bfe229c0e54025801e00d404880d700b212e4193877f01661fe406a80cb004a00541d284dd09a6072c1d0889103ca0632059c20111221d6c10d826a806b00d43ff8091801e00d406b8059123a02447e68fbf0559024606085a509720c9c7e68fbf0122219c276876e81233f4439d8f8501221d6427687888123079410083eb10c613b43b6405981ae00d40078113123a0eb40608fcd1f7e0ab42d2806500ce0f3424086f701660c9c13f8059011f023c26584c510b5023e41f84bf107901660328067079a120437b80b3011e0164276883c811f13b442d405980ca019c03e83450b4a01a4031805909da21bc3c488670eae0cf41d587a71f9e108c7ec8ecf1dd2024404784f909ee16a4817427f80d2009400a87590ebe1d8c3b787670402132c1d583a50eda0e347ac41138226035c032806302ba06ec094827e855b1dcc276886a84ff1d6c135c4ed0fd5044e06b806500c616b206bc7cf001e00d41918898806b19bc06b80cb00ce018c40080350aee15cc2b4877f05c61ff43fd85bb093500d640080350fd2003c01280150ff209ac1d287eb071a09fc089889d0ff500d626c84e10fda00d4442427f8fd2003c2bc877f06421eec3fc826b0fd60e340128015074a200406a835f00d20194031815d078a0ed409085cd055a1fb425e827e82271fe43f4806900c61ff4089821d088e0f12135c80100ca018c26f826b02ba1fb409487bb06423ef43bf85f10c3215e408a87fb0ffa0e24150c523075614dc1f282a082271fa43fc80d7019601a4012801509b2137c27087ed074a1fac23681130a31126e2d0849b0aa23c6a337c0d500ce019403e83cd0dee19bc1ae46b380c6153411b85b184763a7a2a5c89d0af90f762c8834e801f1f9400783dd105e18843f2445781aa032c1f081ca87bb0f74407881e87bb20541ee806700ca13143f2807d10760d147ec85a310650f7641b83dd0c3a1f921eec83708d620dc034806700ca1fc400084f10fca152c1e684b700050dfe2ce85c280a7014c4ba4309840a24ac0e384d3000508161ee81011306115c7e585ff05e2079425c84dd09be134c10287b1037222143e583a10c520dfc18443a18c221fb21bfc73b1f0a1c7c29f430989d21db2102c3dd0bfe0cbc0dc898309be137442283dd0bfe0cbc0dc898309a63f2c102861116b213bc4794205820207fc1ee85ff065e06e4012898309ba12e40f2845712de1fcc31486b30bc1076e0ed845707ba0bc42ff896f02520404083805500660e8418441db88ae0f74178896f02520404102803306fe181c1ee85ff0bf217cc2fe8fd708ae04a408082071226160c2bf85b3038616c40ed498382520f744c0c5ff02911ebe12687ae8b6316c44da496f85de0f723bbc0f302b6214c09c472f8e5e1dda32bc0870cad1f9e3f38af092c7139467645018a022a844db832517f91406280832312c5140656283271305092e125850087ff3b9c7b183ff1ead12ce7bf80e2883b03441d9835c8667188c259841d0bee17fc1994957856a0af4545462d8c2218b22f0cf79020d0cce2f083329273268c5c1832716690c663108318920317bc09b431985d60c62463c8c711da0c9c48046e58dca23a2344c689181524ce50489790572272a497c19f0a3d18ae3158133027524a630e8fd68beb139c2fa446788ce1762489c1f90201243e31c8d7c91d7243c49484e9199d1ee60448f9c83d7148c0f5853a8e1323ac7cd4185830a265c0f481eb144516be38484ed0f71105620a85af08211b96372891282d305a42b249278c6e17ec1a9492188ea0dcc26985ab0bde0dd408a450181e60a220e8c01703a1051e280814691d7031c20e47978f2e237221ac43511d522f60f781fb006510d645e88ec81bf037c21a490f89ce13bc4aa48bd868e240a440c88109da139448746d18da22c5a375c6eb159921ce4ff8c4d06422c3225ac4b50ddf0c8c37748699af235fc40d8d86866b0cd45b0465f9896197c58547f58fea2e9242acbf715820c8c64a47ab868e0982371c5f30bd6) (ReplayFast.packedGroup 6 0x2cc2074c59f047219a40b680e90b850dfe65584e719f5016652e80591a210ce651e8c1b182e1af45da432f88a20dfa185c45119910bb63ab88f485ab0984136838e85770d4c1df852d0ac50ae62ff82d4853714ac23242058e7a0812147c4630da909fe19c86e2843f11dc19740c38c62030c14d40518c3e014202dc3cb00b505ee262888c802b185c00a403f807e087c0bd40bf817e104210fc68d0bf214420d3c1c70e2105ee01f833d03f2086c454866e821305ac047403f8ad615bc01f40a38146015a01fc03f02f63f340848205038e1d7a084c10902f50606448867304c905ee5c7803f807e188417582270636052c7e5410985d6188411383170636069c08480c106b90426310822705d60c5c20e8fcb03e20bac3108227062e0c6c0d3867b1f9a0424259888b06b9042e15d8c7b097e31c201fcb49021600fc102806d838e1b0201fc1a3030218b411a827f007e0a3c036835b0252087c26e8087010a1f0c406842f02f61dc2147c62d0c521ce47bd8b2717322cf44128b7e84ff1314265828f168d0606316827f0572081415d86290e763e140e38199074e06a40c0889084ff0bb47df80c107c2079415d86290e763e1413f84371a1613b44ae42bb898a132c67342b98c5a0ae45d282bb06162dd42a78bae86170d6c094821f09ba021c04287c30ef2204c217817a857718a43a08653173e28d42e08b40857313142658b471106087c67341a9861636020cccd0b09ca35ca085cb49046a19f40858429038e06645c9860d007e01b633b8b6f174222440f281a8807f0dbc39d871b0c1a19a42cf82390fea01b42c482bb0b8e0ae4131803e8333071c214810b09961abc30686f7164228ac5b78b33068e0662357c42916e919f648584448a9b13a44a143b396ce13b447a41dd825207742eb428f8fde087c5b2411f96d613945ca410b8766042a080c11f051e040216ac2ef023e084416a4525868e19a2184c54d061219f4131852486130c241318bc4888b2d9c2728b8686131abc67d427f9a2e13b44b2406585aa0192112c75d09d21fda072c27f01c9078e11281e280cb0c240168064885304a422241ff83fe10a20f1c26d03c513fe27f82608e5b1f34276872c8edb1db43db89348edb13b42778caa8ebf1d7c49b84e919f91d7e27284ed12a913fe136876c8143028427f40ab803607bc05545e38b22178c21045ad8c1e1d7a26cc4d90b5a3322095c5bb184d008e09581ff03e2008a3b6c225071d1d8e62384e5183d04ae7d5810102560b52011c2d5004604123a2c76309d21d12392c725127613ac496472589da13bc65847038e0613b439247098e122da427488f083470bb40d180c08ecf13bc46e476391de139c47b466f8cde2d5c27788f08cdf13b427588ee8ccb19bc2768664893721d424d8cf68e3b1c7440e89e08ebf18445be475b89ce35123acc5e3052d09ae23c826a84030804448437389a611d4031837106e51d5e2778b5a83473ebc0d1474589de2d7239ec20103b51c8e47c84e917291c7e27689488e3b13b427288d083470cc40d18fb08e171e5c476470989da1ea237ec9e309da234a37bcb4d09962daa35bcd0709ca35ba2a6c9ed14c911f62a6878511c1051623e81448d4711e435146b38d6633f42738cac8d6713944b646a3840607cc019451f82b2147a337c9d709de2332332c4eb119514b6296852f023d033606682de8cc327e427289e48caf098431ec3710bad110e221884c88c3189423041458c4605122f7c3230e29178e3858298809301240ae45e18e3a28ea2e6c4d310c11196296870888bf119422f80da80d301a45fc45bd871e00022ddc32315d516b62758cf686cf052c03e42ab85563232098c3671315047e098811e8b4b162c0a4811507220dc22c5c47704c20dc41cc81388aa314cc2fd853106e20522292c4e517990e8e29283a305891536276874483430bcc1aa81a102c1013633d804c8a0f141c615411f823e00ca084c621044e0a0430480f902111466276894285030bdc14044f98d462c2a27bc4e51a0d136627384e5195112ee3328ae8895f1c8c47342a5854a2c3a07cc1ff01f1126e43a84ed129d125e624832316110cae59783271339042e1d682ed1f5607c40ff86090c5e042c08b832a890313945a2447b88f60caa033c067123106fe41480e281af035c27681be81af035c48b421f89ba087a22bc4cf058910965a284e5169506662cf82630cc1014e02980a703311036597897f16a9015602a8260840b04a410281da86c304a41b043fb82523f2a1fbc3f709de13a462f43f79236139c48a4199829211e43a64053829204e423c84770332014c1d141698bf617fc0b44001800217821eec0010f710cce0008332875f000448041db8002076a1d0c00112410e0600088bc86e300042f740478002011a10fc001043d0146000805086bf0004212410b8002042a19dc0010b790cae00086b68213000408442678002099a18fc001100d0c3600089ae81070004041430980020c7a0dbc001036d007e000801e85ab000449142ad800218f2147c0010f6109fe0008a4e84d700047c440db8002036a019c001006509860008f78837f13a4633418183ca10da06bc4ed09ca246a06ac4830bbd032e2728c90816f139464740ad89ca31f204fc34504c102463018f82811f165c053829a80d30c8c561406789de)))) (q (q (q (ReplayFast.packedGroup 6 0xc24795403d807a0164080801d00aa0994032803101660594102835b01f60fc4084838d0a2904261ad807706123cba07dc20506b6019401e83a9070a040402c801d04020994304861b059a03ec1bf8b4502120c1c2418ef08213224402c40fb84ca0e3444881e501f610dc214407780ee1a4c34c403d80b200f417883e081f73e14394838d07a22dc4214832f16d900f6080801d00ca0db4102835b046a03ec084849303fe0e3c1bf8ec31e923d1401e8f4e82130404102835b00b2140c28a81b7071d019602c803100aa02cc00e8205001a12c42bb81090712072c0324109840a016402a800d096210342bb87f5006202cc00e82650a5e0e3403240b383f20422032c52f0746016e27280b2803b01542b58059040a0404006835b0ae22d24258801d02420dd41db82c304ca152427181650d42133c7a1838d1a290076102805902020154006857109622d241ad860900ca072c1bb8005069e3e0c2058165083e00742a484e3099e3d342288d7e803b0074017802b00b6093444840658ae214c413281a30db601920d1c571003a00bc01580fb00ca0e3c129805a80ab016402a837503450156102835b044a001408080590c120154100857704360e7c09789130b310bc62ff8518840308042bd40558ae214c402a856b073e0bc4126831c85e321742b2422586ee086e0d1805883ff01640dbc25911210156132856b00aa1ebc44840558be6187c7d584e300a9040602c810100471e94011410180b204040158441036d0486045837d00450406102835b03fe001402c8101069e086c20783e102420bc43a6421b80b20f8409085ff0bfa19041c3802283ff1a942bc80590116008c102800d06ee06d6132843e820308140da81ff06b6001430485ca80ab11a402a810083ff016410288a904020d6c0da80050c1216620dac0590116008c1bb81a384ca1f62080cb4904b20f1203bcd1b0cea345a02cc20500b2131c0d1405980b21a342fc851100b207e410d866e80cb138c2a485030a823d4202cc0590af20164080820506b607fc30481b508720a2c231858f00ca001400683e9061e12c47fa8076836b04040ee8205001a16ba02cc10103ba081400680590aee124202cc10103ba08142c285e509c2161c7de81e50c1609ac21a805909da06d447f8255044906d64b289610206257a02cc429086e1c147c281b50e522dc419c825500b110a62148d12886b10d4276852e8bcb081400684908b0b15c4102800d02020774248c49119e5158e2f28c108a5f2dd459983471641040608083a68a2b0c4c1bf8f5482030814094821b020a07c42f982f10a2a3f5c3ca8101043e211228ac2050019133e7a58f2d0b0a3d4a243c4e9197511ee2438d0888af16846ba4367849a0d9a11cc40711d6211411c871887a30e345b443c788a214521d1c52b0612063c326859f0d1d02ce6b7890f17b629d40598d7c8677133c22b8375074508fe19d8245047e3c0a19dcea3046e3ab202dc61f0676159201ec03d00b50f0e06782de871f0e3c1e183c707a23d1a1c7cf411d7a0f2c79f42db85b611ec01941d187a20f2c79a41cb8f8604bc1c74055873e0744138812f039601540a440fb88d20fa407d42058372081224ec58d0a5e04ea1e1cebf07863b02102c2050ac502be057862886ff12741bf462d846e3ac22e8cea51e2a0f2c78845cf8db234f43338d14815f1d0410a80ae8a8b15141a744b38dba12ca123c247048a08fc78045ad9f7a17b413745899d660f0c75a449d8ba212722b1c1c7074d11be2cf846e871f0e441c745198bfa0e1a26ac6150f21127634b8ca2892313b44a5448789da256a214cd0d0206345a102c20504350dfe2e78ca0815f019c057842906fe32ca215c75b197d10a6277894d127a1e444a243f9865e005465a437f998e31743c88cbe86cb238c2778ac886a7162460042b991c613b456a42a99f0a1c6c253897b09a909ae28c8cea83eb0fe419d830c823f183c3088c26801b2e34006811e81330d942e2400d813200340dd81f504d60bb20fac00d013206ec26e862503ea1c2c2778334844b2dd427689028133003434a8099023f0ecc0dd800c81331374214812902720e245c48b4902f62dda006c62506fe0034222826b072e0efc08c8099090e080c0f984e904c2229c3854119877e158c1a98119024e020a006c6250d2a047c2d6800c823f1a541128709023e22440f285c70c1e0aa42728b39172e0c9c01f89a685532ccc193849c844b1a541bf890b0252124410f842b0e4608942e382b9055116b64858b46893b268401f8952892318443128939007e16b21bfc49d170d09ae1df812904d50b8e1bf84eb09ca333214cc08501920b8c14c41378bf604da177c49105dd1796276890c85df081c17742c589a60b122c4c4ef121914b62968bff09ce304a296c4e509d6300a177c5931f5617f417882ef02760e4c1cd80328a5727046a1442b8f8604a410f82b907c10d061a084cb098a2b4a1a0cabb097e2ae20fac5930682249c0fa83971fca10ac09c44b399c613146364465808a03d414e442b9f9e10aa217c0c905c107d61df81f50b1618da1a0c593077e0e5c31b89510b150aee48884ed182909ae1cb82bb043e09ac08341bf837e0d021ebc59307ad0e3e15c81048663030419881e50c850476096811d010507a62f2881903d228420b6c8ed09de) (ReplayFast.packedGroup 6 0x49c23182f909ba1cc4221803a824f049c00e87bc824f0c8c4014057814a049c1cc805686731bcc7bd832301be047c3128bfb18ae193c0da8c510c9613cc1d58345026a129219ac01d03e10c761ae88c485730ae41918562861f2204191847c80bb167c1e0846f00ba1d3a185c9b315e10b462f682d08613071c178430785720c9402c423b84760f9a17cc4630dc10bc65c384e911e90bb64f584e9119d0b8e6a484e912910b6e53284e911b10b6627488fa85af09c4196418d8c1a0e2c266818c8557088c362416782ce0aac0f842cd8e060b0e193866482cf0ac40b342bf867616aa0b6cbf9154226ac2f041678556059c0b6899f055605b431284ef118d05b6155816d0556189400e8767066905b6191816c8487148c121824f0d6a0faa155c1c703a317d40e841e38a4612b20a2c53303c500be017814482e700740b940ed8a6603b2031c47700c50aa63d78582854f0b4c2f141e385f2078a14ec4b50d110a6e0ab877684fb18442894269820e015c2de426586aa16ca0ffc5a1091505a627488e682cb16ac2b086c4819f033c15f8168801b059400681ff0376095644b83230f810276312809d0dcd094e405832301b108e63548ada844b1a2c27586ef01b1086e296832312b108062f7884081bf2de419180de83ff00340b281f083f307e4193877c83f31efc192878283e30d4c191836482df05bc08a41dd8da60aaa09bc4d3026d076e23a84d3075d0746243891e83971c0455941b58cc62bda08fc6110c1e16ec08f41a78e060c8c39641a38286135c0ae418b864a28420bac68b097e1b3a08ec5fb023a041a09bc475067e16ac0638065872a0452027c14b029100360dc8065009e00340d981c7036e019a096c12d0986133463d412d8346324a032c1b9034d013e0dc804e80330064096874c809f013c0e382b30c4a08e40b2804f038e0b5c032404f8372013c2b381c706d60d1407ac8eb080e19a438c40ed85ea2412075c2db006617fc1db84b6809f06e40068625009e165414e80eb052e1bb40ec825d0b02165414b80ed093a05aa027c04f001a06d40e381e1077a18a43a08739042a194c7bd88eb080e0fdc38c85f50b3e0fe465b85e71995013e0b2818b036a189402740658e2a0c94032404f8aea16340e5804f01ea055c09b81748397056c027c04f07f906de23a84d30c46050c4cd418b8b1a19e40c541b58c4a069c00481c706d60d1435982e30cd209f20a8c15104b903d67f180f48353050c26b829a80cf17d403341a3898a34d2076c0ed0539003617681b9001906464e784c513b9019e65984c500cd037e45083ec80e701cc06f418388020c8c1a040f381e6214a0b2c89102c903d607a826910a50606231851e82cb0ac40b24175827616342c04165840a18940b24167864e05b20b2c167003a231c276816482cf00740ed800c82cb26841938b328217042c49941638c22123a0afc3fb074d04be00e80590ac60c9c01f4125804e00ac23f410b92ae31644ab810a822f045c09280328243277c27289ea82170adc522410993ee13a446940fb803a05d431f865080cb27ac27389d880b3233c27689de80ab15346a1402389b63f1a00ec01d00b201540328022812f025c0e88588804703ec011410382521242011c0230922008c0ee88ac820333642738d7081f73f3400e40f9889a0c2a078c3ab006102c666c84ef12b5019630e82eb0636053c7e340599f96007201fccc509de252a011c023067a0072011c02302c60072011c03f0ade00747e6801d00ca008a02ac24d0561008e00e83fb007e01542c7801d1f9a03e405880ef00460b6402c40ef815203bc02c40b1803a02be7e683a680ab00741fd801d00aa0814842835080ab00747e687110d920ef4057876c807f00741fd803f00a9016e081818307cd015600e82eb1f9a016c06083ad03e2015202dc01d01f216d402d84b905d6081430480f10c460d44484814301f6107449882e104460ccc01980b1059903c6102801d00b63f3413583bd01e2079420086d9021612cc12a834710e103ee1758117032204fc140824b02b9016e00e83fb00b503c6158801c80b700747e6801d00b601961d680c103e20bac02a405b803a0bac102805b044e1f4202dc20510e2158c02d80650a4a0d1c3568d5881c7168420140b381e21042032ccf509da253202ec4470551016e38f8cf080b30a9c23340559116038c0b38828807b32e42758ce48047118c20c884f0829007600e81bb00b1007602c898900b2008c00e820500b215e4006803d00aa072c21f4055803a0164102800d0af206d201ec059003a22a41028101001a00f42ba8579169215bc1ad860900aa0ddc1ba839f000a04bc18e8273020a235c12c82e502be016c02e8d8f1b12168c6c5405d80ca060402e870480cb1f1c5f6405b9e923d3c1e58ec280ab00341328404807b08142bc800d096100c6291855507ca14e200ec05500b200c408080b302ca08141ad8065007a072c1c980fb0202015402c8031016600f41c9801d06ea072c1c4806502ca08141ad80771e9222440f282590a7e3b0c7c28729084a016c084407780ee1394487863908ae06a202dc3cb0b86016a01ec05904ca019402a8031020202cc0b2801d040a0d6c1008577007a03ee35b8b9509ca2f1c6858d0507de296a01ec05900aa00c4059826500ca0594102835b007a)) (q (ReplayFast.packedGroup 6 0x3fe205ec1270023000c31281bb01be0044367861100d203b405e406986461f72008c0690376037c00182350ade047c314873b1f0a04bc00883eb1869004606f811f0c521d0410a873b1f0a18940b68011155e2a9c1948523075609f43588559055e40540e7412f864606ec06f811f0c521ce4379812f064606ec06f8389114e11c455e8ae515ea1f9c24f412f8c521cec7c280f784ae2bd2034c06900e503b629a81e881d70c8c19389950b82259a034c1bb01be06ec034401183da0042034c0ab0c0e000c07580ed0a7e14e41f583890bb6229c31487410ca603dc03480c5186903de2ff8f81069a0504009835c81db02ac00181e5017614d41d840eb800606f47c287410e5218a4308850718420c8c39b8f77142d03161918b01143a170458840bb8246188405d822707320a0418f80ed00864012055c0c501d63f3405540eb818a036206dc5dd01b5036606c825306462b5206dc32303da0c0c2428a3c818b000c29a80c509ba036c00e836102520a8c09c40db818a000c29a81bb02ce06ec26e82d7022a04e42ff847706e207540eb84c9079a06fc03540c587f6095205dc2270c42048c45381390bfe054a02cc32700b102ae312812e813b085c09a4045808a0a2407b841880ff03cc0ae406f8d9a2082034c3eb00d1015e2fc85eb1f05014619f819f036d012637a8ace800701bc29a805700060ac40b9835100a2071c20e400380de071c02b80030c4a14d40fc80490d1604f4365860d0175015e02b820500fe02ac03780570b220ac40f28fcb02523f341758609000603142318181013a176414886e8818b0314392860d0b8e1db2062c2c30801015e03781c700061894367861100ae1a2c09e80bb8a9e191a02bc0030d9e18440fc806f0a6a181c26e80ab0aa202ec0dd86fb027a131416087390de603140b3846300c61cc449784f105360d7402b80b509420c32062c62503ca02f62e38646817718942c140a18caa0c6a037c06f1f9a057a04ec55f0df61f42037c00300fe02f42c886250a6a027402480a100de18942bf40498286134c2d5857f02ca0edc17a82ad03b60dc4024409d800601fc05e8591013a0284055806f88c20b4c0d981c308be01bc06d40a1800601fc11282650372059c05d80a0813b000c03f862501560274062813d0d9e1b9c06f86cb0c2218a4279873908461bcc1a284a10c8e05ec1c4810702b20452062c2d30b66013c44f855f000d0276062816703720272062c59103ca03141698265038602ec0dc8758818b189409e829d0dce063436540bd886607e2055c5350c4a000c2bf40a183860a9a03fc00300e7189429a858280771c74192847c800714d4001803b00e60b3c2b785910c4a135c0e281bb00fe059c14b85e905f21cc40a383dc80ff1644126807f0d8901ce01d81c70a6a18942bd803b0006017611384d70286224c36b8f81028e0d7201dc003007601742d98359086616443c681430386019c22f873504ce41f41bd80f50799019e0e181b90b220b2c055833480bb00ec00185350c4a15ec38b82270596188c0a181b30d8a0a047c086f10bf217ac17a805d0b2e10b403381df052d019e2bd81fb070203ac1db907d0551017629a86250af606cc02e80bd0c4a15ec0d9805d073e06e411386c505ea17ac2fc81430de2188c140816703f60e0407583b703860d7c36d405d8b560cfc1dc85088077019c039803b059e093402e801d004a0c3a039c0030076019c167859700e6028414b40738dae01ca050c89304fe1b12039c24d210a224a033c003028600ec2cb86250a6a15ec113807f0e91017601d859700060b142d5833f03c20e441cc8561095615bc21682ac8077019c01d8fc1000500ee00e8200800700ec0dc85350c4a017401d8003003a060c0dd801f8006007c05383f5046a09e427180b51f0637440398db4803f096c12c80248007165c3038123021e087c0d680c50142000c0f7824d0702007c09f8754818b15ec0a8863280bb00ec0dc803b0376019c312805d003a037c113803b0a6a048c08780c500fa05440aa825d05823f5439d828d05263e141348389094e2bdc191864f09ce30220aac22700fa054408786070c420a0403c815505e613fc0fa41558246056c02941518bf219ec1a6407d8282067403e40c5803a07940f781fb00020e2429f81bd0e820b0202ec03b0376017203fc5f90695017602e8067803a086a02ec03b0a6a18942bd82cf0b2206ec02e824d04460a5c36f816a80bb007406f8123023e01742e3887d03ca0e2412e88a7027205541e6405d81be0b040628738807700ec0e383a70076019c03f82270c420a042b78597038e017417187df062220aa02ec1c70b2e10b416584b90c4e04b40ee8063070205441a2805d05c501fe2cb82cb0366071c31285350af60ef43c6878b0866117c39a859b01ea013c2a486290e8201fc3d6404f8b2e227c168804e81eb09340ec8420809f17e42fb84f502a6013a033c03b02ce07bc19a82cb038e0dac1a2806701e90cd6165878d0b22070c0b5875885831b1c335403b8076007415c40c586722bda01dc01d007618842b78227066a049c26e8063028a0344069829f0b720d7406282c10ac9051626e8063044e188414086070aa20e0419d90850c5e0bcc0a2858b0c010cee113834d09920bd431e412790060c8c3de403b8c4a14d42bd8591066a) (ReplayFast.packedGroup 6 0xac00b853501320e94209876a813324a404ac00f0006226a008c8ab0056009c00b80290a2e16ac246400f8006003c008805b8d76014e0dd84908063106c201400f801e0044360400f8022003c2bc8094801f02647e280bb0146014c008800f0062016c1c680ac80b7016c6338c1319f2337468081e3013f085412780758ea61cac02b405b8712258c02d8c6318e2035c279850b00e9016e4b18cdb0756032c4b94031814602dc008809e801f004405180bb013202f430e801d001e0e342728c8b18ea2afc5268c9308e6185c0f6805b05ca0f8a007c011014602ec05e801d001e319c56b8cf914b233741d581ed0c2e02cc018400f817a00744b180d518c6303c569800f14a9035607680d5061501f603e832e81ab03540f683eb0e0a3e147bd872912ee3ddc2288c7081ab292421e8a5c819713cc31a40bd813e02de1c680b6801f11440f6800f1eed02ee2b880a30022000c679838d0195028e04c8fc50132028c2b8801d017613946a282570e0a3e147bd8729017a324c02b8bf4817b095c7c287290e0a3dec05e8c2300ae34d205ec2570e1a08ac38281af0a4611cc25e861703c6064c2428301160d02ee0088099014615c400e84e51a6235dc581880908e6185c291825701760f6201ac303006902ee386830104561212051c0110146027c05d8c1319f2095c3828f851ef61ca468080578b42015a05dc0bb08a226e205dc18f043a258a059c5a11a01028e2b88098813f271c67e409980220256001843e80fb25c400a405781321962029c7d9002300440e3801109ba015c0dd80530b4a006c111804d059e07bc020825d02ae175a02bc01100ae014c29a86bb028a15ea02bc01100a614d40dd805700d71aec2bd405789ba169403980ce80a7000c00886bb008706ec01f404183de088c16a80ba802702cc20b40118006004449488ac802306e40098019002100b609184df13b6169402981ef04da1a0a00cc1230c0e06b405381890b2e18cc16880570cf6422a009c1b90022004c001807d14dd004e00886070026000c0088041005a11e42ff85f1003a048c3038535008604e400c822302a5010e2ff85f70be2039c03540198c8a0064130402d803a07947e085030246087c3038535020e276c1088389065a150429f802d0e0a3dec6b5804300c2065431d87c7068e30ea021c2ad03ea096405c40418086028c02080bb04c101067e0809f0ade01f42a0801d0246041c1c4809500821d3c4348bd51ad630ec4128d268147048c03c8399014502ee111806b899201ac1e6409f80fa02ec04f407d89be276c2d2822300fa1324021835c813f14d42bd409596362bdc589811b0219004600188db11a9000e00880170052000c3128535012a083c04f82b103f207040b384390b05027e04f8095037214d40018011002e00a410782b1027d027e29a80030022005c0148095041e07e41b080d4812b027c0e38094813f027c0088003003a025429a80170052084c06980c90116021401581b902ce0e94209876108d9027e0088003012a03440dc81b7013e02f409e8876817b130c443409f810e05840dc801d0f7a027c41540958a6a000c008801700520074109810f02a21d9404a84cb028d02563b287a30a6a005c0148213010a02240dd8167087210bc04a84d700de051c308838d017905460a8805d03c1054604284dd003a1e8c04481bb02ce10e4217809500de13140a3c769102d043e008801d0262043c0a0c4e50ec9043e008810f024d04c63c087d281b72bd40d58af8802300441028011038e04c406d813f85da0c943de40db81b604c41d340db8a6a016409880db027a34742628c7c827b13a4261893c821b168c34740db8a6a000c02c8131002204f43de836f0e76027c1aa8161021a231402082da813f0dbc39d86b91f0a0b6c42481ed0082177c1f584710bfe036c4a08d4502fa027c1a640db86de1ce47bd84e9127a036c4a2413d905604c60dc801081b7089c06d40419f0a177c42380388023004400185350262242400e8040826b062c4b541318a6a004402c82b90376004429a805901ef04fc076c925182101ce17a82aa80b301640f0837305ea08a43624059857e0142008c01100e63f3402c856281c70c9c0c884bf0d09016603980111f9a007402c40d59f9a0354193888081ab007438e407387f6004600880730d9e05d4001868b0c2218a439d8f8501aa03b429f838d027903560018611064e18a439d8f850d1604f41c681310a7d02ae19182390e7e2854071845880e7004400181830156047c314873b1f0a0f6c06a816d00e605045574073826a0e3403940d583060c8c55e8323023e18a439d8f8515aa0e3407b40ab8022051c554800303060b0439d83db1f0a01cc055838d01aa1782055c0ab0306000c51e81ed0b8e3062039c0730a7d051e191856f157a060c16087410ca61cec7c283230006051c2548af6828f0c8c22c873f142a100c2cf8af682830eec552413f86460c2a09ac239135628f206dc64b09e60d1409a8162817b18a439d8f8510fa00e457b40ab8c1a1be2039c0db0a6d004603980110156000c05e804d8b1e181c26e846300c61cc449781c5082a10ec026828a80e701cc00180110156189429a80bd025f15ec067c4dd0b4a088c17a80630c0e0cec3a48141021a05440678fb106b9033e1e9822305ea1d2431080cf05c2))) (q (q (ReplayFast.packedGroup 6 0x4c0e380030d7621ca011c1a9005e0e840a184d70c0a18ac0d1807900660ccc1ba802280a701cc1d084d70b26010c28e81bb0c55010e2c9807900660e4c011c2590275004e0118001002615dc02940238002008c00984dd00c6010a009c001002601cc1d0805a802700040dd8003018a15e44ad8013000615e4024895b0002013405d40c58006031423d86bb0001031600180490002008c4ad80c5019e02ea062c001004615ea05dc4ef19b101260e38000802713b46844001802602ec000850102060314009c0490026000400185751911012606580130092000405d8abf06462fd42b580d703c21b0206bc56b1916323c64980d70972152403181b907ed035e2d083130ab9032e009800100063222009c0cb0aea004c06580490002139409087068027004c065856b000207840dc80d68027032c024800101b604b465184e509d231c4273801318c1036e2b58c7f18e6130c279855d0b42320a065c00300020124560832301962fda024c00101763212000c0db000201244f5832515e10126083800100923522075c1cb0646196a02cc135064e1022000c0db01d603dc00080590176002409f80da80b3000c02c84e513c60c9456c40eb81ee036c266804902120dbc3a0865301da03ac0e540ed81b6012407b8001036606dc076410994160c9458c40f781ee15d407b856b000201240f089c68003036c000810901760024086813e8213000c08680db0212048e1ab8327064a2ab2084c1b902120c940b4410d8002041e2ba80f781b6000c065811a81db1394330832515bd000602480db0002133434386290e82194c07581cb03720b8a000c049000215ac076400181b6012400080f709ca116207bc04901b6000409080ec8003012406d80ed099a1a1c31487391ef61cec35584e71986271c46f800115ee2c6414a8b108003164c1cb811912a20794101800102220d9c173835517a503b60018d5281b7036c05d80491b06000c6b880091159037e30a881b02fe1e4206dc003017601246b3885f00123552062c1b9027d012602480c5064e08d409f81b90a35031602482350176031408186e6818b012411a80bb10be2bec0dc88048157041c51040498176012406280ab0dcd0316024800301b6031406f86490ad6078407b40df8d82031406f856b03c1037e00180590a550316001804901b603b432480df05820484091856b0e82194c06f85bf023e086c1c1810d018a3102091c77b0ec5043639c8f7b0e82194c10a80570b4206ac356869b1046209c6118bb908aa11240cb834902190486091825481db03b4360410da0c609f444a90550a520862076c0cb0ad6036c02480ed03720742076c0ed0b26018c1cb811909722544101862904c21d0445382151a3a351400a87de81b7012405d80031ae2040c08680031ae215ac6c38c4514ee000c6b88d790b42100c3938f7b01b504362b581e1087d040e05d81b9115903b6308860f1a59036e6c385410d3615ac6bc40498b7e02ec001804909ca139c4f984cd01b61a2c14e83570b9a1b3c30886290e82194c07589be81b70124055c1b905d9012622880db09ca040c2668049015603b439f81ab0ad608e2076c5cd1f820802055c00300b20472009c593072e254408c820304c2229c00983df0ad6251c18a89448093048408184cd09ce139422885bf05821d04329856b015601240d5810d0b823032055c123015603b2091c593072e254408c820304c2229c09341218206000c08d411d8d86305208dc6bf15e5040e05d800309d21394081811d023610147e08844823b256c7e08d08820702ec081411b8b2610fc42f83970232048c4a882030001040e0898d6b0ad6040a089c0031aa9043652383231445036e0658451017615ac0868afb099a2bf42df80da821b15ac05d810d022606e44154113899a11440d5811312c617342154113899a0dbc3a1822f11ca0f1a086cd6b0ad6040c6ae84510b42170c39486ab09ce10fc42f8cc503360e5c08e8593022204ec0e481e505ce2f52081c45100c215042138d5c80c7018c49386a30c6d032e00181b900a902ee06580bb125202f605e812081e3109c68140cb8c3a000c2bb8fd70a5502de001849a815f02dc089862c80370e4c1cd82ac801f052c3a44003801e3f34057800302063f2c007c0af0006226c06581bb000602bc08688e9027a006c07880af0006003c065810d038e23a429a86070df6046c054401b819606ec00180af001e043429a80cb11d213bc5688583003604f62768ae0821b000c00780af021a201208dc4dd08c6169449782f506ba15fc3108504815313bc14e401b89ba163c23185a50e62071400d80a90dd1043e27688be821b071c065c0af0196000c57d40cb819602bc00780031009041e4bc83211489032e0dc80ca81e302bc29a800f0b05032e00188ad015f1aec07880af019503c61fd80cb819624a407883a7037202f2078c00f13d5032e7e3800f0176137c05e80ca81cf18742b680a19f7a053c17580a081ab184c2d082430e561714120823a819713944ef40bd81da0c84185409d868a027205dc1b90c3a3f5c1d340b782263a9a059c0b3048e16c474e40b3848208dc1228ea8815b0bdc1bc409983da03c204ac7290e9e015a007c095001e000c04c40a389ae050c28b831d0aa5026635d889a812b003c06480d3012a15e4236808b010a) (ReplayFast.packedGroup 6 0x6400e861d01420ac200dc2b1000100667e58000802b000400a800f003a000c7e581290dfa006419382ba803300047e58129005900560008015003a3f2c07382b0802b000400e857c801f0814000c00f0d76000400a81c7001f000400c800f0029006630e8fbd001e000426f80bc801f06e40074015809a19b2009c03b0e8d003e1d38001125204fc4564001801e06ec00080030aea006400a811a8003003c0dd800f0002004c00d8019002a004c007845b000613e426b805d00e6125c1d0802f054a21542d084cb0d5a06942ae40198026003c0008019003715ac2ca84d700e6008a00cc013001e116c0894015838e003e0008013002a003c0fe800d0032029c0398024803300540008013001e07f400680190ad604dc187401983fa0b2c34e80a50036006412e80730106010a00dc6ff0c46088c0d0816a801f000c009800f1f82006c26c400f801e006e009807306e600543128003003e06e400d8648803f004c0398373016d00560008013002a15ac2bb8137080a01cc0fe801f014e00960618498803f15dc2b581370e8d006e272802e802b000c00a81010026000c7e384d109b1006631180ac802b004c7e280031ae21a7c03983728027004c2ba80150006046c0e380130aea005400985790002000c00f801b09ca139c274811d0dd60064257401f802600040338013000216cc1a2819d002a000c2bc845f106a166c00f85491fb214f4019401f8f1a03d40274015802a15d40094015802615e40894013846a000413c801303fa15ac00f81c7006a003408f8119030618a439d87410e721c6c10a86531ef6009401e8015036a04ac2ce85570102015c02f80e8807b0004009856b003e00d40fe800d0232071c0318458804b007c000801303fa00d40068119038e15ac031873e802b000400f81c7002615ac01a811f03fa003408c81830c521ce47bd87410ca6085400a80630471005600a85a100ae11cc27685c5011a0acc0128906806b007c35d8d670002007c0e386bb002615ac0fe803f006a00f469e8ce51a7230b46a084ed012a24fc38d808f04be214201ac6bb1ad61aec43685b50d7616546428d5d00c20eac020813b0a8600d478985cf097a149c06f8ae1092a0bfc399404180c2148406e85551e2608541278075008100d603083890a860eac7898041012a0f6c01a809f0f2100d657b80351a29010655a8c55183a0bfc29384730e6500fe000801f038e1aec009859503fa1374022816f073a01940208337007d007e00f80490002004c02981fd001a101200ac707002a1a02029c01f0092138c2a480130ad616d403b8e9300e1012600f8001002607f408c800d11a9011e27980de803f15dc009c01f00261aec0e381bb0006025c00180b0803f004c001801f09b100ce0018d72805f0474684401f8026000c00f8d6f09ce335a00fc013003e24a400181b910aa00bc00d80f90cba000c30a84f30e42139c66a401f80061fcc009c01f0376004a00fc013038e1aec00f8003005a01e4257402d800611ea00fc0010026071c0a2806b0027000400180130372007c6b7865f005a13da00fc0030002004c0dc803310aa006c01784c1003d00ce0098001000600b40198d2b09ca337a019c001002606e401685710c0608d4001803315fe32246b98cf71ada30fc25e8473008e13ec5ec40478756168430a87b3068e1d3c3a886b90492093c3d58277094608b444a40338002004c001802d0ae2066400189d309e61854001845109ca03c2017c4bb1a6d006e3248d708027000c02a400f80061fca000c0030002004c3128049001e135c0a180330246011c0d4800d0036249c01785930b0204ec004807e806700cc007801300e601241d080d88067000400780730742012402e84d7000600bc01981bb04d500ce0d48052801f00040dd8049002607c400780030092004c01981230c4a002402480130066003c00181230002118c02d400f80260124019805901d61b3c30886250002140426286290e82194c00784b5089a17247bb82b7037613bc464400f800206ec007404d80d2146a007c049002600cc31280030246000418384dd072e16940e9858105ea08a40074033806615d4000804d0376000c0098049012f1bac27784ae809b00040dd8003009200cc0098001095e013403c4033800206ec019406383060b0439c8f7b0e82194c031832315fa2be402b8af480c730f461c82fb186a30840468bf2806700cc02480130002018c0b3820303e6069c032c4dd0cae098403240638066012400980010572011626e8062806700cc022408d8c22131431487390de61d0410a83ab0d5a1684251809d0ab501160018013009212bc02284ef0dd501160018013009212bc022807989da0472022c0130092189409780008027004c019c1bb0001004e02480330026000435d86e500f2011426b80470152006e2b381430c0a0f5c1cd801b0d8a08a42b08332808b01e401985670026012400086bb0dca02a40248013000200cc35d80ab0da2042c16e86e50b26140405d83d703ca3f940228097088e11742e48729047a0a1c046912b082d025e05f809681770e5c087407f826601fa03cc0130092000435d86e50b0201e423180a880f300cc000801300921aec2c0805b053a1aec27786e480b716340e284150362016c164912a80b707142c68415036219e489540338002)) (q (ReplayFast.packedGroup 6 0x182c2f9889d076a3f1c1b185350a4600145d880131466177c0f6803908961c4c3878b2904660c14174801b01e627c40b8820d016603341e183690386039200dc0390e1e08c40f68b810a4608d4004802b013213542ac85a904321a4482a90310d4e0944142828301c20b1a009c3b500223f1c0028b81176200cc29185350712006c009800903ca14ec38281af09aa2eaa00dc0111f8e00141da8b8117620e2401989f103d61c147bd8bab0b46179c00ac1c7173500167de85ed111e0ed444e85431f8e15e4079853505fa3ef42f68603041a006c0b88015016600141398006802b3ef42f6801480273ef42f6809105963ef42f8889d1f8e0e7c138803b02ed00467e381c7002600a40084013807a00dc01a838900660ed47e38577038e168401f82570e0a3e147bd8729002500fe0058b7b087a2e5201ec5bf0a9500ee0ab8148806f071c01983b51f8e2e1401b800b075615dc4d6889d006a150c2a385bf1f7a17b45cf845109823c447b281e7005e28d201bc3b51f8e2e1401a838900662e9429185370e1a08845aa81c7173e130433840359f7a17c4011c1c7004500ce7e3889d038e2e5c0dc82d8805f0244234402d80da0444218402b974e0eac5c0402991b63f5c2f886370e89009e0008b4c804b00444948a968047045400840219f7a007e26f8010803709ec4be896903da26a200cc185140229ec0f38b0e802f06ec00840158baa09ba009c65902f21712008c0010889003e00083ce801b00045c8400b80022d22001c00116aa000400e832b16a626740058b4b0012000c5a680d5001a22745a7400d8002003a001c001001600741958b53000600045a5801d133a00242ca85a705de081c2328469168615a407d800c800700045978009003a267415e832b16a628a40018569169d003e26f8480800700042d086130005002e0008b2f001200744ce82bd06562d4c270846b16aa182c30c857d169e002c2d08a29000700c404a8345000625fa006c44f047d002e1038586801300045a840078ba219fc1ea83c91d410016000899c800708f419840018002022c06880030c5e00141ae820500020344001862f011600141ae85ed0bee0214043800702863f140e3899b0faa0032003c00101a2000c317808b000a0d740e3800101a2000c317808b000a0d7400c80c9002e002c06980d10a1a122405c40038002001c0048003083a0d42001c001000e007400480110d76000c00782eb0026005409283f2802b001c0008fcd00221aec00a843908a5005600e858080270024003801d0002000c00886bb001e0d8409484dd0a8e04e2008c001000e00247e68794801f1e4c41683271169002610280078012001c00780011f8a006c02e80d10056009c00b8029053e028a007c0011f8a006c0a180d1001e089c3a587c8801f0004007801f00023f14008400f80560cfc06385aa800f000400480070d76006c00180150ad600040018009000e1aec00a800f1136022c0428183023e051c03787650c521d040e684eb0f8a164c13a8417088e0e247b987db064620c2007c0010d76000c00a83bf037600040f8889a800f00240008003000e003c00985730035003e0008579000615d400a40078012000400180070026006c2b48001001203f400080030012001c00980c9002e002c044800f0b2a0a6200dc1f91071004e3eb8793064220b2003c0070ad6000400185710029001e0038001003615dc009801f828204c200ac7d7105a0c8c45a40078002001c00d40139176230443f88c3115601f4425400d8032071c02880128013071c0dc801f001215a40068019002500360008007003d002600c800101a6034406484fd0012050c0e383cd0a120052004c001003e00640438161010a005c0448029004210cc2b9820b0012070421c800d10b220443f088c10f3e1dd43da809304c6079c76d40098032007c00080d301a2032427e8017005210cc10580230ae6002400940238ae6000406980d10192005c1df800d0a1a002c3cf8541015d00860e380190b02000400f80190192021c0b0801700160084007401f8032000400187d70f260c9445a861d08d624a401188a28033006c2b580188037000400188888033071c00080190aea001c45c87d8803300640008003115e22d400d80010006228c00f802389ca219200fc0d1036d006e0008003114621e42618fd10e723dec45b85e70b4622c200cc00101a6032404580850056009c00b80290006187423585771f8a24a42bc88a3115e210c28b8879074a22cc23684510756104c1ff8856802b00ac01380170052145c1bd400f8192034c23685b701a213f400b80890052082c00782df0f361e643ce87a10f1e1e1c01b85a308a23cc2007c2df041602ca003c3bf01fd000600082eb000e005400f85f70c5e04141028351121208a47e48117076e0dea003c015000e159c00d40078032003c000801d0036008c16e80151f9a007c2b480070c5e18841758749062e0534498804b00f5001e1588129003a0b742af824b000e026c18c810b029e009405a401f8002006c2a282b08037000400c80031f9a04a4135401580023f340008015003a081400d82cd0036005400f85ae803700040948018802b00542c980190002006c10481f7003e008c00e81170726160401680ef051d00b600081870031009607184008047081c158401f8002) (q (ReplayFast.packedGroup 4 0x116c000800917162ddc15083430765005600180011349004e0008b8880230004178400d80020c22002c001003a2694001c001000600145c88325040a2a52002c0130009000e0008b37064e00340018b8900222e1c00a846a8023000459b8327001a0c8454a80190be6041409480108033143c010401189ca2d9a001c001166e0c9c00680030c320062001c001166e0c8454a8327001a00440018207145a006c2b98b8e8037000459b82b506422a5400386130b4200c404a8345068e08f41988b228007000459b8321152a001c193800d01822c8c1a38573171e000c0038613000219642d087530062194c51681ff05de2d6a00cc46b004100560038619002203542f985ed0002180c5c78b3706422a541f088f509de0a2c5ad401389c2007a008c001171500260008b8e800f00045c94005840a00147e381c70372009427488dc800b3ef42f8802305fa00cc7de85ed113a0ed47e38005001215e42b980f30a86009c0e3888f041a16b42e985d502e2001c059872f003227a402389fc801300140088fc71746004c2bb8547001203cc4f881c7076a22742a180331f8e2e041d58fbd0bda2e6c01784c1000e09147674013800a004444e83b51f8e2e8c5c08a330aee151c004854313e200ac0f38f1109820052002c38900220bf4019802d1f7a) (ReplayFast.packedGroup 1 0x800511b6005a000c0050372000c000800f003a2692002c00d000a003c00880150016001c27085790aee004c23586190be2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32072 : (runProg 6 (evenMask 217) (s32072,get4 s32072 0) p32072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h45 h46 h64 h76 h80 h87 h94 h100 h109 h116 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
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
  have good : Claims4 f s32072 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4366 u27 27) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z905,(R Z5182 u127 127),Z905,Z905⟩,⟨(R u46 Z1933 46),(R (R Z5600 u45 45) u109 109),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2964 121),Z6240,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4618 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5305,Z1088,Z1088⟩,⟨(R u46 Z2137 46),(R (R (R (R Z5683 u45 45) u100 100) u109 109) u117 117),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z3425,Z6652,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z392 1),(R Z4964 u27 27),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1291 28),Z5398,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2434,(R Z5773 u127 127),Z2434,Z2434⟩,⟨Z3762,Z7490,Z3762,Z3762⟩⟩,⟨⟨(R u80 Z679 80),Z5075,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1701 65),(R Z5478 u27 27),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R Z2717 u100 100) 116),(R (R Z5849 u117 117) u127 127),(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4436,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z943 u27 27),Z5206,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1986 7),(R (R Z5617 u45 45) u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3059 121),Z6376,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z290,Z4650,Z290,Z290⟩,⟨(R u7 Z1135 7),(R Z5340 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2212,(R (R (R Z5704 u100 100) u117 117) u127 127),Z2212,Z2212⟩,⟨Z3534,Z6799,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z478 76),Z5005,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1405 28),(R Z5421 u27 27),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2507,(R (R Z5791 u45 45) u109 109),Z2507,Z2507⟩,⟨Z3821,Z7613,Z3821,Z3821⟩⟩,⟨⟨(R u71 Z742 71),(R Z5092 u27 27),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1760 u100 100),(R (R Z5495 u27 27) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2830,Z5964,Z2830,Z2830⟩,(R Z4188 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4486 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z981 28),Z5240,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2022 71),Z5633,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,Z6460,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z314 7),(R Z4716 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1204,(R Z5357 u100 100),Z1204,Z1204⟩,⟨Z2247,(R (R (R Z5728 u45 45) u109 109) u117 117),Z2247,Z2247⟩,⟨Z3614,Z6851,Z3614,Z3614⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5029 u45 45) u109 109),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1498 u94 94),(R (R Z5442 u27 27) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u116 Z2589 116),(R Z5816 u127 127),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3862,Z7771,Z3862,Z3862⟩⟩,⟨⟨(R u80 Z800 80),Z5120,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1816 u100 100),(R Z5527 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2888,Z6048,Z2888,Z2888⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4564,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1025,(R Z5281 u117 117),Z1025,Z1025⟩,⟨Z2064,(R (R Z5662 u100 100) u127 127),Z2064,Z2064⟩,⟨Z3357,Z6576,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z337 7),Z4942,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1232 u87 87),Z5380,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u76 Z2287 76),(R Z5757 u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3665,Z6988,Z3665,Z3665⟩⟩,⟨⟨Z602,(R Z5051 u117 117),Z602,Z602⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5462 u27 27),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u116 Z2649 116),(R (R (R Z5832 u45 45) u109 109) u117 117),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z4080,Z7814,Z4080,Z4080⟩⟩,⟨⟨(R u65 Z856 65),Z5150,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1893 u45 45),Z5579,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6136,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4405 u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z910,Z5190,Z910,Z910⟩,⟨Z1957,(R Z5604 u117 117),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6260,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4628 u45 45) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R (R Z5309 u117 117) u127 127),Z1103,Z1103⟩,⟨(R Z2183 u110 110),(R Z5687 u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3443,Z6672,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z418 65),Z4980,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5403,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5777,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3778,Z7518,Z3778,Z3778⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5079,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1712,(R (R (R Z5482 u27 27) u45 45) u109 109),Z1712,Z1712⟩,⟨(R (R Z2741 u54 54) u61 61),Z5855,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4150⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4444,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R (R Z5210 u27 27) u100 100),Z958,Z958⟩,⟨(R u7 Z1993 7),(R Z5621 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6400,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z294,Z4666,Z294,Z294⟩,⟨(R u7 Z1143 7),(R (R Z5344 u45 45) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2224,Z5711,Z2224,Z2224⟩,⟨Z3550,Z6807,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z482 76),Z5009,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z5428 u27 27),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R u57 Z2522 57),(R (R (R Z5795 u45 45) u109 109) u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3827,Z7639,Z3827,Z3827⟩⟩,⟨⟨(R u71 Z749 71),(R Z5096 u27 27),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R (R Z5502 u27 27) u127 127),Z1765,Z1765⟩,⟨Z2843,Z5984,Z2843,Z2843⟩,(R (R Z4221 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4506 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z997,(R Z5248 u100 100),Z997,Z997⟩,⟨Z2036,Z5638,Z2036,Z2036⟩,⟨Z3322,Z6480,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z318 71),Z4908,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1208,(R (R Z5365 u45 45) u109 109),Z1208,Z1208⟩,⟨Z2254,Z5732,Z2254,Z2254⟩,⟨Z3620,Z6859,Z3620,Z3620⟩⟩,⟨⟨Z545,(R (R Z5033 u45 45) u109 109),Z545,Z545⟩,⟨Z1568,(R (R (R (R Z5446 u27 27) u45 45) u100 100) u109 109),Z1568,Z1568⟩,⟨Z2611,(R (R Z5820 u45 45) u109 109),Z2611,Z2611⟩,⟨Z3875,Z7781,Z3875,Z3875⟩⟩,⟨⟨(R u80 Z804 80),Z5124,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1823,(R (R Z5551 u45 45) u109 109),Z1823,Z1823⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6068,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4276⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4578,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R (R Z5287 u45 45) u109 109),Z1046,Z1046⟩,⟨(R Z2077 u100 100),(R Z5666 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3375,Z6592,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z344 7),Z4950,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1244 57),Z5384,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5761 u45 45) u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3689,Z7018,Z3689,Z3689⟩⟩,⟨⟨(R Z624 u45 45),(R Z5058 u27 27),(R Z624 u45 45),(R Z624 u45 45)⟩,⟨(R u80 Z1640 80),(R Z5466 u27 27),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2694 116),(R (R (R Z5836 u45 45) u109 109) u127 127),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R (R Z4092 u45 45) u109 109),Z7827,(R (R Z4092 u45 45) u109 109),(R (R Z4092 u45 45) u109 109)⟩⟩,⟨⟨Z877,Z5159,Z877,Z877⟩,⟨Z1898,(R (R Z5583 u117 117) u127 127),Z1898,Z1898⟩,⟨(R u121 Z2952 121),Z6172,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4322 u27 27) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4416,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z914,Z5195,Z914,Z914⟩,⟨(R Z1971 u110 110),(R (R Z5609 u45 45) u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3021 57),Z6276,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z264,(R (R (R Z4633 u45 45) u109 109) u117 117),Z264,Z264⟩,⟨Z1114,(R Z5314 u27 27),Z1114,Z1114⟩,⟨(R Z2188 u110 110),(R Z5691 u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3500,Z6692,Z3500,Z3500⟩⟩,⟨⟨Z440,Z4985,Z440,Z440⟩,⟨Z1378,Z5409,Z1378,Z1378⟩,⟨(R u46 Z2456 46),(R Z5782 u127 127),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3784,Z7548,Z3784,Z3784⟩⟩,⟨⟨(R u7 Z720 7),Z5083,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,(R (R (R Z5486 u27 27) u45 45) u109 109),Z1743,Z1743⟩,⟨(R u126 Z2813 126),(R Z5863 u117 117),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4452,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u87 87),(R (R Z5218 u27 27) u117 117),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u71 Z2007 71),(R (R Z5625 u45 45) u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3197 126),Z6420,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4680 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R Z5348 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2238,(R Z5716 u127 127),Z2238,Z2238⟩,⟨Z3581,Z6815,Z3581,Z3581⟩⟩,⟨⟨Z486,Z5014,Z486,Z486⟩,⟨Z1464,(R Z5432 u27 27),Z1464,Z1464⟩,⟨(R u121 Z2547 121),Z5799,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3833,Z7681,Z3833,Z3833⟩⟩,⟨⟨(R u80 Z788 80),Z5110,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1788,(R (R Z5507 u27 27) u127 127),Z1788,Z1788⟩,⟨Z2857,Z6008,Z2857,Z2857⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4522 u45 45) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 Z1003 116),(R (R Z5257 u100 100) u127 127),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2047,(R Z5643 u117 117),Z2047,Z2047⟩,⟨Z3331,Z6504,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z324 71),Z4914,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,Z5371,Z1222,Z1222⟩,⟨Z2271,Z5736,Z2271,Z2271⟩,⟨Z3645,Z6866,Z3645,Z3645⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5037,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1578 u27 27),(R (R Z5451 u27 27) u100 100),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2631,(R (R (R Z5824 u45 45) u109 109) u117 117),Z2631,Z2631⟩,⟨Z3883,Z7791,Z3883,Z3883⟩⟩,⟨⟨(R u1 Z817 1),(R Z5129 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,(R (R (R Z5562 u45 45) u109 109) u117 117),Z1831,Z1831⟩,⟨Z2914,Z6086,Z2914,Z2914⟩,Z4286⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4590 u45 45) u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z5291 u45 45) u109 109) u127 127),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2083,(R (R Z5671 u100 100) u127 127),Z2083,Z2083⟩,⟨Z3384,Z6612,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z364 71),(R Z4956 u27 27),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1271 121),(R (R Z5390 u45 45) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2401,(R (R Z5765 u45 45) u109 109),Z2401,Z2401⟩,⟨Z3713,Z7144,Z3713,Z3713⟩⟩,⟨⟨(R Z647 u109 109),Z5066,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1666 1),(R Z5470 u27 27),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2701 116),Z5841,(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨(R Z4108 u117 117),Z7850,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z892,(R (R Z5169 u45 45) u109 109),Z892,Z892⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5589 u100 100),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2956 121),Z6192,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4338 u27 27) u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4428,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u27 27),(R (R Z5200 u45 45) u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1976 u110 110),(R Z5613 u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z3046 121),Z6352,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z270,(R (R Z4642 u45 45) u109 109),Z270,Z270⟩,⟨(R Z1126 u94 94),(R Z5321 u27 27),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2196,(R Z5699 u100 100),Z2196,Z2196⟩,⟨Z3517,Z6741,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z4994 u45 45) u100 100) u109 109),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1390 u92 92),(R Z5416 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u80 Z2487 80),Z5786,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3801,Z7585,Z3801,Z3801⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5088 u27 27),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1756,(R (R Z5490 u27 27) u117 117),Z1756,Z1756⟩,⟨(R Z2821 u117 117),(R Z5868 u127 127),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4464,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,(R Z5231 u117 117),Z973,Z973⟩,⟨(R u71 Z2016 71),(R (R Z5629 u45 45) u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6436,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4702,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1197,(R Z5353 u100 100),Z1197,Z1197⟩,⟨Z2242,Z5723,Z2242,Z2242⟩,⟨Z3591,Z6835,Z3591,Z3591⟩⟩,⟨⟨(R Z515 u12 12),Z5019,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1484,(R Z5436 u27 27),Z1484,Z1484⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5809,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3858,Z7713,Z3858,Z3858⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5116,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1808,Z5514,Z1808,Z1808⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6020,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨Z88,Z4548,Z88,Z88⟩,⟨(R u116 Z1012 116),Z5270,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2053,Z5650,Z2053,Z2053⟩,⟨Z3351,Z6520,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4929 u45 45) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1227,Z5376,Z1227,Z1227⟩,⟨(R u76 Z2278 76),Z5741,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3653,Z6882,Z3653,Z3653⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5041 u127 127),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1585,(R Z5455 u27 27),Z1585,Z1585⟩,⟨(R Z2637 u52 52),(R (R (R Z5828 u45 45) u109 109) u117 117),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z4050,Z7799,Z4050,Z4050⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5140 u45 45) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1841 u52 52),Z5566,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R Z2928 u128 128),Z6108,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4294⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4600,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1076,(R Z5297 u127 127),Z1076,Z1076⟩,⟨(R u121 Z2119 121),(R Z5678 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3390,Z6632,Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4960 u27 27),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1279 121),(R (R Z5394 u45 45) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2420,Z5769,Z2420,Z2420⟩,⟨Z3722,Z7287,Z3722,Z3722⟩⟩,⟨⟨Z652,Z5071,Z652,Z652⟩,⟨(R u65 Z1694 65),(R Z5474 u27 27),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2710 116),Z5845,(R u116 Z2710 116),(R u116 Z2710 116)⟩,(R Z4120 u127 127)⟩,⟨⟨Z901,Z5175,Z901,Z901⟩,⟨(R u46 Z1926 46),(R Z5593 u100 100),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2960 121),Z6212,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4346 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4368 u27 27) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z906,Z5184,Z906,Z906⟩,⟨Z1951,Z5601,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6244,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4620 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5306 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u46 Z2154 46),(R (R (R Z5684 u45 45) u100 100) u109 109),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3427,Z6656,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4965 u27 27) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1302 28),Z5400,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5774,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3763,Z7496,Z3763,Z3763⟩⟩,⟨⟨(R u80 Z680 80),(R Z5076 u100 100),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1703 65),(R Z5479 u27 27),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R Z2718 u100 100) 116),Z5850,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4441,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,(R Z5207 u127 127),Z945,Z945⟩,⟨(R u7 Z1987 7),Z5618,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3060 121),Z6380,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z291,Z4652,Z291,Z291⟩,⟨(R u7 Z1137 7),Z5341,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2213,(R (R Z5706 u100 100) u127 127),Z2213,Z2213⟩,⟨Z3545,Z6801,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z479 76),Z5006,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1407 28),(R (R (R Z5423 u27 27) u45 45) u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u57 Z2509 57),(R (R (R Z5792 u45 45) u109 109) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3823,Z7615,Z3823,Z3823⟩⟩,⟨⟨(R u71 Z745 71),(R Z5093 u27 27),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1761 u100 100),(R Z5496 u27 27),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2836,Z5968,Z2836,Z2836⟩,Z4192⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4492 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,(R Z5243 u117 117),Z982,Z982⟩,⟨(R u71 Z2023 71),(R Z5634 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3319,Z6468,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z315 7),Z4724,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1205,(R Z5358 u100 100),Z1205,Z1205⟩,⟨Z2248,(R (R Z5729 u45 45) u109 109),Z2248,Z2248⟩,⟨Z3615,Z6855,Z3615,Z3615⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5030 u45 45) u109 109),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1499,(R (R Z5443 u27 27) u100 100),Z1499,Z1499⟩,⟨(R u116 Z2598 116),(R (R Z5817 u45 45) u109 109),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3863,Z7772,Z3863,Z3863⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5121,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1819,(R (R Z5531 u100 100) u127 127),Z1819,Z1819⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6052,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4268 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4566,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R Z5284 u127 127),Z1032,Z1032⟩,⟨Z2070,(R Z5663 u100 100),Z2070,Z2070⟩,⟨Z3359,Z6580,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4944 u45 45) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1233 u87 87),(R Z5381 u127 127),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R Z2289 u100 100),Z5758,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3666,Z7005,Z3666,Z3666⟩⟩,⟨⟨Z620,(R Z5052 u117 117),Z620,Z620⟩,⟨Z1606,(R (R Z5463 u27 27) u127 127),Z1606,Z1606⟩,⟨Z2658,(R (R (R Z5833 u45 45) u109 109) u117 117),Z2658,Z2658⟩,⟨Z4082,Z7818,Z4082,Z4082⟩⟩,⟨⟨Z859,Z5151,Z859,Z859⟩,⟨Z1894,(R Z5580 u127 127),Z1894,Z1894⟩,⟨(R u121 Z2949 121),Z6148,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4310 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4407 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z911,(R Z5191 u127 127),Z911,Z911⟩,⟨Z1962,Z5606,Z1962,Z1962⟩,⟨Z3018,Z6264,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4630 u45 45) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,Z5310,Z1105,Z1105⟩,⟨(R Z2185 u110 110),(R Z5688 u100 100),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3445,Z6676,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z422 65),Z4981,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5405,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2452 u127 127),(R Z5778 u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3780,Z7539,Z3780,Z3780⟩⟩,⟨⟨Z705,(R (R Z5080 u45 45) u109 109),Z705,Z705⟩,⟨Z1724,(R (R (R Z5483 u27 27) u45 45) u109 109),Z1724,Z1724⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5858 u117 117),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4154⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4446,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u87 87),(R Z5212 u27 27),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u7 Z1995 7),Z5622,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z3105 116),Z6404,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z295,Z4668,Z295,Z295⟩,⟨(R u7 Z1145 7),Z5345,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2233,(R Z5713 u117 117),Z2233,Z2233⟩,⟨Z3564,Z6811,Z3564,Z3564⟩⟩,⟨⟨Z483,Z5010,Z483,Z483⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5429 u27 27),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R u121 Z2535 121),Z5796,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3828,Z7652,Z3828,Z3828⟩⟩,⟨⟨(R u71 Z751 71),(R Z5100 u27 27),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R (R Z5503 u27 27) u117 117),Z1773,Z1773⟩,⟨Z2848,Z5988,Z2848,Z2848⟩,(R (R Z4222 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4508 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,(R (R (R Z5250 u45 45) u100 100) u109 109),Z999,Z999⟩,⟨Z2041,Z5640,Z2041,Z2041⟩,⟨Z3324,Z6484,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z319 71),Z4910,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1219,Z5366,Z1219,Z1219⟩,⟨Z2256,Z5733,Z2256,Z2256⟩,⟨Z3635,Z6860,Z3635,Z3635⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z5034 u45 45) u109 109),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1569,(R (R Z5447 u27 27) u100 100),Z1569,Z1569⟩,⟨Z2613,(R (R Z5821 u45 45) u109 109),Z2613,Z2613⟩,⟨Z3880,Z7783,Z3880,Z3880⟩⟩,⟨⟨(R u80 Z808 80),Z5125,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1825,(R Z5558 u127 127),Z1825,Z1825⟩,⟨(R u116 Z2905 116),Z6076,(R u116 Z2905 116),(R u116 Z2905 116)⟩,Z4278⟩⟩,⟨⟨⟨Z141,Z4582,Z141,Z141⟩,⟨Z1049,(R (R (R Z5288 u45 45) u109 109) u117 117),Z1049,Z1049⟩,⟨(R Z2079 u100 100),(R (R Z5668 u100 100) u117 117),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3378,Z6600,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z361 71),(R Z4952 u27 27),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1265 121),Z5385,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z5762 u45 45) u109 109),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3690,Z7031,Z3690,Z3690⟩⟩,⟨⟨(R Z625 u45 45),Z5060,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5467 u27 27),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2696 116),(R (R (R Z5837 u45 45) u109 109) u127 127),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z4096,Z7831,Z4096,Z4096⟩⟩,⟨⟨Z879,(R (R Z5165 u45 45) u109 109),Z879,Z879⟩,⟨(R Z1919 u109 109),(R Z5585 u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2953 121),Z6180,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4330 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4420 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,(R Z5196 u100 100),Z915,Z915⟩,⟨(R Z1972 u110 110),Z5610,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3029 57),Z6280,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z267,(R (R (R Z4634 u45 45) u109 109) u117 117),Z267,Z267⟩,⟨Z1118,(R Z5316 u27 27),Z1118,Z1118⟩,⟨Z2189,(R (R Z5692 u100 100) u127 127),Z2189,Z2189⟩,⟨Z3501,Z6700,Z3501,Z3501⟩⟩,⟨⟨Z459,Z4989,Z459,Z459⟩,⟨Z1384,Z5410,Z1384,Z1384⟩,⟨Z2459,(R Z5783 u117 117),Z2459,Z2459⟩,⟨Z3786,Z7551,Z3786,Z3786⟩⟩,⟨⟨(R u7 Z722 7),(R Z5084 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,(R (R (R (R Z5487 u27 27) u45 45) u109 109) u127 127),Z1744,Z1744⟩,⟨(R u126 Z2815 126),(R Z5864 u117 117),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4454 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z969 u87 87),(R Z5219 u27 27),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2010 71),(R (R Z5626 u45 45) u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6424,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z303 7),Z4684,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1182,Z5349,Z1182,Z1182⟩,⟨Z2239,(R (R Z5717 u45 45) u109 109),Z2239,Z2239⟩,⟨Z3585,Z6831,Z3585,Z3585⟩⟩,⟨⟨Z491,Z5015,Z491,Z491⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5433 u27 27),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z5800,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3835,Z7682,Z3835,Z3835⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z5112,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1790,(R (R Z5508 u27 27) u127 127),Z1790,Z1790⟩,⟨(R (R Z2872 u117 117) u127 127),Z6012,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4524 u45 45) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 Z1006 116),(R (R Z5260 u45 45) u109 109),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2048,Z5645,Z2048,Z2048⟩,⟨Z3333,Z6508,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z326 71),Z4915,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1223,Z5373,Z1223,Z1223⟩,⟨(R u76 Z2272 76),(R Z5737 u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3647,Z6874,Z3647,Z3647⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5038 u117 117),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1579 u27 27),(R (R Z5452 u27 27) u100 100),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2632,(R (R Z5825 u45 45) u109 109),Z2632,Z2632⟩,⟨Z3884,Z7793,Z3884,Z3884⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5130 u45 45) u100 100) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,(R (R Z5563 u45 45) u109 109),Z1833,Z1833⟩,⟨(R u116 Z2916 116),Z6092,(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4288⟩⟩,⟨⟨⟨Z164,(R (R Z4592 u45 45) u109 109),Z164,Z164⟩,⟨(R (R Z1073 u87 87) u117 117),Z5292,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u57 Z2086 57),(R (R (R Z5672 u45 45) u100 100) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3385,Z6616,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4957 u27 27),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1274 121),(R (R Z5391 u45 45) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2407,(R (R Z5766 u45 45) u109 109),Z2407,Z2407⟩,⟨Z3716,Z7145,Z3716,Z3716⟩⟩,⟨⟨(R Z649 u109 109),Z5068,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u1 Z1672 1),(R Z5471 u27 27),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2703 116),(R Z5842 u127 127),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4114⟩,⟨⟨Z894,(R (R Z5170 u45 45) u109 109),Z894,Z894⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5590 u45 45) u100 100) u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2957 121),Z6200,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4340 u27 27) u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4430,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,Z5201,Z940,Z940⟩,⟨Z1977,Z5614,Z1977,Z1977⟩,⟨(R u121 Z3047 121),Z6356,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z271,(R (R Z4644 u45 45) u109 109),Z271,Z271⟩,⟨(R Z1127 u94 94),(R (R Z5323 u27 27) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2198,(R (R Z5701 u100 100) u127 127),Z2198,Z2198⟩,⟨Z3519,Z6761,Z3519,Z3519⟩⟩,⟨⟨Z472,(R Z4995 u100 100),Z472,Z472⟩,⟨(R Z1391 u92 92),(R Z5417 u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u80 Z2489 80),(R Z5787 u127 127),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3803,Z7587,Z3803,Z3803⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5089 u27 27),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1757,(R Z5491 u27 27),Z1757,Z1757⟩,⟨Z2825,(R Z5869 u117 117),Z2825,Z2825⟩,(R Z4176 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4466 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z975 28),(R Z5235 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2018 71),(R (R Z5630 u45 45) u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6440,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4704,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1198,(R Z5354 u100 100),Z1198,Z1198⟩,⟨Z2243,(R (R Z5725 u45 45) u109 109),Z2243,Z2243⟩,⟨Z3609,Z6838,Z3609,Z3609⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5020 u127 127),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R Z1495 u94 94),(R Z5437 u27 27),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5810 u127 127),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3859,Z7727,Z3859,Z3859⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5117,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R Z1813 u100 100),(R Z5517 u117 117),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6028,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R Z4254 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4554,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 Z1015 116),Z5271,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2055,(R Z5652 u127 127),Z2055,Z2055⟩,⟨Z3352,Z6524,Z3352,Z3352⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4930,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1229 u87 87),Z5377,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2280,(R (R Z5753 u45 45) u109 109),Z2280,Z2280⟩,⟨Z3656,Z6947,Z3656,Z3656⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5045,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R (R Z5456 u27 27) u45 45) u109 109),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R Z2638 u52 52),(R (R Z5829 u45 45) u109 109),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨(R Z4062 u27 27),Z7808,(R Z4062 u27 27),(R Z4062 u27 27)⟩⟩,⟨⟨(R u65 Z851 65),Z5146,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1843 u52 52),Z5569,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u57 Z2939 57),Z6120,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4296⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4603,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1077,(R Z5302 u127 127),Z1077,Z1077⟩,⟨(R u121 Z2123 121),(R (R Z5679 u100 100) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3415,Z6636,Z3415,Z3415⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4961 u27 27),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1280 121),(R (R Z5395 u45 45) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2425 u45 45),(R Z5770 u117 117),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3753,Z7291,Z3753,Z3753⟩⟩,⟨⟨Z657,(R Z5072 u127 127),Z657,Z657⟩,⟨(R u65 Z1695 65),(R Z5475 u27 27),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z5846 u127 127),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z4124⟩,⟨⟨Z902,Z5176,Z902,Z902⟩,⟨Z1928,(R (R Z5594 u100 100) u117 117),Z1928,Z1928⟩,⟨(R u121 Z2961 121),Z6216,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4350 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4390 u45 45) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,(R Z5187 u117 117),Z907,Z907⟩,⟨Z1954,Z5602,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6248,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4622 u45 45) u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5307 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2160 u58 58),(R (R (R Z5685 u45 45) u100 100) u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3428,Z6660,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4971 u45 45) u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5401,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2449 u109 109),(R Z5775 u117 117),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3775,Z7498,Z3775,Z3775⟩⟩,⟨⟨Z683,Z5077,Z683,Z683⟩,⟨(R u65 Z1704 65),(R (R Z5480 u27 27) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R Z5851 u127 127),Z2735,Z2735⟩,(R Z4142 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4442,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,(R Z5208 u27 27),Z947,Z947⟩,⟨(R u7 Z1990 7),Z5619,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z6384,Z3071,Z3071⟩⟩,⟨⟨Z292,Z4654,Z292,Z292⟩,⟨(R u7 Z1139 7),Z5342,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2214,(R (R Z5709 u45 45) u109 109),Z2214,Z2214⟩,⟨Z3546,Z6802,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z480 76),Z5007,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1409 28),(R Z5425 u27 27),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u57 Z2512 57),(R (R Z5793 u45 45) u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3824,Z7624,Z3824,Z3824⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5094 u27 27) u45 45) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1762 u100 100),(R (R Z5498 u27 27) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2839,Z5976,Z2839,Z2839⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4494 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z984 28),Z5245,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2024,Z5636,Z2024,Z2024⟩,⟨Z3320,Z6472,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z316 7),(R Z4730 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1206,(R Z5361 u100 100),Z1206,Z1206⟩,⟨Z2250,(R (R Z5730 u45 45) u109 109),Z2250,Z2250⟩,⟨Z3616,Z6856,Z3616,Z3616⟩⟩,⟨⟨Z535,(R (R Z5031 u45 45) u109 109),Z535,Z535⟩,⟨Z1553,(R (R Z5444 u27 27) u100 100),Z1553,Z1553⟩,⟨(R u116 Z2599 116),(R (R Z5818 u45 45) u109 109),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3866,Z7775,Z3866,Z3866⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5122,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1820,(R (R Z5543 u45 45) u109 109),Z1820,Z1820⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6056,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4272⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4568,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,(R (R Z5285 u45 45) u109 109),Z1038,Z1038⟩,⟨Z2072,(R (R (R Z5664 u45 45) u100 100) u109 109),Z2072,Z2072⟩,⟨Z3372,Z6584,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z340 7),Z4945,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R (R Z5382 u45 45) u109 109),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5759,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3668,Z7015,Z3668,Z3668⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z5053 u117 117) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u28 Z1611 28),(R Z5464 u27 27),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2665,(R (R (R (R Z5834 u45 45) u109 109) u117 117) u127 127),Z2665,Z2665⟩,⟨Z4084,Z7823,Z4084,Z4084⟩⟩,⟨⟨Z864,Z5154,Z864,Z864⟩,⟨(R Z1895 u45 45),(R Z5581 u117 117),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u121 Z2950 121),Z6152,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4318 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4408 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z912,(R Z5192 u127 127),Z912,Z912⟩,⟨Z1963,(R Z5607 u127 127),Z1963,Z1963⟩,⟨(R u57 Z3019 57),Z6268,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z247,(R (R Z4631 u45 45) u109 109),Z247,Z247⟩,⟨Z1106,(R Z5311 u127 127),Z1106,Z1106⟩,⟨Z2186,(R (R Z5689 u100 100) u117 117),Z2186,Z2186⟩,⟨Z3446,Z6680,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4983 u45 45) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1339 u94 94),Z5406,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5779 u117 117),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3782,Z7543,Z3782,Z3782⟩⟩,⟨⟨(R u7 Z716 7),Z5081,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R (R (R (R Z5484 u27 27) u45 45) u109 109) u117 117),Z1726,Z1726⟩,⟨(R u126 Z2809 126),Z5860,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4162⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4448,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u87 87),(R (R (R Z5214 u27 27) u45 45) u109 109),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u7 Z1996 7),Z5623,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6408,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z296,Z4674,Z296,Z296⟩,⟨(R u7 Z1146 7),Z5346,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2236,Z5714,Z2236,Z2236⟩,⟨Z3568,Z6813,Z3568,Z3568⟩⟩,⟨⟨Z484,(R Z5011 u127 127),Z484,Z484⟩,⟨Z1447,(R (R Z5430 u27 27) u127 127),Z1447,Z1447⟩,⟨(R u121 Z2541 121),Z5797,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3829,Z7656,Z3829,Z3829⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5101 u27 27) u127 127),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1779,(R (R Z5504 u27 27) u117 117),Z1779,Z1779⟩,⟨Z2850,Z5996,Z2850,Z2850⟩,(R (R Z4224 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4510 u100 100) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1000 116),(R Z5251 u100 100),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2042,Z5641,Z2042,Z2042⟩,⟨Z3326,Z6492,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z320 71),Z4911,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1220,Z5367,Z1220,Z1220⟩,⟨Z2259,(R Z5734 u117 117),Z2259,Z2259⟩,⟨Z3642,Z6864,Z3642,Z3642⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5035 u45 45) u109 109) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1574 u27 27),(R (R Z5448 u27 27) u100 100),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2625,(R (R (R Z5822 u45 45) u109 109) u127 127),Z2625,Z2625⟩,⟨Z3881,Z7787,Z3881,Z3881⟩⟩,⟨⟨Z811,(R Z5126 u127 127),Z811,Z811⟩,⟨Z1827,(R (R Z5559 u45 45) u109 109),Z1827,Z1827⟩,⟨(R u116 Z2910 116),Z6080,(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4280⟩⟩,⟨⟨⟨Z160,Z4584,Z160,Z160⟩,⟨Z1054,(R (R Z5289 u45 45) u109 109),Z1054,Z1054⟩,⟨(R Z2081 u100 100),(R Z5669 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3380,Z6604,Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4953 u27 27),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1268 121),Z5387,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5763 u45 45) u109 109),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3694,Z7100,Z3694,Z3694⟩⟩,⟨⟨Z628,(R Z5061 u100 100),Z628,Z628⟩,⟨Z1659,(R Z5468 u27 27),Z1659,Z1659⟩,⟨(R u116 Z2697 116),Z5838,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z4098,Z7843,Z4098,Z4098⟩⟩,⟨⟨Z882,(R (R Z5167 u45 45) u109 109),Z882,Z882⟩,⟨(R Z1920 u117 117),(R Z5586 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2954 121),Z6184,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4334 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4422 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z916,Z5198,Z916,Z916⟩,⟨(R Z1974 u110 110),Z5611,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3030 57),Z6284,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z268,(R (R (R Z4636 u45 45) u109 109) u117 117),Z268,Z268⟩,⟨(R Z1123 u94 94),(R (R (R Z5319 u27 27) u45 45) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2190,(R Z5696 u100 100),Z2190,Z2190⟩,⟨Z3503,Z6708,Z3503,Z3503⟩⟩,⟨⟨(R Z461 u12 12),(R Z4991 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1388 u92 92),(R Z5413 u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z5784 u117 117),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3787,Z7557,Z3787,Z3787⟩⟩,⟨⟨(R u7 Z723 7),Z5085,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,(R Z5488 u27 27),Z1746,Z1746⟩,⟨(R u126 Z2816 126),Z5866,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4170⟩⟩,⟨⟨⟨Z35,Z4458,Z35,Z35⟩,⟨Z970,(R (R Z5221 u27 27) u127 127),Z970,Z970⟩,⟨(R u71 Z2012 71),(R (R Z5627 u45 45) u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3231,Z6428,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z304 7),Z4688,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1193,Z5350,Z1193,Z1193⟩,⟨Z2240,Z5718,Z2240,Z2240⟩,⟨Z3586,Z6832,Z3586,Z3586⟩⟩,⟨⟨Z493,(R Z5017 u117 117),Z493,Z493⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5434 u27 27),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2560,(R Z5801 u127 127),Z2560,Z2560⟩,⟨Z3840,Z7705,Z3840,Z3840⟩⟩,⟨⟨(R u80 Z794 80),(R Z5114 u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1791,Z5511,Z1791,Z1791⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6014,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4528,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1008,Z5268,Z1008,Z1008⟩,⟨Z2049,(R Z5648 u117 117),Z2049,Z2049⟩,⟨Z3335,Z6512,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z327 71),Z4919,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,(R (R Z5374 u45 45) u109 109),Z1224,Z1224⟩,⟨Z2274,(R Z5739 u117 117),Z2274,Z2274⟩,⟨Z3649,Z6875,Z3649,Z3649⟩⟩,⟨⟨(R u76 Z581 76),Z5039,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1580,(R (R (R Z5453 u27 27) u100 100) u127 127),Z1580,Z1580⟩,⟨(R Z2634 u52 52),(R (R Z5826 u45 45) u109 109),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3886,Z7795,Z3886,Z3886⟩⟩,⟨⟨(R u65 Z840 65),(R Z5136 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,(R (R Z5564 u45 45) u109 109),Z1836,Z1836⟩,⟨(R u116 Z2917 116),Z6100,(R u116 Z2917 116),(R u116 Z2917 116)⟩,Z4290⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4594,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1074 u117 117),Z5295,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2112 121),(R Z5673 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3386,Z6620,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4958 u27 27) u45 45) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R (R Z5392 u45 45) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2411,(R (R (R Z5767 u45 45) u109 109) u127 127),Z2411,Z2411⟩,⟨Z3719,Z7224,Z3719,Z3719⟩⟩,⟨⟨(R Z650 u109 109),(R Z5069 u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u65 Z1689 65),(R (R Z5472 u27 27) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2705 116),(R Z5843 u117 117),(R u116 Z2705 116),(R u116 Z2705 116)⟩,Z4116⟩,⟨⟨Z897,(R (R (R Z5171 u45 45) u109 109) u127 127),Z897,Z897⟩,⟨Z1924,(R Z5591 u100 100),Z1924,Z1924⟩,⟨(R u121 Z2958 121),Z6204,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4342 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4432,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z941 u27 27),Z5203,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u7 Z1981 7),Z5615,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3048 121),Z6360,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z287,(R (R (R Z4646 u45 45) u109 109) u127 127),Z287,Z287⟩,⟨(R Z1128 u94 94),(R Z5325 u27 27),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2207,(R (R Z5702 u100 100) u117 117),Z2207,Z2207⟩,⟨Z3528,Z6793,Z3528,Z3528⟩⟩,⟨⟨Z473,Z5002,Z473,Z473⟩,⟨(R Z1392 u92 92),(R Z5418 u27 27),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u80 Z2498 80),(R (R Z5789 u45 45) u109 109),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3805,Z7605,Z3805,Z3805⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5090 u27 27) u100 100),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1758,(R Z5492 u27 27),Z1758,Z1758⟩,⟨Z2826,Z5956,Z2826,Z2826⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4474 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,Z5237,Z976,Z976⟩,⟨(R u71 Z2019 71),(R (R (R Z5631 u45 45) u109 109) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6448,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4706 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1200,(R (R (R Z5355 u45 45) u100 100) u109 109),Z1200,Z1200⟩,⟨Z2244,(R (R Z5726 u45 45) u109 109),Z2244,Z2244⟩,⟨Z3610,Z6848,Z3610,Z3610⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z5021 u45 45) u109 109),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1496 u94 94),(R (R Z5439 u27 27) u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5812 u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3860,Z7731,Z3860,Z3860⟩⟩,⟨⟨(R u80 Z798 80),Z5118,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1814 u100 100),Z5519,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6036,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z4262⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4560 u45 45) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5276 u127 127),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2058,(R (R (R Z5655 u45 45) u100 100) u109 109),Z2058,Z2058⟩,⟨Z3353,Z6532,Z3353,Z3353⟩⟩,⟨⟨Z334,(R Z4937 u27 27),Z334,Z334⟩,⟨(R Z1230 u87 87),(R Z5378 u117 117),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u76 Z2281 76),Z5754,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3658,Z6955,Z3658,Z3658⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5046 u127 127),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5457 u27 27),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u116 Z2645 116),(R (R Z5830 u45 45) u109 109),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨(R Z4064 u27 27),Z7809,(R Z4064 u27 27),(R Z4064 u27 27)⟩⟩,⟨⟨(R u65 Z853 65),Z5148,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1844 u52 52),(R Z5577 u117 117),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2945 57),Z6124,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4302⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4614,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5303 u117 117),Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R (R (R Z5680 u45 45) u100 100) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3422,Z6640,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4962 u27 27) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1288,(R (R (R Z5396 u45 45) u109 109) u127 127),Z1288,Z1288⟩,⟨(R Z2427 u45 45),Z5771,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3754,Z7366,Z3754,Z3754⟩⟩,⟨⟨(R u46 Z659 46),(R Z5073 u27 27),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u65 Z1698 65),(R Z5476 u27 27),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R Z2715 u100 100) 116),(R Z5847 u117 117),(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,Z4128⟩,⟨⟨Z903,(R Z5179 u117 117),Z903,Z903⟩,⟨(R u46 Z1929 46),(R Z5596 u100 100),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2962 121),Z6224,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4358 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4392 u45 45) u109 109),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z908,(R Z5188 u117 117),Z908,Z908⟩,⟨Z1956,Z5603,Z1956,Z1956⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6252,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4624 u45 45) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5308 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2164,(R (R (R (R Z5686 u45 45) u100 100) u109 109) u127 127),Z2164,Z2164⟩,⟨Z3430,Z6664,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z405 1),(R Z4979 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1322,(R Z5402 u127 127),Z1322,Z1322⟩,⟨(R (R Z2450 u109 109) u127 127),Z5776,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3776,Z7508,Z3776,Z3776⟩⟩,⟨⟨(R u80 Z689 80),Z5078,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1706,(R (R (R Z5481 u27 27) u45 45) u109 109),Z1706,Z1706⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5852 u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4144 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4443,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z952,(R Z5209 u27 27),Z952,Z952⟩,⟨(R u7 Z1992 7),Z5620,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u28 Z3081 28),Z6392,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z293,Z4662,Z293,Z293⟩,⟨(R u7 Z1141 7),Z5343,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2222,Z5710,Z2222,Z2222⟩,⟨Z3547,Z6803,Z3547,Z3547⟩⟩,⟨⟨(R u76 Z481 76),(R Z5008 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1412 28),(R (R Z5427 u27 27) u117 117),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u57 Z2518 57),(R (R Z5794 u45 45) u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3826,Z7627,Z3826,Z3826⟩⟩,⟨⟨(R u71 Z748 71),(R Z5095 u27 27),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1764 u100 100),(R Z5500 u27 27),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2842,Z5980,Z2842,Z2842⟩,Z4214⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4502 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z987 28),(R Z5246 u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2030,(R Z5637 u127 127),Z2030,Z2030⟩,⟨Z3321,Z6476,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z317 7),(R Z4906 u27 27),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1207,Z5363,Z1207,Z1207⟩,⟨Z2253,(R (R (R Z5731 u45 45) u109 109) u127 127),Z2253,Z2253⟩,⟨Z3619,Z6858,Z3619,Z3619⟩⟩,⟨⟨Z538,(R (R (R Z5032 u45 45) u109 109) u117 117),Z538,Z538⟩,⟨Z1557,(R (R Z5445 u27 27) u100 100),Z1557,Z1557⟩,⟨(R u116 Z2602 116),(R (R (R Z5819 u45 45) u109 109) u117 117),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3868,Z7777,Z3868,Z3868⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5123 u117 117),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1822,Z5545,Z1822,Z1822⟩,⟨(R (R Z2902 u54 54) u64 64),Z6060,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4274⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4570,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R (R Z5286 u45 45) u109 109),Z1044,Z1044⟩,⟨Z2076,(R Z5665 u100 100),Z2076,Z2076⟩,⟨Z3373,Z6588,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z341 7),Z4946,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),Z5383,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5760 u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3670,Z7017,Z3670,Z3670⟩⟩,⟨⟨(R Z623 u45 45),Z5057,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z5465 u27 27) u45 45) u109 109),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u116 Z2693 116),(R (R Z5835 u45 45) u109 109),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z4086,Z7824,Z4086,Z4086⟩⟩,⟨⟨Z875,Z5155,Z875,Z875⟩,⟨(R Z1897 u45 45),(R Z5582 u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2951 121),Z6168,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4320 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4414,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z913,(R Z5193 u27 27),Z913,Z913⟩,⟨Z1969,Z5608,Z1969,Z1969⟩,⟨(R u57 Z3020 57),Z6272,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z261,(R (R Z4632 u45 45) u109 109),Z261,Z261⟩,⟨Z1108,(R Z5312 u127 127),Z1108,Z1108⟩,⟨(R Z2187 u110 110),(R Z5690 u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3498,Z6688,Z3498,Z3498⟩⟩,⟨⟨Z436,Z4984,Z436,Z436⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5407 u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2454,Z5780,Z2454,Z2454⟩,⟨Z3783,Z7547,Z3783,Z3783⟩⟩,⟨⟨(R u7 Z719 7),Z5082,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,(R (R (R Z5485 u27 27) u45 45) u109 109),Z1734,Z1734⟩,⟨(R u126 Z2812 126),(R Z5862 u127 127),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4164⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4450,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,(R Z5216 u27 27),Z967,Z967⟩,⟨(R u7 Z1997 7),(R Z5624 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6416,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z297,Z4676,Z297,Z297⟩,⟨(R u7 Z1148 7),Z5347,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2237,Z5715,Z2237,Z2237⟩,⟨Z3570,Z6814,Z3570,Z3570⟩⟩,⟨⟨Z485,(R (R Z5013 u45 45) u109 109),Z485,Z485⟩,⟨Z1461,(R (R Z5431 u27 27) u100 100),Z1461,Z1461⟩,⟨(R u121 Z2542 121),(R Z5798 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3830,Z7659,Z3830,Z3830⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5107 u45 45) u109 109),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1787,(R (R (R Z5505 u27 27) u117 117) u127 127),Z1787,Z1787⟩,⟨Z2851,Z6004,Z2851,Z2851⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4516,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1002,(R Z5256 u100 100),Z1002,Z1002⟩,⟨Z2044,(R Z5642 u127 127),Z2044,Z2044⟩,⟨Z3328,Z6500,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4913 u45 45) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1221,Z5368,Z1221,Z1221⟩,⟨Z2269,Z5735,Z2269,Z2269⟩,⟨Z3644,Z6865,Z3644,Z3644⟩⟩,⟨⟨(R u76 Z576 76),Z5036,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1577,(R (R Z5449 u27 27) u100 100),Z1577,Z1577⟩,⟨Z2626,(R (R Z5823 u45 45) u109 109),Z2626,Z2626⟩,⟨Z3882,Z7790,Z3882,Z3882⟩⟩,⟨⟨(R u1 Z814 1),(R Z5128 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,(R (R Z5561 u45 45) u109 109),Z1829,Z1829⟩,⟨(R u116 Z2911 116),Z6084,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R Z4282 u45 45) u109 109)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4586 u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1070 u87 87),(R (R Z5290 u45 45) u109 109),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2082 u100 100),(R Z5670 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3382,Z6608,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z363 71),(R Z4955 u27 27),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),(R Z5389 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R (R Z5764 u45 45) u109 109) u117 117),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3708,Z7141,Z3708,Z3708⟩⟩,⟨⟨Z631,(R (R Z5065 u45 45) u109 109),Z631,Z631⟩,⟨(R u1 Z1663 1),(R (R Z5469 u27 27) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2699 116),Z5840,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z4102,Z7847,Z4102,Z4102⟩⟩,⟨⟨Z891,(R (R (R Z5168 u45 45) u109 109) u117 117),Z891,Z891⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5588 u100 100),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2955 121),Z6188,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4336 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4424 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z5199,Z917,Z917⟩,⟨(R Z1975 u110 110),Z5612,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3032 57),Z6292,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z269,(R (R Z4640 u45 45) u109 109),Z269,Z269⟩,⟨(R Z1124 u94 94),(R Z5320 u27 27),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2194,(R (R Z5698 u100 100) u117 117),Z2194,Z2194⟩,⟨Z3505,Z6740,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z469 76),(R Z4992 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1389 u92 92),Z5415,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2485,(R (R Z5785 u117 117) u127 127),Z2485,Z2485⟩,⟨Z3789,Z7584,Z3789,Z3789⟩⟩,⟨⟨(R u7 Z725 7),(R Z5087 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,(R Z5489 u27 27),Z1755,Z1755⟩,⟨(R u126 Z2818 126),(R Z5867 u127 127),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4171⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4462,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z972 28),(R (R Z5227 u45 45) u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2013 71),(R (R (R Z5628 u45 45) u109 109) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6432,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4692 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1195,(R Z5351 u127 127),Z1195,Z1195⟩,⟨Z2241,Z5720,Z2241,Z2241⟩,⟨Z3589,Z6834,Z3589,Z3589⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5018,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5435 u27 27) u45 45) u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5805,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3854,Z7707,Z3854,Z3854⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5115 u100 100),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1805,(R (R Z5513 u45 45) u109 109),Z1805,Z1805⟩,⟨(R (R Z2874 u87 87) u117 117),Z6016,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨Z87,Z4532,Z87,Z87⟩,⟨(R u116 Z1009 116),(R (R Z5269 u45 45) u109 109),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2052,(R (R Z5649 u117 117) u127 127),Z2052,Z2052⟩,⟨Z3341,Z6516,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z329 71),Z4926,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1226,Z5375,Z1226,Z1226⟩,⟨(R u76 Z2275 76),Z5740,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3651,Z6878,Z3651,Z3651⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5040,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1582,(R Z5454 u27 27),Z1582,Z1582⟩,⟨(R Z2635 u52 52),(R (R (R Z5827 u45 45) u109 109) u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3935,Z7798,Z3935,Z3935⟩⟩,⟨⟨(R u65 Z843 65),Z5138,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1839 u52 52),(R (R (R Z5565 u45 45) u109 109) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2923 116),Z6104,(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z4292⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4596,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5296,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u121 Z2117 121),(R (R Z5676 u100 100) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3388,Z6628,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z367 71),(R Z4959 u27 27),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5393 u45 45) u109 109) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2418,Z5768,Z2418,Z2418⟩,⟨Z3721,Z7275,Z3721,Z3721⟩⟩,⟨⟨(R Z651 u109 109),Z5070,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1692 65),(R (R (R Z5473 u27 27) u45 45) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2707 116),Z5844,(R u116 Z2707 116),(R u116 Z2707 116)⟩,(R Z4118 u127 127)⟩,⟨⟨Z899,Z5172,Z899,Z899⟩,⟨Z1925,(R Z5592 u100 100),Z1925,Z1925⟩,⟨(R u121 Z2959 121),Z6208,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4344 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4434,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z942 u27 27),(R Z5204 u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1984 7),(R Z5616 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3058 121),Z6368,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z289,(R (R (R Z4648 u45 45) u109 109) u127 127),Z289,Z289⟩,⟨(R u7 Z1132 7),Z5338,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,(R (R Z5703 u100 100) u117 117),Z2210,Z2210⟩,⟨Z3530,Z6795,Z3530,Z3530⟩⟩,⟨⟨Z476,(R (R Z5004 u45 45) u109 109),Z476,Z476⟩,⟨Z1393,(R (R Z5419 u27 27) u100 100),Z1393,Z1393⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z5790 u45 45) u109 109),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3806,Z7607,Z3806,Z3806⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5091 u27 27),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1759 u100 100),(R (R Z5493 u27 27) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2827,Z5960,Z2827,Z2827⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4478 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z978 28),(R (R Z5239 u45 45) u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2021 71),Z5632,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3317,Z6452,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z311 7),(R Z4707 u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1203,(R Z5356 u100 100),Z1203,Z1203⟩,⟨Z2245,(R (R Z5727 u45 45) u109 109),Z2245,Z2245⟩,⟨Z3613,Z6849,Z3613,Z3613⟩⟩,⟨⟨(R u76 Z522 76),Z5027,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1497 u94 94),(R Z5441 u27 27),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5815 u127 127),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3861,Z7769,Z3861,Z3861⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5119 u45 45) u109 109),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1815 u100 100),(R (R (R Z5524 u45 45) u100 100) u109 109),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2878,Z6040,Z2878,Z2878⟩,Z4264⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4562,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R Z5277 u45 45) u109 109),Z1023,Z1023⟩,⟨Z2059,(R Z5656 u100 100),Z2059,Z2059⟩,⟨Z3355,Z6572,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z335 7),Z4941,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1231 u87 87),Z5379,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u76 Z2284 76),Z5755,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3663,Z6978,Z3663,Z3663⟩⟩,⟨⟨Z599,(R Z5047 u117 117),Z599,Z599⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5460 u27 27) u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u116 Z2646 116),(R (R (R Z5831 u45 45) u109 109) u127 127),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨(R Z4074 u100 100),Z7812,(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5149 u45 45) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5578,Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z6128,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4306⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4616,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,Z5304,Z1082,Z1082⟩,⟨(R Z2131 u109 109),(R (R (R Z5682 u45 45) u100 100) u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3424,Z6644,Z3424,Z3424⟩⟩,⟨⟨Z387,(R Z4963 u27 27),Z387,Z387⟩,⟨(R u28 Z1290 28),Z5397,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2432,Z5772,Z2432,Z2432⟩,⟨Z3756,Z7392,Z3756,Z3756⟩⟩,⟨⟨(R u46 Z661 46),Z5074,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u65 Z1700 65),(R (R Z5477 u27 27) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R Z2716 u100 100) 116),(R Z5848 u117 117),(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩,(R Z4130 u27 27)⟩,⟨⟨Z904,Z5181,Z904,Z904⟩,⟨Z1931,Z5598,Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z6232,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4362 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32072 ok32072)
