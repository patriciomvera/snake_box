import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36068 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440987) (lf 1071964470836330564) (lf 155653)) (node (lf 15235113123) (lf 94568469331996) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 126456051843126) (lf 15235326147) (lf 15235326147)) (node (lf 15369543845) (lf 1130525564072607792) (lf 15369543845) (lf 15369543845))) (node (node (lf 614411) (lf 10470121500) (lf 614411) (lf 614411)) (node (lf 11879653541) (lf 8855247895680004816936) (lf 11879653541) (lf 11879653541)) (node (lf 113263389532354) (lf 1008922871206723668) (lf 113263389532354) (lf 113263389532354)) (node (lf 1974385) (lf 7231844329804901122060) (lf 1974385) (lf 1974385))) (node (node (lf 1728659) (lf 131950724382810) (lf 1728659) (lf 1728659)) (node (lf 8781505959783715651750) (lf 8412553061706957799468) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564368581) (lf 1117018059967381604) (lf 14564368581) (lf 14564368581)) (node (lf 16712130777) (lf 8191327228716233981974) (lf 16712130777) (lf 16712130777))) (node (node (lf 50031738740763) (lf 9150404799263056248856) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120623145) (lf 963869283418030132) (lf 8120623145) (lf 8120623145)) (node (lf 104576584825608357357961242) (lf 1130514567211335702) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522845) (lf 999887084515360800) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3359079) (lf 8191327257303536304202) (lf 1597575)) (node (lf 95119098552453) (lf 100066027552796) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747289283) (lf 117660227125306) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 138001997496390) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552835717) (lf 11543830572) (lf 112711552835717) (lf 112711552835717)) (node (lf 783720904639398026) (lf 7896125290236420390952) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990904631520952460) (lf 14227947604) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974899) (lf 8781541968785162420236) (lf 974899) (lf 974899))) (node (node (lf 12147990661) (lf 6198808653873847435288) (lf 12147990661) (lf 12147990661)) (node (lf 1080961229026328720) (lf 9150548925446248644652) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122609976631447) (lf 137999045009434) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007261) (lf 7969759136447480545306) (lf 2007261) (lf 2007261))) (node (node (lf 10478164998020239958028) (lf 8265105198911463276568) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 34638576050203) (lf 9150611980239078457396) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804045) (lf 1130534358689366042) (lf 14832804045) (lf 14832804045)) (node (lf 3326251) (lf 7969786164642314584102) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952419553286) (lf 9150539909450900865052) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12027736550504384708614) (lf 9150666026733141884986) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876137) (lf 7453115184498247565320) (lf 1876137) (lf 1876137))) (node (node (lf 1187979) (lf 837769590141796359) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 92366091010088) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 14362165334) (lf 13893198023) (lf 13893198023)) (node (lf 2056419) (lf 7969714098252183502870) (lf 2056419) (lf 2056419))) (node (node (lf 118209782161559) (lf 7895963151853741735960) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824083) (lf 9150666019036560490540) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 1130507969201946632) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 8191246166121964421146) (lf 3449251) (lf 3449251))) (node (node (lf 6375858207) (lf 9150611964845915668504) (lf 6375858207) (lf 6375858207)) (node (lf 499757) (lf 102266795671606) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 1130507971080994852) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 7969849220534656024624) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 6641602578033813061672) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630345) (lf 1008918473831350348) (lf 1630345) (lf 1630345)) (node (lf 16175177901) (lf 909801896888844296) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957257) (lf 12483387450) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 7527082324569524437036) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 136347495776346) (lf 5704933395) (lf 5704933395)) (node (lf 8121147495) (lf 8191210135125922136086) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893705) (lf 9150359763266782461976) (lf 5972893705) (lf 5972893705)) (node (lf 105015642742935) (lf 8265060178308352278580) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 1130500272888872972) (lf 16711885013) (lf 16711885013)) (node (lf 3293455) (lf 7305766425083811184672) (lf 3293455) (lf 3293455))) (node (node (lf 1335331) (lf 7527028272577902870556) (lf 1335331) (lf 1335331)) (node (lf 516145) (lf 963870382929657910) (lf 516145) (lf 516145)) (node (lf 1153045214564909216) (lf 1130500274902138922) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3457357) (lf 891817185193279550) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286731) (lf 3211615) (lf 7969903275824812474438) (lf 286731)) (node (lf 29140078370853) (lf 7822230220953321111580) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161633475) (lf 136351656640566) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365607) (lf 1130512370872401982) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1663115) (lf 954855489308098600) (lf 1663115) (lf 1663115)) (node (lf 1400875) (lf 7896026211044618059816) (lf 1400875) (lf 1400875)) (node (lf 113263322349706) (lf 14227816532) (lf 113263322349706) (lf 113263322349706)) (node (lf 1657386792661942320) (lf 8781370831999322030092) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10537345171) (lf 123154631311456) (lf 10537345171) (lf 10537345171)) (node (lf 7583703085) (lf 102266124582956) (lf 7583703085) (lf 7583703085)) (node (lf 52232775720983) (lf 136354743648356) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007723) (lf 7010483408616565243930) (lf 1007723) (lf 1007723))) (node (node (lf 85232590957989897477251082) (lf 7822338305145354944536) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 991285) (lf 1026919677798596660) (lf 991285) (lf 991285)) (node (lf 6241869909) (lf 1130491477735243802) (lf 6241869909) (lf 6241869909)) (node (lf 3195173) (lf 7453250307880231714852) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3441003) (lf 8781650096957661364312) (lf 1335443)) (node (lf 125906229502117) (lf 8264979100320919928860) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758931077) (lf 1080966172667232314) (lf 13758931077) (lf 13758931077)) (node (lf 15504023721) (lf 138002265931850) (lf 15504023721) (lf 15504023721))) (node (node (lf 7527046280383705464964) (lf 918833289358835764) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 954855486019764264) (lf 1417261) (lf 1417261)) (node (lf 1062970472097415308) (lf 1117010363385856086) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 811091) (lf 8781623033578455236620) (lf 811091) (lf 811091))) (node (node (lf 810733705035399300) (lf 7822122132363240767512) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 3691421747) (lf 94565114265644) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 138001460928574) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249018081) (lf 792718202181648410) (lf 17249018081) (lf 17249018081))) (node (node (lf 14832345243) (lf 117657945423896) (lf 14832345243) (lf 14832345243)) (node (lf 94905178115550791936065562) (lf 126455917625396) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1826911) (lf 1130500274231050272) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 972868784883367974) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 127005875314855) (lf 10469720092) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503777987) (lf 8265096220299510841420) (lf 15503777987) (lf 15503777987)) (node (lf 2039977) (lf 7010438362724686807048) (lf 2039977) (lf 2039977))) (node (node (lf 1695883) (lf 100064887128118) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 1008898682622050344) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1026943867054456922) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 7969741119849947774998) (lf 1859763) (lf 1859763))) (node (node (lf 7896026202252887867526) (lf 8486258962213521129496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148170917) (lf 819754094268170292) (lf 12148170917) (lf 12148170917)) (node (lf 14564384981) (lf 1130522262853320712) (lf 14564384981) (lf 14564384981)) (node (lf 3211529) (lf 972862187813601306) (lf 3211529) (lf 3211529))) (node (node (lf 6509830173) (lf 9150620972045170425880) (lf 6509830173) (lf 6509830173)) (node (lf 4094009373) (lf 8486421108292781178934) (lf 4094009373) (lf 4094009373)) (node (lf 53332689952801) (lf 1130525563267301412) (lf 53332689952801) (lf 53332689952801)) (node (lf 3547567) (lf 891809488611885104) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061028098481635332) (lf 918817896196046872) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288670245) (lf 8264916056523206393896) (lf 3288670245) (lf 3288670245)) (node (lf 1777801) (lf 125358016593996) (lf 1777801) (lf 1777801)) (node (lf 1080994217999302828) (lf 6493929530858903093260) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9731940489) (lf 112159515033676) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 8264952087519248678956) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 16643981402) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 882787995705966614) (lf 7986798647) (lf 7986798647))) (node (node (lf 88520954929289) (lf 7896017195049270280216) (lf 88520954929289) (lf 88520954929289)) (node (lf 1107989974220161190) (lf 7896161325630509187124) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272217) (lf 1130514566540247052) (lf 15101272217) (lf 15101272217)) (node (lf 3227927) (lf 8781505950983259668512) (lf 3227927) (lf 3227927))) (node (node (lf 3422871587) (lf 756690506419077148) (lf 3422871587) (lf 3422871587)) (node (lf 401441) (lf 1035927976699183158) (lf 401441) (lf 401441)) (node (lf 7181475939) (lf 1130514568553513002) (lf 7181475939) (lf 7181475939)) (node (lf 3244369) (lf 972881979022901310) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 999907975236288582) (lf 548899)) (node (lf 55528357404677) (lf 810733701947621404) (lf 55528357404677) (lf 55528357404677)) (node (lf 55531042021443) (lf 7896161328929044070458) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400242012121219110) (lf 1130525565012131902) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 80999653353768227677749252) (lf 1035920280117379083) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 8855256902879259574312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 9150593983432754987092) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952497) (lf 7453250294686092181516) (lf 17248952497) (lf 17248952497))) (node (node (lf 14295474323) (lf 126450951569415) (lf 14295474323) (lf 14295474323)) (node (lf 132503030849709) (lf 7896161321232462676012) (lf 132503030849709) (lf 132503030849709)) (node (lf 65427317907527) (lf 9150666050922397696102) (lf 65427317907527) (lf 65427317907527)) (node (lf 761917) (lf 8781370839695903424538) (lf 761917) (lf 761917))) (node (node (lf 102265051635850) (lf 7896161310237346398232) (lf 102265051635850) (lf 102265051635850)) (node (lf 991273) (lf 12080332852) (lf 991273) (lf 991273)) (node (lf 6510321741) (lf 1130500273828397082) (lf 6510321741) (lf 6510321741)) (node (lf 3227943) (lf 7969786163542802956324) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 7822338307344378200092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377247941) (lf 9150611983537613340730) (lf 125908377247941) (lf 125908377247941)) (node (lf 2040039) (lf 138003205521488) (lf 2040039) (lf 2040039))) (node (node (lf 139271) (lf 1008905281906409524) (lf 139271) (lf 139271)) (node (lf 33538124898341) (lf 9150539916047970631720) (lf 33538124898341) (lf 33538124898341)) (node (lf 6376005711) (lf 9150593984532266614870) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 7969687076654419230742) (lf 2023669) (lf 2023669))) (node (node (lf 954862087519273092) (lf 8412417942723020161048) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12282405043) (lf 9150593961442522431532) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 1130480481410842632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 8191210137324945391642) (lf 3187075) (lf 3187075))) (node (node (lf 2214846491) (lf 1080947480969560088) (lf 2214846491) (lf 2214846491)) (node (lf 1126004372998078618) (lf 131953475846196) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12913153249393488019486) (lf 1130514567882424352) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3424565) (lf 7969849217236121141290) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 9150611967044938924060) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127007486173379) (lf 963882476483821644) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030076604459) (lf 7969714090555602108424) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 927837190414745734) (lf 918836587893719098) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1062946280693907596) (lf 9150611973642008690728) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843418129) (lf 15033172058) (lf 62127843418129) (lf 62127843418129)) (node (lf 958565) (lf 7305703369191469744150) (lf 958565) (lf 958565))) (node (node (lf 18143619768329) (lf 92369177608216) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228309015) (lf 100067638165556) (lf 4228309015) (lf 4228309015)) (node (lf 136904298930391) (lf 1130488178260787212) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178765) (lf 8781623041275036631066) (lf 3178765) (lf 3178765))) (node (node (lf 123705863938201) (lf 10201415704) (lf 123705863938201) (lf 123705863938201)) (node (lf 105015911309487) (lf 8265096208204882935862) (lf 105015911309487) (lf 105015911309487)) (node (lf 12986944728738600517664) (lf 1130507971215212582) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211591) (lf 7969903263730184568880) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11342520453) (lf 83571944275992) (lf 11342520453) (lf 11342520453)) (node (lf 10920688686960707141640) (lf 6715425583125804515368) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 58829979623499) (lf 1117004865827848268) (lf 58829979623499) (lf 58829979623499)) (node (lf 110620845065368920025317422) (lf 675616915288408076) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456905) (lf 1026937272601968724) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 8855247897879028072492) (lf 12819243183) (lf 12819243183)) (node (lf 963886882651390098) (lf 126458870415456) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16712130743) (lf 891795194960723990) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563942553) (lf 810731502924365848) (lf 14563942553) (lf 14563942553)) (node (lf 9076653868811560468630) (lf 8486457135990288580660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52233044189259) (lf 1130488178931875862) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195163) (lf 8781532972581023940640) (lf 3195163) (lf 3195163))) (node (node (lf 11208532131) (lf 6715389547731715719196) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 1008906379203444790) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 1071950177655177258) (lf 15504007363) (lf 15504007363)) (node (lf 3375445) (lf 8781623061066245931070) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 8781650087062056714310) (lf 1335429)) (node (lf 99517413499043) (lf 7527091322972686172188) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953940561512599404548) (lf 8486457139288823463994) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911015) (lf 138001863278660) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293082253) (lf 810742500255236140) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082665643) (lf 8486340035802906968104) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849541) (lf 1035944469642133588) (lf 121509793849541) (lf 121509793849541)) (node (lf 958547) (lf 7969849200743446724620) (lf 958547) (lf 958547))) (node (node (lf 14295474329) (lf 136348770959466) (lf 14295474329) (lf 14295474329)) (node (lf 132503030833297) (lf 9150539918246993887276) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748119) (lf 16107044970) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056413) (lf 7969741122048971030554) (lf 2056413) (lf 2056413))) (node (node (lf 18143888236557) (lf 8486457120597125791768) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 8855446060660679245876) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 1130514567479771162) (lf 6241755165) (lf 6241755165)) (node (lf 3162411) (lf 7969903257133114802212) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 954848888949997596) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 126456320278586) (lf 1630279) (lf 1630279)) (node (lf 1974501) (lf 1130534362850115672) (lf 1974501) (lf 1974501))) (node (node (lf 385055) (lf 1116991671687872523) (lf 385055) (lf 385055)) (node (lf 11068316686594672508964) (lf 8486466136592473571368) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 7449731147) (lf 1035945569153761366) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 6493974572352735019030) (lf 2056439) (lf 2056439))) (node (node (lf 84023517438318590189256710) (lf 6641584554839210524696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550856883) (lf 9150620983040286703660) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603545) (lf 1130493675550572552) (lf 48934106603545) (lf 48934106603545)) (node (lf 3252619) (lf 8781532969282489057306) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 8486511163792654336024) (lf 4228112411) (lf 4228112411)) (node (lf 4094124085) (lf 837769592289312822) (lf 4094124085) (lf 4094124085)) (node (lf 15034212566) (lf 1130494776941264932) (lf 15034212566) (lf 15034212566)) (node (lf 3277113) (lf 7969885246033140170794) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1122439) (lf 3441021) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 1116978477548781596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630405) (lf 1026932871938129996) (lf 1630405) (lf 1630405)) (node (lf 13355992209000575352874) (lf 7969849198544423469064) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 3288473613) (lf 102261695397895) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 11275157544) (lf 3288719403) (lf 3288719403)) (node (lf 12396716473473078771728) (lf 1080990361923141722) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007269) (lf 8191147084731138834454) (lf 2007269) (lf 2007269))) (node (node (lf 48929945346057) (lf 7895981166252251250712) (lf 48929945346057) (lf 48929945346057)) (node (lf 65425170161703) (lf 102266661453876) (lf 65425170161703) (lf 65425170161703)) (node (lf 136903762043033) (lf 738667312957390860) (lf 136903762043033) (lf 136903762043033)) (node (lf 3162383) (lf 792721500716531744) (lf 3162383) (lf 3162383))) (node (node (lf 1008894837687255184) (lf 6346436651858344083484) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12819284142) (lf 116560447045686) (lf 12819284142) (lf 12819284142)) (node (lf 141302345490593) (lf 137999850012710) (lf 141302345490593) (lf 141302345490593)) (node (lf 3342663) (lf 8781623053369664536624) (lf 3342663) (lf 3342663)))) (node (node (node (lf 6198790635083801870468) (lf 810733704162213916) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 810740297943646248) (lf 97318121824393) (lf 97318121824393)) (node (lf 99740291179273090748661770) (lf 8486466160781729382484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436235950) (lf 7305604284502109274124) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1812127763) (lf 1117010364661170262) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 100067101294636) (lf 16040452267) (lf 16040452267)) (node (lf 12544308438262711230546) (lf 131956428636256) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1117028512710705334) (lf 7969903249436533407766) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 32437673631771) (lf 7822239225953552613400) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120623157) (lf 963869282344288308) (lf 8120623157) (lf 8120623157)) (node (lf 52232909905947) (lf 1130496975025029142) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375389) (lf 909815091028377632) (lf 3375389) (lf 3375389))) (node (node (lf 11476983971) (lf 7895981168451274506268) (lf 11476983971) (lf 11476983971)) (node (lf 6644359235) (lf 8486529194683838267446) (lf 6644359235) (lf 6644359235)) (node (lf 1603345245797105732) (lf 1130512369932877872) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3490133) (lf 8781541999571487998020) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 8191327254005001420868) (lf 286725)) (node (lf 8338730055520019054755) (lf 6715425576528734748700) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 1116992771199942710) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 1071953476190060592) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155211) (lf 774711504212951080) (lf 1155211) (lf 1155211)) (node (lf 11342749833) (lf 9150395800859894513704) (lf 11342749833) (lf 11342749833)) (node (lf 927853687049044106) (lf 1026937269984641108) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856716849) (lf 7453205258689818394636) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403111059) (lf 136348770959450) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 8486340038001930223660) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 15301689444) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249018073) (lf 8781623039076013375510) (lf 17249018073) (lf 17249018073))) (node (node (lf 50031738707987) (lf 100065759117336) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120623129) (lf 9150548929844295155764) (lf 8120623129) (lf 8120623129)) (node (lf 104576584816600607743361050) (lf 137998776270870) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244321) (lf 1071944679627030560) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204363) (lf 3424615) (lf 8781623067663315697738) (lf 1204363)) (node (lf 99517145063557) (lf 7527109337371195686940) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840311491) (lf 1008908577555562554) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175128805) (lf 1130522267014070342) (lf 16175128805) (lf 16175128805))) (node (node (lf 112711552966797) (lf 11543863340) (lf 112711552966797) (lf 112711552966797)) (node (lf 837765199746654346) (lf 9150503887250951602216) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1062962225558880396) (lf 9150666041026793046100) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1007715) (lf 8191264172823892541452) (lf 1007715) (lf 1007715))) (node (node (lf 14295474309) (lf 6346382606463792283672) (lf 14295474309) (lf 14295474309)) (node (lf 1080961229026295952) (lf 117659287601196) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804653068487) (lf 137999850315814) (lf 135804653068487) (lf 135804653068487)) (node (lf 1941725) (lf 8191120065332397817882) (lf 1941725) (lf 1941725))) (node (node (lf 10805813403) (lf 8412679151501408124952) (lf 10805813403) (lf 10805813403)) (node (lf 32439015923739) (lf 125356405981236) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832803997) (lf 1130493677161185312) (lf 14832803997) (lf 14832803997)) (node (lf 3375405) (lf 7969849215037097885734) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 116558702215196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504854511622) (lf 131953878499386) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 2040049) (lf 630578719991365640) (lf 2040049) (lf 2040049))) (node (node (lf 1433745) (lf 837769595577647158) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 1080956277062582312) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 9150666042126304673878) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 8191075027137100775446) (lf 2056403) (lf 2056403))) (node (node (lf 118209782145171) (lf 756688306322079768) (lf 118209782145171) (lf 118209782145171)) (node (lf 1482805) (lf 131952938975276) (lf 1482805) (lf 1482805)) (node (lf 53332287332377) (lf 1130512367248523272) (lf 53332287332377) (lf 53332287332377)) (node (lf 3482023) (lf 8781541976481743814682) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 125354526933016) (lf 1318945) (lf 1318945)) (node (lf 499741) (lf 7822338321638029361206) (lf 499741) (lf 499741)) (node (lf 53332690051153) (lf 1130512369127571492) (lf 53332690051153) (lf 53332690051153)) (node (lf 3350935) (lf 8191210149419573297200) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79790579942186610048679940) (lf 102263909990407) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288670247) (lf 6715389554328785485864) (lf 3288670247) (lf 3288670247)) (node (lf 1777861) (lf 9150593979034708475980) (lf 1777861) (lf 1777861)) (node (lf 15906676941) (lf 972852292208951304) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288604689) (lf 112159514902604) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 7822230229749414133804) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 868442) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 8781505945485701529622) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780631) (lf 94568200896536) (lf 10805780631) (lf 10805780631)) (node (lf 135802505322663) (lf 918833287144243252) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368537) (lf 855760903269236748) (lf 14564368537) (lf 14564368537)) (node (lf 3326223) (lf 855771895499833376) (lf 3326223) (lf 3326223))) (node (node (lf 2617548835) (lf 7822176177757792567324) (lf 2617548835) (lf 2617548835)) (node (lf 516129) (lf 9150548930943806783542) (lf 516129) (lf 516129)) (node (lf 1153045214430691488) (lf 1130507971483648042) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3490125) (lf 7969885257028256448574) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548875) (lf 3277151) (lf 8191264204709729747014) (lf 548875)) (node (lf 55528357437477) (lf 810733700873879580) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235375299) (lf 918836584605384762) (lf 15235375299) (lf 15235375299)) (node (lf 65428391780423) (lf 1130514569895690302) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1155085) (lf 963862688562855976) (lf 1155085) (lf 1155085)) (node (lf 32438613270563) (lf 8264961092519480180776) (lf 32438613270563) (lf 32438613270563)) (node (lf 1679437) (lf 8412724220483030745172) (lf 1679437) (lf 1679437)) (node (lf 202317723467824) (lf 7453223273088327909388) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 12147957907) (lf 1117015862219309152) (lf 12147957907) (lf 12147957907)) (node (lf 7583703081) (lf 8265060173910305767468) (lf 7583703081) (lf 7583703081)) (node (lf 48934106488855) (lf 1080990361923174502) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 7305631313796454940698) (lf 1007707) (lf 1007707))) (node (node (lf 85232590957989897410068490) (lf 8265060162915189489688) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120606761) (lf 98963160776756) (lf 8120606761) (lf 8120606761)) (node (lf 6241869901) (lf 1130493676758532122) (lf 6241869901) (lf 6241869901)) (node (lf 3309861) (lf 7969759141945038684196) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3457387) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 8412553052910864777244) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369674949) (lf 1116994970223067194) (lf 15369674949) (lf 15369674949)) (node (lf 16712081639) (lf 1130522267282505802) (lf 16712081639) (lf 16712081639))) (node (node (lf 7527046286980976582794) (lf 954862086377865268) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 8265096200508301541416) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 14362034262) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 5903651740395191353366) (lf 811059) (lf 811059))) (node (node (lf 954848893111255172) (lf 7895909108658213191704) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 3959857203) (lf 1116987273641672748) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 138001997799494) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248952545) (lf 7969786158045244817434) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805813389) (lf 1008889885857890328) (lf 10805813389) (lf 10805813389)) (node (lf 105015911276715) (lf 1116991671688314932) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 855771898385514528) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 8781623047872106397734) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1351813) (lf 3473785) (lf 1351813) (lf 1351813)) (node (lf 100617059360931) (lf 8412724189696705167388) (lf 100617059360931) (lf 100617059360931)) (node (lf 14430101703) (lf 8412670172889455689804) (lf 14430101703) (lf 14430101703)) (node (lf 1117024664420122792) (lf 7969669054559328321544) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1433735) (lf 1116992772475125814) (lf 1433735) (lf 1433735)) (node (lf 130304007577765) (lf 8855446054063609479208) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 1035951066443415642) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 6494019608349008805910) (lf 1728691) (lf 1728691))) (node (node (lf 963870386017198214) (lf 756688307395821592) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 134152566751396) (lf 8264961099116549947444) (lf 134152566751396) (lf 134152566751396)) (node (lf 136903762043093) (lf 1130525561388253192) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227913) (lf 999883785980477466) (lf 3227913) (lf 3227913))) (node (node (lf 6509830169) (lf 126454038577176) (lf 6509830169) (lf 6509830169)) (node (lf 1564735) (lf 9150503894947532996662) (lf 1564735) (lf 1564735)) (node (lf 53332555800657) (lf 1130534359360454692) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178821) (lf 7969885249331675054128) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740061028098951421958) (lf 954846693215076376) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 26940786647049) (lf 774711501998358568) (lf 26940786647049) (lf 26940786647049)) (node (lf 118760544960648) (lf 1035940071595622476) (lf 118760544960648) (lf 118760544960648)) (node (lf 1957999) (lf 7231799293808627335180) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 1117004867103031372) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 8412526040109193527340) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 9150612004428334268512) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 7969876227838769135638) (lf 7986667575) (lf 7986667575))) (node (node (lf 119307817394327) (lf 810731501850624024) (lf 119307817394327) (lf 119307817394327)) (node (lf 1107989974220161174) (lf 954862083089530932) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136904298930329) (lf 137998105182220) (lf 136904298930329) (lf 136904298930329)) (node (lf 3277079) (lf 7453367399271520305184) (lf 3277079) (lf 3277079))) (node (node (lf 6644097059) (lf 9150341751067296202780) (lf 6644097059) (lf 6644097059)) (node (lf 1441185969645944864) (lf 100062672404534) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 7181492323) (lf 138000118448170) (lf 7181492323) (lf 7181492323)) (node (lf 3260753) (lf 999903577189777470) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 1071965570347958342) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 9150395794262824747036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042086981) (lf 954865381624414266) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400238163494748198) (lf 1071961172771455038) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 81000833945388945089052676) (lf 92368305733672) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 9150404808059149271080) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 123159530176596) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011731837104) (lf 7969759128750899150860) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14295670931) (lf 1117019160754192486) (lf 14295670931) (lf 14295670931)) (node (lf 132503030849705) (lf 8265096202707324796972) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232641372183) (lf 131956831289446) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711434936395464764) (lf 6272631660065350516762) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 837755303000948874) (lf 954846689926742040) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 991257) (lf 8412724202890844700724) (lf 991257) (lf 991257)) (node (lf 6510321693) (lf 1130507970409906202) (lf 6510321693) (lf 6510321693)) (node (lf 3260711) (lf 8191147092427720228900) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 8412526037914533249156) (lf 8265060165114212745244) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747289221) (lf 125356808634426) (lf 117111747289221) (lf 117111747289221)) (node (lf 16711999657) (lf 138003608223824) (lf 16711999657) (lf 16711999657))) (node (node (lf 253969) (lf 1026919680415924276) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 116559507521576) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 123159664394326) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 8191048005539336503318) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 9150287705672744402968) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 123156845821996) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 1130485978969063432) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 8781505947684724785178) (lf 3195139) (lf 3195139))) (node (node (lf 2214846487) (lf 1116976278525394968) (lf 2214846487) (lf 2214846487)) (node (lf 1126004372998013082) (lf 136351522422836) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12913148743045081579550) (lf 137999447359520) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3506485) (lf 8781505956480817807402) (lf 3506485) (lf 3506485)))) (node (node (node (lf 188423) (lf 3375485) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 125354795368476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044291) (lf 9150548943038434689100) (lf 127008023044291) (lf 127008023044291)) (node (lf 58830516477995) (lf 7969732104954111623176) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187857) (lf 102263641817146) (lf 1187857) (lf 1187857)) (node (lf 1062944631225090188) (lf 125355600674856) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632502292496) (lf 1117018059967332442) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958549) (lf 7453277321781414592534) (lf 958549) (lf 958549))) (node (node (lf 2214797335) (lf 6641602569237720039448) (lf 2214797335) (lf 2214797335)) (node (lf 3691307031) (lf 7822257255745224917044) (lf 3691307031) (lf 3691307031)) (node (lf 123709622509721) (lf 720652914045222924) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195149) (lf 7969741125347505913888) (lf 3195149) (lf 3195149))) (node (node (lf 123705863938193) (lf 9150666008041444212760) (lf 123705863938193) (lf 123705863938193)) (node (lf 105015844192430) (lf 8486457137089800208438) (lf 105015844192430) (lf 105015844192430)) (node (lf 12986944728738600452128) (lf 1130511269750145062) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227975) (lf 972874282441506864) (lf 3227975) (lf 3227975)))) (node (node (node (lf 92919001391241) (lf 1116976279800709144) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824421) (lf 7527082322370501181480) (lf 97318121824421) (lf 97318121824421)) (node (lf 58829979639883) (lf 13691076684) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503521126143666798638) (lf 7969669056758351577100) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 11879587985) (lf 1117009265149542484) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 9150395803058917769260) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1117015860944126048) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 7969885235038023893014) (lf 16577781975) (lf 16577781975))) (node (node (lf 119307817394313) (lf 8855247886883911794712) (lf 119307817394313) (lf 119307817394313)) (node (lf 450613) (lf 954862084163272756) (lf 450613) (lf 450613)) (node (lf 52233044189211) (lf 1130491477466808342) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244315) (lf 891800692518862880) (lf 3244315) (lf 3244315))) (node (node (lf 11476967587) (lf 6862963500321660567580) (lf 11476967587) (lf 11476967587)) (node (lf 5570601027) (lf 8855446061760190873654) (lf 5570601027) (lf 5570601027)) (node (lf 15504007331) (lf 1130534359763107882) (lf 15504007331) (lf 15504007331)) (node (lf 3391829) (lf 8781650082664010203198) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 972888576092667978) (lf 1597573)) (node (lf 125905692565667) (lf 7822239228152575868956) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758931139) (lf 954865382698156090) (lf 13758931139) (lf 13758931139)) (node (lf 16577781927) (lf 1130525565414785092) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479126669) (lf 837764098019508268) (lf 112710479126669) (lf 112710479126669)) (node (lf 102815948431523) (lf 8855274917277769089064) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 9150621005030519259220) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007735) (lf 8191210129628363997196) (lf 1007735) (lf 1007735))) (node (node (lf 12147957893) (lf 1138794) (lf 12147957893) (lf 12147957893)) (node (lf 797232803100295312) (lf 116559775957036) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610110881991) (lf 16643981418) (lf 122610110881991) (lf 122610110881991)) (node (lf 2105589) (lf 7010528444612839030810) (lf 2105589) (lf 2105589))) (node (node (lf 10478164998020239958042) (lf 954846691000483864) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 34638710399003) (lf 9150593965840568942644) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101305045) (lf 137999044706330) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 972867685371740196) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 56628540153895) (lf 8265096193911231774748) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687883331) (lf 1080966172667363386) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175112361) (lf 1071978764957499486) (lf 16175112361) (lf 16175112361))) (node (node (lf 647199) (lf 1116991672963498036) (lf 647199) (lf 647199)) (node (lf 11068316686594672508940) (lf 9150548923247225389096) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6375989319) (lf 9150621006130030886998) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 7010483406417541988374) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279848181766) (lf 6715371531134182948888) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388643) (lf 126455380754476) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 1130494775062216712) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260675) (lf 7453376403172240179226) (lf 3260675) (lf 3260675))) (node (node (lf 6375596059) (lf 9150593950447406153752) (lf 6375596059) (lf 6375596059)) (node (lf 4094124077) (lf 8486340043499488362550) (lf 4094124077) (lf 4094124077)) (node (lf 15034212558) (lf 1130496975964553252) (lf 15034212558) (lf 15034212558)) (node (lf 3359035) (lf 8781541985277836836906) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1237127) (lf 3473789) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 10469851164) (lf 1384489) (lf 1384489)) (node (lf 13356277897) (lf 112157300310092) (lf 13356277897) (lf 13356277897)) (node (lf 13355992207350703931434) (lf 8781505937789120135176) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 5435957261) (lf 102263910383674) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 9150666016837537234984) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 1117019159478976602) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 8781442895090918227990) (lf 2007253) (lf 2007253))) (node (node (lf 5972893719) (lf 8264916047727113371672) (lf 5972893719) (lf 5972893719)) (node (lf 105015642841255) (lf 7822338320538517733428) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 1130493675819008012) (lf 15101272277) (lf 15101272277)) (node (lf 3211535) (lf 7969786161343779700768) (lf 3211535) (lf 3211535))) (node (node (lf 123156108116120) (lf 6641584557038233780252) (lf 123156108116120) (lf 123156108116120)) (node (lf 105015844192430) (lf 963870381855916086) (lf 105015844192430) (lf 105015844192430)) (node (lf 1153045214564942040) (lf 1130522264866586662) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195211) (lf 8781650074967428808752) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106507) (lf 918820095219302428) (lf 106507) (lf 106507)) (node (lf 11879653543) (lf 8264952085320225423400) (lf 11879653543) (lf 11879653543)) (node (lf 99740291233317385855918090) (lf 8855401042256591503444) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131957436039342) (lf 7453178237092054122508) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1237139) (lf 14362402902) (lf 1237139) (lf 1237139)) (node (lf 12819226791) (lf 7527109346167288709164) (lf 12819226791) (lf 12819226791)) (node (lf 12544308438262509879364) (lf 136354475212896) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039929) (lf 972859988790345750) (lf 2039929) (lf 2039929))) (node (node (lf 50029859676187) (lf 7896026202248525037592) (lf 50029859676187) (lf 50029859676187)) (node (lf 450601) (lf 8265105214304626065460) (lf 450601) (lf 450601)) (node (lf 52232909840411) (lf 1130500273559961622) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391773) (lf 7969903254934091546656) (lf 3391773) (lf 3391773))) (node (node (lf 12013854883) (lf 8412490002516081475612) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 9150611981338590085174) (lf 13356277955) (lf 13356277955)) (node (lf 1603345245797105700) (lf 1130514568956166192) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3359063) (lf 7969903274725300846660) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 8781623064364780814404) (lf 548869)) (node (lf 1351717) (lf 6862999529118679597084) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 12214681654) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1130534360165761072) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 810740301231980584) (lf 1269899) (lf 1269899)) (node (lf 11879653513) (lf 98967321215016) (lf 11879653513) (lf 11879653513)) (node (lf 113263389532298) (lf 1035944469373599828) (lf 113263389532298) (lf 113263389532298)) (node (lf 202317723713616) (lf 720652911562194956) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14161207443) (lf 1106010) (lf 14161207443) (lf 14161207443)) (node (lf 3288703017) (lf 837764095804915756) (lf 3288703017) (lf 3288703017)) (node (lf 1761367) (lf 9150666049822886068324) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284696) (lf 8781650060673777647638) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85231410240267290920763402) (lf 9150422813661565763608) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 434217) (lf 117659824472116) (lf 434217) (lf 434217)) (node (lf 1810525) (lf 1130525562327777302) (lf 1810525) (lf 1810525)) (node (lf 3277089) (lf 8781623044573571514400) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335435) (lf 3359083) (lf 999917870841004112) (lf 1335435)) (node (lf 125906229469349) (lf 7822257242551085383708) (lf 125906229469349) (lf 125906229469349)) (node (lf 14295867589) (lf 1035930175722438714) (lf 14295867589) (lf 14295867589)) (node (lf 16711999717) (lf 1130525565549002822) (lf 16711999717) (lf 16711999717))) (node (node (lf 6346382602072256233604) (lf 819754097556504628) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 837764100167843978) (lf 112161460944936) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062970472097464460) (lf 131955623329876) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1007699) (lf 972854491232206860) (lf 1007699) (lf 1007699))) (node (node (lf 14295670941) (lf 6641530511643681980440) (lf 14295670941) (lf 14295670941)) (node (lf 1080961228892078224) (lf 1008900880974168108) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609976533143) (lf 138000118751274) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153058959936815324) (lf 8781415875692177211418) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 88521223397517) (lf 8486466127796380549144) (lf 88521223397517) (lf 88521223397517)) (node (lf 94905178124558541550665770) (lf 8855473082258443518004) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832738461) (lf 1130494776672829472) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 8191210143922015158310) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1155205) (lf 3408249) (lf 1155205) (lf 1155205)) (node (lf 100616656707747) (lf 85769021243420) (lf 100616656707747) (lf 100616656707747)) (node (lf 98531217821735768159698950) (lf 136351925076026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712081577) (lf 7969624018563054534664) (lf 16712081577) (lf 16712081577))) (node (node (lf 1695889) (lf 918834388870463542) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 11275026472) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 131955757547606) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 8781370837496880168982) (lf 2056371) (lf 2056371))) (node (node (lf 819738705199775878) (lf 8264898033328603856920) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3557187621) (lf 136350985551916) (lf 3557187621) (lf 3557187621)) (node (lf 66526426865689) (lf 1130514566271811592) (lf 66526426865689) (lf 66526426865689)) (node (lf 3383707) (lf 909811792493494298) (lf 3383707) (lf 3383707))) (node (node (lf 2214830105) (lf 1035911484293300248) (lf 2214830105) (lf 2214830105)) (node (lf 4094074925) (lf 7896125297933001785398) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018385) (lf 1130514568150859812) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408193) (lf 8781505959779352690736) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9739988966106397196292) (lf 756688309610414104) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26940786663433) (lf 6862963506918730334248) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564237449) (lf 123158993305676) (lf 14564237449) (lf 14564237449)) (node (lf 15906676909) (lf 8781623031379431981064) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436088337) (lf 1008918476045942860) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 7896017206044386557996) (lf 7449468971) (lf 7449468971)) (node (lf 6107586579) (lf 1117024657037197402) (lf 6107586579) (lf 6107586579)) (node (lf 8121147447) (lf 7305793441184017317910) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893321) (lf 7527082313574408159256) (lf 10268893321) (lf 10268893321)) (node (lf 135802505322647) (lf 9150503893848021368884) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762026649) (lf 1130507969470382092) (lf 136903762026649) (lf 136903762026649)) (node (lf 3162391) (lf 7969849211738563002400) (lf 3162391) (lf 3162391))) (node (node (lf 2885984291) (lf 756690505345335324) (lf 2885984291) (lf 2885984291)) (node (lf 4228259873) (lf 117659958689846) (lf 4228259873) (lf 4228259873)) (node (lf 1859683) (lf 1130511270018580522) (lf 1859683) (lf 1859683)) (node (lf 3178833) (lf 8781541996272953114686) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 8781560015069509140550) (lf 286739)) (node (lf 55528894308389) (lf 8264952078723155656732) (lf 55528894308389) (lf 55528894308389)) (node (lf 8338874188302428700867) (lf 9150503897146556252218) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65428391780391) (lf 138001460625470) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 24740152582149) (lf 1008898684836642856) (lf 24740152582149) (lf 24740152582149)) (node (lf 58826892337187) (lf 8412535045109425029160) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535388921925) (lf 8486511196778003169364) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194289) (lf 7969732107153134878732) (lf 16175194289) (lf 16175194289))) (node (node (lf 14295441555) (lf 1117018061242564708) (lf 14295441555) (lf 14295441555)) (node (lf 91882494582086001678942224) (lf 9150503889449974857772) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641470535) (lf 1117019159479009382) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007675) (lf 720660608143589402) (lf 1007675) (lf 1007675))) (node (node (lf 102814874558611) (lf 9150503878454858579992) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120606745) (lf 1080962874132348980) (lf 8120606745) (lf 8120606745)) (node (lf 6241869853) (lf 1130494776270176282) (lf 6241869853) (lf 6241869853)) (node (lf 3162407) (lf 7453277329477995986980) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3162479) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 9150422815860589019164) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295801989) (lf 12482986042) (lf 14295801989) (lf 14295801989)) (node (lf 1974503) (lf 1130525565817438282) (lf 1974503) (lf 1974503))) (node (node (lf 7527046286980775231620) (lf 963869285632622644) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 33538393350187) (lf 8412670153098246389800) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465227) (lf 8412724221582542372950) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 7010456384819777716246) (lf 679987) (lf 679987))) (node (node (lf 954862087250788484) (lf 702645110793535512) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 3959873587) (lf 11543461932) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 138002266234954) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303889133792) (lf 7453340374375221149722) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 14832378013) (lf 1026904284635807768) (lf 14832378013) (lf 14832378013)) (node (lf 105015911211163) (lf 12080463924) (lf 105015911211163) (lf 105015911211163)) (node (lf 105784551419033653416149022) (lf 1130507970812559392) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309873) (lf 7305703380186586021930) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1613957) (lf 3506553) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 9150593952646429409308) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503843527) (lf 9150539935839179931724) (lf 15503843527) (lf 15503843527)) (node (lf 61030076801099) (lf 7969687068957837836296) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695879) (lf 12214919222) (lf 1695879) (lf 1695879)) (node (lf 792728653582860428) (lf 9150593959243499175976) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1071978770998051014) (lf 123152416637018) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224480056518695862450) (lf 7010555464011580047382) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963870385950048390) (lf 8855193843688383250456) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1499191) (lf 819754095341912116) (lf 1499191) (lf 1499191)) (node (lf 119311441764505) (lf 1130534357481406472) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260681) (lf 1071941381092147226) (lf 3260681) (lf 3260681))) (node (node (lf 87046200935750735069642768) (lf 1080947480969691160) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4228341815) (lf 112162400469046) (lf 4228341815) (lf 4228341815)) (node (lf 53332287299617) (lf 1130496976098770982) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195205) (lf 8191246178216592326704) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92919001325701) (lf 1008889888743620632) (lf 92919001325701) (lf 92919001325701)) (node (lf 2751766537) (lf 9150359772062875484200) (lf 2751766537) (lf 2751766537)) (node (lf 1663051) (lf 9150621000632472748108) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 7305586270103599759372) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456909) (lf 963886877818667092) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 8486313016404165951532) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 125359358771296) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 8781532967083465801750) (lf 16712130791) (lf 16712130791))) (node (node (lf 119307280507017) (lf 8264952076524132401176) (lf 119307280507017) (lf 119307280507017)) (node (lf 1107986125593821334) (lf 8265096207105371308084) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711884953) (lf 1130525561656688652) (lf 16711884953) (lf 16711884953)) (node (lf 3293463) (lf 882793493264105504) (lf 3293463) (lf 3293463))) (node (node (lf 3422904355) (lf 92369446043676) (lf 3422904355) (lf 3422904355)) (node (lf 1597507) (lf 1116992771199811638) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 1130522265135022122) (lf 15369789635) (lf 15369789635)) (node (lf 3293521) (lf 1071961172301447230) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 8191327255104513048646) (lf 1138821)) (node (lf 95119098552483) (lf 98966515908636) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042021381) (lf 8265096210403906191418) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007335) (lf 1130534361105285182) (lf 15504007335) (lf 15504007335))) (node (node (lf 81000834017446539126980612) (lf 1116985075893731368) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 100066832859176) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12249052440094493458500) (lf 9150611997831264501844) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 974965) (lf 7305703363693911605260) (lf 974965) (lf 974965))) (node (node (lf 10537345157) (lf 15435874315) (lf 10537345157) (lf 10537345157)) (node (lf 97318390276241) (lf 8412670155297269645356) (lf 97318390276241) (lf 97318390276241)) (node (lf 65427317907479) (lf 136354877866086) (lf 65427317907479) (lf 65427317907479)) (node (lf 2105595) (lf 6493992588950267789338) (lf 2105595) (lf 2105595))) (node (node (lf 102264984453258) (lf 8265096191712208519192) (lf 102264984453258) (lf 102264984453258)) (node (lf 8120508441) (lf 8486511179185817124916) (lf 8120508441) (lf 8120508441)) (node (lf 6241820749) (lf 1130511268944838682) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 7969849213937586257956) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 9150503880653881835548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 1035930175990972474) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892521) (lf 138004682096720) (lf 1892521) (lf 1892521))) (node (node (lf 385041) (lf 1035926879670681652) (lf 385041) (lf 385041)) (node (lf 33538393350181) (lf 8265105207707556298792) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302214727) (lf 9150611998930776129622) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 8781343815899115896854) (lf 2007251) (lf 2007251))) (node (node (lf 47832447000599) (lf 85772107743256) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170915) (lf 9150611975841031946284) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 1130488177992351752) (lf 53332287348821) (lf 53332287348821)) (node (lf 3219847) (lf 7305793443383040573466) (lf 3219847) (lf 3219847))) (node (node (lf 4228128799) (lf 10201284632) (lf 4228128799) (lf 4228128799)) (node (lf 1126002723126591642) (lf 7527109351664846848054) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025162959) (lf 1130525562998865952) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522869) (lf 7305793452179133595690) (lf 3522869) (lf 3522869)))) (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (node (lf 8486322021408760414342) (lf 126454307012636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466157489704943750) (lf 117661435084876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13355992209000575549514) (lf 7969741112153366380552) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1140957193) (lf 102263910252602) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693858444) (lf 126455112319016) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716465226540220432) (lf 15301640282) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 958517) (lf 792716003158392854) (lf 958517) (lf 958517))) (node (node (lf 48930482233367) (lf 6862963498122637312024) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638307680295) (lf 837768492777685044) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885015) (lf 720652914447876108) (lf 16711885015) (lf 16711885015)) (node (lf 3244301) (lf 7231916398394055458848) (lf 3244301) (lf 3244301))) (node (node (lf 123705863905425) (lf 131951596797976) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819316918) (lf 954863183674900534) (lf 12819316918) (lf 12819316918)) (node (lf 12986944727638820388896) (lf 1130512369261789222) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260743) (lf 1071953475720052784) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10268844169) (lf 10201653272) (lf 10268844169) (lf 10268844169)) (node (lf 92919941079177) (lf 7822230227550390878248) (lf 92919941079177) (lf 92919941079177)) (node (lf 58829979607107) (lf 136353133035596) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503521126143398363182) (lf 6051225687487578062860) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 792721505079361672) (lf 14228185172) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11745452199) (lf 98967589650476) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369477) (lf 15033253984) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781943) (lf 8781541974282720559126) (lf 16577781943) (lf 16577781943))) (node (node (lf 972865490711134344) (lf 9150395792063801491480) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 3691421737) (lf 9150539922645040398388) (lf 3691421737) (lf 3691421737)) (node (lf 51133398212635) (lf 1130493676490096662) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277083) (lf 7969885240535582031904) (lf 3277083) (lf 3277083))) (node (node (lf 12013838499) (lf 7527046286976412385308) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 9150593966940080570422) (lf 5033746499) (lf 5033746499)) (node (lf 1035953273856082082) (lf 1130507971886301232) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424597) (lf 891820483728162884) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3506533) (lf 999910174259544138) (lf 1138823)) (node (lf 125906229436579) (lf 819740900128636956) (lf 125906229436579) (lf 125906229436579)) (node (lf 14295802051) (lf 9150539925943575281722) (lf 14295802051) (lf 14295802051)) (node (lf 15503777959) (lf 1130534361507938372) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552868493) (lf 94567328989228) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082649251) (lf 102265856147496) (lf 102816082649251) (lf 102816082649251)) (node (lf 121509793849485) (lf 126458065109076) (lf 121509793849485) (lf 121509793849485)) (node (lf 974947) (lf 8781505939988143390732) (lf 974947) (lf 974947))) (node (node (lf 14295441541) (lf 16644104312) (lf 14295441541) (lf 14295441541)) (node (lf 1080961229026328744) (lf 8265105209906579554348) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122610110881943) (lf 136355548954736) (lf 122610110881943) (lf 122610110881943)) (node (lf 2105581) (lf 7305676349792728727578) (lf 2105581) (lf 2105581))) (node (node (lf 85837127663781805736280076) (lf 9150539907251877609496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064422427) (lf 123157382692916) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101305037) (lf 1130522264061280282) (lf 15101305037) (lf 15101305037)) (node (lf 3244331) (lf 8191327236412815376420) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 8412670146501176623132) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027664488512300269574) (lf 1116994970223198266) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2040037) (lf 1130534363252768862) (lf 2040037) (lf 2040037))) (node (node (lf 647215) (lf 12080021511) (lf 647215) (lf 647215)) (node (lf 11068316684945203691532) (lf 117659019165736) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7449731143) (lf 126458199326806) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 7305631311597431685142) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279781031942) (lf 7527028270378879615000) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 1116987273641803820) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348761) (lf 1130496974085505032) (lf 53332287348761) (lf 53332287348761)) (node (lf 3318163) (lf 891797393983979546) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 123155503644696) (lf 4228112407) (lf 4228112407)) (node (lf 4094124061) (lf 837769593363054646) (lf 4094124061) (lf 4094124061)) (node (lf 123160269340878) (lf 792723702625468452) (lf 123160269340878) (lf 123160269340878)) (node (lf 3506491) (lf 972870983906623530) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1368199) (lf 3506557) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 131951865233436) (lf 26940786663461) (lf 26940786663461)) (node (lf 1777863) (lf 1117004865827717196) (lf 1777863) (lf 1777863)) (node (lf 16175177957) (lf 7453367386077380771848) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731785) (lf 1116994971498381370) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 131952670539816) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 15435874394) (lf 5839167571) (lf 5839167571)) (node (lf 2007221) (lf 855766397941694486) (lf 2007221) (lf 2007221))) (node (node (lf 2214797321) (lf 8412490000317058220056) (lf 2214797321) (lf 2214797321)) (node (lf 105015642841239) (lf 7896125296833490157620) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930389) (lf 1130494775330652172) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244303) (lf 8191147090228696973344) (lf 3244303) (lf 3244303))) (node (node (lf 123156108116112) (lf 6715371533333206204444) (lf 123156108116112) (lf 123156108116112)) (node (lf 516157) (lf 8265105215404137693238) (lf 516157) (lf 516157)) (node (lf 1013431976714764448) (lf 1130525563401519142) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244363) (lf 7969876249829001691198) (lf 3244363) (lf 3244363)))) (node (node (node (lf 221195) (lf 1116978478823964700) (lf 221195) (lf 221195)) (node (lf 11342766217) (lf 8486313014205142695976) (lf 11342766217) (lf 11342766217)) (node (lf 99740291233317385788735498) (lf 9150548947436481200212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317645164718) (lf 693631313797922828) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1269907) (lf 123154631229530) (lf 1269907) (lf 1269907)) (node (lf 16040452263) (lf 7822257251347178405932) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262711230532) (lf 9150621013826612281444) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1693419988264583256) (lf 999881586957221910) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50029725442067) (lf 8412535036313332006936) (lf 50029725442067) (lf 50029725442067)) (node (lf 450585) (lf 8412679166894570913844) (lf 450585) (lf 450585)) (node (lf 50033349713947) (lf 1130507970141470742) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440925) (lf 8781559994178788212768) (lf 3440925) (lf 3440925))) (node (node (lf 15235080355) (lf 8486276978811053899804) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 125356540198966) (lf 13624713411) (lf 13624713411)) (node (lf 13134604253569890156580) (lf 138000521101360) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359067) (lf 972885277557784644) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155659) (lf 3539291) (lf 909835981749305414) (lf 155659)) (node (lf 55528357404707) (lf 7527082315773431414812) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235342531) (lf 131953610063926) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365639) (lf 1130511271360757822) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1400971) (lf 918826692289069096) (lf 1400971) (lf 1400971)) (node (lf 792726454291169416) (lf 7822239234749645635624) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 112163810721930) (lf 1117009263874228308) (lf 112163810721930) (lf 112163810721930)) (node (lf 202317723713584) (lf 7969714092754625363980) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14161240211) (lf 1138778) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672361) (lf 9150422824656682041388) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721031) (lf 131956697071716) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056315) (lf 6493974574551758274586) (lf 2056315) (lf 2056315))) (node (node (lf 85232590831888008332066826) (lf 102264782405656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 434201) (lf 1008905279020679220) (lf 434201) (lf 434201)) (node (lf 6510321755) (lf 1130534358420930582) (lf 6510321755) (lf 6510321755)) (node (lf 3178789) (lf 7969741127546529169444) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3391851) (lf 1071975465952673872) (lf 1597579)) (node (lf 99517413499013) (lf 837755298638151708) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369609413) (lf 102261695660090) (lf 15369609413) (lf 15369609413)) (node (lf 1892581) (lf 1130534361642156102) (lf 1892581) (lf 1892581))) (node (node (lf 7526974222789667537028) (lf 837768496066019380) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 837765199679471754) (lf 7896161319033439420456) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854107422429315212) (lf 136353669906516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007667) (lf 1071933684510752780) (lf 1007667) (lf 1007667))) (node (node (lf 14295670917) (lf 6715317487938654404632) (lf 14295670917) (lf 14295670917)) (node (lf 1466419) (lf 1026915279752085548) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 138000521404464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249018097) (lf 7305703371390492999706) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361549) (lf 9150548914451132366872) (lf 10537361549) (lf 10537361549)) (node (lf 94905178124558541550665754) (lf 9150620987438333214772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008927826794610844) (lf 1130496975696117792) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3522861) (lf 8781505954281794551846) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 100617059377319) (lf 1116978477548650524) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430036163) (lf 954875277229064268) (lf 14430036163) (lf 14430036163)) (node (lf 1974441) (lf 5903633718300100444168) (lf 1974441) (lf 1974441))) (node (node (lf 1433739) (lf 100064886997046) (lf 1433739) (lf 1433739)) (node (lf 130303739125925) (lf 8412724196293774934056) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972615) (lf 136353804124246) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 7969732112650693017622) (lf 1859795) (lf 1859795))) (node (node (lf 963853893275631750) (lf 8412471985918548705304) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11363716799950764785700) (lf 7822239241346715402292) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 66526963769369) (lf 137997836746760) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178761) (lf 7969903251635556663322) (lf 3178761) (lf 3178761))) (node (node (lf 53328528777241) (lf 8855473066865280729112) (lf 53328528777241) (lf 53328528777241)) (node (lf 4094074909) (lf 918834385582129206) (lf 4094074909) (lf 4094074909)) (node (lf 53332690018337) (lf 137999715794980) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522881) (lf 7969876242132420296752) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740061023700435124228) (lf 810731505138958360) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2751782921) (lf 774711500924616744) (lf 2751782921) (lf 2751782921)) (node (lf 1613961) (lf 9150611993433217990732) (lf 1613961) (lf 1613961)) (node (lf 15906480301) (lf 5903633720499123699724) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436219409) (lf 1026932874555457612) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 810742496966901804) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 16107044954) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 7453367393773962166294) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877015) (lf 7822230218754297856024) (lf 14563877015) (lf 14563877015)) (node (lf 855784546461073558) (lf 112162266251316) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711950553) (lf 1130512367516958732) (lf 16711950553) (lf 16711950553)) (node (lf 3211543) (lf 8191210140623480274976) (lf 3211543) (lf 3211543))) (node (node (lf 2886000675) (lf 8264898035527627112476) (lf 2886000675) (lf 2886000675)) (node (lf 499761) (lf 1008906378532306998) (lf 499761) (lf 499761)) (node (lf 6913040483) (lf 1130512369530224682) (lf 6913040483) (lf 6913040483)) (node (lf 3211601) (lf 8781560010671462629438) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3408225) (lf 972886377069412422) (lf 548883)) (node (lf 55528894341157) (lf 8486313007608072929308) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 112162668904506) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1130522266477199422) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 42334217805837) (lf 1026913083346157608) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 819747498272145448) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 8855446078252865290324) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177905) (lf 7305676342096147333132) (lf 16175177905) (lf 16175177905))) (node (node (lf 12147990675) (lf 15301927012) (lf 12147990675) (lf 12147990675)) (node (lf 97318524526761) (lf 112161729380396) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232641470487) (lf 15435907174) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056379) (lf 8191075029336124031002) (lf 2056379) (lf 2056379))) (node (node (lf 85772310036618) (lf 112160387203096) (lf 85772310036618) (lf 85772310036618)) (node (lf 335897) (lf 1116991671688183860) (lf 335897) (lf 335897)) (node (lf 6510321749) (lf 1130496975293464602) (lf 6510321749) (lf 6510321749)) (node (lf 3211559) (lf 792723699739787300) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3244399) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 102265050841116) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15369543813) (lf 123157785346106) (lf 15369543813) (lf 15369543813)) (node (lf 16175128745) (lf 1130534361910591562) (lf 16175128745) (lf 16175128745))) (node (node (lf 139275) (lf 98965375369268) (lf 139275) (lf 139275)) (node (lf 26941055131661) (lf 954855487093506088) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 8855446079352376918102) (lf 5436465223) (lf 5436465223)) (node (lf 111830139851395718072385586) (lf 693636811356061718) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954862087519223940) (lf 8264843990133075312664) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 92484965266054652776169490) (lf 8412724198492798189612) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9076798002144061472918) (lf 138003608412254) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162371) (lf 7969849208440028119066) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489084556) (lf 83569997987864) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1126004372998078634) (lf 9150666023434607001652) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12913153249393756454942) (lf 1130512368859136032) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277107) (lf 7969786166841337839658) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 123155772080156) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503909063) (lf 116561923440716) (lf 15503909063) (lf 15503909063)) (node (lf 61030076801067) (lf 7010483398720960593928) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1695919) (lf 12214951990) (lf 1695919) (lf 1695919)) (node (lf 1062946280693907620) (lf 123156577386536) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 1117015860944044122) (lf 62128917192781) (lf 62128917192781)) (node (lf 991349) (lf 7231916392896497319958) (lf 991349) (lf 991349))) (node (node (lf 1253401) (lf 9150341748868272947224) (lf 1253401) (lf 1253401)) (node (lf 4228309031) (lf 9150404814656219037748) (lf 4228309031) (lf 4228309031)) (node (lf 15101272279) (lf 1130485979237498892) (lf 15101272279) (lf 15101272279)) (node (lf 3293449) (lf 8191327230915257237530) (lf 3293449) (lf 3293449))) (node (node (lf 88521223381137) (lf 1116976278525526040) (lf 88521223381137) (lf 88521223381137)) (node (lf 11732412989545260630046) (lf 7896161326730020814902) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12986944728738600517712) (lf 1130500274633703462) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162439) (lf 8781541988576371720240) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10268778629) (lf 1026904287253135384) (lf 10268778629) (lf 10268778629)) (node (lf 3288670217) (lf 94569274638376) (lf 3288670217) (lf 3288670217)) (node (lf 50032947060803) (lf 126457528238156) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076833871) (lf 7453160222693544607756) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10805715081) (lf 1008922874092453972) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 810742498040643628) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 9150621011627589025888) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 7453376400973216923670) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805780617) (lf 8486313005409049673752) (lf 10805780617) (lf 10805780617)) (node (lf 1107989974220062870) (lf 8412670159695316156468) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9150593986187843240088) (lf 1130534357749841932) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3326231) (lf 7969876233336327274528) (lf 3326231) (lf 3326231))) (node (node (lf 6644129827) (lf 6641602571436743295004) (lf 6644129827) (lf 6644129827)) (node (lf 4765294659) (lf 12214550582) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 1130525563669954602) (lf 15369789603) (lf 15369789603)) (node (lf 3342673) (lf 8191327250706466537534) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 8781623065464292442182) (lf 1204357)) (node (lf 99517145063587) (lf 6863008536317934354460) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953868503918561476612) (lf 8412670162993851039802) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911047) (lf 1130512371275055172) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017453136398098442) (lf 11275395112) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90068884532267569981440010) (lf 837761895707918376) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249052438445024641036) (lf 125358553464916) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 958563) (lf 7969786150348663422988) (lf 958563) (lf 958563))) (node (node (lf 12147990681) (lf 131948912394247) (lf 12147990681) (lf 12147990681)) (node (lf 132503030833321) (lf 954857686116761644) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151174) (lf 1117024657037197418) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056429) (lf 7969732114849716273178) (lf 2056429) (lf 2056429))) (node (node (lf 1286173) (lf 8412670144302153367576) (lf 1286173) (lf 1286173)) (node (lf 11511308763640348606488) (lf 1008905279691817012) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 6241820701) (lf 1130512368456482842) (lf 6241820701) (lf 6241820701)) (node (lf 3408169) (lf 8781505953182282924068) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113757855876) (lf 112160655638556) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670172895966150788) (lf 8855473085556978401338) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081637) (lf 1130525566756962392) (lf 16712081637) (lf 16712081637))) (node (node (lf 647185) (lf 1116991671687872519) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 8412679160297501147176) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 125358687682646) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 6272613643467817746454) (lf 2007219) (lf 2007219))) (node (node (lf 84022336846697872777953286) (lf 6346436649659320827928) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 125355869110316) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882133) (lf 1130491476527284232) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227907) (lf 882790194729222170) (lf 3227907) (lf 3227907))) (node (node (lf 2080595991) (lf 8412724187497681911832) (lf 2080595991) (lf 2080595991)) (node (lf 499771) (lf 7896044233139708969014) (lf 499771) (lf 499771)) (node (lf 123160269340878) (lf 1130534359092019232) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211577) (lf 891806190077001770) (lf 3211577) (lf 3211577)))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 8486322024707362447494) (lf 1080949679992946716) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14564253893) (lf 1008918473160212556) (lf 14564253893) (lf 14564253893)) (node (lf 13355992209000575549482) (lf 7969786148149640167432) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 2214731789) (lf 1035930177937129530) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 1116985074618548264) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298487312) (lf 126450951569498) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2040053) (lf 7969786155846221561878) (lf 2040053) (lf 2040053))) (node (node (lf 1677910025) (lf 7822194189957278826520) (lf 1677910025) (lf 1677910025)) (node (lf 34638307581975) (lf 837768493851426868) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384921) (lf 1130491476795719692) (lf 14564384921) (lf 14564384921)) (node (lf 3326221) (lf 7305703374689027883040) (lf 3326221) (lf 3326221))) (node (node (lf 88521156264080) (lf 136349643374616) (lf 88521156264080) (lf 88521156264080)) (node (lf 12819316910) (lf 9150539923744552026166) (lf 12819316910) (lf 12819316910)) (node (lf 123710025179297) (lf 1130514568285077542) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293511) (lf 8191327243009885143088) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11342651529) (lf 10201686040) (lf 11342651529) (lf 11342651529)) (node (lf 11342766245) (lf 7896017203845363302440) (lf 11342766245) (lf 11342766245)) (node (lf 99739700883462732043010058) (lf 8265105231896812109908) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436235982) (lf 6272586616372495335436) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1204243) (lf 1008923973604081750) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 8412535047308448284716) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632900) (lf 9150666047623862812768) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577650871) (lf 909809593470238742) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 98966247473176) (lf 1269787) (lf 1269787)) (node (lf 3691421721) (lf 116560312827956) (lf 3691421721) (lf 3691421721)) (node (lf 52232909905995) (lf 1130494776001740822) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326235) (lf 8781541979780278698016) (lf 3326235) (lf 3326235))) (node (node (lf 15235063971) (lf 7822194192156302082076) (lf 15235063971) (lf 15235063971)) (node (lf 5570617411) (lf 123157516910646) (lf 5570617411) (lf 5570617411)) (node (lf 1876069) (lf 1130511270421233712) (lf 1876069) (lf 1876069)) (node (lf 3473749) (lf 7969885260326791331908) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335431) (lf 3539301) (lf 1071967769371213898) (lf 1335431)) (node (lf 99517413531813) (lf 9150404801462079504412) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369543875) (lf 116560715481146) (lf 15369543875) (lf 15369543875)) (node (lf 131407143297191) (lf 1130514570432561222) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479093893) (lf 1116987274916986924) (lf 112710479093893) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 7822338313941447966760) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062970472097464516) (lf 1117009263874359380) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974931) (lf 891789697402585100) (lf 974931) (lf 974931))) (node (node (lf 14295670937) (lf 16644137080) (lf 14295670937) (lf 14295670937)) (node (lf 8855234388183685070992) (lf 8412679162496524402732) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441649815) (lf 137998776573974) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105565) (lf 765696604417376282) (lf 2105565) (lf 2105565))) (node (node (lf 10478164998020038606860) (lf 116558433779736) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 34638576115739) (lf 1026919678201331764) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101304989) (lf 1130525562596212762) (lf 15101304989) (lf 15101304989)) (node (lf 3260715) (lf 8781623046772594769956) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3473779) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 8486457122796149047324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736546106338197510) (lf 12483117114) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16711983273) (lf 7231754255613330292744) (lf 16711983273) (lf 16711983273))) (node (node (lf 81605370723245044590002182) (lf 12080701492) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068316686594672459788) (lf 1008898681950912552) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7449862223) (lf 1117010363385987158) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 720658409120333846) (lf 2023603) (lf 2023603))) (node (node (lf 100615582834835) (lf 7822176175558769311768) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824099) (lf 11543593004) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882073) (lf 1130500272620437512) (lf 66526426882073) (lf 66526426882073)) (node (lf 3350935) (lf 7969885237237047148570) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 8486529178191163850776) (lf 6375596055) (lf 6375596055)) (node (lf 499765) (lf 9150422830154240180278) (lf 499765) (lf 499765)) (node (lf 14967029966) (lf 1130500274499485732) (lf 14967029966) (lf 14967029966)) (node (lf 3522875) (lf 855780691592855600) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (node (lf 2751782949) (lf 136349911810076) (lf 2751782949) (lf 2751782949)) (node (lf 14564253833) (lf 13690945612) (lf 14564253833) (lf 14564253833)) (node (lf 16175177933) (lf 882780299124572168) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473609) (lf 12483354682) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 136350717116456) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 131948912394330) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 7969849206241004863510) (lf 2023543) (lf 2023543))) (node (node (lf 5972959257) (lf 774702705905336344) (lf 5972959257) (lf 5972959257)) (node (lf 100617327796375) (lf 918833286070501428) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622493337) (lf 1130496974353940492) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260687) (lf 8781442900588476366880) (lf 3260687) (lf 3260687))) (node (node (lf 123156108083344) (lf 6862945485923151052828) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228358193) (lf 8486466144289054965814) (lf 4228358193) (lf 4228358193)) (node (lf 1153045214564941984) (lf 1130534359494672422) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3342667) (lf 8781532989073698357310) (lf 3342667) (lf 3342667)))) (node (node (node (lf 352267) (lf 10470088732) (lf 352267) (lf 352267)) (node (lf 97318121808009) (lf 810740299017388072) (lf 97318121808009) (lf 97318121808009)) (node (lf 113813212455107) (lf 117661971955796) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407076245678) (lf 8781343810401557757964) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1466515) (lf 9329000538) (lf 1466515) (lf 1466515)) (node (lf 16040583343) (lf 837764094731173932) (lf 16040583343) (lf 16040583343)) (node (lf 14295916741) (lf 126459138850916) (lf 14295916741) (lf 14295916741)) (node (lf 17249018103) (lf 1071939182068891670) (lf 17249018103) (lf 17249018103))) (node (node (lf 50031738724379) (lf 819738702179123224) (lf 50031738724379) (lf 50031738724379)) (node (lf 991287) (lf 8486466143189543338036) (lf 991287) (lf 991287)) (node (lf 104576584825608357357961290) (lf 1130512368188047382) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490077) (lf 972865486348484640) (lf 3490077) (lf 3490077))) (node (node (lf 12013887651) (lf 9150359765465805717532) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 1035927976967716918) (lf 14161584323) (lf 14161584323)) (node (lf 1603345245796859940) (lf 1130522265537675312) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3391835) (lf 999906875724660804) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p36068 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x433487291411bc2079c8a18dfd01ca36a40b4912b1c02452c11f87950e7a1f5c2308df9087e110c1f785071bee11946ff514b8c1e11846fc512b80b60ba489587d70e7a1e5489b834d114544ae89880552256131c2618df91bf6183c8a4c3f5087d451e1fa8444a28734fc89ec0e11bf944e61fa851308894336858808321fe373c450913d2282378487380cf2286433489c514383ce0ba402a825b225e36448a1823f0c1e37e48418dfb0ca244cc70091458af6338a8a1d12f1b2244c417480550f221e5439c873d0eba1f5c05f81bb1c0244ac6fe5141810644c46e782e900aa096c38782f705460b141ed82a7069a0784143823d0f2a1cf423384610fae37dc6fc83ef227f183c21f513d8e1e01f403f8d911bc242d417b913b80520a9a89ccd7b22620ba402a825b017e1d7439c879106a644de02a870f047a433c0f08de105ee0a9a866c083219a443489ad1011b5142c638790b107a943360d881b31b2243346bd51338a4a16fa858d0ff114242c46fe5131897212f4896cdfb210637e2858cdcf21ea43846f081e705d2096c02a834d047a1e4439c875d1ac201ec06d84b3017e42c48978d91037644b4700512f810a4332896c07b09661e5439e87d70f1e1cd43ed912b0986131c6fd8df90ca2123c1fa8478a25712cc02a85bf0a0a14946fc860f088544a68418e24a24f365c8418d98a24b03e488c512380c6000409b5119a23202fa890c8410ed1447e3b4911d90821d7288dc3e91b1144663af907d026d1eb639e87aca22f09bc69a5115836e06ec6c25113800a10fa888c07d00fe363a887c0e701be351a886cd91036e35ea862c08303564312868c20d15e9432605f90c90e8d1dd641887749143434445087170e1e43b4167910b85ee0f5a884c527028d441e16d80550e1e02fc3ae873907aa1e441a6823ca20b433c881c34d07a943fe38790c6a1ef06dc09b50d1a1ee42ac8688db70e1e1b1435c816321ad43de87b90d11b6e43cc87f5101834a42b287fc1ab03ad43f60b78078a1a343dc45082c921a143ee02c8078a1f321443b850f7914243b487ac7170e1e0b4416a808705ee43a2879c70f217143a60f982a6914343846f988a121d243b470282af1ade03ac8708df321d243b470288a1055e35bc04182ab1b96011c0d580a4a0b7122c841849b1c4e387471a8057095e0fbc8778e3d098616ec2df85c10a0a416a878c84f0f9d43be2578057037602fc3ac875d0e621ce43f287d309a616ac21e50ed8e1e43ae17883d6a1bb43743b050e99b6e0fa487382f11c09439e38783d6a18f0bec1eb50ad8e1e064604281909403431c0cc80831add228e07d81448f271dac41887928ecb04dc0318765109e1d1a450cb2d0e2a1c3c35c86b307aa0f5c06180cf05e2381487283e91b6e2284591814112c6077c1c990ad168922863878b09114643346d0817f1402228428285bf1c7a16ac2bd8b331c5e0744244802b028d439638783d705f642c41ea50e390c220f2870c70f046f021c11b50df81ca38d2837c08920dd437611e90db8e7a1e5286cc1950056122406783d6a1af0f5c86ac2fb06d9209e42b8826a1a71e5405f873d0ec143461f48e04a19b1c3c866423785ee0a8a117c22f003208da867c1e7047943360818194a19702fc3d490c9909e1d62863c197033235bc862c0450149430e25d84b72183389c8418e2ea17f017417d90bd83e2094285dc05d05f607c412948398d0e1d0e3a18838a173030c1eb50b781de01e285ac70f216702140ca50b18d8a1ae41b650af8e2a1ae43598704a15b154438250ab8e1e0f52854c70f214f0bfc1eb50a58db610942d0850283fb1b6c2a5870483f707ec0fe86cca147158438250a182820db284fc17f033542762c784f8a137191418d4aeb8de2424a429c38515d51fd642987128e831fd43a0885990b21c4a84cc30b0d0d425e839802ea12b011c11850938dae1c12848c77d211f21243fa508d900a204c3de508b8fe21ff643087fc904303cc18d47fb90c21fea3d8c70f07620ecc19f82a08e8b21243d844e5805200ac2fa43f38e26214c42c87450e821ff441088190afe17e42fd869f07e600f430881e309c9422617a82a08e5f16843318431093d139626f84e5082e004c3e5884f0e5d07d60fa81f30769421e1d883b5010e07cc17b82a0a10b0164078827f00f1420e04484c1080612221dac70f0769420606285baa0ff1f5483ec8310ed541ee199834aa0f30324066802ea0ef1b442ff90758e2620644248858a0e707d40fb86cca0e302246a5906f89861222836c10109e141ae2ce84a4a0d312b426b506780560ffc200812f06921b32832c16320c703ec09550618b3a12a282fc70f187d41760798320a0b710f426990598f9e415e42787e48a5f042c10c802e8a5314bc35e8528a0ab1c5438c85e2a0a735142bd8d4aa0a308ac10e802ea09f1694392504d8b161c2c238904b8afe1c4c3fe904990c2214a823c1f9053d4116422881790ae205a821c70b0b160ae4820c7130f4a20ec42d503f8d861ad4333903d8b3a1c9281dc6cb0d7a09241b650398e16162c2388582a06f161c2c05035820e063a657d035191e14dc65750358a76150463d503389d213ac017503186121a2a817c1f905ea0962816c5870e1616ac271857e892b164424a4a9186fe0e44548502b86120ae237ec6cf0df9) (ReplayFast.packedGroup 6 0x3bc0b48078a0a7414c69a517b84c637728bcc67f0c5e19ea8bbc00300cd45d618190a9016145ce1fa8012a2db01048b6517181d2271a8b7c0fd216945b602c8079018a45ae33f862d0cf519be3378d71036235ca8b4c0e900f1459e6f490831bcd441e0f39106a2c7021c17b870f054e0784883510f83ce183c121510580aa433c120860f1bcd4396420874aa197014c05f911f027942c607380be987721843dd491786a62ffa488d0831c411e3e0f1823e8cdf06cc0db8d888527065c0c340b1a1ca1c3c88580b08517375c3078e1e816302c489788a121620b7c12d90ff0e2e1c5488889170f1e45143378dd7210643346ea84bd05260a2c33686930e691ce642887528e6b1c3c6738c43051e0604398d0cb06190a2e87f90b10526228439a828a8527039c6ec428b914243fc8418dd5097a433485882df04b61c5c38a828b061a1ea439882930d26337a145d083219a096c38b87150e1e0aac6dc82831a761a4c66f8c3b0516458c32487311a2e1d1c1c9806a8e6b1a0c6ec466f914243fc89780b10f1e451448b91112162096c48888a103ce015485882df04b61c3c39c87351142183c337866d2162096c38b87150e1e1a4c7108ce71886039c0c091068e73228430790b105be096c38b87150e1e0aac6e182830d26388488784b30d061ce41478c428e7301543878cdf1876060405f875d0e721e448825165869a433a8a2cd8d1b32183c8418d968f1f245c89790b111421c5c38a86510f1e2ca659486931a312ca63418d9a8f1f228448b80b1216243fc3c78651228a37748af8dd50c16181c69186510e2e1c3c671857d0aea459c156839d160a0b3c10f83bf16ad0a4e3ac879905260a540f281811b7202fc14180df1a751e3e45089170ca244bc88880b121621834304860f16521e3c1568ce30afa15d48b291678e0e41241d1905ea2cb34ac8af8d2ea0931abc38990491079458e3ac8799017e060414b51619c42457c719511d9ace457c6b6478f83ce015432882df04b61c3c39ac2930f361cd43c79104a20717ec871c6af21c62052594c8a1122e19448a24917a25e444405888a121620b7c12d90ff0e1e37346c780550c1e379c841915f165237a46f784b9037615ec05f875b0eba1cd439c87db0f22245c881823c99b319b467149178c1e379c8418de909721c5c38a801108fa19b43498ce68ce3011c05240b1a25e228485882df04b643fc058908322be19c448b8dcd1bde363c6f484bf01022ca402a915f1bde1c3c0dd80bf0eba1ce41ea8791069a0902594c0e71bd5245e2308cd88ce302c48af912f114242c416f825b21fe19c448886511652363448b8ddc965301fc02a81e722560a4c3c788510f35245e45090ff04b642c405886711222194414487170af6335c5948633059e087c67083891715244603f915f210644bc6cc8dd71c5a06ec0f384bf22c2441a338c3090ce120be88e87908ce3457c89782df04b6458c25c86510ce220bc39c87911222377402a912a9223096c48b862f1222459466b4917922e337c8b2d12b0af636328b1c07f22be420c89782df1b32375c7168055225612fc0dd87910e721d7405f916181ce38a28afc4c7226545760d88199017e024c8adc759109e1d428acc04901513366387808705ee0a8c66c90f4938f020c01f80a48f5b1c3c61c40b1a1fe433435c86c10c42228485882df04b61c5c38a80b121ea43843d68d5f1b9a379c06c84bd22a234f43498deb0d06271a8a8c0331a16019c11f874700221cc43e7843e8f5b44bc05890ff114242c412d87ad01ce03646b540b1a1fe44bc858825b114202c48a8910f0f59455e25c84bd1c3d1cf68ab912b0f2a342c39e8d450fae45228abc70f1b1a375c32883f5186a335c21f81810e7f1f6405f873f0ec5342e3c687950e621cf43a387d71a15454687f8cd9219a1ae43608621225e2284858825b22a1455639c91538eba02fa8a8c7170e2a1a4c61b4cd981061c3c17b82a3058a0a1a61bd10f05be1c3c8888d8f1bce37ac69e84bd0d06336461b8181222702fc3ac875d0e621ce43a387d31a17444c03340b1810643fc35c86c10c4244bc45090b104b61c5c38a80e900ee02c43d686931a16271a8a7c0bf229b10fc3ae914190821f4a688c2c50545271e03b89c70d8a1acc1418649069634441c68ba49a17433402d82df0e1e1b0c35c86831c4237ac25e82f708d2450415385270052051a3d6c07f219a1ae4360862105be1c5c38a8693016e1eb4895878d0f221cc439c87a90eba342c3418e211b3638cc25e81bb017d342e3878d0b186e0a3c18647ad80fe0b7c3878dd91b1a377425986830376342c61b80bf051e1d843d6830ca19b015402b8dd4816f01fc16f870f016e12cc3418d0b19b230dc147830d0f521cc43ac878d017e44ac0c08d8c816f3764710912b097a4532058c0e9010643fc45090b105be096c05880b701ce43348a08dd91c4244ac8a6c7950e7a1f5c21f844307ea1414714914b898616fa8a0c05b0e1e37ac6ec8e2105ee0f6c068834d09860904714879507ea1cf43eb843ea19b039c058808305be096c38791411c6643346f58dd905ee08fc8a1c1e1054d45060738e3301ce02c416f90cd1bb244ae0f3823ea19b039c05b80b10f2a1cf43eb8e21087e110c1f785071c32119471850b184b643fc4508dcf00aa0ba489890b10106)) (q (ReplayFast.packedGroup 6 0x12a492892531bd60be4153525380fa43be07090eea4a31c3c16b82dd01a20a9c0768de0a49f01443878db11bd20374043889d05f249361538dd703e60b9c925cdc523cf02fc130803523cd492630f8e20a48f38f42898d86a48b477470552438742062a920cd7d1b02444c908523f8ebe20c44058da71bde16bc2e48deaa47b1c3c91dc3a1185948e63b180bea46f0e8491ac70f240948ce6c2857b1b0148c671e857b218148b68cb8de70c3e48b2917d22f05c60b94704861f1c2948be8cb8de31bce187c8e3473790821cda916d167097237ca913d1c7244d48ae7048e11210615ec7055229a2ce15ec6f752279bc60b9470a520d891248341fe8e06a44b144c65552238e1e30b41d08d791bde144c2d95221869a0f3a90fc27b063548762458484a437122c2694c2f8b9230ba90cc62d0645485e2889048a417014400c80312415485636185a90d7210e4298870f185a30842bd85131b01484e41691811b414846328847ca41f15ec52451c785c6471a906c75d10821f4c3ac884f0e8e0fb40168051006e019c21f91c384b6470a905c06704b6094a904c4891bd1481e2e491aaa40b194461f520387924122889c2e30742003c008818b08ea0a5a326c0f906a204da28ac0512225143e07c857b0c9a062c0c385af0b660e7c2c985150a1e4122900d0831c59455e28990ca8f57455c71384b51c5d1d2e028803504d6018c3a588410f560c341f291ff8556378a8fec759017d47ee028806aa3f3472c16e8de2a3ef1cc41f28de3055637028fad1111b1e079c8695127896e12ec89351f38c2e37e28f8c3a1184547be8f782e905d637428f7cddf05ce3852894d1291c5947b61f28da6a3d715ec8ea51e9817e479e3ac884f0e8e019a8f2cde90af633728f1c35923c30d5482451df8ca2309a869d0d3047d47763288ce2a3b719446f151d982ae446a8ebc1e707420aa414851d58e1e2fbc1e68c2ca3a70144130803500c54326864806aa3a314142e085b8a39f181433f51cd9be645b46e551cb85c60b646fa51c987c636d230fc61f0cfd471e1758df2a38b0d4470551c38c0a094a8e0c5c909b1448e34083228edb186433f476580a21db44068795047a003400187648edb01443a7876d2245430e25f90c2905f20bc12051bf85520c6a8dec4b7017d46ee6fa83571af543a638782f107b51a3634686789b7f1c3c6df8de1010e43a28dcd1b91b4145b60f9916ca3730e846f951b78f861f628dac68d064546ce041870f05860a8a8d8c2f3235f1a3433d51ada2b602fa8d4c0bf2352134a8d5c0bf09b246a682b8758a34b37841d08df4a32f021c44e516d8e1e021c16082a4a1cb43943aa511b81f204da88bc3a10521435e2c384e30b56160285bc05d17e1295e177831a939b0bb4153489d8e1e465a416c7bb225e227436286b90e1e435c1b547bb8f7620b46c89117216e362488d882d1b221eec12d87190e2a1c5c02c804100f245a406181af22da366c6d086930d0627340e28a56a16f446c3dd825b234a34d402c8041216d446e4168d910f76446c0b79116a23720b488d8d90a34b1eec416826f1b2120b644e87bb04b61b1435c882d00b20104078807902ca43b41b5482d905a34d28cfc7d3087d20b641690ed234a467a8d3c6c50d720da28d2c38f0f75468e3f791a18f861d5a8cfc89d0d8a1ae44e8816706d520b68768d9d113a1b1435c8d9323460da402887bb04b60bbc8cf91a1105a058403251a39b3a1c6438a80f31b3636242f185cd19e920b63a3884f105a0bbc3dd825b06461a043468d9b1b420bac2598672a34303846cd519f806600d46a88d8b233b03b4164831a8ce3020c07682c90ce1466e8768d90a33315a42ab85b8a32f07e417a82a6a3230bbc12851878e26211442b8854a3071ae4361853102d6149a8a1c7d3217b0fd421e4bf185de42f2594c61d04ad1ffe42b87fe913b1eec1bd8c04908f212442347bb8f762b623f9c8570fe51eee59487bb113a2fc284ecdad07d237d244ec89d0e1e46523f8c7f120bd227638b808701060b4444e4bf18f7636448c183e11b252f5602a870f219e08f48a18d8e8f77460c82f86c50d721eec6c991910fe11eee89786c50d720dac82f87bb0fe30f3460247bb8d8a1ae41b5905f1afa461c1408beb1a520edc35986c50d721c1c38a834b1b822d341a28389070e0e9c601897f0f761c142b2856b10c214cc5ea8bf10fe2137c84e518786a609ec6e85185871230f2594cb2920bd45fe8c68d92a1571c5438b86929653460c8558b291b2644bc8c350ab965242ac8c2834d22fe44bc1a98d7ca313382c25c8e14a30b0d348bf808505521c3c6e891891b8207c413982a51bea378c15791851ac9462685a834d22fe0214154870f00520a946f182ab04f637d28bfc70f22fe0f6a855cb291b260d348554b29879a46241e59187225e2ca28cac0fd03292ca615487150e2e1c3c6c7808705460bb417c8d91165236828c7c6831a3146268c483cd231d464e01b8066a31f0f2c602918f1b160aac6c886c50d72464613d8368a31f0f2c36286b906d209cc8c6c3e11b21462e1a78d8ca3130f3489783cb230f1b1435c836b18094616042870f01fa069c0c95183a1ce45fe17f82f10161431607590c4a2eb45d48bf8a6ea303363c3288d98a2ff0c0c85490ff11421c5438b82630d2637643418b42a2fb) (ReplayFast.packedGroup 6 0x479e7148e2f0e2a1c5c38783a111c2034461780f323c71a4c6fd91d98d06310a617ce290e321c5438785df185e36c2327c2e50e1e375c3278e0b07b60d348f3464f9bae079c1728d2d037601f438383a105220a5c1e783c10c9e478a594c0510e1e021c44e82a71bae07cc174924a813315ec71480e1003a38bc86181bb00fa014438780cd018a133421c80991bd20b9405f875d0ebe210441887690f221f04594922b07b60d348f38dd706c2476491951e780a2099c8674b298af638bc1728e2903761c5438b83a1079e0d3431791e70d2609ec59451e78e1e310c3418dfb1c3709ec191462f874206ec17283cf0af602ae1a78dd681330334064801d0af638bc86181bb00fa0144387889d054e375c01481e103e60ba46e280bf04c200d43ac875d109e21043a3879100c608f40a7834d028a0f6c91983571c150076055801d0112420c26284850912389424583ed07fa386c01b8e3300fa014407084af01320b5c17982fd05fe38046ee8e1104ca06e48f44099895e038433d867f0d02181426a905902f500760558e2d0aea15f4697801d00fa01443838e3301c212b404c80cf05ae0bcc17e82ff05f238046ee8e111bde09940f381b921a602fc302875b0eba19dc42888410d021e6c3c88731052e433c156865323c502660558e2d1c6612b438791e7013237bc31781b924a118be33f8605015638b49308e1124be18bc8a4c4ad00a24522930c67f0c0a12b4070807d00a20b8c05f875b0eba214442087710f361f4c889817b0c5f185c712417b80a210fa04cc67b0d0219fc0558e3301c2007403e80510e2e1c3c043889d05460a9c6ee82a9003e07cc0688dc90632098470082d505b61cc4317809902f6277a8f3c0ab1c5a38cc38791e724a1497e71684ad01c201f402887d310821d7405f82d921da38028f3c0ab099238941fa80c5019212b4070801d00fa01440dc919f1bde0b8c05f87590eb61d74427885110821f943cd87d3087e181433c868109aa122c238848d091e0a5470d8d6d22b30aa48ac519f80a21c3c44e82a71bba07cc17391e71b91060e02884bb22aa060a8b9c0df01aa35820c1c051233d02ae05582ff05ae033c063857b030648ac7058e0d0e971214244848b07da494a0c1c0ab05fa0bcc16b80cf018e15cc2bc857b0376007403e805103061d2c84184850912122c1f683fd22e6181433b8681242a37646fe8e211c32099406f84bb006e47a290ac1bb00fa014407084b123ef02fc3ac884f22f31f9426a5173837601f48b98dd91bfa388413280df097614528b9c1bb00fa014407084b124a637546fc81e721bb0994869474b80a21c1c6968e291bf6375c07084b103ce099405f90d30eb21d6c3ae8605109e214442086770f521e6c3c88681061a0a5c11e82ad0bd6478a055d16b003a02ac3a5857b037601f426484c51c3e437490a474b8af61c3c904925902a30f5c6f140aba3ee0f2c38c871703060a2417180ab0112420c2628485091219ec33f848b005a008400d83ed07fa1a0406884a901a603ac04e80ed22f21864311823124be370c6bf8daf1bf205443a540ab83060b8c8fb857b0376007403e8051246638a407c80e1096202fc3ac875b0eba213c42888410e8e1f943b8879b0fa61e440c280ab0cf619fc340860524ba387c30f8dd706ae079c12140ab9c5212c407080c9019a03142648e1f238602ac14841838af606ec03e818322e6022426280210911496e1f28db0a3ef016c1e581bb003a01f402887190e2e45cc14482e324b6022484184c5090a1224068867b0cfe122c016801b07da0ff40698681095203ac04e80ed22f21864311823124be38846ea8daf1bf212c413291f6a4bf06ec03e80510976494c6e38dd91b6637f413091f6a4b715ec0dd807d00a238a407084b1017e1d643ae884f10821f943e9925b0cf619fc340860524ba185c70f525d8962038402884d90b56110a92dc07d0af638a407081bb00a212c405f875d10821f4c3ad88510f361dc43ac884f0e8e016c06480c50992387c8e182910156061407b800f0002495621e8065249f14140a78146a38701440f080110006079c21f80672386375a055c1970e321c5c154924f014a02ac024849ea49f1c6438b870f094a35a40478c0ea2e715ec0dd807d030649649279166830738a4258924c803b06040c1801d24aa0bfc8b98e10a4ab1c3c8b9925187ae3842904c70f21df0f5c705401d803a01f49048089098a1214244848b07da494416b82ff1c1a43bc9155251a41213148b55209803a15ec38790a71c1500762bd870f0742494400f801d0042032c06682a7241145ce03e870f074237bc043889d05f249641538ddd1c5a07840f982e71b92098401a8e3300a2038425690d3017e18143ad867f10a2132439991731c49437671484b100a21c3c7058e2905fe03841ed834d06c2375c17081e704ce437405f52518af6060403e870f074249449148087113a0be415381e103e6495492cc70f24af021c17c82a7005a1314244525580a2387c7148dd71b8a132407084b105ce098433f860521a549461d08181249f493c25d857b00fa1c6438b924d011213142428489091600b41f683fd09524944075925301a20be46f5524d80a21c3c6f48e29010e227417c80e12499493e25d857b00fa1c6438b870f249e022426284850912122c01683ed07fa))) (q (q (ReplayFast.packedGroup 6 0x371a694c0d30e1e30e43168e1a86270b8c14490c300a202fc3ac875d109e21043f287d306260f3c46fc8df07c237f246fc70f187e420c04490c300a21c5438b8693188619b43418df907f305ec22183ed0b56486c24343cf87c23812189d0c300a202fc3b0880d10661d7c41887c100ba0c4c1e7834d07f2181413d825687f3017438b86750d02386c13d80ed17e20b4c18e4313a186014405f875f10621f043ac884f0e8e01748418e271c6a0f3c1a6823b0c0a096412b81f104b6372c180c03500cd08ee02880bf0eba21043e98759109e1f94044817b24ba14541f6868104b61224062832283071d2c04c801d07f208ec0c180df01c238341788dfc8307007404c874b07f208ec70a8089019e12241fe83ed05ae420c86181bb00fa014405f87590eba213c42087470fa60c0417891e30306183c6e78dd3006e09bc0334301803a3854028922b227e374211dc089019e121424582d70d72420c36086210512430c0dd807d00a21c3c1e583a1060208ec05f80e1122238d461c860f1bb108ee16b86b90d8218840dd870f0ebe20c43e088df079e30e461f866d188648541898a9d0476376246fc75f10621f049258dde87f3237c1fc873581be038470690ed1bf90fe63a5801d11be385417286b90132420c3608621218606ec03e8051017e1d7442087911a52478c88290c300fa06ec70a82e500a202fc3ae88410f221f4c2b985790e0e1c3c39a860f225630e413283a3073a349c1fc47358e2a1c5c3498e1505ca01f40288dcf0d0634641378734a3c738246ea91e31bf134a600e90c30e96237c70a86b90132420c36086210e1e34a461c925f24c343b4704525f8c1e43b46e84d2980fa06ec1728051017e15cc2bc83a3073a494c694905aa4a71c3c8ecc3d71ba134a63ae88410f221f4c17280510e0e1c3c0f3860f07f2090c6949155869a0f6a882c2e500a21c3c6ec8e0d03ce183c1ed834d0485416e38783d71c11237e00e86b90132420c36086210e9606ec03e870f07420b8c82d8c3911be038488248df8e1e30fc35c90830d82188461c866d18861c5438b86932186014405f87590ebe213c41887e50f820f3c38788df01121c6438b9155090a1224068918387fa03b425451558e1e1ae484186c10c4230e486180c52306183c8aa8dd8a3070d3c6ea51558e1e30fc336860f09b247042e085ab1b4a077c8c18c20a0b7416c0708e34a0b7377c17190c300a202fc3af88310f82492a3a5c70f0e96416c8cb90c71bc5416e00e874b1c2a430c0dd807d20b6455416b82f705da48ac6e88df50c1e037c1328514a2ab416c00e874b1c2a0264387921722aa0f5c8f7515581121c3c153802d090e122c0f982a305521ae484186c10c42430c0dd807d00a202fc3ac884f0ea2499492f849b23664982882cdd90c1e388270ac8a11c29416e3a580992106007486181bb00fa01446f98dcd1bc60ba482d921722aa441282dc01d1be6373417492290132022406784850912122c1f6905aa20b1e44174870f07b60d3413391048e970264044874b019e0b5c242848909160fb4929919723b1494e04c80890e96033c244802d05ae1c3c92982ed054a498c89ec0df2279498e00e86b90132420c3608621011212241fe8485218606ec03e8051017e1d6442787472326498638c87150e2e1c3c2548693014649840bf8c3f187219b4621519380a2377c7028e1d04ca464a929c09901121d2c067848907da121424582d723b348a482dd2531bd51d2e04c801d242e416c8cb9229232e471c04485730af215ec6f5839f018a1d2a1cfd1971bd6430c03e81bb00a2471c05f8759109e1f946f987150e2e1c3c1cf883f0d2647646f0483f9c3618b4931439fa32e37ac861807d037601448e380bf0eba21043e98759109e1f946f98d250e0e1c5438b839f07360fe430286070c161abc41f883b1056498c3498de10d06196c68c526380ba022413d8253005a121c24583230d02135290bc0df01aa03846f58dfd236635aa82dc01d079647bc35c809921061b043108089218606ec03e80510e2a1c5c38780bf0eb2213c3a8905b242e0a8c15382a9005a07cc243848b24c605fc61f8c390cda310c34991b324be49960198094a4c7122c1548051017e1d6442787510d721b0431087150e2e025c92f91b301461a4c930ca5d14b619b452a525f9aba359c6ad92518c1e098428a5217803a430c03e81bb079647bc02880bf0eba21043e986b90132420c36086210ae615e4383870f245234946e6860f18720e7c1cd83f980a205ec22183f9242d416e044807d0e1e37cc15182a7055200b40f984871b96122c82d8035012a35ba925c34f079d07ae05f875d10821e44869824103d60d6482451e787c237ea317ce2f0d821ae4387924a813300742bd85730af2430c0dd807d00a238a4070809905ae02fc3af88310f82479c6f4862f1c160bec1788dd71bf6478e13291068c5f15ec7148e2f0e2a1c5c38783a10c5e0bbc8f1462f8af618bc717524b8c420a2c61c51e7a18601f40dd8e2901c2014416b80bf0ec2203441980c71c5e34b438387150e2e1c3c17b889d05da382c6eb86931bf61a0c6218675073e0e6c327c60d0c12412204cc57b1c52038400e8e2f0ae615e486181bb00fa014404c8b291bd20b9405f875b0eba1d7c428884110621e6c3c887c10c9e01748f390ff1c15) (ReplayFast.packedGroup 6 0x7489e81831a5e07ac0f48e1f22be131c6e58d8083d300740dc82eb00fa014405f875d10821da40f5857d0aea07a20f5c0511baa457c2638d770b7e03e4282851b027205646ed41e9810e0bac02880bf0eba21043c887690eb2213c3d483cb0d8a1ae4383870f0c9e032c06785bf0a0a36e48af851b06e237fc1328301054a0aa418683df0fe219b4869824103d20d5c68f81ea86031d7442087910eb2213c3a3805103c207cc11e8357060235d26ffc051237637fc6bd8159027536e6043875d10821e443ac884f0f521d1c17580510e1e37e41328db905520a9401481e103e608f46e1834d06ae474c6bf814f028936e6175830d0d063882327c0870e321c5438b870f05460a9c154801f03c207cc16a864f098e16fc2dd80d10a3603ac2f1464f8eba21043c88759109e1e1c17580510e0e34ac6fc8dc304ca00d4109823f047a0ca41df864e9a5f021c175807d0372014405f875d10821e443e98759109e1d1c38784390476375c1458dfb04ca08fc12081e10022000c1a68357054e11140318d8101961414697423b80fa014405f875d10821f4c1fa823b1b9e36e48d9c0cf21bb16fc282843c9b73021c3ac884f0e8e014438782a703e636e401a826b00cd08ee1fa808700a202fc3ae88410fa61c3c3079149088a14142df80cf054e37f40f090dc8307021c03e8051017e007438782ed22da182415182a70552007c0f0818322f608ec70f517b8e321c5426385bf0b76034428d8d5b81e6178a11dc75b10a21ccc3ac884f0ea201f40288dc31ace00d411d418380fa014405f875b10a21ccc3ac884f0ea2356c01a913f1bae35741fa8182a27f0144307826121a5356e3ad88510e661d64427875100fa01446e28d5b07ea00cc0c1c183012144f6175807d0372014405f875d10821f4c6f48dcd227a379c8af84c71b9635e289ec60f229237aa85ec01d08de0f2c36286b91be638bc043889d217a1eac2399105a2be0dc43f850bd9be6021c44e8ddf079647bc0dc807d00a202fc3ac875d109e21043a387d31a5238141328d111c4e457c2638d871b9716fc07c83570a0a432a688c3f5010e0144387843d00ce141401980350b7e35bc6e580cf1a2134a63ae88410f221d6442787471be6021c44e8ddf079647bc028870f239a0bb413081e323a60a9c11e814f003e00a41a68357028a361a237c1b900fa132c2dd85c11a52465c17e861f0cf6379c851868108de1f3c42787e509b237aa694c4cb0b7e06e41898dd31a52428c8af851b153237346f68de11af2056413283570ec9428e70d8e1f20b712b47104e1b896a12bc7144dd385ba0b9c6e74d298626132c0dc807d00a202fc3ae88410fa61e442378c431bce183417c91ce9887132c2df8505037201f48af8a991b9a02646bc4a9985f2185c33f460d80a21c3c6ea8de71bf2021c17c82a704ca078411f446f899616fc2828051217a4932189c4cb2361026607c83572195007636086b90e1e007404c8e3d0626420c712846f1a521f04708860d030243b470090ff016245ec6ee86210c1e2a62306ce3d0c1a0b9425e807d00a2079c876860f1ba6434a3e0cd2900fa06e41d08e3d0f82380471988d78e2a1c5c38786830d26310a3e0d0831c7a389425e82e500a202fc3ac884f0e8e1d7442087d30f22235c02e875f10621f043f282ef1c66386c0bd860504f6488412b4e1b85de02241f68489018a20fa46bce3d05ca389425e80510d821ae43878ddd0c42079c307824311ae10fc221834d06ae00142828d8500ca34be0a7814a88df007404c8e3d0626420c71284bd011201f46f7889d1bba0ba43078e1b08de38440dc8d2e9c3702646f780df242e0bb47004d2f811222746ee90831c4a34bc28a8dd384ca3802697c08905da467a189c099062634a60708e328e971884339c60f1869182617691b28627007404c8e3d1c5a0c4c708846f1bde1944304860da1fe3772304c01d013243b470080b104ca2b62237c70f22150c4e00e80991c7a0c4c8cb92371bdd0c4e00e80991c7a12e403e81b900a20bac05f875b10a21e6c6ee83131bde19441d081e7052d0c4e04c8ddd003a38f425c807d0372014417580bf0aea15f41898e0104ca11bc3418e3288df021c17580bf0eba21043c88d2f0e0e1c3c39883df05520a940f090d3047a183430491e08627021c3ad88510e661d644278751013201f4028870f05da46cc15182a71ada0aa40f0803304774994048846f030705f40094099803a02643a58183062608ec0708573a1fe383211dc74b003a02640c183131c2a0b9486181bb00fa014405f87590eba1d844278841101a1f943e98833047643fc6fa922b1c1a0fe634183f90ce508ee00e90c300fa06ec3a5809903060c4c70a82e500a202fc3ae88410fa61d6442787e5047615cc2bcd0ed1c1915ce841870f187e49841fcc08900a20f3c3368d28879f022402883f884770bbc03e81bb05ca15cc2bc870f07460e741e782ef2106416c02880bf0eb2213c3f2875d10821f4c17780890476182c30388df1a53136426a85ab091610f41f6848691bf1acc35c87070e2a19b482486cf0da6346c8518ca0879f0f5c7064313837601f41d0831305de44f418982ef05c6430c02880bf079e1d643ae884f10821f943e988de86270c4c06f80e11bfa34a4070805d01be37f4387860504f6094c54e81f104da)) (q (ReplayFast.packedGroup 6 0x132c35c84c70d8218840088e15019e1c3c3288c350c1e4762488c011003a132c70a815105ca130c25580cf00fa01443878181017e1d7442087d30f22494c0f3860f2292090c8aa8e0a82a300440a8919721fe378a0a8c01d09961c5438b81510d26004470a84c3098e12ac06780c902ee1b0435c870f0c42060c15182a9047606043e6c7ad0c1e235c6e7423b8ea601f4028823b1bf6375c13286830e611d4e16f82e91b9d060e02880611bc23734132860f186d054606780110e1e060c8cb81508307004400e84c3019e060c90487530f9a18248768de28f9b00448768d648ea71c6438b808b091e12943878c0e8307004400e84ab019e01f40c0817f0ea607bc0c1860921ce378a0c1c011003a132c70a84c30956357c0c18d5c8ea7004400e84cb1c2a130c2558de91bae060e174818283df00cc1fa848f01261d543a9884110a21f4c3f3864e8023007400880d301be03540708dfd0e960e846b5808303de1e343cc89110f9934ae1ab865117791f363c683cb0b521b1435c870f1c52458486e8dd906e20d5c8d88bbd0ca238d23c6c4c71c4107be00e801101ba03540708d6b0106037c6fe874b0742034c030843903de16ec3cc878d090a36cc24d85d708d51e6602e82ef01a107be00e84c303dd1e368d881e99c5238d432881e88e9735ac3048dea852f37cc3048d6e83df004407080d501be00743878db91c5237f46b586091bd60e8490241e988721b0435c870f0e963762008c01d03d20b8c1d0801108da420c26181ef1c320a5c71083f389661db4860429781120074261848907fa420c70b8d2b07da1214245846d0b5201f43838dd51b9619ac8d88df904ca079c01b805100ce1d1c3a4884f10a21e343cc87cd047e0a5c1488417083217ac156858907e5372e2368dca9c3307bc00e8011098607a425e84af1c6a1db404484c309120ff48d882e300a237646fe8e1904ca00dc0338747109e1e348f04d1f811212241fe8021090a1c5c17780d101da41820f7c0110112007426184890b76121424583ed0b7e14140f482e300fa06e402880bf0eb2213c3f2875d10821f4c68f85c109a62442008c1e90742007400884ab1c3607bc70f915f220a187c71784b31c51187e17e861ea20b36041e586c50d721c3c6eb83711c570d5c5e041ef803a004470d84ab097212b42398e2b1c6a0bf40f74e2b87961b1435c91051c4107be33f86171c4100460f482e30372007403e8051017e1d744208769002207bc91b8e1f22be131c6c085bf01f2141428d813902b238aa0f7c01103d20b8c03e81b900a202fc3ae88410ed200740f685bf0a0a0fdc3b681eb03de02648d9ce1f22be36021fbc1ed0b7e14140288e2707ee146c07c813902b238e2891c2ef249219ec34084d883df00740f685bb0b8216fc28281e905c601f40dc8051017e1d7442087690eb621443cd8759109e1f941d085a903d6079c14b847101320fdc0f790bd0cee1a0483490dda2c2360a85ec0510c0a434c13291f283df0bcc0f743f79c4e457c6c34099837201f404c41ef83da0f2c36286b90e1e46bc713805f22be45ec1b88d8706ae230a0f6c4c70996389a008c1e905c601f40dc8051017e1d7442087d30eb621441d0801d0b521c1c85e92371a5a07b42df8505087a1e6c3b8807d001e00441fb8185052216341e4904a83db07a4171807d0372014405f875b10a21e6c85e923703da0174335875d10821f4c3ac884f0e8e0e840678e2923860a4415481ef11ae37ea0f7c0c5019e487a0f6d0bd087207a4171807d0372014405f875b10a21e6c3b881ed1bae0a2c0f3826721a507b633586b908721b0431083a105c606e403e87070e1e15f42ba8651052e30d414a800d03ce07bc0f6860b030a348c90150bd803a437485e8e2f09961db617e876ca17b07a4171807d0372014405f875d10821f4c3ad88510f361dc400e9113236642f286ed12303d20b8c03e81b900a202fc3ae88410f2243746eb8dfb04ca47861a790cea24707a4171807d0372014405f8759109e1f9400e912305de42f471784cb0cf616ec3408e292377170426c50bd80ba07a4171807d0372014405f875d10821f4c3ad88510f361dc43ac884f0fca1d1c1d0801d0e1e444c85e91490c9e10f4302848b08e2123c282920b11b60a542df82a9018a132c0548d6ea247007486e83131c5d43760f482e300fa06e402880bf0eba21043e9875b10a21e6c3b88759109e1f941d0801d222642f4028864f087a11c428282970b7e079c2658ddea17b014486e8db9899638d2327c051087a474426941e98372007403e81e908da193c69792591b72372e86084b3122136e625e84af1c6934be2369167095e37aa327c4c30b7e1414044848907fa0fb4010802d21060f2c028870f0c9e227492c82a723de0bb405f87590eba213c42087470fa6464c68f8db91ba9347e028843c8c9f130c2dd85c1011212241f68485091611b48b383010f9e213c3f284d31bd507a685e81e9096612e471441e9a17a0bac0dc801d00fa014405f87590eba213c42087e50fa61da40f491971bd209046f3915f098e35e42df80f90a0a146c09c81591bd909068cb805107ea0c041208deb1bc21a0c1efc4d923a210f2180c05121b9090617783f5232e01440628deb087a14142dc827b0b82448c26c41e9a17a0bac03e81b900a202fc3ae88410ed2) (q (ReplayFast.packedGroup 6 0x357266cc4af00221ae421c86c10c4210ec3ad88510fb601f471e8e2f0a0e11dc71c848d08c6387221dc43b19b9332e02884af087246c43ae88410fa61f643ad88510fb61dc43ac884f0fca1d1c0dc86b90d8218840088dcb19960224242848909160fb426a8cd902f5332e38a87190bbe12bc21c801100fa332c0bd828b0c1e11f46ee8da50cda47026e5c7150e32177c008870f1c7a36dc69485c923e1332e008807d00a2001400783f5087601940c38db1038e332a3ecc439087a110c1f683f50c0e0a2c717460b8872004436086b90c1638446e881bb0fb238546bac6211ab7183c66e47d9819e12bc008807d00a2131470583f50fb20e748a447d98fa21f4c42888410fb61d7423b80bf091e0b8439acd650c12378a305c4af087201f402881b90c1647bc26680bf0e6a14141b0807d0372014405f875f1062202c06780c900221c3c9119247233e45b415385131aea078489f8d768e6b1d7442087d30eb621443b88759109e1f943a381b9018a0324257801100fa014421e844307da0014007848700ca062c0c3848b029e0e840cb84d31a5217040e3860f03b23692305c1b9019e033406484af00fa014438787350fb2141430580bf05c60b9c6ee8dcd0a26141c1538d771bb600a40b58146986f033448dc6c50d720da40a547d9898a06e406780c9095e01f4028870f0ec602fc17182e7249a37341fa8609054610f46ae82a90fb2123c8d092648ec701443ad875d10a221043b887d3003a10f239ac4c5037212bc008807d00a21c6438a87170bbe182c05f82e305ce49346ee8dcd1b4a18242e484a51aba123c62b460b898a033c257875b0eba214442087710fa600740bd839d8c0a1a321b0c0cd0d8a1ae407d815186d2053200ec1b9002201f400783f503160e84926401180221cd4387801d218e0d8200ec151073a00742d4860b0ec6246c03e8dd91bfa388486e8265210606dc71484b9220e458c6f5491ba1da1d8e305866b073a0044704876321064622305c0111c2a42a41b04481a15238521b0c0111c1a05461ce801d02a216ec2df801109020d8470a84b3123643fc6fa82df0c15246e24082ef21da00440a8801d0b7e16ec1ce848106c23854259922f0c150d8635c870f0d860bf430f8e0907b60d8446bc54f0a5912061ce801d02a216ec2e085bf0a0a004438a87170e1e120470a84b30ec643b4349875301621f348af88d70d06246c0db81811aee099454d491b8d0612cc03e80512355235e03e81771b9e44346bd80f906a6432a3e6c7150e2e1a4c6ea8df904ca1a0c56e4763a3de182e1ce801d02a216fc282801100fa01442bece0922be146c6be8e0f01f206dc0ac8573817e447c09c4481873a05448d8848105ae19fc30b91f305b63752240c01102a246c41ce90a91c12120484184ad1c1512061ce801d02a216fc008807d00a237447048df504ca457c28d8d7d1c1e06dc0ac90c8873b0044240857309020e740a88011003a01f4028857d1c2a12f418087530fa621043ae80bf03021ae421c86c10c42376430787ac8afb12040a8801122d60bfc7064481873a00740a885bb0b8216fc282801100fa01442578481232e15f470a90ff1bc637d4172868309b21fbc3e18763017e060446b457d85fa182a240c4af073a00740a885bb0b8216fc282801100fa01444888e150ea61f340c080bf0afa12023e6c6b908721b0431087cc922312bc028860b05ae0bfc17c8de31ba237d40f382650af210f41f683f50c0e382a2bcc7cf0fae213c40687e50f2a136411f86810c0a19da1cec011073a15e2337c1770e1e06c43378dad11bf0d841ed473da32e37aa1d1c54f0bc50e761ce801d02a216ec68f8011074600440288151003a16fc28285bb0b820e74177860b1c2a12bc03e87190e2a1c3c1fa843d0f9e1f4c42788410fca1d74269848f08e21cf405f818111b61e642a78d5a8e7b465c1728d5f123603b43cc460b895e19ec33f86810c0a182a1cec011073a15e2180c4bd087216fc282805106020fb41fa86070516110a303c08909110c0625e8300873b00440a891b11c2a497c0288151003a16fc28285bb0b82004421c91b11c2a181c24084bd0d721b04310807d073a1eb2305c44320b21362240c4bd08721d643ae884f10821f943e984d3087a110c24583ed09020a2a303c01102a246c470a84bd003a16ec2e085bf0a0a01f402883f5087a1f3c3e9884f10821f943ae84d308e2417c1cec181017e0b5c174925282a3004400e87150e2e131c2658e1502a238243c6839d1bf21a4c87f80b10d0637541328adc873b00742638151002249820a8c011003a132c70a84c70d821ae40a88e0d073a37f487f80b11bb21884307826515a90e760a880110af10546008801d0996385426187150e2e05441ce86930e7a43fc7058df50ca2463a05bc0511bf6375c1458265016d15f63ae88410fa61d6442787e500a20fd48a4843d0c1e14146e785b90d0646ea1cec011003a130c1ce83a3a1da382a1cec39d002200742658e15246a05421cec01d0986033c008870f21de12ac03e8011003a132c70a815105ca01440c080bf0eba21043e98759109e1f941ce83a30afa15d41fa9149087a181c30585050b72170446f84d88e7b004400e84cb1c2a054417284c3098e12ac03e817700a2018436086b90c42244461b8dd70516099c39e4c37803a) (ReplayFast.packedGroup 6 0x5ee3ec80c902a20bbc02e801100fa014405f8759109e1d1c1cf850d02f6181413d825303e2370401a826d00cd05ee02880bf0eba21043e9805d0a2a05ec13683ed07de370470381f1009e03ec017450d8b5210e435c86c30a6248946be439f80fa014405f84390b52133406280110e1e48ec3af8831101611b40a882ef002216cc2d7850d0b860e7a417c1b9037638423ecc1510d1b0bbc30c868c8f1b1c6438a81c30b92177c6684787802248f200ec75d10821f4c3ad88510ee245240bd801d1c15054687681508ea320bc05f41eb85c2433a0a8c15103d6383222bc08723b623fa21dce1519b23742180ce1507ea183c8a741eb82a2004436286b903d612ac18091b108761e1c710443b897a38d2180c4ab0602430c71e84bd097248048644301895646c20f5c1b902a201f4028843b08ae46c48f780bf0eba21043e987690ea20c040f5843b02a2115c0dc807d00a246c48f780bf0eba21043e987690ea20c042df85050b52026486e4787a2be0dc48ea47518b7e141402887d907ed115e00886c10d72131c2658db90f1a35d46ec443b82a237640dc807d00a2054421d91b123de02fc008870f08ae38d491d9083087206e403e8e330ea2459c1768b288ea3017c00889070ea203441768dea8ea305dc38c80ed01e61d2c6d981af0332483a2bec05f00a20fb4002845500ca019c318839519d1115e00886c10d7218848648d5b08ad10ee0dc8151002201f4028870f0192033c21d91ef017e1d6442787510e8e1e1c6ec8c2d074237ac3a5916d054e0a8c0198dc7003200a40f082a904c2474c1098091029e0d0c0cb812888af0044387923b1a5110ee06781b902a201f402884c5099238a46ec8e2107ea0b9c05f875d10821f4c1ce843e82a3115c21d8dd102a2004403e8051199616fc8d8850523de38542be8cd98d821ae421c8d749997004403e84c70996130c7048e151c16183c1fa91491a461f44612c8510fb510ee21d8457895612bc25984ad2362430221dc1b902a2004403e80510e321c5422b85bf0b7614148d891ef017e1d6c3ae885110821dc43cd87db0fa61da4305843b07ee07ac02f908322be146c04c92410bc644f4079808705da034221dc5bf0a0a46c403e81b900a202fc3ae88410fa6182c3ad88510fb61e6c3b88759109e1f943a385bb0b82375471384d3091610ec70f864f8112121221dc01100fa10ec24792111ace18246f3460b80a21f6222bc1b902a2004403e8051098e132c26191ef017e1d643ad875d109e214442087e50fb61f4c22b8dd51bae377c1fa8e190c9d115e03e81b900a202fc3ad88510fb61e6c3b88759109e1d1c35c84cb0d82131c31084c3019a004422b8e1f0c1610ec23b445780fa06e402880bf0eba21043e9875b10a21dc43ac884f0e8e004438784570742062c61280f7001e000407c860f087a01949278d8688af01f40dc8051017e1d7442087d31a5244f4307916d0a2a45241308dc482a3004403e805102a2332c70b84571c22374470481bb00be420c7058e1b23de385405f875b10a21f6c66c8d229c370bcc33d867f1c7218146f182e120bd385e25884ad2251115e0dc8ccb02a2004403e80510e1e46c48f780bf0ebe20c440590c900be115c6ee8c2d120e16bc1d085c91b9a36941768dc381e6034222bc07d0372014405f875b10a21dc43ac884f0e8e06e4008807d00a2385c22b83a1031600046e14457a106017c3af883110161d6c42887db0372004403e8d291c3616bc2e2845705da2ca471c8477099e339a22bd1671bda11dc22b848d1bc9432636086b90e1e389c3108cdd185a338c482866d0742339c6f382ed1c71417e133905980a202fc3ac884f0e8e019c00190d29c731c3c04382a31c3b0c640684ccb82a2004403e80510192033c2558ccb1c2238240dd90830992382c8f78e15017e1d643ad884f10a21d443ed8d23000a38748ee8de29c3b1c3c30482a31aca0aa424780949a47484423b8de3091e18246b24cd9a106382c1f884591c0d332e2558151002201f402881b9199647bc05f875b0ebe21444188771101633648418e1d1a45386e7168def08ee18242478d6c9bb71d6c428879b0ee206e403e90c11a52444c70d4d23837212ac03e87070e1e348c6ee8dd71bbe16cc6168ce30b5e14141cd85c90b8a143c6d28ddb1aee05ac61b4e1d8022385c70d8ce3089a33743368ce70c8e099c5624e1b8eb621443ed8771037212ac06280c9002201f48608d2908ee0e84245848d091e062470e8d6f032e01240534e178eb2213c3a38051000a370e133806699b3033c06480110d821ae43878dd51c4e18846168ce319ba0e843368de719ce45b415183171b8609845624ccb837212ac06780c900fa1c3c26284c91c3e375417380bf0eb21d6c42788510ea21dc43cd87db0c1611dc00291131bce18241518d6705520252305c2e7018a032403e848b091a123c70b8d670c1201246f391d7015110ee0dc807d00a2001488980671bce09848b68dc282a3004436086b90872182c8d8862102a237446ad8e1482a3182c8d891ef095e004403e80510d8a1ae40dc80bf0eba1d7c42088310fa6202c3ec8505199603cc21d80890912008401580d105da0544911443b8eba21043e9875b10a21f6c35c84390d821884257801100fa10ec0bd8cd90516183c23b8e19a422123c6e5cdcd0c12))))) (q (q (q (ReplayFast.packedGroup 6 0x6008807d00a21c3c0c585c30002019c0328643072a30aa0bcc07d00a205448e580bf0eba21043e9875b10a21dc43ac884f0e8e0a24008870f234a234c0c580f7001e000407c843d00ca493c6bd401d82a205e400e8dd305b6374200ec179016e01f402880bf0526496417c91cf00390a4e03e8051017e1d7442087910eb621443b88759109e1d1c0088dcd1bc6099403380010006062c1e6823c82f305446fa8de124b20be423782931c0102de0a880110e2a1c5c05b919702f243fc349851107ee06e44178e151bc6130c341873d9c16194466f43f78022054405b919702f243fc38a87170d261444913807d00a202fc3ac875b109e21443a387710f360fdc2e183a10cdf060c70a45c3802201f4028870f031630a4000800d00ce0c1c14845118e1e11f68d28c2c87ef1c5438b86931bc20e7e6f981838d06339a0bcc0b7019e1c3c2658179105e237c88a4179819e1c3c1eb84c5099602dc06280cf019a03240a8801100fa01440bc91cb017e1d643ad801d109e214430287470fca1dc433c920b0d02136426a848b030638b4708848f074235b40c48197014d060e2e287871c1e382c24684631c0d05e626284cb016e465c0a8801100fa01446f18def1bc237a416e83f5017e1d6c3b188510a0e1f6c6f68477091a118c6f240b78872054400881770d821ae438a871702f21a4c310823b030606e40dd8e1519ce1a0c6fa8dcf1c020e7c30784c319ae194405b439f819e01446e78dbf073e183c1308d0a830705440bc823b0e2a1c5c34980cf002201f4028870f017e060c3ae88410f220fdc1ed88a101620d348878dcf08af1a0c1378ac287ef05440bc823b03060a240a8823b00220fdc22b923d1ba1115e03e8051017e1d6c42887710eb2213c3a3801102ee099482c80670c1e000470a91b903150fde91e8df4847747bc3a988a083071c5c0a880cf01921c3c0bb817903060a8c15381f305aa0aa4016843900fa014405f87590eba213c42087470fca1f4c1fb8457099a08ec6ef8e2f04ca344222bc4870916126c26a86832325060e21c86b90d82188438a87170d26060c6f943f79b9e36fc9288e0482f3033c38784cb02f20f5c41741798e1e033c1eb8178873f033c38783db069a03246e78dbf04c244da0bcc4cb019e03240a8801100fa1c3c0bc8ddd1c0238441738265233e41646f78605074219e4120c647152d05e626280cf0192054403e80510e1e09040bc82a703e60a4c6e88df51b820b6c132803523d10a4e3358151002201f402887071ba6493405f83f50eb600743b188510c0a144428387db0cf211f42f58657104a218432188430dfa33a2120c4c5018a033c064815100fa01448e580bf0eb2007442786050fca19e434084d50f0e122c6e88e0b1bea123c24682650e6235948ac8e0682f313140a8807d00a237846f182dd017e1d8c282851306c235e20a8c15100ba465c1778179095609041cf922d2492430c1fb8e1509720a4a1fbd0c300221c3c28783a11c4223548bd439f848212ac25a84bb052738cc7148d1f0b75090625584af096612b470b90c10b76187c68f8e1e82f3054417790e702f107be2658e3282f305e470680110e1e48ec0bc873d02a105ee3878e0d247637aa0bcc15105de0174008807d0e1e05ec12081b9036e19bc87680f3105e35f406885bf0a4a020c04488d51c123594705817903dd0906149817b02a20bbc02e801100fa0144120922f017e1d744208769073e1db41fb8e151c223824841917b08ae382a1fbc2ef232e0174008870f0a1e16fc2dd83f71a3e170c1d08c2711aa19448bd8e1e8b8714140288de70a4a146c6bc8ded01f2056409c450f8e1e38946f78e3d21060e848ef8e2c873f01f4028817b02a20bbc120922f017e1d6442787e5232e004428785c3073d143e0bd815105de465c02e80110e1e187c8918e091bce17241d08daf11aa370a120c17b02a2465c008807d00a2143c3ec9227017e1d6c42887db0482378c70a8e110a1a16ec68f8e0a84831d7442087d30eb621443ed877102a2465c008807d00a21f042df85bb0a0a347c21e8241001e490a3e0c01100fa38f46f787c10a1a38b23ecc15105de46ba287c17b02a20bbc8cb805d002201f4028850f244e02fc3ad88510fb6170c6f18e150a1a382c044920c8b8705ec0a882ef00ba00442e180f3120e03422e1c75f1062202c0a8919700221c3c61685af074217246d34515891e238a287c15105de46bc0bdc15105de1c3c1eb817a8a1b0fd4908429382a20bbc873417b82f60a4c0dc882f098e3822149c17b02a2465c3ec801105260e7e6f18e091c2a420c922429382a2465c3ec922700fa014405f875f1062202c3ad88510ee205ec06280110e1e376c0b5923b03b337bc2638de682d7465c02e807d0e0e1c3c2d98c2d19c616bc28283a1073617042e485c522ce34942878da71bda35e40b5814703b203dc149417b8fb205441779197002201f4387817b037219bc4178de31c2a130c7058651184e05e40f78a45035635920bdc151232e1f64913801100fa014405f817b0eb621443ed839f1c2238542618e0b07ea348a1cfc151232e1f64913807d00a202fc3ad88510f361dc43ac884f0e8e05ec06282ef00220e7c1d0818b00020034033829104b646fa1cfd1971bde130c120c75d10821f4c3ac884f0fca465c69482411bd1) (ReplayFast.packedGroup 6 0xb9c1cec39d00d505ae000870f02d611ee1f98d9282d70a4c0b591b08527000406e80d501c236cc6b591011b3505ae00084cb02f2132426284ab01920a4c17182f30e1e11ec0b5847da32a366a0b5c0010e1e05ac8ca8d9888f70004237c70f08af46546cb43f7a25e06546c080f706ae455a149c0010e1e0a4c8cb8d8f07e702148ca439f887a43c43a34293a3620fcc17980010192131426584c9052608ec120817905ce0e7a1f9c0d501c21d2a1cfc08109560bcc0008051017e1d7442087d302d6366c0f7839d225e44e46c1423b80021c3c6cb823b1bcd0a4e000870f1b1a08ec6e6424180021c3c6cc8de9047744ec0ca416b800220b4238816a82f306f40e08d85225e367a0b5c08100a201ac05f86050eb219e4427868122f101ae02880810e7e4522000c00101be03846fe90ed00d505466e88e150d821ae43108e090c1e335a035c00101c2035406f8dfd1c1a1e1c3a54011a34e4752002d1311c0900060a88011000a000403580b104de2b12035d0a9000300047068787000a01ac8cb83e11bc502de15282a90e6101ae00080110d8a1ae4706806586d24752002c00102a237f2000c15100221b1435c870f000212ac25784b3095a385c86083f3215244b4002908322be382c6eb806508dd001600284b3095e12b486080110e1e37547048e1f04ca496469783a10481001625984af095a430470b84ab00221b1435c870f0cf60be48b380052106457c7058dd700cb0dc46c0801d87420d5c5dc4005895a12bc25990c1095619ec17c91670cee00443878dd51c1209941d08635152d00060a880110e2a1c5c0008693003a22840588457000a0544000801d21fe228405887cd047601f40bb80511b9e019405f81bb221a457c700406580a21c3c3ad875d10a221043ed879100ca378404382f7054e0f6c6df81e1069a098411e4065a10637ec008807d24220fc422c8df6803b054438a871700021a4c008801d030600040329197244e01f40288011000a054438a87170d26007414981b9017e1d6c428879b0ee21d64427874702ee0e7a032c065003a054438a871700021a4c002801100d605ac0dc81b7016e20ba0b5c001003a054438a87170d2600443378001003a054438a87170d2600440c1800123de01f402880bf0eb2213c3a3801d1bbe0994033800302f1019600e81510e2a1c5c0008693000a00440329197244e0a4c0dc816a852738547048de30d06420c39e416b80fa014405f875f1062202c3ad88510f361dc43ac884f0e8e465c06281510e2a1c5c0008693000a00440bb8293098e143c0b5839f9be646e42e142938e1e389c6f38683074230a2032c01d02a21c5438b80010d260014008806b098e20bc00880050002054438a87170d260074035908323de033c064807d00a21c3c0328e151ba2382c341826519be1cc432882a90546378a032c0110002054438a87170d26033c064870f00ca0a9c0f081790306377a0bcc07d00a202fc3ae88410f220044132823d069a4752032c07d00a202fc3ad88510f361dc43ac884f0e8e054438a871700021a4c008806480d7060c713401d82a21c5438b80010d260014008807d00a237d46fc8e050a2206e484182eb010e22746fd80bf1b9e1d74420876900d60a4c700801d02f10a4e2df85250a0a146c6ff4179837201f402882eb017e1d8440688330ebe20c4405875b10a21f6c3ac884f0e8e00442d985050b5e19d4267857d08ed01ae0a88087113a373c14482eb0372004403e80510e1e033c1538dbf03c20984869801d99c619b46734001a1520014008870f0002465c3b684c91c1248ec6f34001800a00740358001037206dc4178e09016f44cc6be4001800a00740358151002201f402880011c1237448418a9904ca0b6c7058de3017e079c3ad90bd10a219fc33b87710fb6031c06186810e620aa415782ab1aca370402380a9014a122c0cb847b051e0622000c005003a01f402882dd017e1d643ad884f10a21d1c3b8879b016e0e8400040b782a201f40288005003a0b7405f875d10821e44035829305f22a6433f86050c1901ae0a8801100fa014438780c9019e132c264882f1baa38241738265017e1d74420879100d6181433c86810e620aa48ea82a3069a433c6f3406b9baa0144895860c803b0544008870f1bf2132454c847c800b054400886c10d721c5438b8439000a1a4c00e90ff114218840c18d5b1b9d00760a887150e2e00143498011003a465c288806b037219ba035c005003a465c913801102a21c5438b86930a2202dc03e8051017e1d643ad884f10a21f943ed806b1c2a378c341850d1202135490e8e0a80d7001400e9197244e01f402880bf0eb621443cd87710eb2213c3a3801102a21c5438b86930a2201961cf83a10b8500760a887150e2e001434980b7002201f402891ef003a02fc0dc8e15030637d200ed1ef0e2a1c5c34987590eba213c42087470fa61e4430585050b7e00740c1924700b614140288ddf248e0994033806b0006053c11e834d0295007621c86b90d8218846e78d5b1c09001605b800505fe45aa002c151016e1db400281b9105e16fc2dd85050b822442002c0b702a201f4028801d239602fc3ac875b0eba213c42888410e8e1dc43cd87d30f2205e400083a11ba2099482c90cf00ce01ac302834d000a053c33f843d0196141409a814b1af9)) (q (ReplayFast.packedGroup 6 0x8ee38783d7001102de0358009079600046c88d991b1a02dc25c8480816f09940008d9901020024028870f017e458c3ae847d1b1e210417f879122ca0f6a035d0ed00130004387800908f500de25584b50c3e3822004c06b0002014405b80892106002402e9197047608f401b80b3017605e426185bf0c0e12141ce850507da122c8978d911b2e368421e8d9b0f9e415c1cf4037a1060224236800100a21ae438a87170e1e1b0c01b90c1225a365c8b380df225e065403f802b0912121c25584c3091602fc7108693225214c43ac86830306213c66287e50b56135a01bc0890e1e00dc8ca823e873f1a0c26a423f800201446c88d712222368406f84bd017e1d643ae8761109e210440687e50fa620cc11f860707da10f428285130b7e367a01bc00100a244bc6c891111b42037c25e80bf0eb21d743b0884f108220343a387e50fa620cc11f860700560fb41fe8d95006e495211fc0011b4212f46c880df0e2a1c5c2618d9b0d26367c1fc8182847b13143b64009816e420c035800100a2002405980bb02f2130c2df8607073a14141f683fd225e36546c88d971b1a00dc132839f00cd002605b908301120004387845700d602dc044870f00120654015846f091105ae2898be48013374c0ac846d000201446d08d911b1a451425e80df04ca41646858009047d0566841800100a2131492c860700560ff485a8d951b22365c6c69111006e037c13280670e8e213c3ac80bf095e366a05bc15907ee05ac0ac806b0e1e47bc1f980011b4211f46c88d991b2e363404084b9016e06f40bc915f1ae102de13280df010e000441680510e1e02fc3ac875d109e21043a3879107f635c41ab8751047a19b40f080b687f7099406f80fb00be021c0008051082e474c0318d8b006200dc0f9802f07f6365220bc05f00a2053c0a2834d22ee08f20b5c15902d60fde8cb916f08f90d561fb8d8685bb37ec6f086511c0905ae035815922de10e435c86c10c42000438a87171b4236446c6860f0d26366c3418d1282b305ac3b682dd02d601ac38783f31ba600046c88d991b2e363406f826506aa16fc292851b1ae236740de835702b21d921aac0011b2e2a646c781e7105a194c0408d9104ca037c69080510e0e1c3c0bc8d9f224e434c05f90bd0eba19dc42086810f221cc486782ad051e1ba41aa8c2d0aee15c482442dda2de0b721cec0010d721b0c0de81b502f235cc2df85bb0bae14b21acc0dd01be44d48b942dd82d600046cc876d07ea12d403580011b220b7406f8d8d04ca45ac17c8d8f03ce0d642dd85c10b7e14140008051087a15e46cd435980023634132916b05f2363c0f384b501020b7406f882d00a21c3c0bc80bf21a61d64302884f0cee1ea43f28681061a366c14784d508e230b20b5c06b0e1e03248ca816a8477472c8fc8de082d700048c6406b80021c3c23d816b0e321c5c11d806b232e45bc23e8089090a12248c1879880d708ec000870f00d60d6404490830912365c015819486b301ac0b591ef047645bc000882d00a21c3c6cb8da11b1a366423e805f010212e4043916d0c120bb41518e3922f6362c6a880d102f2078c13080d5062a434c3368adc80d705ac8f7823b00020144387806b0b7e14141ce846d01121214244848b005a00ac1f683fd216a36546d08d8d228a00dc25e84450f9e1f443eb884f10a220343e587330f2a106420b89cd000220b42f48d2100a21c1c8888d8f03ce44ac887801304c20d641aa84e122050e7611d806b0b7e14142dd843902d647bc35c86c3073a44bc46b439d88721eac00080511b4236346cc847d0c1e0fd48b684451b161f5c0f18261101a1e5411f406b8d7205ac36084390c4247bc11d800100a205e4035846d0112122401583ed216a36848a284bd087e24543e988410eba0a4c05f406b80d645bc1ce406b82d600040bc91ef22de038421c87ab000236846c68d990c1e01aa23ec00124250e760008d9a8477000411d80c90e1e11f211dc0c902d60004387839d047605e42879197238e1432287c001073a08ec0bc816b23de143a11dc0cf019a0324000882d03da45ec261823b0ca2387a287c0c90e1e14368ca80e10956033c0648001105a01443878d971b42420c8c08d9922da182415180811b16354415480bf006a123c8ad8094873b05ac1ce846f8e1e03248ca43f78ca235e21e7cdf30c1e37321cec0e1095603140678001105a01446d082eb073a465c8889181098605e405f8759109e1f9441f439d80023684175843901c212ac41686c10d7218846c6860f079e4604261839d19b90f3e000805122da18246c58d5104c245421cec0011b42363430784390d721b0431082eb01c212ac0288179099a367c48a80bf0eb21d7442788410fca1f4c1e7416b80021c3c23d82f302d646ba120c7190e2e021404180891aa2129428a8d9882d705ac00086b90d86132c26483f70482366c0f7912f073a360a1fbc0010992032423742418002132c26484c502d61ae436182411b3238b48978d81073b14c4912424181921c3c8ca8241232e0004265817909560a4c1798d8f05c60e72120c001099605e426284ab01920a4c179870f0a1a375c1208d991c5a0b9c03f83f68a1b0004265817909560324179870f0a1a065401482a70a1e0b8c288c2e71b99143e14982f30739143600084cb02f212ac14982f31b1a) (q (ReplayFast.packedGroup 6 0x34ac6a6406b803a484c36286b900120dc40598de31bd237346bc8df306ae12e4035843901ee131c2df85050132131c2df851b0b76000469e87190e2a1c5c6f585e301b6357c0b5845b093d05ae01f808301e206ac05340f7a4522fba035c6c10d72379c31083cf1801007636286b900120dc400087190e2e0bcc00e87bb1b26366469a8d8d1ae2366c02c80f106ae01ac26480d1010603dc120406b9b1a35c41ab86b90d860c4c6cb853102d6367a00ec2f3001201ac0bd805f0872132433f801d089e16fa00ec2f30d8a1ae41b887190e2e007407880d1010612940f48e0b2456383428a8d6483d31c3c1d088c311aa236c468923308e20d5c6eb417b8d8a1ae41b886c3062614c400e817b1c1637447048e111afa144c2bd835317b505ee36186b9062614c438783a123aa48cc0bd8dd71c3e38b41ab8513176d05ee36186b90a621c6438b870f246615ec6ee8e2506ae2ef45db84710a162ed471b8465093d007636286b906e200043878d3b1a663504829801c80d70bcc36286b906e2000438c87171a7a378c6f48dcd1af20164078835700d6132406880831192231c07bc4a508e22312035cd790d721b0c1898de70a6237bc289857b17b5002638c8715001201ac90981ef01ee03c40bd915f03d205a41b0851f052507a6004806b242603dc0bd915f087207a4705922b1c2a19447088dad0e321c542ef8e0d0b9233320f4d15f0872484c1d081e9246e30bc89441e9a2be10e4918923c82f707bc02d817b00820a148be417b8e321c540bd8e0b1c1210ec2bd81e91c2105ee1d0862f0e321c540bd81e98b7616fc28e85e282f70e843879205017638f207bc06b001207bc07b8361089607bc1b08169018a13342da81de81ef002403584ab016644440bd915f219a03dc7058dd71c3e08fc71780bf0eba21043c880ab221d03de0359111001207bc0bd915f219a16a425580b301ee37447048195060103de09983a101ee07a486e40f78742433491b84ab018a016c36286b91bbe36dc0f380e5017e1d6c42887710f360a441548a01030a03dc1cec16506d205120bdc17b1c1638b41d08c2e82f71c5438c85df02f6384491b8e3c82f715ec0bd923d1b5a38542e48651199907be00086c10d721c3c69d8d411a8a35341d08651184e414c8af86210ce6350a035d1b100d603cc00086b90d86132c26481ef073a34d20f7c4c9099601ac07980010d721b0c1ed81ef073a352a1edc0f300021ae43618d45073b0d84293835982d2153c0ef41ef895601ac0798009222215ec1ac8851101207bc0b483610a0a16b42e081de86c305a402d891a86b315ec26484cb095603cc38c87150fb607bc0b480bb1c1a38241fa8477091a381c23282938bb6077a0f7c57b00021c3c91d8d4080d702cc0f78d9b1b12039403591b083df46c400480b3099601ac0ca823f017636d407281ee847f38a40728db0832b38340728dac817715ec91e4065800234dc0728d468013016c0599111000234f46f48d8f1b9a01540328df3097200240b480bb032a02fc11f915f0b7e379c6f5850507ea0f3c06d84451abe1f5c01f9169101a421412d87950f1e36ea11fcd8f1bd2378c11dcdef03b315ec00841959bd237cc25c8dcd00aa1d743af884110621f4c4058195047637ba0cac0011a7a05a46f48df30972363c2bd81950b5e16cc4da853d08be37b205dc0011a7a05a46f48df30972373402a805b016602ec05f8deb01b6357c01f828522d1065636086b91bce18841e791e48177000469e81691be612e46e680550eba1d7c42088310fa6202c05d84b90af616cc2828c36801337a40328df30972373402a8d8f016644446d3800903b2065211ec16500f107666f984b91b9a01543ae88410fa6076411dd15f0b7e379c28283f5079e11120eccdf3097237bc2bd923e8013369c6f48df30972373402a80b30012065605f815981ca37aa004cdf30972373402a875d10821f4c00480bb83b20fd41e7843e80131d7c418880b097215ec00485b280cb46c46f48d8f1bc61b1435c84cb1bde15ec03240b381660b8c1708dd0816714446f1406b8992433426584ab222202fc03580bb0166462c6c940b3899600040598159050a35020acc34d23aa02ac2bd834f1bb902ce25584c9219a02fc3ad88510f361dc43ac884f0fca132c06282f306460c6c34082a901660e847068dad2382384205dc4ab0992433405f875d10821e4406280c905e602ec6c68bd504b646d205dc4ab0992433405f875d10821e4426586c50d720da405d825b219e37446eb91eb1bb902ee06280b785e646d2059c291001a079c0c58dd70af63772035c75f1062202c2558de91b1e37ac6f78da70af617242d680098a0a0d82000c70f0012431c004870f02b2022486c800900021c3c035910b1b1d01ae03580011b22363413281592106365c23680b7017602cc05c800900a208f445091451a1644aa0acd16f00121c3c88580090e1e429c23e40b780120a4c87f80b701121c3c0ac819500561224067823a82b302dc03590830012000402886c10d7236346cb8d9104ca0b6c0ac88a10162188425e860f23ea22448b140b780121c3c86380090d8a1ae405b823f225e0d641b690e8847f037c0048001233502de00486c50d721c3c05b82d707b608fc897836c847f00240008d8d05b6466a11ec70f214e002205bd16f016d) (ReplayFast.packedGroup 6 0x21c17c870f05460a9c0f982d5003e00040b584cb01a203a40354241a4b637ea00ec009003a479a11dc0e7096202fa0f7c2cf015107a63af80be82d703dc0b5801081ef076470040b38e321c5c16881af02da0e8405980f702d715ec0a8c3e51b6903de3878aff07ca0abc6ab40b38e1e36a46b08e01033215ec5134099800201ae0598d3e803b002400e83e11b9d0076004815100aa007403584cb0b76175c04c80f703d205aa0f6c4ad216105ae01f808301de1c6438b816b015107a60f383a100aa374c03e86b30d8a1ae438a870f05520a443ce83690e0a21041a78791219e0e445df40f7899616fc2828dd3037201f46f08deb01ce03da04cc4cb0b7e14142dd85c10b5201546e987190e2e1c3c16884a503d20e8404c8dfd1ad60abc5828aff08e22bea04cc055037201f425681ed1ac2039c05f80990eba353c4209143223907b62568055037201f406d848f235107a626585bf0a0a374c0dc807d1bc2357c6f580d901ef12b405f8c430eba379c420914280d701546e981b900d608ec1d081e703b238cc256807d1c02039c05f875b10a21e6c14882a9218901ae38c87170e1e0b44252806b074207a407b8dfd1c660abc2bd8afe83d307646b640f78e1e123c57d8c0b055e15ec700406b9abe37bc6f5857b01ed007600481511ba61c6438a801d00d6132c0c4c5bb074616fa035c0e900aa06e403e816d0742079c0f4875b10a21dc43cd82910552271c03581970312061407c923283d305ec6fe8db31c66038c8de417b895a02fc07380e51b5101ae01f80e90106016438c86b90e2e1b0c054849f01f60594232845b2211007638a80090e321b1435c8717094a06bc03584cb0b7616fc2f1851d06e20072035c71705a21c6438a870f0bbe05b41d0806b0af6289c6058c2315fe023c0e48d5682db47b46f041519ba606e403e80011a76351c69e8d3f00aa039c25683a103ce02fc3ad88510f360a4415482af1a62431400080b387ca34da046c6510fe100e62b485e2803b1c6438b870f094a06bc04683a1003a02cc1ab8dd91b4a00e46ae40b38e1e35cc6c180391a9d02366f58da71b9a357c6bc848f03320d5c50c406b8e1e35b46da8e33007306642478a22803b1c3c5de8bb908e22ed2004c001007234d423086b9003a1b0431080391b4236346cc8d930012182438c86c50e2e0da4252834f02d900e6000806b1a821184004828900d61cd48b68dc10072374402a801d2312382c03e91ef0e1e021c17682a703c238241fa808d1afa03e40db80130e6621443ad80bf01b63832046c6b900023504004870f010e0bb41538029003e1b141ce406b80fa00743878009010e0bb415182a90c1245b40dc808d08c200046a280011a9a12e469d805500d502360dc807d003a47bc38780090c121c6436286c10d721c5c3d58621011a0dc405985a9094a05446968dd71b0238bc1458e291ad20d5c5f48bff17762f2406d839b0132138c82641518e2e1c6430484a5010e0bb438782a305520a9c35c86c10c4243340f0828902a205b40f787170e3212941ab8d831a9e35fc247860f18dd05b6304828902da07a46e5817b1bb105b60b68be883d3183c7108d6702f7123c5e6416d97fe11c45e4415180fa361c71a8297239a389c07c816c81671c3c004808705da0a9c00f916d0c120a8c154801d00fa06e405980f1099a0342059c7ab219a02ca046c6b9003a1eac866870f0012021c17682a70052007c15182a90c1245b4362839d016500763878009010e0bb4153860900021c6436286b90e2e1b0c25281510996132400e8d9f1b2e364c6cc8d351b1a366c6a8808d091e0dc46b8853106ae144c5e2401d8012054426484cb0e2e1c6430484a50e1e021c17682a70512000435c86c3003a35047058e0d0e6a3844704808d091e15ec6be853102f3144c62841518e1e021c17682a7003e38e433d401d80fa0074004808705da1c3c15182a9054e18248b690cd0626428c059808d02a2375c6c08e1f1c5235a471682e706ae03e428980db2195054618986b90d8a0dc4866807d0c121c3c04382ed054e078415182a922da054407c91eb1c6638946e48d6d02db0fd401c848f01b6025400987370ea9054638b8719094a48cc6c18d4f01ef123c62f40b3800201ac6a2408d8052007c36286b90d860da40a2814d02da149a035c0011a76351c69c8d3105ce00e424780db006346b404a40098d821ae43878009003a484c0dc81b7105e382c6e88de31c2a35f48af86510c4238240a8860f030230d200ec01d1b260c4c0bc401d862620ba004d11100120074909806b02f600c400084611a8100c636286b906e21c3c1d080311bae38ac6c040318d8a1ae41b880b308720e8407b80f100620d3c0f7403187421c3c46088c317722ef4239857b06aa194423a80f91bbe38f40f681e70b7e141404c813d0ed61da441888410e761e7c3b9801305220614018808d0552065c0528d6e82f701ac00e86c50d7200241b886c10c4205ec7058dd11c1238546be860f0ca2245a0bdc6b9003a1b04310806b24261b1400483710e1e0e840bd8dd71b0238bc1458357177505ee035801d24261b1435c800906e20e8407b870f03d205ec5dc41e98d721b0431081e903df0d446bb41e98e1e0d5c6bf8d8706aa19ca0bdc7190e2e1c3c5de8471176a05ae233849e81ef00043878d3b1a66)))) (q (q (ReplayFast.packedGroup 6 0x2ee41d87a48167058c055c05b11450266333849e811b017c22a4079836e0d4c3b240118f861f7a004c04321090016020823c800745bc001917f000600148cb868d2425000e00280010022350413e8011000a000c0048df5232e378c70580011a82017436286b90e2e02ec1b5806b1c2a194403c8dc1059e0aac1348a6a80f3385438a8df500023504077805d0d661ae402181f100f2095431681731c1a1c143418a911a2d01ae02e82fd013100260008d4101de465c02e86c50d721c5c1778279001202cc169803f22fa0dac90c825680230014008827d011900460358003000a465c02e86c50d72023405d836b0156004205dc04122f902ae17e805d0d8a1ae41b580998c32095a046c06b00020f8469f406b8372000c00291972222017436286b90e2e03cc04c922700d602ac13c800901660aa4169803f22fa01e40a7836b2322078488b879d10821da405d808d1b024714029911a817706e46c380530c9902ce13c80f314ad02ae0008d45246e3532035c00301e600148cb805d000234f413c806b007e43f2035c005000600048cb8d3d001209e407982ef0e2e01aa04cc68d000901ae169831a801309e402e86c50d72010c5f8917d06d5000e0048003213900260018009048101960b2852c803b07c41184009800a000c04c827d001100461f080f68013001400187150132465c00480410022017438c806500f200748cc84c70bc616ea032c7190e2a03140c4401da32e1c540b6801100ba1c6435c86c300f246642f185b90a5a050407b808d07d236da008c16d017605447004009800a0bf40018099232e017438c87170eda032406284cb016600fc30c827d04a6119c0f8849f03dd000e0048e0b000a465c6f180031c2a19440008d411b5a1c6438a87171c1a11a42338e0f0bc6127c70385cd091a3182004c011001201ac0008d45000a09e40018e2f232e37a40dc922705de44440068e29047e12cc05f8065003901ae029805723650076078827905de1d6c428879b0039019602e80648013000c002800900d648dc86f8db680d7465c0ac8da6803b46fc88b4009800a465c8888011000600240dc9227003a0e84006806b08c21c3c3d580bf00ae23643288e2680d703c413c82ef00ba1d6c428879b06360aa488b806583c218b41294037889e14b200ed197244e37cc6f584b9003a11846f3401d80ae0fd405f87590eba213c42087e50fa6003434083de801b03c413c82ef064500268cb80011a9a48dc69e40038022001417780010996002433d867f0d0218140018d411c1636b401b8e0d032a382402b83f5087e1f3c42787e509b213542e6848d1c1e11947034003800a0bbc00884cb0cfe181433d86810012465c88881b9000637a4714823f1c3e0b8c02b84af017e1d643ae884f10821f943e984d923a2110a001c1b9000a0bbc00884cb0cfe181433d86810012465c888801d04f203c4032831b055201ac17183a10156000c0068db31b5e036c1fa8d57087e46743e88da310a207943cd9116801b0b8c154800900ca0bbc33f860501ca035c924816907ea079488b87a1236e10fa001c3a105c60aa403281b90d0202fc3ac875b109e21443f287710f360a5488b800d000607940c58471006213540b4cdc7059235aa055c4cb0e1e218c3cc406b80ca465c6d38deb1bce039402b83f5087e1f3c42787e509b213542e6848d1bda11946f24065896a416a00ec0011a7a01946a38d4305c612b402b83f5229d00460088e0b1c2215ec7088dad0f1a3832008c01107c636c2008c005232e47242bd923d07c6369a004c4c90c3d0016002800922fd001600480010e2a1c5c03e80051a82382c6e88df500aa0b6c05580111c2a46240b58e0d0d26039c341801d03da1d643ae884f10821f943b4806b029e05a46be83532235007670a8dd10d821ae40db8d7d22be188470481830c1e06043d640119ba237d416d80550002350402c807d02d638340bd8dc10086098c00881b71afa0a0c8be4011899616ec2e08e0d01ce12b40008d4101de07b43ac875d109e21043f287d3002201ac39884d703a20aa4247801c82f7132c2df85050b76170407384ad05b6015403e81e304ba05ec0db8d7d22be38241fa8579087905ee12e81e301ce12b416d805503da434c3ac8605109e19dc33f87a90d020be48ff830c82d737d46e886c50d7238442bd83691c2220bc0008d4101de0b6c02a807d1c1a08ec3ad875d10a221043b8876902d635f407c8353030e04dc0cb814f03ad05ae07780590e321c540b4814b03be0d642ed40ab800a002484e401d938e3592008c4ad09961a0433b86050c2e16fc7048505228d001603e8009000206e46e9801d000a00446a28dd71bf638bc71480550966039c34180bf0eb21d7442788410fca1da4035814f02d23604055911a80d703bc8dd81de8023002403583e105121c5c38c86c50d721c1c6e78d2706d200441a785750fe20f74238871310b620ec3d28bcd094a022c15d870f178205ac57c406b801200741f0806a82d747540bf8a2101462f3207bc2dd0fe100160048241001200741f087151ba606e403e87191b9e001470281d91c02062402a84c71bfa37e40bd83f50c1e4532035c70f05ba469461f401d8012479c38b8009003a021c17c870f05460a9c0f982d500d603ac00f80d109960f8407b406b80120904004801d0e2e) (ReplayFast.packedGroup 6 0x17a422b47f18a861fbe26f847a8b5b020c0118015010a16b23f1c083010e021473a8f13055e3c523e7c03300c51f262d4847487a71f643e787c911c2008c0a2814d018e0f4c48f80c9018e03042ac876b0e521c9c2dd81dd0cf61f8c440817f120d1f8e0448087010a3c6c7968f2f1e623c2479985c70ca224223f0c83905e51f7e179839d08b51f6e1d784888fb323841e688ce8d671acc24442018e1a0eec10047d3843e0b4a3e7c37f119d1f2e7978f6503323a623e4c023028a1f2408b87ca8f9b020c042859f03a206ba3e5c37f071222923e4c0b3004605140b3814d010602140d781170e3e1dac465837311751c1e38388588f8f1d0423747c38d9e1bf442287c1902e0c0435184568f7f0bd40fc82528f770bbc0f8827304a50e960a084e703de11642964201851e1fd461d83a483ff07fc10086cc8f731b3410083b48f6b40b429d85ab0f5f1ffc40785d083c709840f182128f5b0eb40c9428b85da0b040f9828a8f5700ac3ca9033025503be0778523808643ea203c4ed0a46101c36647a9888e00ba3d3c5e908f11e963cd80d1010a0ed23d0c04b02591e7e3288442830b06dc07c818481234394048479d87ba0c323cdc08705ee03422b9c0530ae51e66027802e8f2b17c437a86cc8f270314061867a864b08ec331866501590c7619280c306391e3e3c78791876e0efc5ac478f8de21afc08b81ed076e0f0c50b83c113e6087c1bd89de8f1b0f0c512478b86a23b223c4c5e708ad1e1e26e853508f51e162cd81ee8f030bdc1ec477f888a20a23bdc7270e491dc617987430d151db6364823a8ed71bbc84947698e52424a3b2c33307691d8e3f9881708b61aa423744d78fea0e6c26b47618dee14c23afc3310e751d7637b836a8eb71cac2f14759a11e11ba3a9c2f3075e12523a8c8450df91d2e2ad81ee8e7b10c411d473b8dee05041b547378a66176a39ac47b079e213437e47338aae14aa398c80f0b9d1c4e1ef83128e0f423c23d4705881e116a359c39b0fe91abe2a0847a8d1b0c4470e46738d621c9230fc5890c3d19be0e980d08cb7156c2ed465998761de232bc7f5065630ec1d44655a30e1bf2329c32b075119364238828833b07240ce462f8bd2125230fc4df08ed185e04180eb01a11836327860707fa4182305c60d036e182a306c60d1d5a06fc798460d837a06e40e08eb28c1706ec0dc8ee08c131ce43e840d981b2124401d809480630364248803b0061180e74184931ed500fe01f80a68bff040c0c945fd8cce129a2f0c5690bbb178438f85dc8bf71b34839802f0bda08d22fcc0fd0346064a2ebc0db0076124c04a45c38b8612c425d90068b874074257900a8b670bc41904405880e101436645af8b3a127a2d6c12d0b4606ba2c1c6470635160619881ec8aff131c046457d808a02922bcc5a10e4915de1eb857587b215c619c83b4826304ac09880ff03d914be2a484e7214914961f7843c86cb03ec0a6435d86ca0d7436640938926024a28fc5cd0399147683982308a370fbc21f4401882e0c4a0f5c35303d61e4c15243ff88020ffc366451581de05bc288c04121f5143e1d9830c86df051c37b836886cf0d9c35f836e806301ec018450d81ae4572281c04d20cd13f608d852e89f71c3c84344f981e6077227bc07b24c91386000905280cf0144033406380a2018a034c05100d1135e3848658892b1c2432d44898e12195a243c7090ca91216385857e88f31b442fe418580fa061204ac07b0129110602b8440887f015c21f409180f60242221c08108f110f602b843c8487015c221405580aa090a09ec053027904e602981388277014c09d413780a604da049c07b0125025e03d80968907133c24a43478daa0d1a240c6d309f911f636984fa88f71b4c27c43a58e1a0e9223bc70b0b0511d6385858088e71c2c81b43a98e1a0ea21d3c70d074d11be36984f688cb0f04815445f8da217fa22dc6d10bf1115e36885fa800b016c00244559092208a222c84910310c0642b83008877215c3bd4419909e47f220bc7c90f8d0fee3e487be87f31f243da43f78f921e9a1efc7c90f010f76409881087b7204c40243cf90261fe21d9c8130fc50ec6409877e875f20ec41543a190761f821cec83b10350b8e43082e28737218441243718f861fba1b0c80d10650d66406878a85bb20c416e43579062202a1aac8310f710d2e4188784854f2144153432f90a21e22189c85f0e250c3642e87128603215438942f390b61c4a171c83d0d5d0b763d7832e80271cec00942a78e66004a0f5c05503d50a9607c805321ed0a8e074803f21f50a8602e9190853f1c2c86b41fd8dde07f214bc087211102b604180ac8153020c054425180ba094214ac08909050a4e044848684b3017412c425580ba0952129c05d04a5095e02e82568523021c153428b810e0a7a13ec087054109060439046847f021c152423d8e1e0ec20a2c05b0289052e02d814a829b016c0a640a78106029a052c0830149052602d8148828f016c0a3423b8db2180a0f7c6db0a0507b636e834a83c31c3c1d941d98e1e0eba0cac0852069063e042818e832702140c9418b8dba41ea0c4c05d205d061e0008d4c830700046a54181800235220bdc0011a8d05ce0008d4282db000469f416b800234f20b4c0011a7505660008d3682a3000469840f78002350205fc72d0e49)) (q (ReplayFast.packedGroup 6 0x1884366833905410dd636a8d5d078e27b41ba8a208d1b2eb456c83751809067e144846d0d1a13140cf871f0d260c5c3218d710c72348a6b9c38515a135c618b8a7f0c7235be69d8ba31a83306c66f4d2d8e1e0eac1ec86cd06da0414278460189de1b320cfc4c508fe03340cf82c30952180439589db88c6176a300c19f058612a4387877b21060a24236860113b634b42138d4a9a67137c699861e9a5b0c5c387877b1405276e16184a9062e1c3c3bd8289084e2eb469d8b7d0ec234b44ed4d33a11611ba300c2c309520a6c0448d32833f1c3c3bd829b2106022423686930e56180425480a1005e18e40cf4d3f81f60db2688ca7b07222e6a66ccb91142a2e1466c8bb2833f191c0cf476189de050c3b0419f86820a64144819f047a0f646888d238daa34fc5014d119a76040407d876114fe2df65be8a14833f022c14481771a22067c5014d119a76306c6a046018936180416a804f1a451a36044860700421a3430383fd081635bc11d82c51a2135be14d86070036348c30380210532022416a809d01a134fe1df8d3e9adb2e2c5cb8bab0f6a2e0256bc0e723ed280e1c2838915ad276e50989db0702280a688c4a90e3e3442696c3c31a592df61e18cdf17122e4c5d08cd916f91dee36b877a9a4328245b68b7516d233660e487b496df006c69147799a422dba0cfc3bf0daa337c64b8779033e33623bcc7790ffa187c1c48cd28bbf1cac2ef486385ee218a53fca7f175535a61b2817488030efc20083ea982f1b546928c169acb2d4c1db8b6e955f0e145574d61876e2d626afc4d70cda32723a0c7090da61d026aeccdf1a0e33fc33684d69ab707cc11d4d578dfa1b8c5c24d51871230c26a7c459095135362b385da9a970efc36a8d3e9a93337c65b4d4786e62fea6a2c373180534fe66f8d3e9a870e2468d4d419a5a2eb269fc3891a1134f61c28ad898370f0c50a4be186e62f8232bc6d50cae306a69dc6cf0da62dd21d4c3130ea60fec35583a916b134e61df8cdf19d934de1c48cf29a6b1b442f483c30ea534ce214802e8ea71c243a94d3185e60ebc41e8ba89a5f07242ea4d2d99be2e8a326c64d10a934ae6908d2999be325a693c69b06011dfe3bf84569a4b0efc66f46018c020b52691c647046534861df83c314112dbe5b78b731a3f1b4466f4d1383f20bd41484b4d86fe2d32688c69305f2188c33f49918a762642685c1c90335337e38485e90ea5195e386865699b30e245284ccb87122962405c6d3078e202a636c2f90cf52d5e386870916ad31862a08535170528161e183b7140931461bf8b5094ff0e4453f44d78e12135a621c7091759230e38788c280f3099c03c473f89761cfa61dc54d074929161de8a448fe316243f8489187262242428c6db10a1078e01a81e28127036c0494c3785e2370a3a5c59b0e9523fe2d288fe8f0f163c3c344f781aa13da000c00120e130d619981d884c3152c13045518e521542120c2f5048130be354847698530efc17942bb8612410415d4c2786720da25ffc20d08ad15762ae909297e315240f74be98cda20f441388350d0d2f6e2ab852897ab082c3c44bc585de095a3cbc8170f2d2efe014801704652ef60f8825497771b2c1b64bb9866608f2139c273216d079e1f7844080ab079c02a4bb7809604ba3c6c3b70f192ed620987a696530e2450a4b058dce1b8c68a4993932616344944aff81e6177257dc78908ae17a4635427f84fe03c41914a99876a0b0427d40919936104c63640338066024254bc45f152320e434340e98b9a136201fc0e9007d29ae59784131625295e0f98230948b163484f4a258d9a0ffc500c5f3005d27364c1897706f2275a337c1d10cde16d40a3429783f20a5a048c0d50122018a06ec15d01ba018a33cc4c30b7519de33b80cf0cf1012602480a4938f14e429e853f19211cfe03e80570a0e06ec39f8524924b0efc19490488f3b162426f846e8bab1e742ea491b8abe075a0f4c2db03d114c63798530874b1bdc1d249179cc2124472149158b121fba003c7d5228241f48a980070271244636386bb0a59242616f850d80fa1432480c5e708b523fe33380a3095123863a390f10879237e26e846e84c31bbc46c425d84ba098472b48d980be016c273852c91af056c72348d386da0ce41eb48d185820c6a332c66504521db63b681ec919f1b1c365820291930a4419c823c918f24cc1c48924918b07ec12848c3814a413c054413d836e03e409e48c181d6069405248a589da228e20586cc913b058c0a3405585c20152448c38f070e2a0a440c54f0bb5218e337884090c30bcc1d7848690bf0ebc401485d80b6051c01180d090b70174129802501a1215e422881708b5215637086fc90a3139c427c6f70d9921362b090a4909317a422d48418b3e177a41fc6f70a4d143e08681d6890716442878482907b19b42f584869077199c05182d09073111441b48338106021c332822905a520c62b29092905f1ba42f59048905b179c3689048905715b48494825904a39c42468e6a904b123c2488ee88eb3103c3ac45d18f3a17423a0c7410f0d208e2aa876a9037159c84945518aa21daa402c59d100920661e7846e90271694252481182fe0e9a407c07702e9201632f8804901b1bcc01b480b86260f7c0cf480990120824107888e9013221410588b2900b022404184a48ff3) (q (ReplayFast.packedGroup 6 0x18a46af4a5b8c6e1b546528c1f0772357c3128ca68c6f1b5431b8d28940b30543da8c108fff31ec3da8c8e8c6f0ee460b4495940a18dc1c4828908da125436987ff09be0efc2f2c7090da621643a98745211e179469647ff99d218943ff44958da61c2452d84948f431e8409682d500320bb41484b57805200ac1488a53819e181a3ffccdd185a17ac1dc87528c6f0e243ff86371a351ffe671908308da30bc67a47318ffe1cc2502c28908da2d5c5d68b91140a294c3698bb11ac234c231bc5a50e5235321d4c0cd075235941c48d3d0c6e329a69ec6d5051211b43218c9f192a34f460e4d65851211b46b286370c762dd46b7c39114e90ea60cf80cd07520e241d48d6f0c6e18ec6bac38515bd35be23682890c8a1b4c1d483bf19be190c6844d3d8772337a1d4c0a31a7a19146b783a909be1b4c144846d1ac22e7466f85410ca62e8c3118b5590aa2ea21d4c6d3051211b45aa83b70c720ea26b7c6450da611b41448d611766337c31b8ba29a7b169430685df019e07441488a5d803200a40964645975a0e243224697803608ca322cd1b0c8a34f2066c19f114a1a5c1c480cc94b70ebc614443587162aca066ca5d114a1b54144846d086a0efc69480cd194d10d6452829b0042296c066843519a70e1c4eb4a5b94ba2294144846d14b6281424acb4719a620f424a85e91aa333fc3198d25870a2b4a669c6d51a4a341a52dc6d5077e296a557c6d5155d332e356847694bb29741c488a4886b022408a8109005e0ff447f40cd8b4a1c3c14d80a30042310421a40218042033252ec8a514ba328438586d50e1e028c2d2908308da30bc67a8c41077e1fd43fe861f02ee06bc0e88387139d310636b87290e4930be05185a5185d30fe3fe83bf0fe930be26f870b0daa0efc42c87f5211e1ff430f902d02ee33040d787f108f6274429981630a512b06276802e94bb33841c2864915811a5e0cf88a505360a2434b8a5d07121694387877b08da2d1a5a4c14117b52d1e36a8d251a112abe6928cd294bb067c52e88a4953705dc30f4a5d87121694387877b1a3522961448a5d175a2e445bb846d140a12542f588a4886b10d447f4a5d851211b45d68b9114a628145bb4a53892a17a45d14a0589be20a4847847d13b7103c47f497186fe2d1a3dec37f16911abe1448bad16ee1694357872b0e03276c47f46af8b4a1c3c3bd846d1722137c5d98ba3173a17a424a8829211e1aba34bc5a50e1e1b6439280a30e56195c2118435019b033430346578146169425444358b4a022421184350c0e00bc062818d035e04240ef4653908a1fcc35744d783a20e4c4b843a99716337c5c4419f833e0ea41df8a048753067c92b8d1321060a2423683a90daa294c32b8aaf0e02194c52e84d70cda35ba329c7090daa194c34b84d70ea605fc33685e51872188431286f5188a0de45e046538c7a2a6c0bf86530f7a0f6c30f8ca495373104320838b15351c0636a8cdf0e121c0434b817f18652abe36a828908da296c3138aae94b7337c66a4657833e0ea46718a5b051211b432b4b538dde149a32bcc3f02fe194c3de83db0c3e195a529c6d5051211b431c8c2f19be325c31c8c2f08da0a2436a8cdf19aa294c23682890daa337c5a986431aa1184612f8610985f328467182890c86332c236918516a705fc30f908d0ca5217e23e8699879e20721d4c19f051211b45ab83a916a62dac5048b7302fe1a5e61786970d32125442f8476985f1fd43a987fd185d0ea60cf8b57051211b43698a15175a2e441d4817f16b1067e0cf8d71877e306a6b7c62714a935761e18a0e914b189c5d44299877e1de20cfc299033e22946a5c389194d22960cf8299114a0e2436a828908da346c38488590ea61d1484785e50d5234b26a4c6c70d76149a0cfc46d033e0a644528d3b18862eb45d88d318c4e34c26a0c103031d34b6355834708fa0814207823a9a5740b4845878692ff16ac2e848a585320a2423687411a9635ba3bcc3c314251d066a18bac8e03337c529464d8a66149a24cc8a50c0d0c96326883c8533067c19280cd018a11fc24c863d05311a36207847c85331ca438f829b0532420c144808908da1c04254808b014200bc69687790daa25fc69586d5077e1d046a484ef0d1934b66968bac9a7307240d04d2d877e1b546718a5b19ea1c2c0e48d238e260682380c49b0e0131b61e7847c97c3179c3ef47018c9210a41918d4089330c9423f80c50dae067c387908308da1c9424e84990c7a0a2438087790c62348a4bfc6d51a711c063188bad0c920a6c2fa86d705320c8c3df82d50466010c23585550e0215b46968c2712fd2abe36a8a4919ba0f1c1bac5eb0ea50c960cf832506e91a3637785550a4d0c9638f860707fa12a48418c6d0c0e102c2368299053610241fe801b01160b1419287290dae1c3c14487030dfe149c36683390d1a192412886211a461de2346c649175a33d41df868d155e07245f08787212206821bac19f0dae1c3c392849d0c920dd24bfc38706e625fa691c6d5077e35721bac6070816102400d8c6d0536420c1ba86251a46350611982d493d30e141b98a948d1b0e144f443758c0e006c1fe840b08121b5c14d82990e1e420c144846d0c7a08cc16a832301e211ac38086cd067235041ba868c9a830a242368bad0ef31de45d186d31a81348e36b870f0dda) (ReplayFast.packedGroup 6 0x1cac357859d0e02202a357c46d0c9e033c357862d077e1c243698d35061a0a241ed861f02ee1cde2bb81e08d5f335462f83bf19690e86395801308da28545d18b910b3e162450286b707421abc47f85db076a103c29981771a650e865c884df0b1211b45b38737074134ae0bb82890769033631c80cc9a23137c3e34c2f88261d8a322c3c51a210a3669687f708dd0336066846d051a2e7c32287090da60efc1c48b4705121fd43fe83730c3e30240bb8570973f0e24674428d8c8a1c243698af517462e445d983c11a3e31443fa828906721ff414648bd87820c3241dc46d0c9a0efc1c4883a914b15dc3d8483b9a122d146bb8c748c9b2bd41e08d788c5f16242c78b86892f16242ca858f18ad033624b862f0c8a202c066838910760c5c6ba46458b12163c668462f8e121b4c23683891a1233a463a83bf0b12347c42c8289088a30bc5da4497802611b450a8ba317222ecc5ce858909be15041d08b67114a20ec18b8b6e8743104c23787f7073a0e841d78bb5092e18bc102808b05120b4a009c0130c8918ee519863b0c0d179657c8b23026a258a009c597032e22f44058013210611b46c1864d1466181c0678b9f0c761cac1e38597032e33a467d84df1a56179466382890aea0dcc3b08c088c9b360c2cb8197117a202c00983c721061c3c2368d871a6e342432686d72079193638486d3210611b46848cd519da2e7c26f8d2b0c0e216465b8409211e1bbc326847a9b0f165c0cb872b0e4e33ec6748b471a560a24663837318121d846b94d8581d602926c1c389002535ce19c8d31831e0ed245ec64f0526033c016802b117a09f406781970ae9160e2c184c4917b0a4c1fe840b0056193c0678013078e165c0cb846d0aea0a241c488bd098a0c5c160823b0c8634c269acd1f06ea33fa698cd1f1ae522f623687270c72165c5a34013802634c216ec59d0bb50a3654d83b48027165c0cb839908da360c69a880b0c5a0f0c57a85970da6337c14687090fea1ff442c844500fe17a45c888bd1752137c30f86e106fe41240be8aaf10920b741088411002534d60cb846d0c9e0a4c067802b1a6a0a242ba4d358b2e34d22bac18f0ae9360e31c8ba28aeb15d40f04d778e1235da6c0c2890c5d35fe1798859073a1d141a386ab08ad2d8e2cb8c4316c51206240881c9afb08345374d218b2a1c246904d7b8e461c746a64d798e122d9c5d18d778b2a0eca6b6c387133d35960e585d49ac31bd41b647c78da61f1a6afc58f149d34f637b81410a5534de1e386d30b2e34443218b449a63190c5d94c27852e309a696c39d1091011e02380ac9a530e245bb4d2187820ece20986d3061a216466f83b3088a125c1598bb4914710244514b9f818a2e7a688c20f155d28ce016801b146518ee06780c5098a18ec18d47df8bd21c243ef4ceb8826116a65ac4130bd21c2436987de991f083c5da4b6395de0f245b14b9f8e4e033c84d84c4857b410415e4b638da62bbc5cf8b630826023c18683b3092d28ce20583fd047618ec1164a319466323c51885911475323e2c98599189128ce2ca858f0b2e28ca63dc047014d30f65208599189925c61c48970985f081410682cf062e2b7a60bc37317e92b366888389159906761ef841703920f0c1da81d902ee0f2c0ce83eb01160c0c1684c1587122eb2608c33918a112061e78480977f0e245a64aa3870a2a8a539c39114e5131626286928f671ecc1fc83cf06261a9423e4ba18e1e0ce43ca4b6f87222a12566c38515992d5e1b98bec95072a0c1bd8b4e901718e4066880b093a0b441698311092b0c5c5df84950aeb063c2ba449583b2078419f84950465202e066880b0e56177c2ed8a050d6e0ed431b856903ad202e066880b03c20ed419f833907b2033c188860716de0b3a405c70f0ef60334841846d02ee12540c7802b0682181c0ec80cf07960f643b0880b1a9634845b5480b805203342368c1116ae34dc5d0831704660b4c04583890e12202c5264b5788da03346088029077e2e84181831704660b4c0458b5707120e144f54c1199b22e725abc1c9033a2d5c1f54ba1859e191c5df4b7d840a2aba5abc43b0f892abe38485e914b741d422b48618e1217a44304a058e1e1c924bfc42511fd20a661e8a5902fe3382287c4330042168414d850f0ffe140447f47ff811240cc0f783fd0ef30444017450f8536022401084332066143c218874b0ef11e861c989d08ef3143c2d087790c721b6c38780be8ef30a6c0448021086640cc2d0843103de1b6c38787030e49143e14d850f0f4214bc14d828908da20a43ff8533140a0e2450286d50e121de455785e919d6294465a83bf039225fa502c3a916f91ffe04487fe8f430a6c3d0850f8ab602240108433206616840f785dd07fa181c01780c50a1d1e863d085a10db61c3c392872d10530a6c0448021086640cc42647ff804210cc81990a48f43168436d870f0e4a1cac3d047798ef21b541df87528ef30ea43bc87528f431c3c2d0877b08da1ffc3d044338b4210cc05084a88fff1c3c2d0877b0c8e280a3d0cb97142207242978d6c8c6f063c062802b0c0d125600b818e886b20a4222884887531b3c3688ba0833f42942b18128819b420c144846d033e169405180cd07522d5c85981af03861e840e8817102c614a424a8ca116ee1b54644863714b61ffc50284350772)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67e2a58b52833b004c36d870f011206742cd872b0bbe176c2af8a530c9e0a4c067802d0056006c6968128833b06745d9819d033e1404149801b005a193c2368433098a18e40f082890c5a1b541df8d1f0ea617ac67e41e18cc2033c0f0831704660b4c0d387368aeb0e1c4d945018a02162c2c38c628a03333c2c88c5c83c3033c16881e1034e15da0f0c2d1034e0782262c19f0c9e0a4c01580cf033a11b424d8575051218e45a344958d560d1a219c19f033a004c219829302322d8c32780c5098a34242d1801b0152077c0d781770e121b541df87f50ffa216463a8b45041e32d43568387207226ca219c19f052600b432780cf04fa00ac2ba419f833a2ecc0cf84950146197c00984330daa16840ce80210e1218dc47f840f0a020a6c1698205098a1e9c1ce8c288c6f004c32b8d08892b067c009819d0929188e61381d8892b0efc36a87090c461254684863710b21c1465a87b1841e2d12382c329181118de5ab8587182d1256519833f0929188e1df86d50e1211b419c84951a12131442c87f51a3e1ff41448b45076a083c0bb8cb5199633a2262cce90b0e33ea24ac5a10cbe10c426284a9034e0ed20cfc0130b42197c0ce87090936067c311850f092a12a404583bf09361b5418983df1711188e24d83bf0daa1c2442c84450bd2188c38285a10cbe02242548045014a030c31b869187b21ec2311c46d09360efc68f82891ae5086e02280ed0149067e0ce849b0026197c0cf850f199a35cc6a385a1092a35cc0f7865f0db62814219849b00421c3c3118691059e086c50186070056102c094854d0df21b3419387b516ad2e2652f8d3919f51ed636a8709077e331c68a8c0909c620ba24ac4310929126e24d8ccf0b1a293224dc5870b26291a0cfc013033a32fc684419d833e0a4c016864f019e004c36d870f0112126c1c4819f0526006c0168021002611b466c8b89033a168c3ff81191a422e445ce897703961ed42a48b84833b17dc0ce4b898712004c6af8389033e193c149802b19b22e2406786cf0aea0a24236819d1836188c1ba8ba8971318e45c44cd98712067c149840b005600b432780cf002611b413e8d2119b204643878b91173a31444bb833910a2072c3da8b8499b3033c2ba419f8026067c014802d0c0e033c66c829b12fe15d266cc013071233646afc1190d5d067e00985a10cbe00846af8433033e028c28084a8833f004c04480210cbe357c21990330712294c69a850f1ae6280c303802b033d29de1c88a769ae70ce46b980fd0769357e009838919b2357c6284d8787822ba26c1caf5173a25dc6bdc3c11ac935e65c885871739357e32f80210672352c0c68d5b8b420224091802f07fa069c2544d4b876a08f417b827c9467168432f8021086228cc2628d4b0952181c19c809f14052e265c485871725352e2d0865f086228cc26284a90c0e0ed404f818d20f133661c48cd918a134de06783d899b311b4009838909ae294c69a8709210632fc5d18d1f051217a466c84eb1ae5336626b86cf1a6a216422285a108da3364299870503dd336626b86cf1a6a216442388551a6a2e745d4839319b21bd44bb854d0a4d34d669a8a0d0b1a2e1a69ac5870b26282a690cd210b0e164462f449b8b361cac2ef849b1a5b068c392866104fa2292690cc650b163342533c20f14cd333636584eb1a61294e2d0865f0db61cac50246578cbe10c432b44c59466294c262491b86722142280c5010ffd195636786548937166c48d44958cbe0ff424d860705a20b4c0678494997f168432f8431146612a430380cf018a131405280170ae932d63a2834698df1b84637491b8e5603142ef891b0bb530466088a350b222932608c5990b26318a5cfcb9f18ca2f462cc8a4e973f16442c98a3696e72dcc5b0859914192dce2c88593140d06761d486610e1211b45b38c1b176628545d18b9d0b32347c1898289182206725b1c65d146529fe1c48b7294a31b5464b86451635004e3218012947732242c58c4e94731b5c38783390de21b32262c4c504f927be4f785870b1a28ea4f7cc810b2628e2009c0131a9627ba508c37317a1280e04480cf08fe00bc1ec834103b127be0098b7691870dcc5f548c199e632fc8168ce09033206440e486389be20ee26e8ca889af0f0c1e089ee8743165c6af401380260e846bd84d68c7716242ca8c5889af004c38e865f0742198432e846d0c76350c5d58b6309ad202e2c4859516bd19361e2820f20ed0e8632180130cbe197433083a10c77004c330865d0cbe20ea009c6430025135e50884d71081004e0098740898b17bc6ad43a1898a338c6818bad167e346c67a8c730e16137c1e283a08b07280c53f44c58b12163c66643a18a8203ae20987c6819b1c3c82740138c86033439580130c761b643958a050b3e16743278293019e1314015840b07fa15d4160823a8027033400983a10c9a1cac405859d0bbe03ac06780c50b05202e395846d0c9e0a4c06784c5005a09f440585890b2a0e2462e480b86061cac1c487090da61c3c405859f10821c940e186b703b20f2c200480b946a27fc6908a508e0316242ca8c5e8c9b0334009864d0b3a1c042ef40eb80420224303860d003603ac46188c1014a1adc1da886304791c0650a8bb303a21abe1c989768c9b0e84236864c874303341d086af0b122e7a357c0cd0742) (ReplayFast.packedGroup 6 0x45c31389cb1af62cea640c4df1686316e1e0870698b30f3c23d4b89971218f4674468986121a2441a83c106012e265c4863d19f52e265c4819d0c7a18e43964b898b0e28cc010863d06ea2d14653833307821b4c3fa87fd17d22e22624c4c30c9d311e18386869853045c4de4c2789da1b325f4c17717d1306e08b89b4982f0c243f04bf186662fa627d818a97a71ff423a45d1839617425cbc37317dd1e061da878104792d8e3368cf095e70e14567482f98ca2e046684679884e127a1bac375172200841ba882f0cf22d945cd8c431a76125c57983c105e61d0c31c8baf099e40c2417c37500422e745bb8541004219e41ba8d3b16ee310c24b872f0e0b0c341e787ee86eb19e41c48ce9077e008424b850116c6346c26f86d506ea1c1441743758a020c341ed8b8902ee0ce41da828918ea11c41ba8b96905f30244178b978c4e34525b1c021194d09f60f9827c892f125c5b1447389be11ca5c4c61f18ea11c468d4b8189be40e25b1cb630b22161c6234b639892162c64047c78d3e1f1a519c70914652d5e1df83c115e529c61bf839114e12d4e37286e117a519e60ce872d084e19e25a7c58f0b12333a5a6c385129d19e62d2866300422d3433c849e969b1694331801295e313743e34ae18b1234ca460c587190d1ffe04280251a95004e009849e88571b943708c00804310ac010475387822b82398c97506fa2d3a010c63d004110ce5c885ab170900862d1843300411cbe1e08af48bcb0f0457740bf87822982010c639024a046405f80210bc919761c9896c8bcb2ecc2f2865d173917966218b9d176617943678d57108a0c043978b67099e360a397c3c115e119762a3853b12d102fe31c80be8bcb16442c38b5e8b5b03040ef85ac8bab06346a545cf8b9e3fac2e68f668b9f171c2e28f628acb3d947f485c91fdd0cfe19f8341005d14c60ef81ae8a1f0e241b9838713011406385870919c1102e1b98385152509f6176827c86ef1fd43fe90388653139c2d18bf080430ddc21583890b461c3c0108d210816317c674822d065232ac67384cf023226d429e8ce30e121b5459683c51ac9102e36a85a3081614cc0f784e70232140428783c5164614f44b1450f8a6607bc27384db0a1e18f4663450f8b5614f4826898e8a03330429e89d08817168c280850f078a2cfc5a28b43161e08b4267847108162c8a287c5010e161b542d1830d07ba143c38586d50b4614c42b285cf045a2c8c4608cc48b9f347426781190baa072c4eb456598ea08b462a45318e161fd43fe85ab205a174423881cb0232263a287cd1b1a3231cc11684cf198216ac2e745018e161b542d1870f06520efc63a8d1b0fea11c43fe902d198e10ce2738bf080430084397440b8b561cc4816437980a644921bbccf516660f143848cd100421b542d1870f071233ec1948cf90e5e348463282f308e20ebc5a643298cba1dea11dc37317cd08b6273854b03dd008633c83430041067636c8663019902fe36c870f0cc6169405f4021833a168c841802114a608b4194819f04760a4c016801b0812102c3ff8a390aca0d945a18b2d1646179458785ab099e3bf2194c22d07122d12116ca53210610cc38486d5033a11b41e2822d033e08ec3128d2116ad08ee2d186d90e1e198c21887250e0607bc25481a70ea508b60ce843314a614041e287090daa11b45a982f306261fd41d783f90ffa08b48168378845b420c0ce846d16c620f411682930056102408c814504760ddc4e6423b97ca14c4600422d8e1e198c218850f047608141168329068d08b636c8be51802139c31486f3024608b25b1cc071a3a0e0c08c89d496a7161c1bccce906f22fba280c3c521061c2436a846d0a02067c3128b5316af0bcc3fa83af0ffa2d5c41e8cdd205a32f25abcce7205a33125a9c62508da161c6738cdd06122fa2280c3c50b461b6438486d50e1e11b439687250cc60a4c2048ba10a020bcc1d783891a3a20f468a422da0e608b25a6c83d0c4a33c2311c3390c452d1e1b98bf694a70e1c08c89bc8a03168c36c872d0e4a198c1c4850094671c2c671491b8daa32d442c4433877e10cc48d8cf519422cfc2c786d51a06338c107870b10b211143c48d0f0c621d02501c70b1a21246e1c4863d1a35230618488a5899e1dc23dac3390de2188a3bec3090d0d1d4e36386cb081213ec149866304751ab60478d588c6f1c3c017833f144910ce2369083071218dc1498409086633d231bc38919ea18dc4268d1a8c6f11b467184e70daa161c1df8636886710cc67186d5077e1c2c356419f89ce067a356c7f50ffa40b468d819f198118de385830d07b640b4660450f8cc6008436485ef1a9603f46ad818e87530a5c1b3419d8112004c36d819d0b361cac52986ad0bbe176c32782930abe033c016802b003604a413e81a3114906760ce8bad07520674009838919ea10cc32186d50526102c2368ce10e160efc3fa87fd118218dc6a244338b22161c62d43a9833a004c236865f086618e43be8b8b17562e5c1d485870f6a2bbc2878753002606744bf8aee8f6b161c38583c10fea1ff4816852f17011df60ce80130866350a3a9cd7316991cde3be83df0e8a0c4c353c6a7068d1ab63308a048caf164c68546378e1e246a262c5910b0e3162219c6db0cbe1684219419d8c860672219c72714090786107820d14d1)) (q (ReplayFast.packedGroup 6 0x67426282b519aa0fe46348d030866190c683443397461b543fa839b08e220f46a843f999aa131408b81251a060fe464b42b587822cda0cec19d0c860ad21fbc3bf0e5d0ece36885a3045a103c3ef434188e20eca192c14706da09dc00e419d813e28cc0ce8433064a1b4451983f7161e2cfc57a8471077e120c207841306822c6a1fbc5870da228cc18483c107ee229463943f78b0e1b441e086450da228cc5b38471090635dc207834116ed0c9636883f7161e2cfc591832515e90fde2c386d106120f0418987f507ee1ff429e85d1175a3304107829f20860dcc0bb82890ae230122e8c3090b0e1b441e087f50ffa11c48168d77170a31fc08c83731352072c3d7453d96ce3154107829f08ca0dcc0bb82890ae22f32219c09f033a3484596843317210d062d1822c864b138c2d583bf2099067604f8125092e049408b83330da228cc1a0819d161e2cfc4b18325163506761e0830106261f141fb819d0396263c4e8882f133d0d0608b8b2d136a072c29e43258a861e7204fc0210e1e1694699809f1a0e027c0108a330682174408c8ccd1a062cdc5d186d5064a19b46a845d18682027c01089c3070e2e8a1a0c09f004228cc08b8125199a0d0464b8d03022e0fe63698b37138622f41e787f08683333459389ad19060f040e586d30681027e38785a51a66027c15ac6d119ce2d0c68c8587117a0f3c15a864517610ad608b812513aa1fc465242ad8bd21a1c15682b50efe34b204fc6d10042027c51985d1022e0fe459f8b2d15ea17a42c383bf05e60e745ff86338c9229ba1fcc1190ab2045c36886ef0b4a28cc1e083090dd6161c18083130fea0bcc41a83f707f21ff41ce88030c66083c23283730f120a24403817708e6187c2d489251a1e301419c814121421874294492588da0c241e086d106260fdc15f808b05e60e743d3891b881e1282403c3b5064e0d1a319c6d1175a2abc343820b0cda2a143198ba890072ddc5288ca08dd72e44644858f08651746368809f146617442c386eb1006258c57a83bf10b2423c29787f11635200e375809f0ba2161c3688a3307822164847852f10061fc44e8864512ed200e6b68b768fef1bbc2d286d709ce08b4130812319961ee2375c5a50ba228cc09286eb12c619241c78a6e8dd70ccc2c386d107820c0418987f50f8a0fdc3fe819d0386072c4cf84df0dd611cc0bb83b5035e0a243dac08b05751bae3688859211e171c23d45d18da228cc59689b5039614f41c38b908a7b0f040928c890b1e0d0618083130f8a0fdc0ce409f813e05dc38785a51a6628cc01083411a0e2cdc65b8cd507820a7c2c38803100e0f6c05d8417061a1b545d18117033a072c4e143418682045c368809f02ee28cc29e8b23165a2bd42c38c3f053d14f608b892507821b4451987f50ffa14f45c8829f170914f63688433053e191466044338da219146714341813e1b440bb870f0b4a34cc519853d0fee10cc1df83410b0e17421a0ca330fea1ff41b986eb06120d043d7c40107960e1c3da89828a7b2c8c59689630a7a161c14f85ab03961eba3fbc6d10e1e169469983c10fee163c2c3812519111fde17983010fea02ec3e287fd0dd606741a0c1cb136a0a7c4d4419d86120fac0ce83408dd7339c14f8cc486831fdc232409f8682027c01081170dae2e8c1b98cd917f90d06368809f022e28cc1a083bf14ba0f2c3da823d064e1bac107891b124b163c2c3811919111bae3688a3315f22c8c59684e30dd6161c49285e9167d297638785a51a661b5c52e8cd986721bc408c8b8099030e145374a5d877e28cc1b986d117de301c57c85870612083c17984010176070c15f808b035d0d065d68af5170a35e445e83cf02321e1c5bb409f94ba1b2c35f8333068232042d290a5025a027c2148cd9095110ce4bb8b850a7a10ca2e8c387136910ce36884330e5e25dc6bc85d0990315846404a5d9a2213ec0c5884d14b934ce32f877a9a5b17a42444d119a9600a435e83b5052e1e04685c14706d933c640f87f88f731c3c3dc8d4a99b31c74849481f87ee207a15dc3c1057533362c7858719052dae2c7858716d5332e210833e8fb70bcc2f487da997f36f483a4cb587b622f2640c5a51516077c09681ab018a006c21486070941297652e8d4a98bf0f045934ae1805a13c23fbc20503151e7623884130f3a2b843fb8177075e36041da4c1b955a0e3c4cb4af188262bc25f4c6eb20912f9e368864497031c3c6a583b500522e025c4c40501192e0601684f103fd2cee3688aae88bf104c3ce869908bd131e295852d098e16ea545c1af008a04b24e7c0c50b7922f638488bc93630f3c32a869f08f526ae2769050905f0ccc1e087f50ffa2fa45c047e197ce0df44d547c982ee1f223b8c37d15150dd608b89ce833b0f2c1448c34804318e40ce8020864b0c241e087e08043008424b832517121bec1ba86cf19262ccc67a833314660f043fa87fd17d220ba192c639064a06760ce8b890df61cb2192cb890df60dd40108497064a18e45198ca1167e31cc68c8541099e1b3c6bd811713a10c9631c8021092e2e2437d837514660c943b88c89165a317c2a084cf0d9e35ec60d47718726045c4d843258042125c5c486fb06ea28cc1928c4f1636329426786cf06120f043b843258a82137c3678c81064a316c58743258a821b3c23884cf064a) (q (ReplayFast.packedGroup 6 0x162465041d38b12004c2cf870f1a66329458d830903a619b43188c9c83a71ca42cf85671a9a29a40e985bf019e132c1908fd888ef004c2cf870f1a66338c6738b2d06121ca42cf85671a9a29a40e985bf019e132c1908fd90cda18c466e428d91860a340098ca10eb2299a146c013118611dc14687598de2137c394859f1a9a29a42d487810b7e05dc0d284c308ea12843ac8800851b004c461847709be1b5c5c087290b3e353453485bf034a130c48d828c88ef1c3c009859f1a66329438584770dda2c6c4018c9c88ef004c36b859f170205dc38586d1163631fc45e84e307b611dc4928205041e07b45bb4a698e52159c2f14a679036004a52ec0c50b7d294e394856b2125230e00988c30de2206e394881a9187294c5f588c306fa2e2c08b89ae94a7322452984dd1955294e59686d114a3316445e4a11942216242c58c4c9423321c2ca8c5c9407438c3c44a01993e31c41e080ea8867004c2cf870f086631024d1cca915e231724d0c4df09c631f22e8c3c10ba1200e33682ac8a1f26dc29f8cac804314ec010409f83e64252010c5471345004e04f80130042143c398c3891745143e08b8393138508461bf8bfc813f004c04f80211a11004e108801306720ccc3f74211842204640098339013e143c009821102320ce4199809f0e610dde384858b06ed004e401801292b71bcc36688a58be22802009c09f002633ea401c3891005210e29b8cb2900f14fc4de48038026210c40388030026324c5ce85451851201e4038013108704945ce4807900e1c2c00986d10f5e324c59984df18b5201e0098cd09007004c04f8b9b024a0842009c8430026046440388030d5d210e1c48806905f334c5d948278a1e1cc2403c09f10062ecc10883870232275a401c12500251fee1e08b2a8fc3085c111802e8f7b0e4c4ab437586fe0632009c2110d9e027c51982b50efe15043de83f70e820c043fa88450ffa21543f787f709be0e24501879d15ea2ea42078b670dea16940098bb10fc20dd2009c65f0026127c2d4846d09091fde1c48b908fdf0e2462847bd8efe0ad43de81170a8228cc3678859211e1fbc3f8c39313691f861e586228f7b045c1e087b58726258a3bfcd290e5f045c1c9899e8423008404f8d09013e084467d432597660dcc6044211813e2d1404f82111a350aee37b90a08423027c108858f05761b443228bb28577027c15d8cf316620ccc10886d10a020f045a78ccf064a22f417985a507b60e740c5820509f61e9c0bb840f0c3e11b44928cf70cbe127a375c41309022ed215dc211013e2d1404f86d105751a2627687948577163c68d8ce9117a0f3c08b87f113ad084604f8ca681270f0468f85e90da21fd41cd848909720c0441a83090a7a0aec3ef868b0422036c04984132346134a2e8c6d10e5d14f6678846486eb1b44385858f07820c043e2830906ea0faa239c3890f790dd62d2858f0da20f0442c908f09be11ec0e1858f117a0f6c26f85c70b9a11cc242868902ee19443da81ae855b1b4415683010fea2abc41a839b0d0e0aac69642b186fa0dd2156c2ad106a205c41387f9056234b221ac4351a5913161c48ae2890f1bf482287f8864b33cc6678b31064a318a241c5450a6e2682192c3c106490ece32f80cc86831fec421419d864203b407981ae831b0e4c4bc4111841e067204fc09f004233b4088809f19e904461a08111031a027c010853d090634841d944838a7a1b4424b8483161629ac3ef44838da214f4384849705e60e746498483064a19145b04483970e323c62b43418222027c092849706661b44262872e864b1c241a041118ba2027c29e811115d22c941928b1302320e1c4ad43258bd21c24368858905e60e745ff864914d1098636885890c8904462e8870f0b4a34cc0c686ef0bd2027c36b83250232139c2a5822d04c216b4091840f084204443fb81a70c6e120c263814515d61c7442488150736121c23684a4864b14f43d783251675174604f84c516661c3c2d28d3319f2334409283330b4a07b410287af0da21c2417980bb0fea1ff4199892508ca0a241da8a9b192513161e08b3284770c2c54887f8831b027c0c6853d0476131419c87090da233446598d2118ca138c3fa84710ffa1742262c09f031a131211dc09f031a08ec5298b9c8bab00a42ea45d188ee34ac66f453d877e361a262cbf706e62e7211dc18d0bd21c24368809f0dd608ec19383390a7a17445a384c48dd7027c599423b813e063438785a51a661b5c11d86f1170205dc3d786d1117a0f6c6688c930c3e1c245ce8cf9041e249211dc6d10e1e34cc1e087090a7a1bac2e888bd0fea0f6c1cd823b0fc205dc3bf47e18dae2e041da86ed0512120c696423b84762e1a3bfc61f124a0c961078b9c831b04940c68333022e1b4404f8497064a0f04397cb7d03d90c965928b0b0e5e2c4a0c6c125013e06343bf8b32831b0ccc08b86d700421bc45c081ed031a012c192477f813e045c2d2870f1a662fc40bb87e10efd1ebe3d78cd08eff16943bf47e18fc21ebe2c48c928eff0ccc38486d1117a0f6c67c81ed040a2494649861f19a11cbe58e895b0a721e72375cbf306e62e622e8c62f0b1208ea29eca1116d913165c38b4b16f6361c5b684df17d1120e5b18cf88867190c33443f9841a299a15ac58f0b0e32220cecd7d15e9027e0108a33013e) (ReplayFast.packedGroup 6 0x1f7c38e871b067d098608b89628137131408b87bc812714cc37b8a3306721b44009859f0e1e1dfc2a282b101260f041c48973171a074404d4093871214cc36885c1032e09840e88b9109be16242ee88bd055a024c2d483db0ca21212158c339022e15142e8858913690a4e032823d0152004c1498b450dee0ac2149c293015201941bb823d0dee14cc19c86d100260ac45ab84770b1215d451986d10b120c4c20b86f70672004c2cf870f0612188c1e583eb0386026e2ee809b0f390a4e0548065047a1bdc29980130ed2329a11ec0a900ca0ddc149823d0e810a4e054806506ee0a4c1ba84c50a6e0e2457243759a5214dc1ba858917ce2e121bac53707122de2149c0a900ca0a4c5a2853314cd0a4e03280a9047a14cc009837716ae1404368859f19d22684653858910b20c34189908f07b6105c14981d10072177438e85bf09861a3424f42938b1226845ab83390baa14cc009859f06ea0c241d4829315150ea619c85d503860fac0a383cb07510a4e3e485dc847b02a42998a6700c9026e04d85a90b6a0a4c0bb823c86ef0ce429980130b3e07b427d81a3034e178c2ee871d033b067483543759946274c29c8cc2867f16d42078499093d0a36252819d8c1a11fc8374065851a01940928119033901961ba828d01522efc00985d90f9a074429985e10b520ddc4b8866902ee1e0434881150d961afc065833f0836111c032846a8cd31c2436883f705261fda1bbc0130b3e074401c871d0bc21f342df80cf09860ddc34845d98bb219a2130c545136a09844bb46698cd225e41b989668cd30e0c5ec437581520a3408b83750a8a18de1bf89828bf717ec29b854512b117ee588853f12ad176637d854513990a361468325015214cc009872908ea167c35f89b288eb004c158c5330ed10a4e26f85890eb108f611e8d4b14d60ed2146c125066602a429980130bb20a4c14685dd194e16a43c084750562300a23ac177168a1b44674858909be32d423a45d98666004c2cf82930bc6177438e87810b7e130c1bbc1a720d50a4e1998a6883a72c64590853912c102a60e980a905260ce408c837689ff0514296447388d6191c28a429385260e240544293934602a423981d30bf62eb42f485d50ffe1b6c009859f0e1e048c14984e70dee07bc46c840f144a13fa149c5d918861b446ab884507ee0a4c18045d98356004a27fc45b208a2d520d5c59f084a429427484ff0e3a12a424f81ab0bb117ee054847318a1176683785dc89ff167c2f185db035641bc250437788e60672149cb670b162e420cec6fb07262732054c47303a6004c4d180a90e56067435f8339103d06760e986db002602a44d1859f033a139c41386f712361ee20cec1d30db6004c054872b076617544d18473033a07440a3837717661ec400986810b82065c1cc81ab034613ec6a58f171d1a3b1c016818505261ddc7cd8f9906e2036c247906886ef268c05480130e5606745758a68833b004c395859f0bc502a64d1847303a61b6c009859f0e1e280441383390ffe175405484e70dee214409181ef0f7223641ff86370bea068c0d385fb0cee07fc3ce82931a361cbc3d88bb28153280468d84731402140427f882703a61b445ab8bb30f6219a44d186db0026167c08c8123033a02a40bb837703de103c3d3839d05e60e1c4d840a98b3e06bc05481e994ba17720cec70f0026167c39283390baa065c1cc85d90356068c44e84fb047a0ed478b8ec71f3a3e6c74683d1052e01f40db818500a612c406d819d1f0e1dd40f48f9089ff074c08c8aaf0026167c0e9882713462a6c0d38aef09fe429254dc3390baa0ed414b8147153513fe27f84a895df167c571c71d0bc52abe0e98827067217544d181470672068c1da829715370db435e90a494d7007c3cd4a6983461e02413c1d308e6209c500c9a300261ca43da80130e52268c5758a0094cf004c3948aea94a314542354a0180261ca42cf89a313671e040d185e28bcb0efc2f249b19366162c4c643779a36136c1c389b306ee26321d4c3a903b125d644889749347074c2ad80129337030c1ec49259672083c5d348278232209a48dc1a30eb5230e0e885e2903f046484988268f6b1afc849472f9f163e643288f9e88e704940e9c1d30e5e0ccc19c8bbf103e1cbc19c833303a60e2457a87b50b1211ca3dac7090f69207e0e9872f06660ce44b8472f9466074c3978d29182a207c1c48af4903f0e243da858917211ed61e086d1136222f23d0c38915dd1cbe0e9872f0f6a1e82401c7e103d91ed62c481170fe11e863da81170f411ed62e881170f69200608b839313351c161bf8bd8886715a43ad41d383a610cc38247fb882631d2382c33906660c92219c0130d7e206a0e9c1d3051a10ca322cb41041e2eba219c5010da2329c2198b3d19c20f042c487048c3f137c2c4859f02ee11d430f85a908da17740d284a0886710cc65345758c8a2eba23bcb57171e33941b98bed0dee0c245c7820f0026153c2ba808b08ed15d65c780130b3e1c3c3ce81d10ae91e762ee85e30b6a1c7438d849920d510ce5a286d119d2162426f8a50851b154400941d383a610cc2808ca714220a344d0850118ea1e745008b3c851b1fec4d141d383a60a323accbd30fe90a361468d1a88ef1fe440f82be851b331c65384dd168a1b44674858914a1074e146847703a6)))) (q (q (ReplayFast.packedGroup 6 0x150447b48ed91da14ec47748fd87122212478c0c103b9239626e853708f510c6331843083370c341d8819a91b70a3c46d47d38106021c3e948db8112020c0438085011e3a4473b847102fe236a471c55b0eb52356437854511e110c62d08431094d226e385870d11a90f161e288e50b0e238a1e2c58b0b2223f21dcc3b9078a226a14ec6fb0539299e0a3836a949f1c7c15b4a4d8106021c38e82d290c3162c48147a38da22182244c6af051e12243d145c3818e170a2b8c087010a15c251ec5931a5d232e439837d1195170e2e183d6839b06640e64765810e02143b24a3b9482163c5264a298b26163c51e4a25944a308c2c98a26944b16342c38a289403104c42442c3858645c227bd0e509ed2206225852c841329ec5c9820b15d107860f08b2f04122b1a390d0e308b51c6e390871b110203424f7c259050d27a61c488ac910316d444049cd991a151c4cc48838a8215144dc437586ea26f241ec66d110620f218ac31505a90ebe18183ae918b1884462835b0d9914f6147853c918b0bec46249b38812181a130c261005d041636d836d020a21440a346af87761aba4d8c7630ea126be02280ac93570cd40f644df89be00ba0ddc1b7036206ec76149a389ce268637b81410a59261e39182d08fef168c3fb49758d1a0ff400149718996255a4b0c93306fe249a4afccbb139214e464d44178d7a105a17cc2f905212566486889f041e22ea031c03500c5255e17f867a9297054c0ae815f1c9506d60da8eac80c709ac03143f587ea12d421f43a7865a0e9a49ac07f00fa39da495c4b3097a3a7a2e7c7290bc5147e072851e8acb173c2b242f58ce20b0c10141f983f20bd412844c1909e010c06190fa88071304201808c8397072c0e4892a9237246c52781c51379246e0e581c912692366379844f0c4122fe0a08174917b12b426a489d821600ba397c3310e5e19a2448c6d10f861a7434d8a5a8bf708142c041d38bf6074a380c6dd0e01220e246868490e3168425447f7a06607ba22bc2250b010ece2b483b2875f17a41ce83af0fee115a3edc6d10fb506960d2838506f62d421cfc0e7073d219e0438083059a220a427c27503e2094241dc4bb0a4920be257850b0a49209e04382f501a1207e25a83f50879204e3ea907d027120061c488be853f05fc14f47ff80ba016c36486bb06d90b8e386832b05c51fde696820505120b3a32bc3c30cad1f862ce8d4c896f16a425b41ab814606aa1d0c3a113dd135e1df84d68e7b198c39e47c981f622723e0c6f114a51eae01687aa8947014c88c400780a6001a250c4a30e4612823dec6d10f811ee610f81ec8f6312347bf47af843e062a15bc08501060ada253c0830112129a3d0c14306d9137e24284de827f04fc1b64773828234f4365875c827b06142898773224204f23cec873070e22ea3cac3930712219a1d4c3a91f820fa47b2477f8dee14b23bbc3d706d116b608c85ac8eeb0cf4859476986720aea188c6f7184d024e582809285630b4c16a831105210a76158838905391d065518b648e5f07c415d470186621e52357c28f057105460b686af02a11ac6385870d1859170e0428087076914c62988c910b223132298c58f0b2a318a157ce8b1f1a0abc7c442b7818214c2159c0890b850aae1558faf1d2e0acc7c842ab8d620aac15b8e928d633a341578f8a8d5f43848ba82af02d5040e08181448b870ff401744b7896e170a348c2f705211a3630380028cdf102414a46018db2180436c84df135519a60a082bb0eba188e17d82528aeb15d45a2461f988a0f34604460d822e0cc41b746018662213a2fec3910726254203cc15700f10dbe1b783668bcb0e441bf8a948bb3268441d8c8689130e6c24445d5952a0f3454e45d1871235ba2d2cfc11f2a0aac7d842b5856a1eba082c36d020a1b322bacd1b051e311226fc6f70c011316087802e89330cd419b802e890b0cec242409b80ba032c04d4485867a00ba17ec2fd04a511fe1c48a76847b08f41c48d7488ef1bdc277833d0d9911d6051881288cb05041b344178d960da2205c82f08030e2435743b383a217721d4c3e107c63d6a1d1c3cd130d0dde1c38a8486eb26d42d589a8867f0cfc1f083e91ecd0cfe7e183e31eb90ac64ba889116990a76448839112710a5e14b837b06fa253a14bc981071e2a4a149c39306fe0e4449d428d8b3e3102130c0ff02021b3211ecb6f176506ae2d285fc834b27a4542409b80b60f5c1b340938dc232f2045c08b08162a0a045c38914e101963808a3a803f02a429980130b3e019419c87ff0baa022c395865f0766178c2ed86b1051a06941da8d4b052e0a7400f866f06d9022e0548533002606ac0548065047a1bdc049808b162e026c2a2895f022e1e8204dc53300261da459e408b81520194049808b182a004c299809b0a8a28cc19c85d50ffe1b4408b8871135e0f042c4830d07220f6c0f6894b09f61f8420d861e8137200453f408b815214cc0328093047a1bdc009808b0ed2345a045c013015214cc0328a33047a1bdc04983770bca026c19c86d10b3e1c3c184826117563384107858905e602ec23282bf0512022c0ec83cb0802070c3ce426188ea02a204dc6f7015214cc0098769193d024e032823d01520a4c049809b0a8a098400985330a8a1bdc19c870f0da2167c1fb8963165a07442c483a30bba) (ReplayFast.packedGroup 6 0x25ea56bc5390a8a2f8a461c979179e14fc5eb473789662b5a389c7230e3a230a32bc6d50e6e0682252c6570b261c4a240c59508261204675419b8786066a024c4a50092127a094c4eb02511a2e26783e90d151f7e36887de9757133c34540ff8aae050445f8bab00ee00a427780ff006e19a2407c141101d2eee1978212976b113c41d477387ae1dca5ccc6f717312eae45f8041025d2e662968b1b966e0bec4d847cf818e12143e74a819e561a0c7a84a73842a088401747cf8dee435455140d581aa1f3a506c39312cd25ce2c78a0c918f231c4b98393142525ce1c388c6929b25cc4a68387150125ce1c2838f12e51ade1c48a72825302840944517872625ca0ffc6bf0d6e1b1436581fe86831b8c27185ab0dfa0d0428b4b17821a047401741cd83620732587c59d163500de3798036897712ec5874a8381ca2c5a0aac155150503a607280e8873f12cc1cf45ad824a16b200fc5f7003d02a62fb80a8972712bc29249a38b8201b213cc2ef04f1027e162809e82a343d40a845af8cbe16ba49ac165015520ee2a689a28a0f141c41d482780ba209a049c6fb01251f8639487e08f6701ec49a47ab804e1eaa158c66105610ab638482ac8f3b1b4c3d946eb8b2a1baa088c34302211e563ca879c852f0a4c14b40398b3a00e25c6c04b212d073606b81cc97030bbc6e14b278b3a2c9c2f143f3875a0fca0d4c0fd0352063a4d8c6bd177519e62ce86630cf10b7639582dc90af119c47f425785f6095a3d4c591082615044d846998bce1ea434c8cea819b004c33380cc8d47195437e86a310ad2c8e12682028e0f1b4c383414d828e1f040a643a58abe166c1d24759883a07ba0bfc58d02fe1d6258fc595185d271e36989c68a4f113c37984e70a4d2c6e2b485da95ef154c2944ac995920e4467943258fde0c92557cd151a3a19b468d44c184ea13024aec11b1139214e1e4808f0b32410415f47b598fe15144d446598b4207ba0efc0f303bd18ce29680fb09fd0e9e1b5836d05f607ea0e2c17f077a07141e68a450cb20e9a312c7b503d918062f38cea892b0cc4300420d8c662abc58d86490a6a150c1068625092a18f44ae46258c7a2c7a24aca6f041a125431e8852892b12542c08b810c4a1cba24ac63d06f62bda106ca6f092a08343188b2297171cbc2c04b238a862c8c1bd8af8964716043978962892b14d4591420d8b1e1a0418e8a6f15ea0efc1a185f7041a12541178dbc892b083436982f310b20e743a2849517fd2e1e27a90488c6718cc557c5c1155d18ce185863297032cfc5bec5810236007241fc53b090d1ea629a8b2c8a5714ac41f81430f5127ce1e083b713e52de61e483bd160d1e7e25c879e96df397c2478e5c96c720947734019803200a40954b618186075a470c607094109e613c825280cf019c25788e096ab17dc3254b4d90b21a8c22d4ac182022b025a5c72703f926d61de87131489241e7bc84911d09241607e818e8d1b1b7424c868d0d9900de2ab80368fe300b411f40178052005c118475d8cbe1cac81e438b866207b43ae8227028600ba124c69f0d36271a036c6e30dc21b9436f890519a232ac5f78cdd120e1fc45c88b4b136a05042a9838b158a092481d8d3d0a5a0aec1b385b508a61214036804b02ea30dc1434b4b8fe20e345c847f1920e1b8466e86e517de1b8c65589050dbe2d1c3f847978f2e1fe25a3c1410aa62cfc1268581168e13b4229852c968f012c44e4b3f86620aea4e6c1d50bc1271e2cb8706934f0cc43dc499596822cc42678b0c9323271c4c885450a8e31da441c883139903be13a80ee9323271c65889c70a8631f24c5c5ab1989120e24189bb133a14d44d3477586721dd2241c98b090626524c5c541132126264c4898b0a82263259bc6bd0d960daa599cd531aaa348a590c5e70d0a20e422d494b80ba2c8246bc94b11ad0af61e4808f0b320af2597c6dd0e492cb626e84130b2a11ba51dca3b0b2e164c64848c1969e23046484b278e3a127a23ac66708e92c9636486bb06d1122633685eb09112c760718b1c82f315ec0bc479f87e21e7a590c1f10f310c7e176831e91a30bb4468474f83f209cc169435986b21d3a0fdc1fb04a52c7616f9152962f12bc0d981550a162c5c0058572962f05540d985c78a16001a28dc4af0a3510f62e3835685d712cc1759152800f001c21e4b138a1615ca0ffc1ff0521018e06f806296231dbc8db82428b6341fc09d43578a0e20ec2d883570fa92c3e2898242863f0b0418f44c989920232585c50b02b604ea56bc68315ad2c1625892068f330ffc3cc49b383e209d4129406781c2019a497c4c3136524a6494892f0a8224ca578c1ed15df012c09549bf872626fa4b2c965070e0e4c5b24aeb8a8a151c645480f8aae203a574cc39079a3002572cbfd079a30ca1d1c3a31305235e46b8e5102ae3b0246bc16111ad2abe5a28b330a822c6a551c4850eb914ae37b852a92cb26341c4896495371b6436e81f104652a2e0488cfc950706cc285813a81d312bc074404f809e10da3f3c045025d110e24688bd0ca21f9c6128442917b123445e4a3d878628f22b9c573000e003c21e450d8076143253fcbd9079a307a53bcc21079a2f92538c1c9148922a61c488a894d70e2445548998b3e074421943b98772229c1dd889891ef0e2444c48ef871222c2476c8ed0a6e)) (q (ReplayFast.packedGroup 6 0x40cc20483ed0f56065c0f482a90c3218142db8483027a0b1c380818507323f5c3f58f5a87330e6480a902920061a0c3cb4399837e0dd40a98f750cea3e120c2cf7f0fd6409209ec4a105a2344c1cc83ad037605e409e80810fda06148138675201d1fb68028ff70ceb0b7c02b413da012408409e8f46830b014c246818507ea405c16f8674830b1f448a090f90fd206141cf8f5082f33f2c7e38fd71fa23f4c795848d02f11fae0a983748f2f146c3e891410e721fa42eb88bd1d451d560298fc91d3e401c7b982df097206cc018473f8dee14b448886c30d960c42269d07f161512b6182830b1681025636886d3192900ee01d84ad091e134c8d180948e0301fc03d80811d211a3606d80e51d0d137e1f7805686230c4426f44839322120a328cbf31ebd041e08390b28a1319442858bcf0a123f3480886832031194602986750a2640947a790290ca23f5a33ad00f1e7e405c7e5865180fa1cda305c65106fe0dec55d427186a219441f0860b1526300c3cb82708c171b8c30583910a6e121c547465195120e445f1460b87222a1a2e2c50b172514363368ad880af015c25e914e86971bd40d8c33106d5036631e836b066208ca04bc27503e203643118279012e14540b281b103830f8c1f48ecc83633ae41f08eba81b30704346827503e2010c3138233012e186c198836b023e1454127801d0c321854318862d08d211842338a9b00b20d2c06c808305920b144ae875721fe0fcc0d843718dc620fa0d8c1b106e23b5475c8ed70b9a2b221b8c3e91d7e3b045f68ec4836306c41b8850d07d23b12286c6511df22fb477b437187d23ada0d8cecb1db6194476940d983e209d40218a9b08ce025c230807508d2186c31686310c4e185430c801d04661a340e0824f0a2a047c1a581170552081402c83710e2e0b2c1638667146210f407780d910f6239c47483c316750366077811f0216045c302814f12ba1d5c1f68d732166034425585c503623b5475c80d91dad06c607782df0a1a2f3c0d845c581de3bfc7628f0301b3173406c450d85be1a0c75f8ef11dd23abc73880570a1910f6044843c86e3070413a81f10086189c119809708ce01641b884a10952022438c843d87e625721b8c1f104ea010c54d8467012e1184234861b0c5a189c30a8619003a08cc34681c1049e14541a581c10d1a0d5c04b43619a260b421abc27503e2010c3138233022e047c30d833106d618c43168a9b0e5a43fc2d3872486970cc408b807520aa1b340ca827f05520d2c0438083130e2b8c168434ba0aa170408b8605029e01644ae80d107da0fcc2558b27007e03bc06c8ebf1dfe3b547788ee91d5e39c402b803b1211036606c80db01ca399a06cc37109a61fa43f59141069610fc0e68ee51cda036477741b19d823bcc76b8eeb1df23ac473981b100ae00c20e0c68d008609d431381f10466186431880970c5a1814234846108ce01640fc827304a242fc61a80c7019e0b5c3ab811f0a2a042c08b819303822fc43aa41c18b52178438081c106c20d5c2e48ec08383070475f8eff1df63bc477484bf08790d862e28a7f14ee14dc67d43578b52182c25883611da23b5c1ab8ece86c3039c1b08ef51e063ad439f8eec86c3039c259868317d61fb41b086748eaf2b0401b47558b6e3c0477e8ed917da3c12380cedd1d9a3b7c5f68ee28d1b059404b459f8b3e2fec1c88a8c8b3f0dfc1bd8ad086bf0d7c1bd8391143d0d7e4ee837f13d5025e13a8043153607c400484c121f60a8c06080c313661bd404b835f0c4e185400e81af0ed61a241304097808609d487d80c3136618c404b43f388121c020d7c717232e0b42083c02b020e1a32077c82516c61d5c73740978982010c13a90fb018626cc37a860501a6031406082a3001203bc2338a9b03e201640d7846908c2189c30a8619003a08cc154833106d603f48b788c5005e40cc56083ed0f5610240cb885707e60b4438e87550b7e210404b41af808609d487d80c31366186423084c1008609d487d80c313661bd430280d3054600240778467153607c402c8627003a08cc154833106d643fc61383ed0d121c043d584e90812065c47f81af08d2167c3aa8097812e20945b1875789263bda04bc0970eae3bec5fb83708eaf26444c447559cce0fa473443718eaa1d5c8a08371087e134c77985cd1d79309e260804304ea43ec06189b30dea030454d81f10c2a0982611c66720c106ee09981b3037606fc7874c2187d23dda5f3cbe7026d07367e58f571e4e3a542e681cc983f14dc2a08ab48a3f1dbc89091b70f0610fc6d78e231ace365c0cc851e97ff0a9409d8d9d0a12367a5fbc4af096612b48064bf395063f3a5f8c5bf0bc124861c8892094db2b6c1848a6c97db1a0c5e74beb89661a0c26c4be9897a2c425f3c50b16211dae0b2814781f6051a06ec26d01b91d6e393876a88e711cc3ad4b0fa14a109458784e90afe11aa5f2c70b0b162f825ebc8170f1103d60ea80f48a2f0e2428b4bd38e1a31125e7ccaf19ee330c29a8ca2977f2a0c79541b5836a06dc0d981bd1e1106d60da81b103723aea0dac1b51d5509061208ec503623ad2120c1b703663c4211bc241046e0da25c9cb930c1318242eb45798db615e2130c05900820982088c111150a082c8684ad7987a165c2ca8a3493032e1429b8b769187230c56b89810a6e) (q (ReplayFast.packedGroup 6 0x189c00e86190c2a18b485f835b06c60bec00585a908c2034c03a8a9b00b2465c04f831f058e07a41b084cd0f49001e04b813304ea07c402180070f7e07e4313834b0465001e13a851501a6002c2d485e108c2025c0998bdb029e11a4233804303e2016400386310c36189c30a861904660d2c61a827304a2031c067810700d6003c01d83511fc101ae01d801100d6172467d8381159d01ae1a88f608077144c305400781a6118404b800b037e053c23482750a2a119c0f88279177a0bf41a68241001e12c40088513000e04ec07380e50ede3d6c0cb8f54802300440738356802312c40df805303ce3d0c1d68f0b1e3a1a0c03f8b04801f053c13884c1001e0fa47b9400f897e06fc2898007027602bc071876f22423dfc8db850680171184069814f08d209d428a80970266119c02181f10022122c01d800f04f22ef43df82530c460364035800b0982038c1f08f62801701ec04080e900160fa47e940e987c63f82005c4bd0a16001e2b9800b000d02067bf8f6d1ee612f41f785c680f706cc0de8f6280d704cc28a806b048206d2035c34d0a2a01ac07380e51eb63d5c7aa84d3105d01ae28a81331732033c0358117047901ae0a784b3069a079c029803f04821ecc1d684190d061f9426c85c10b7a3c3c7a780e91e81003e0698275008607c43138233022e2414008848b007619ac13a80431536119c04b851508d2034c0a784610c0a186c30a81f10c4e08cc08b8349007e01ac259813302aa06cc0d780e500b2003c1a6827304a242fc06380cf0eae16fc19f400f80a6079c03d9239094646dc007843f1e76123c73c407b80f6020473d41e780fa0de20d7c0d304ea07c402186270466045c01f8349003a185430d8461029e11a428a80971536016404481e909fa42b40d78c490c9e079c139415580b2055430180890eae07a482a85b91b6907a604486cd081209820aac48f091a3a02035c48b02aa36cc7b68f810d9a01ac48341558366055474f892b1d4a35ac28581390d9a03e40ca8e7c82ab06cc03d80d702aa3ff47fa84bd1625055603d848b0922137c8088e21200e1b34035c4c30cdd00ee008848b08c2034c0a7846904ea145404b846700862a6c0f8803b0c36189c30a86190466045c1a4803f00d638d481390131f06400475386cd0a1606cc1f780d70922001c80f84ab0cdd01ae0358155150640142498ea882ab3fe42498ea080d73dc42498e8880771184069846904ea145404b81f104f22ef43df862305fa0554138401188c2034c23482750a2a025c23381f100860164008803b00d607a4121862305fa09c67f683e31f05090e0a781f10c4e18641198e35204e404c7c18fd5200210f428581b301c60fbc80f84b5000d01ae0698275012e04cc02181f1040a08e4030805900d607e412890bf177a031c06786310c4e1d5c119811f186a16fc7f9827115c907a6008803b08c2034c23482750a2a025c02181f100b206ec3df862305fa05560f481551fe20f947c24155869a053c0aa824181fa1dd40ec90b282ab039c09981b5048205542578c2082ab014c251915301f244847a181551e21090603f807d1e4906ee1a6814f026607c430286270c3208cc08b834b21fe10f44828bf7048207a407381bb204640345418f7c83d319447ec41bb8102014c91c84a3236e03e41fa8f4280771eec177862d04fd004623080d308d209d428a809708ce010c0f880590732186c313862d0c2a08cc008803b001a06ea0f3c3ed069a181426683f30a3e2ffa0ddc13303e206dc12890bf018e033c61a87570b7e041c33a81bb03d106de25981170c0a053c099834d069643fc21e890503ce06dc12183f50a36142c7fd41b7836e3cec79a83f109660eb478e8f3b1e6a1a0c0738442836f12cc029807d036e03e439b84a306af03947ab403b896609d40f880430c4e08cc06981170216007415486150c5a186c302846100ea053c2348515012e04cc0298467153601640439197063e07e4163809f04c20d341a5843d09420fb43d683570b82079c21f803b00fa06dc07c87370946036c74a403b875a3cec79a8e7901ce00ea0f3c7d5228241f43f482a5073e0eb2008c27503e2010c1cc862704660d2406981170216007415486150c5a186c302846100ea053c2348515012e04cc2338a9b00b200440439197063e07e404f8261069a0d2c21e83ed0f5a209c2558137087e1f5483e82a51e92055478641378eaa3fd2018cf371e5239f40188f44802318140c781e7026e06dc00841379e923c7c79e8f371b36142c25e86cd048624bc3e887971e890046029807d01f21fac7db8ff51ee63884366892f200e12e43cf87dd0022448491c813701c60d341398fc88fd712f409c850b1c623ff47de86cd07de24bc21f901b0fa21e5e612879e82732c4409c41e7a02240947ff8f4b0376142c0f380f9102507a6029873703d119d603f807d1e45036637880d8873311a413a8bbd012e04cc23081f104a62e64067862304f214541cc85258b7e1772283c053097a142c2928b1d1ed913067ac83e31f7d0eb67938bbf1e0d0e662de833e83d33f347eb8a831eb9065e8db8506830b1d941eb413d860a2d0a069c4c1008609d487d80c313661bd406980c501820d34151800908d2145404b813308ce2a6c0f8805908c218c431386150c321cfc00e823306920dac0d788c504c2) (ReplayFast.packedGroup 6 0x14dc5bd4687877e3572342c5630eb20b7a33ac91511ca32aa269c4d30a82210a337c3c1076e2c0a31dc63b1896162c64140eb8d3e1b943708b53179203ac5fc465b992e15144e14651993a15144e5461b87860f044ec461787860f044fe44bb95d612ea305c609042e02ba27fc6cb066e13fa304c1ed024206fa301c6031486165451b46038b2e166462745ef87260dfc4bc8597124d175e0f6801715dd171e02582348a17142c5e185991435142e2cb85951431142628585970a110ebe51483af191517161bf8bc8899b1334167426b8db609aa2e0c5990b1a2f1a2dec6a508dd0eee1de83bb13b116c61db83c1160115ce0f882528a570e245b944f18f7e13c220cc4191412164c5b6451f8d920e9a28dc14115ed121638e84848a2705c42ed450b953e16644f145098b2a27820b2c1651361141e2f685ef07e913f63848ad889e3094c17782ce8927307c24944e58712283226cc3c313d9050e0a183a689ab155c44044d3992614ec63f44d188061282266cc7b05a1131606281dc89870f041e189fa8983130463c853f1331055638781548983151429b89a4897f161c2c78c84897b151c29d89a488ef139423b44bb936e15044cb44b9883a073225bc393137112d61c989ca89630e4c4cc44af87122dfa255c02d003608c21c6cba9071a272a0fdcb3703f512668328366892b0fe453c4493954e14ec55543d187a203420ddc01b03750fd609383f48843168424781ef08420b7a247c4e905bd12361e189f2890b1c8c2f144438886259c29f8b68888714dc2a28968887f1ed429b853f133d10f621e8cb30a8e26a221ec53b100d10662cb89728813153c03b81d1117d0fd6089802e87e313744e343ef94ba273209fc33d027d0f963848d02875f28a42cb8a4a875b0cc40cb81ec873f03f409543998a8a1cd21c5c59d02750e060478b3286f320541cd8d2c84d7139c13543638e460b521b0c0c303b90d6e06281d681df3dbc3d88f7a813703bc0ab809b122e12342498e40859b0c8c1664357859e0b4c076c0ed06450d46122802e80b7016c39f431180b60c4219fc05b08790c7e02d875685f7016c5c642f780b62e02172c05b14e50b7e02d8b1685b3016c3e742d780b62572159c05b168d09e602d838a84eb016c560427180b62292135c05b12b5098602d852a84a3016c3cc424380b62a8a120c05b0e35082602d87f683d3016c44e41e780b60aca0f0c05b0929073602d8778837f016c24c41bd80b612120ddc05b0f5506de02d879a836b016c61b41af80b6185a0cbc05b09f9034602d80d0805f016c017417980b640ca0aac6dd0eb904ee3338b2e8273179c3738a0282671c442098133020d04de2ca84130f5204ce34e869f1032116a083cb1f0ea103a62a289c681cf199c05182d281cb1d0c1d7868681c700a457040d9876e014a069c10b0197016c40140bd8e16412a05cc1a303ad02d62108658815f016c09084c481372dbc71f40978d361a9439a408189ba1c1a02fc66d0ef90176051866705a9016e040837f119a016c02e83670196234c04b805b00ba26c402f808107221b7c04d80af022e047c0c580b511ea165c43f40b590fe0f0c10288f511f6225c29b82250f86243a057c8010101017e02f805b0aae1dfa040c0811239025e040887507262472040c05d00b6020432488cd06f6225a040c9b10ffe28e404d407b8b36196a035c66d0d0901661358e5480af166c47140538da22f82021c3bb077a27fa01dc2f703fd00c6378883080230cf439d400f83c20822006c59b09e1002e0bc8ed6800f09d402181f100b2119c04b813308d2034c0a7807508c2001c16b80b9017a26cc42786050c4e18b430c834d003a08cc08b834b001a2414005808305920b1401f84fd21fe122c1f683f3001e004428585b1087d00460088fcf05ca3eb2008c2d905be3eea007c0bd016a003c0088fcb05b23ee2007c7d5228241f43f482a515021352005c04303e209d40698461000e0b5c4d9884f0c32189c1198117012e2414234814f00ea18b4006801d05520d3430280bd01721454233800b001e00c480b90051d5218240084031806203e41528be70ece3fe475087390bad00c67a18f390b8a39fa007c0bd01720b9416f80310076014c285800e80a73c9c18f8f1c807703e41528be70ece448439c8783039a0c7c74785d71f6900c601882a50ede44848db87830022073418f8fb880633cac18f8f208023146c1fa8ffa801f2fa409d400d869a181405e80b9120a004417282df001e0c7c7e48fd3001a3ca2008cf4d204e0034809400f9f7a3c7c7db800d81f22f9a005c0d3012e04cc00382d71366213c13a81f10086189c119834b0c3202f405c846700b210f438b8719232e228425482e5035e37aa003c27503e2001c311862d001a003c069827503e2010c00386230c4e08cc08b810b023e007430c86150c5a18c430290bf069a0d6c1b18515001616a42f08461012e04cc5ed81bf029e11a42338a9b00b243fc46281e9120a00ec27e83ed006200fc245850902761d9c3b78c25236e12ec008900704863fd43cf8fb6806307c43138233023e186431686310c0a0d342d485e102662f6c0df814f0e0200c40dd8011036e015c2688bcf0d1900c625b8627003a0aa430281bf029e014c1218031026e03e428981388077009c278400f84ea07c402180070c46))))) (q (q (q (ReplayFast.packedGroup 6 0x3a40ff8a3a81d320bc07485e71391075e0ed83490fa2075a19cc03f067204c21b1c1db123636aa19cc0710316192405581db03ae0ab631b89d683af0f5404bc8310726187a02bc097067100fe01f82170446015c142876503ad0a160bc875483af015c01f8223042e18d432482830ab60d24142814b0df2075c46b82ad02f207fc43942ad8ab61d54064852483af1b741ad82ad0e7e03040eb42ad8ab61e143618b8908d50a162ad84e70eaa03041e981d711ae21da02bc64700ad06662f3882e80af00fc1418057007e085c1a48113031e044c0ed83d50fb20fd40cc81490b72235c1d1837512363d9a0ccc41d088e11aa02bc561007e087c112863503fe346c5578d1d09362d141568d08807f07b436583350f5e015c01f859b0eaa0304526813583ae178a01fc1ed0316049c3d783cd0296015c36590a50c9204d401f8467050a0d8c0f7413583b60f5446b83a30b720dd44128f67087a25840e489ba80af07b419a86cb026a1d2c3aa80c1018e075c02b863508ce206209ac1ed0f5e066436586bf02690f3635f86cb0e7a0f4c26341358c92076c852818b091a0f5423082850c66052c2dc83cd0aca0ea421e85b919621f9409a8ee0879b0e8c30f83cd0a7e0e0c2a38bdc8333076c36590a5024e02b4324818b07aa1f6439e883f032216e41ba83a31e623d9c74d819912c11f661ea87d88f5f156c2b085490296076c0c583d503fe187c234883113ad1ce60ff861e88630ccc1cf8780879b1ac430f87390f5e0f34218429182660a420e2c09b038a28d2420c8411dbe055c72c484182b6058472447d987a6076c43b87d9106107166068bcb038a317241fc0ab11ad20c6418815d02a63922418cebb02ae393a417c6d114b5209e4e0837f12f9063e0c78780904b16e41ba8fee90330c844f748138ff21e24686480790c61c1a401c08d08d52006385809719050f266638cfb194e14d41e447ff9a2e2cec68247f7967641dc57d87890826326215ecce918ea0af452f47ef91da23cc485853511f10a0614080028fdb264c2cb858912590f2668d8c75194e1bac6844381850611aa140c677050202c20e3c1c716890af638582bc838f297c0e38c7507920e023f5c4870f1227123f4c70d18651f9667d8ce90b56331a3b6c887111e224c37588888c13182410c80ae86b31c6438b800312ea1db2021c04316f228b215fc3c9011e0afa132c08907fa0fd212ec35903c5016602c825d1ca609947c840599f4201647c3478b8f16098c1338e568f1739541378fa089bf137c1a9834f1dbd137e3c58fa285d3183c26f42e185c20ba41738fb28edb12a432744238056006c09542c18cc6108c3b6427d858209f23eac7d519f11f76364840c838f275c67d81c714bd04d64dd813517e90a3e1478b188fb7165c2c48a468fab262c67347d183da012c83146f3889e1bcc27f852d03da13bc57744818bce12023dac59117a116be521858d19110b7616e914b0b5d1de603b87d0885f10bc2cc87788f5f1ebc2cc858b144d1ebe605858d14451e6650a859716ed1d464f2858913c5170666a8589192d10ae4f3858d157d0ce612486548563050437b83390ed20ed4122882704ea13520ffc1ff06fe30120ffc42b0c821792053c1ff014e0ac2218c5c11432162c50e442b86fe10ac21887510fde1e641bf811f17b110c63da87ee88570dfc5fe87ef0faa1c241bf85e908621f7c59d820517b207b419387af085618d42f247af8d9e2e1c32a443188621fba3d2c6fd0f4a2112218c37f0f32045c3d784308fab1e6408f87ee8fa311ac33386350806127a3e7c69f0e0d1ebe37d83c3022e141c3d7835e81d703ac32a47b5822e1e623c1c845108e205c3c147b3810e1ec604180c1018e1eb619182d08f57116c354847c8f53021c04182d28eb3325c29b8cb6862f1d6418b46e5858a1282346c6e5199a162466446658cc615a431384270cf24184201917108d510be503858b1415107e3468b690a762db20dfc229106619940f6841f085e06fa18bc6dd0cc21ebc10f83170f721d7408d82d503fe029a3d2c7f311c91e7e201846a8f3724141da479986fe0e4c4c14797858e30d218cc1bf03d9079e47f81e708e907fe33080c3063207fc167473d8d7e13fc22381be8dab0f0c1e089f68a0f0f0c1db8a1688630f0c1e089f0853705e414d88ce87571cf4218850681a70ccc06942e38daa0b8a09bc541026d0d0629d834081bb00d406e40958d9e025201dc3ab0075194e2c7865282ff1c340bf46b38e121aca159c6f305651e0e3688b4c8d2b1c344da42498d2a09223bfc33115e11df638487da898313044af4669866219a23bcc58d16bd013602681308a8b1de42a283c1076e25523bcc3c1076e2bf23bac3c116291dbe1e083c3124614fc4fc431587820f0c4fa429187860edc511409d8cce027418a405d81ce017418782908ecf0ffc02684368eb31b143dc47578182031c19047558e7e1d2a0c2c0c703091d462cb858914391b966668c8a81d3195434f86e513062f640748a208e731ce432a471b837e1c6a39fc41d07e91ce637186e5072625ea1e2c585078a1cde0f784e907e90eee1dd89df0792299205fc3bf017d143e1db83c314550086010850e8e6b2e542c78b708e3707a401480ca8e031c7416745278a92149a36fc6df1412165450346df8b2e16645ad468d8a82) (ReplayFast.packedGroup 6 0xac198804d03da081408b81a900da1702141c85519fd096612c86fd108a205c1c987ea835306a42d880d280db0a0c37084bf00da162425842838dfa121c42288170f12335c2c48c98843f06a42d887e90caa1b844df41a983521a7434d86e10cde20ba0d4c6fd0f86211440b85b10f1219ba026c635043e0a3c0c58205047e013434d86e10c2e0a0a026c6fd03520132147c21f091a1ac411f82838d9e216432a908f0dc2337448a8c9c84b31b8425a423f87261fb210fc02b043e062c10b83310401034e02680d30d361f3a10fc63503121ac4246802b0d9e0c4c32a83fb04221a8404986e113461d7c61c8a5507962042108c48d07421b3c108884510aa1bf434d869f10b20c4c84783df074211ec51f8c85183229c464642118fe60c043868210831316bc2cb818884271e7c24f42118e161a9423d8c1282af29640ab84a519e5071e60881c6840324146a541e38cbe109443841d99266164c4dd41d791fe103c48041c58826217c67541bf931e267c09b89bc835321142618bd70c2d040e0818780834f06a43c0418d8146106c61141898b1229220b0c3d903b1056e3c682910a1d055e1e18a5881d30f040b0409b97761d2202ec15f02b63aea01ec40520f22e22015c64700561b7431a805d0e1e1d94199818b0c161ee4324803d0df2228c1ff84fb034e1284015805d06661ee40c584fb034e18d408b82250c9207fc4eb870f0dba1d94305803d0df20ffc45180ab14d20a0c46b85330152026c633403d80ba062c015803d0666045c0558a690a9e03a2099c4470a9e04ca074c2830c92235c156405d807a00ac0ff805d0c161f3432488ca80bb00ac0ff86490c3e049401683d50c6a045c0e2814b031206fc02e8157138206344c6899d0b2a03a20abc1ff155e19dc0eb846902ad06260ff86490c3e0f545578677031107160ff803d0c92187c1ea86350cee2abc2a78ff113ae075c0af80b31ed1055e77181571cb5063e6748589194d06361db89848293328c2c48ce482770ffc202846a807b00f4199802b0f72004a022c775122a317a01ec02b027600f430581490e461f4c0ff808707aa191c31a8649155e187c0224161876e2c1a01ec6470079019e3ef8d0c807b019c01e802b005a04ec02e87f10c6a07fc1ea8649155e0112056cc9f051e3072033c1ff0c92187a02ec21f00b900f6015803d024a04ec1ea8449088e192422e81ff0c3e2abc7f88117090500f601e802b03fe04ec1ea825b024a192431a861f155e3f947f3806708ce118c72d8ff11fda03840b080ad23f61d1c878881f0a6a33ea033c1ff155e187c01683d500ce1ee40c440678d961f7201ec64907fa00ac09d81ff0c3e04941f6802d07aa096c31a8aaf1fca3f7c0c687b9043e045c35f8f97007a019c7f884ff0905019e234856f1cb63fb42828066831b07fc30f8aaf07aa062611f80448293045c15b41458186031433e413b8c8e18d433b413388360e02039c073026307540ba40d39122325a026c04d0ca901a61e083c313fd00fe1848852805700fc034876501a600ac199818e815b324465184cf189901a63248068814f3da41f48fc480d301a4056803f062e02b410f82a907aa00fc0a7834304b601dc0ff861f026101a6323803f023602b405386670fa61c6c3dc83350d921b14365821f05520f540a7834304b61cb409d8077083607fc099861f0c6a2abc7cb8fdf1cb600f403441338cce19dc17c82cf05a60c3c24e867b08a21032053c03f015a087c3dc833505520f5408d814f0686096c0ff80a70c3e01dc098c635155e19dc7cb8e5b006a01a60348749065e084c0f181e51f4e06247d940ad8c8e00fc08f83d5023602b40ff81310c7e089431482c1155e187c07581ed0cee1c6c709832712322374100889e826300fc08f86350c921ac40ff848d012a2abc0758b45182e3472075c7db190e163452040ad8c82192405682111a1102b601f811f0c0602b2074c6b103fe1b4442c84451a36329c5008c74815b18d401f811b015a047c24683d50c9203ac102813101d21b4442c844520ee20bc3c4869d0d56024432a81330e0904c630f8ae90bce20bc386837f178103ae324803f0c6a1b4408f848d03da0c9c3588859088a423c07581310f5604ce27a8413026620b42e28090826731bc04886e9179504c6324813117b103ae0758ca7122a33a2098c37f194d03a63868d63145e303c0478b08808b15d47d9403f807e01140c582230861025e15e8b4480e3130c18a81330da901363e18800808b192415680e9007e192404b821f009a04c40228c2300e2108c3dc83d503fe187c0a2814b10620d6c14a81c4828b0cdc2a781451081025e32382ad007e025c24681ff031a14040a4418d86fa230a0a4ccc7194e0fc452f4097807e025c1128223040a0f54074854f02921bcc0c682831081075e0ff8677155e3fc40ad8ee2831b02542468ae50c3e2ba43708789073a0e0c2f782f3031a1a941cc4097855a00fc00c813100e209641ea80e903ae052c04b425996c24174143863504b1075e09880710032153c05586f311ae2d8482e89ee81d3192407441498fa20f4c07d873d029103a619c8223044a087c01f8635050609dc2188205091a075c1d183d506c6209c1ba898306921f4407484de86eb24a41ba85e7105e164c4de437591062722074c82707aa0e8c1b1848d0a66)) (q (ReplayFast.packedGroup 6 0xe2409a42c196ee26041604135803e18d43678b77172204d45d4443f8df60ab420543c787262482047c08f078d10f62f3844508aa18443c44431841e1ab2160c413058110be5ce8b77026e2d9a1fec78316ee104c5b3405780ae28521fdc93912de2f544a943f1803e19a21ecc01f0e5d0c3e2f9830e816b13a405a400b8a52002a1e9c55f161d0f363688be4878f0f1c32b43c58da21c821dec3c309490eae29c83f082731b4409c417f877a05fa06cc70d01b10e6635b874087071b6c27386f7028220ec08e83a7088e06f207acab3159e04dc552407580ea03d21bfc83b0c3a0aea1bcca5d15fd0dd61c4865c8497092c27843499ae20d221b1c39111f90d6e1c4842e85831b3c16088450dfa1a6c3e342c18fe60b021abc38908850d2632a83398e12305219bc6e30dc212ba19ac3890dbd0cbe1c88492864f190414a83178df608f218ac6c70d82147a187c33b16450be6273854d0dee050426342d39a261a441b442d18e1a2a72166c4f701a90b062de830084971efc1258356857b007c559853715790a562c08294855b007c2fe4295803e1792148c37b181106ae1c88508815f043c19886dd043202bc12883f303550a3e436886b10d204dc4374283810e0adc39187b085030e444a34265803e2e2a12cc4ad14d9013e114801f0dba0ffc027894b0cce08fa12ac8951116222429b876c847f020c06087ac846f021c04180c1018e0b32112c025004e17d2111c01f0dba1472004c2a300120b4210fc3790ff1085e19184cc82930ccc3cd40e581ca0bca09ac70b015104ce0998a470b1628d2099c5990b1a3172074c01f04aa2ef44d540a988262f8204bc4e3105902560f6821907e9006e00d857e80f701ec2a3853b128101ee55a853f128901362c389e480571d442c68597155100861e18a40803f18d432480970042013401589a708ae01ec00f8d0880f701340158581042e269c1998200809b191c010804d0056160410289a708ae01ec04a80e917a602a40a48589026502a642c87ff088a204c6188cfd166a02a4680413399b630ac5958ce101530c24244407b826a3072026c1250c8e00ac4d3848d066200845e98677155e01ec37b8237015204cc0268205044a03ac10f40a9815201ee010802b134e123403d804d040a089404a80eb044501ee0268217040a025c11f8127023e16840108aaf0cee00ac4d382590e3a01ec5578677091a126c2dc87e51c76088a12cc4250b42008425382850e5a16e43f28e3d0af108fe11283aa84472f4c10fc859088a204c68441d387ae0daa09acb19192a328c29e8c9e81a7163434a40a98a5e025e324809701a6062c11283330f721d9430581250e1e1b7401580a90dee1d9c20280130a9e0e02054c09701a604940c5822500420ccc3dc8205022e140450880950152074c26083c105e60e743c48d088153284409a83c1015104d604a813481a7192404b802b004204942c0820508ae269c069413585e6201c1ce8c9b0f123252069c0e90d62284409a40978c920084069818b044a087c04a83330f721e6c1448205012d087e01080d306661ee40c58217008e088c3b281c7823e071a099c6d3015a37c2069c6490056269c24686b102660134112802115ae3424102821f15ae034a099c0210056269c09989af023e049c11f40d3891a1ac468486d101a504d604a82f3073a342409a81a8847f013410b81c7850a076c0e3421f83322a2a0d4c30d05e60f3c1ce84790d52179c23e8c9a831332ec64d853519dd04d63c48a8a8267246443e88dd113e23ac46d890281a741d4065c4790f4e179c68640b187860edc51640a9961a2ce458c8481166901962f381c4804300844d3802a80bf031440140218c820082024c6fd108a1fcc40b84870f1232e46358b2d1931011628985de8043191c31a802b0662012401080450b02085c02f8027011217d4140885080bf085c08986f706621b741fa805f04ca0a04128405f89ce1bdc29983310dba07bc38c80648043017c0158331009a0084011818504ee0dba010c04d0446085c102804500be0124092876f0a6605e41fa80b514661cfc2998785078a008441785e7097a12da036c113024e1b7401783ff0e6d017e08f80498c6a0114299802b06621b74024843f0dee017c3878765031611dc06583ff00cb10141c0405f80560114024843f066202c40f6820500ca017c25d88d500d9017e015804500920cc40f6820500bd01b6099860a80bf19443c48393102e27444b189d5106a017a032c5450d62019431d806c80cb019405440b1808a012402682050cb61234358823f167620bc2f38393138902a60cc8650809300ac1988117015200ac08d8677008a14cc19886dd00921bdc3af8b3f0282042c0c290b90b66091402d802f01621012024c0d3019216fc0608089008a045c2698533026a1674024871d0bb504d601580450eb212342fd813481a7011408b875909a61234299804d040a04d408d811707de034c052841b09a20e0209ac6b10d9e062483a87f681a7046c38d406d8ca21b3c42c84450726196c4c78601133d011631a802b008a0494198806d0153062c10b820080db0114026820500da087c0928259015101ee2ad807b14ba04d2054c393135a1634498406d823e0112026c5810055011631a802b066201340f6820500da02a414188450fe601142e080d280db) (q (ReplayFast.packedGroup 6 0x4fc2c08205023e1bec01485f702c6021c3d88667072209520b1c001005217dc37d85690c9604fc1d6844902c6199c2ce841b08d6127c28a905507e5058e09f80290b02081408f8117037e180c448839109b1013e198864b0dea160410c810b07de15a408f811706960da46a081630ed6093c06888c90856415402741bf87220af2050c0a10852308a0d1c6f7066207b410c84230fa209e40cbd0bb06d9056e2a484e7066207b402583f50e7e098422380f5a10243ec2354001827e0ab409f833103da000407a862d07b103d6000862d01e904a63718391157903d609f811f022e00a404983a1065e01ee37e88450fe619d41c88ab2804f05041c9804b048606f485d82ba800720ec001837f08a60cec16f400387061c6461d400180521bec2fb864b000601ec22781290b020814113821902b6000401180890efe11d406090fb004e0a3c21b839508d614cc3b64001805217dc37d864b000601ec0948581044e08640ad80f50002060608781e68003199c2c08219044e09d419886dd089e1bd43bf84230fa21d8413c880d1ac216a44b8846308d2185446280010e32127a07ac5810432089c07a815b889e15242938113210243ec2dd846b083a41e203dc07b0b0204a203dc003005217dc37d864b0252089c10c807b090615bc0ad810f03ce03d60df839501e9056e19886dd0dea1f443bf8d610202185400381810d9901ee094821906621bec36e8003005217dc32586f5024a044c6858619000e16e403d86670b42109425383f50376061c0c1817b09521f54341867102d901ee1028125079a0f1c3da839100f60f0c4484129800600a414e4003805217dc37d864b00062ed4227855702822d244d084ef09da26c4126815b0252199c3d4831f00de10a423541298b0204a20adc04b20f216ea001c0030b0204fe01483168247009400a8232800700a42fb86fb0c96000c33387b3005217dc37d864b0006048c09f8219022e08140cb841b02b61c3c6b9833f0dc9056e1d0832f064e224209fc32f0df611fc56685d10dc6137432986fc824700a409140038df608140918129022e1cb45188003058e0cbc6b985f702b62242001c7b30216089c08b83310dba065c13884490b4e1c945028137049e465c10b80c52172193c00141378dea0da4853862082531bec1cc8acd026e1742091c11f0df6081423f8acd06e2160a051c3891aad027645688791162229c14f88ae8053028c04e80290c6a007c37d81230816203c08481150346073c09f802503cd048e00f86fb024610242054123803e1bec091801f101e04540d181cf027e22a41c48129116a1204455413f8aae050408386f70562034426a83d7166d04a645885411155041e16c84471731028e04e80290c6a007c05186fb066e13941c68357020e1bf44b28845102e075a051c09d005218d400f813f0412199c0518129066e00f437e8845102e0e240eb8734841304fc00f8029031b0e244058b76827f02740c6813f003e0e2431a83370052260437e88450fe62ddc08388e516b9063600f83890c6a0cdc04e8029007a1bf44228817085e06344ed8762831b075c5b8413f8cce028c094c18d20d641bc1d94011827e004204ec209025200a400f86fb013a102c09fc667003e03fc0ea806b04f609dc123824505aa0b3c04180a1232e04fa035c07700d61da423290eb050d027610481290052007c37d840b0023199c00f80ff11e213140da827b04ee0b54167809d0fce06dc00841b5803e03fc03b806b08ca06d41434209803e1bec205801f0c6a00a409482090b3a0cdc2b48779081e090437e8845102e240434386a307121e62120c3891301082600f8635005200f419b834903df0e2420c4129805204d413b8128827f153c06882410b6a112c1308d490d960c42094c135003e1bec094806b081504a600f83351ae20e6c1c482c0824713944b2813706e901ae37b801f027e2eda01ec389083d00a6094897f025200f431a86470232007c37d85ad0a2e0e344b286e106ea133c01485330dfa212c3a1806b182900a609185a3003e082419d8245042a305433681ef16420ca401441ef8d7a1aec0f78203081e0a2421a402980520cec1228d0a841312e4104422182f21a12094c01f02521bec20581cd8cce168421284a700ee158c0f780b5021a1b1c365848f05ca091414382f5095104a601e801f1ae204d4102852b1676305201ec6350c8e007c37d803d02321e5428b838d0252103c233842d083a07341228215050e0c0c60a866d15222402094c1190e961af436186c70d9613ac274812306a2041201ec03d0ab6166c00f852f084a42946118779025100f62cd8635003e04d41ad821504420e046b8803c87031bec61d840a807b081400f803d081e0ce483b403d8ab61b6c3a583810d7a1b0c36584eb0079110e3178b6b16d910ae325844d08d50ede35c8672872700b434b4329881e0ca21a2c34510590136215859300990c9e1e183b7145d04d62218327026a1cc2140c3930501110e09a801f064e1bec2c0859e887f091415d413583fe16046b8829502690f361c98391127904d609a839b87122d9a1a2c345105d04d609a85990b2a0e6c594811f14850e6e37d82ad118d04d609a843f0712047c37d86cf047a18d408f8ba90c8e2ec45c8870b079a0c043fa8835073620f45d6413583fe04d42c08316826b) (ReplayFast.packedGroup 6 0x66c153817d171d040642c8455061a0ec44ff820d0342092451e8b930c25039e59c8925061236f4084403d803e2ebc322803d0e163392033c05b0c6a007c00080cb00ce2e6c6778cb109ba1b9c460850100df179c1a24067800214042c786d1061a0f3c0008787198d014e324805b003e000402982990c6a0404480881d079e01bc0738711077e019c46f8b8280a7000467d805b015a000431a8ca7023a04540298011807e01640084053800234544808053103a1a941e7846f0a6a331a08ac01f00b60004653811d022a04345d341158f3a007c368810d124a045208ec001169d045635381a8821b179c368845b17c220743528c6c815b016c32480ad0002017a065c001194d02b600086490c6a007c05680cb0202240440b8835077e0f9c5cd8bab16c904061df8ba681cf0efc5ba40cb877e2eba056c64900b618d40008531015a02d62808052815b000468a408f857202b42098c710d5e3032033cb9b18c22dd202fcc750826329a02dc647011e016c08c81cc80b7016c3e08001011e007c31a8119053204740738215048a1404033805f0e95019e368840f0266019a047c05b011e157c210803f0169023e000805b023a04643e0801f16ae18d403b80e7048a032c0998501011d032e02d8001023a039c122833b021a045431a87c10232007c5ab855f0da204cc280837905e616cc190839d082e2c94176874b0406103c10280ca811f007c080828680b7191c08c805b039a1924000811d021a0454608801f053218d4557808f1ae60a243be8d1a811f304436885010fea1ff455780fb011e1e8a08ac03f1076111c017408f811e11c467440fb97a620a40ab406797c2019a02fc29b01f5016e02d8119003e135c000856300ee429432384250a5e192408e86350a02126c02f8101840a042202fc4e902f20914143841700be16ca047cc5318c6303451a829f18b9016e32486470002046400f84d7182218d44d7808f0da20c341ee82f30e86042402d803f1076111c16f405b8fca040402d41098da20bcc1ce8789007a2e9a080c20f1765023e608810114be33ec5d98b4518ea08140e4808e8203297c5d98b45086231d2015c6d100562f8459c40fb848a233c885841680b72cc45868591132a2d0434585d280571b443268be1174d00062fb80010056005401280fb0462160407d805b053903ee02d802b0df6007c3ca405b8056005401280010bee016c118858106c5016e2fb800100560054012801f046a008c02d80fb14d6040429b89e9081204ba080c8f70bee005401282350106021c3e68135100a1d5c2b482aa81f71f3409a852f0f9a04d405ac0770c6a109400d405b803e00ac477805b14d61504015801f11de016c535858f016a27a4068c1410dee03240638087010a15dc2dd8b370e6502d637187a480b700ac47785f70002005401282350b5a04d402d884501a214ec05a40d18dfa1b8c05ac52f13d1016e00084d70da2016a052c9670b1e25b2051c20f007b1b446bf402b80560ab401e40739ac203ec685403d880200ae01580010bee00f4038cb3f00af007c5be403d862e00ac01e807100ae01ae0a0855300e601ac12380d10b6a112c28d405780e20004015803d09ae0e240f78b7700ae15045ce405780ae34a2038c02b00df00fc02cc1410dee155c0848115005e09d4223852c807f0cec21f403d874a0be2015c03d007e06fc000803d003e045c1c8861b020e016401e8391007e045c00f802a80b31954448870d040a062c54e403f823e00f601e8316803715a42ce821308d61c7438984030072176c250801b1b0900f61c4863500ee016401f803d130215a42ce8389066e028c4228817175a212420782130e261e641a4403d80b20004368803d0146211419c83f7056a0c0202cc03f0002046402c856303c6109405a91710afa18b402f40598df617dc038864b007e158c85286bd08420cec212800100e20c7423f85f7045e046437d824d061e0da4080846b085610e40db83ef0bee08bc26b86fb159a01bc29d83411122016424a40718002046426b803f0b42158c2128077084202d4852811d0676091426d84170c6a0cdc02f85b3014a0a1c10281f309521c743cd83d3182a17a43fc8b3b102a34d41718a24807f000401f8129022e007c0d581bf026a08142fb8071112104a601f800102520904051884507122ddc1fe8b1f0ea504a60c6803f823e00042fb8119026a08bc32385f70002046409a8129026a081426b86d106b60ce41cd8859105e1d1435585e7068e2bb4507803f174904a631a822e820f007c09440278246009a080c1650cb1039e2cd82208077199c0738101049600ec15d41018e76119419d84f081ff001c4d840a181fe009c1b084c509f206bc16a406f8722013202dc33906020e2469a40498662008c0c28a6680531bd419886dd0efe1f440808d6106d6186430e861521fe2312000c13f00020ab2001c2fd0f761a4a000c0010092000c2c083d90ebe061415940038092000401485f706c6000c2a98141006e113c35a89b116362d2412685b500b60344037813080071bec001855302821bdc32580270e56226409a80ff014240fc0ea810709aa0342024c1630c5a000409f85810432047c08d81170052012406380c9030a2fc412984988093000409f81630ad216041d6804908360b72024c205023e06fc049804882c7)))) (q (q (ReplayFast.packedGroup 6 0x443788005004a031c00a80190662009c393862b2126094c0b3836c804f006400a80050de200442fb882b0662031c04386f10e3a170c11f805706d100663218027000a005400c85f70022048c3e0823700ce18c4056806c804f001400a80310022009c44540318f82032406385590b7615c43b94027800a004400a87c1111a006444485350c8617dc00880050246005406380c10106021c19188670ada0aaa00cc5f70022001409180150f82031c06086d100621c9c52682f90ae216b419183b911360064068830d07b60e1404e40198bee048c4428867009a028a00ac005018e008c37880110bee00641988765002a15440a681d2802b00ec0118015004a1604118812b0662020c04386f10dae0adc52782830e32261c849862b004e1eec306836d044a00fa01dc6f100761ca42ae403b8192009c0fe85bb0e3e067c22c822c804f1bc402440198de2206c0028015004604b400c8005019200442fb802700a62d2c2dd803a80a700440028027003217dc060801521f603240638089004a021437886d710ba16dc270803b0c56094c18a8053136228e41eb403b8246031c06080890106021c11b894d064601ac40487e3060e0abc2bd8f92803300140088885070e2192002c6f110360012007c3310032016410c8580800b016c01d800f0b02086402580050742060424b405b800a00ec0078581009608640bc8125109a2e7a01dc05b002200ea013c0b5004d016e002858f00ee016c002858f00222aca03bc011000a01dc05f8119000a03461c28d34817f164c2c3811913c902d61c2838f12d5009e4a1838714f1001600786f10dae004400280270662045c1d6811f0b0215b484987150a0610143188581075a00b41f8806f0ed611aa050c535156501be19881970361009e008802700772bcc5ce40278de200142b690930e3a18c4321800f016a01bc01383851751009e03784f3002217dc06880d30142009c125803b0ed22d9c3c880bf16b1034e5d88b850a6a1b9c34c8b671886034c6b888570cee2eb4336823b04da3992069c6d110b210f43368bac81a30e14037c01115aa13cc00885f7150a0efc0378abd0142009c125803b0ed22a9454e80bf8e1a00aa037c4dd0dce13f403740b58c6202fc1c28ba9001e001405f838500b602d408c8d70816b1bc4321856d1762424c38e86d1188602d45d640bf80222a14318801115aa001400783bf0de215b4849871d0c8600443688add15b213f405ac66d01c9016e1c28b76800b004403b800f00b61bc42c08219044e0cc436b863100b2155441182750346098438a8609080e0ffc1d39081000a11aa054c38f133d016e00786f100ee0cc404a802d0ac21074849871f0e6d003e02d80a9001e045c08f83a080cf0e14221400f80b6190c2b680a900da004400785f7045e0c7405a8305070a3e440338b9c816b02d41848f9100ce2b3a05acacb0b0e2b0a033c5cb1f1d003e2fb800f0b0e019a054c6f100b615b484987150c62190c36b80110bee02a405f80b50159032e83682fa815b0c742fb822f015902fe05486f100b615b4849871500221b5c2fb806d016b01c4085858109560b5c07182fa80db004403640a980b6190c008831d0c6217dc08f822f015202b608883f7015a0e141828dbd105e179c5d440ad815a36f41848adc815b20bc05185e714f902a6008811f00db320457a4067892a0fe41058ae680b7016c03686310de2190c033833100220c742fb80190aaa208c38a85d70b02048400e822306d20db41e58521015a0e3c5678add015229ba056c963137a2754054c3c10152205c3de8789097d02a618483c10f8a20d41f590310b9a17247eb40198662025c00c40a59a1642ec533409786621604090810f003a342a033c6310022019c4a685f7063a08bc368809700d60e3c1c2830b0782029465f83fa812f25342fb831d045e02fc054838714ea29f404b8a60815324fc49b8949012f163c18485e71b7a20ba036c6f1002217dc2b090930e2a1c7c03b83310b02049c036801d03ee041203bc077071e0e144bb407780220ddc4a8406b871e0e144a9406780ce0e3c1c2896c80cf25141c38a7a80b7081400885810221006600c805980b2188c69f8d0a80b3051c1b540538de21b5c0fd8366807f14641ae403d867a1e82008c649002100ae36885950151004600f80110815006e4dd858f1339004600d801f0022000432483bf1175006e00d87c10022000431a801f11761b442b888dd0e1a0cac0158903101e10240e180d310f900ae48985e7003e22ec2fb88f90dce15a401588f309ba01bc09c83c50b0a21844ac840f0ef223aa015c6e7003e22ec08c890310fa138c2c6806e8037192400880010c6a244c00f88bb0ae2237406888f912161c3419589030dce161c04b40118002007c00d80110f8200f200dc02b003e016c00880770c6a00fc00d87c10ad2000402980590b3a1de420780b51a2900ae02d80110f82032a00dc7c10002014c033801b081e14040154067994e016668a87fb0219014e3e0818e807f102403540118c8e0004008801f0c9200f61df8bb28023192431a8053015a016c0a7801f000217dc1a680670a0a00fc40780590386131451d81b504720bdc00885c7007a329c0738501021204045cd820f166104062f384150822007c12d86d102120404107820711720e5c45b8a130f6e) (ReplayFast.packedGroup 6 0x306c00b80090256004c304821909da111c1ff80f504c1004e37b822309b61a3400986d300360f3c23d8ced0a86270a00dc3e50b620c3200bc5810096007c2b981f1019e09d42dd826080171bdc00f86dd09ce41cc0ad4005800a189c001801f0002002c00b400f8002007c3188010801718c4002c00b0006001408b82ac8017000c00f8005022e1604198810f014a1bc400e40058006002c002800f012606fc00f81ab00f5003e0018005023e0ab2002c00f0c72000c00780250036002c0108047045608740e38ad7003e009412c831d00d208741988677155e080470180048017000c010800f043a0094198801f0062002c1568665065e080410840198d620e8404986cf0dfa211c1c88028801700c400780030036009400f800b0cca18e418e82590cee2abc2dc87e51fb5002e21380250a02198c00f8639063a01a412c800b003200dc33c906108060a8c235853301d6201a01bc56f090628ec0ed8cfb0102072c7ad4031801e198c00180210456087400d8331003e047c14285a100b218e439683b680530eec42c4027820e1952012c2290b01006e31e800f8006007c007801a80431604001401b8002005e56983911a11003e3218003001e1bc4198801f0dba005c1d6858100de059c3b590930e2a04ea00bc00f0f82000408f83af0de2007c261856d21261c542c08057023601bc111876b09b60c741f2801719da32dc29a8c96802f1c1c3c58aac801f007c000800f00230a04568838f1381003e198801f0de2003c08980a50b01003636c86c70d8217b437b81bd028600ba004c6f70079000e001823d0c82002400087308013190400440059a3615d40028d148013000c0008d08800b17ac35940038c7a19240008d25174500060018001000a247a001c025001200a4001858105660f62001c0030c5a00440028025001200a4001800d022e047c1d685810dea0cc436e80170e1e2e8428184050ad211ac3b580fe802f17dc1d685f10662112409b824f07ae013a006c0030052002401280050022000401f862d0bee140400b84ab040a045c03486f506621b7412c831d023e015c16b8d6106d21dac0b3816d05f6003401080470ece2b5c03a801b08560f42010cd610f9207dc37a8369004204dc85c857d00721c746a74021832a07d200dc6d105e602ec83b8b3b011e2cf2001c0250052045c00480050022000401f8205004e047c01880eb0bb2000c00d80370bd200840e28c74806f140401d40038cc21cac10c8117066216741c58155008a0edc001867106d200dc17f90aa804f00fc0128029022e002400286dd002217dc255811b023e192c01380c3019e15f404680490b3a10dc2df804c809317dc02284370091011639580450cbe0672013c5f70c961cac013867f0992132c022859d086e01362b48a510bc1009e2fb864b009a16743ae80272155013639585f7086e15a402487230d260de418d40498ad21cac024857f0bb501262b4847280772b5c83b882f0bce024201bc3310eed009e41084328037327c686806518e1002e4a7800b13d500661c7899c80172aec1d58ab08013009436e803b0b02089c10c800904ea00a41d6875f167e0f645d090c68013002c3168008801700942c08205000a00040058117023e28ec68d8b3b0786297a005c0250076160410c8227040a001400880010032120c56f800b03020124054845f0dd63382005c001002200140128adf090615bc2c08331044e08140ed87d1073e108c00d83b515321efc162878b21f6119c23080c5139e2384303804900160fa4077401b800200140088adf00362f4c0588026803300440128581000a00040928501003200dc1c783c3126500de1e189ea80332b7c00c8205006d01261c7898c807700243168005004a00a408b8001002200fc08f85f70956081401d82d703e6052201dc06914762f4c41785e71a2900de41785e7071e272200dc38f003500a600280110002007656f838f13ad00661c781d88013009419880050dba004400085f7003200dc01481250b02012c01d801d06621b742c086f70c1213b41f682190a0a0d345aa86050d12114c5d0871705a600240b5817308821f5c86d805502d2093c30c804902da0b2419183d7018a0d62024c1870d0605ea00ec2050bee007411881f70dee0da412c872d16aa236433582ff152e0f5c066805e80772b6c1c789d2806f050403883ad0b0213b401b83d88053006401280110076160410c804902b600a2024c5810432056c0d1403b803200941988005002200042fb8259063a2d5401f801700961dfc00e827104d623643c9851102d900660128331000a004400085f70032045c0928581040a012432586f50076001c2dc87e5030602bc1e44049822e025c37a864a80330014012872d06621b7400080490b02086401886f5009a042c08f80190e1e1e6c19f8251058e0b1459784a10b4d00662ec87e50da2006452f404d806200940248331000a1b740088001009a1c3c0dd8095005101360588581040a1b4424d8b3b01f50126002802506621b7400880010bee096418e803f0956005c01886f50092047c02b8d610ed605b406540498dea00442fb8017004a0cc4685804b003900fe2c0802480771bd40394031802200145aa40278da220bc42c86a90bce423c64d818908f50096002801104790066622817f19d1005623680bc800b)) (q (ReplayFast.packedGroup 6 0xccc698402b801e00f42a580010dde047c01b84590061003e002800f003e00b2003c01f000d003e0078ade804b009455b8aa100562a9a019c0331145010e0198250808300cc392403f800a1dc44a8403d8c9200a201ac0050ba900ce36b86dd0059009e0028950804b009c00f802516fd009e0028ab8804b00041b98bde80430094184830b14dd006e0ed88d68023046c18c821903d100161bd80050722006a002c0050002190c6034005800200444c1856d0c7a2ff48578021000200f400889830c62300408f8bd90da600fc0138bcd0066426457c8835106e001421e82b51a4d008600086810c620082013c001006a00f431e848b023e18c4013804100022f646008bfd08260432020c03d000200fa013c0010b0a0ad428581d1004d00fe1e18117144100f61c2800116a100ee01e803b172100f6000801f158a0dec5f7403b80022e5a01cc2c7001900de2738632806b00444c1403397aa20e46234031845a1c7c411402d80020c92014c0010349009e2b585ce804b04f456e40238a1a2b7200ec70f165d006e0008c08802700041c78a86802300041c3838f16a2007c54a4007803a006c00380230baa383c7d180111cb2009c059802910823f040098024804f007401185d50036004472c80071eca05740128117127602ac26f4011803a008c2ea801b000e145449a8f6509be004449d8117004b006c003801d004617547d180271cb2145449a802509be3b7c4ee81911e5e1f2c0f582c31f61009e00d8007003a008c2ea8fa3004e3f0401483a8804f007401185d50036001c1818027038602cc2fc84df1dbe3cbc28389dd12760a941f5811f20fa1f14543874d0876165c06a81a0804f018400d8007003a008c2ea8fa306863d940168031004e1bec149835f02ea17fc3e540319d320c740c882a90f9600ca013c023003a175400d8343000e3e8c7b2802d1d3203543a68355004e137c1cb40278bfe009c3ad8364805b19c410d8f950552097406e402981be0b6c05985f91dbe01e4797402580360092009c117035a004c014831d03be0a3439482cb0c4900a6347877a8047006c0038023003a006c00380290a2a24d4078804121f6045c0168fa31eca3b7c12f81b31f2a0a2c338846108ce02dc7d88e991fc63f747f882e100fe035c174402d81e20e44003861f07c618c47a98ae908c202dc7ba860f1f0900a61c7801d0036001c01483e30746042c01680b3022e064c1f1802d01e600d412f82671ca6393433880b70062391201ac3e3005a03cc1bd838f1f52395478c8ec901c2014403e81b9054a448405b82eb1f5500c60dc807d06f60e3c17382671cca392c73184b301f2036c251402d9ea6099c72840299f46099c72c402780360d7c30f87ca803b006c61a818b04fa006c003801d1f823e841a78a950036001c011c0250f15007600d800707c20ea47d180b304c6137c54a401b87aa0694003899b0316002400e85e5052218c4321878b1a6e255c00d837b0043301c600866d180900760d283d5003a0ccc08b811f0bca27b426c8ab315be165c36983d50f0205dc27e8081077a2af42a88ace803b266c1ea81a5031600240258333000e43ec00580ab11ae1e2c4a8400991a2002200dcfab04be3e7c00d82f104fd006e7d582631fb1001e00e80070c62095a003c01d004e001c0fc8021034a0d0c61a85d51f2a16940118a6306fa0ea400d85151cb1008e38086248043008400ec00703fe2b7a00dc0351f6207947e085a50136018a003c01d0116001c13989ab0541001e0fc801d0116006c61a8023005209a4003808b1f2a0a5430f400783f20074045801b186a001c39c8e58805307e4045801b186a1ce47e0402383f20074045801b186a09bc7e083910c3d0076013801d0045009e5e282ef0dda18ac0769093063a1c743a74023804618c412b80258a2a0ea2011ce5704d20084729401d84de09b400e8f91004318c45de401d8c622f1200dc3d5217e062a00cc4a1013245c200bc33302c100261998008802300440a7801380020a5a008c14f0a22054c000814f01e2004c00881c08027053c000815302be02ac76f40118aaa052a007c00103fd00360f98235003e295a005c0b90f0100260b082f118690016394838a80071b443698aac800300140048003000206143af40018012000c08b80050eca007c000800b0f820034419889b091a247c0078665023e06ac013853707222222007c3911115002e0028003003e0004005800f0c4e0032007c631001700140648003030a002408b8331003e031c060800110b60da4378811f0eca007c00688330015003644783911219002e44d87ef00321fbc47c88f31476010c04040098012002c3138331003e001406480c70182008c42d818506dd002e00287950c7a0026002800110de0e1c1c788b3003e223a002c003000a0024005870f001e189c006400f8ebe2cfc12783d680170024313800500060cc436e80090d12002c006c003001e0026002800304ca000c0028009004a1bdc198801f001a160402580130c720c740084013a1f6001c8798368802305b41f083e901ee05648628150801b000c00480050042007c025821d001a0782004c0050006007c00080090e2a16041ec882300210026002800300120fc4016800b875a01c2004c0010006007c00880050dee208c2c0804b0aa20cc436e87030016) (q (ReplayFast.packedGroup 5 0x744a8800905a2000c01582b50c7a18c408b8a95153a2acc5698ad5064e1ba4196882d09ea0362003c00f000a007c005801d12a215640034009801e002c01580050006007c2aa80070012045c4a8803f0a860df40094009801e002c2aa8333000a000c00f801900122544081801a8013003c00580190c62190c00f863d1046062c025876506661c3c3778005002a053c08580090186266c0a28017002207cc04f800d0086008c1548fdf1cb63a747f384910599002600786310c86007c0c58003000a0054004802103ba19dc01180a68043042c69b80308033003c2aa83330dde24d423080448017002c0078005003e15b400c8950801700841ea818b1336001400f803d004a2544005852311ad00960078005003e008400183d5000e062c102811f022e009431e8ab7155a14d45634025803e001415a8025003e136459d4025800a2b62010c365001e008431880e88043008400f8005003a254400180248043009c01080151d76007c002801d12a2047c0b8800701422af2013c01f000a000c5674025822e2b3c00f81c913d9008600f8005152a000c00a800506a600ec2dc80471f490076002801f00330df454a40158002007c01a800f0c7a003c32183cb031630d410282890c62001400f802315a6087c56c4011801e062c61a81f30eca2ee407e804b005e0ccc38786ff0065000e0078729009a000400183cb0ace18f484986bf002230d40258039034e0072008c01f000200d4001c03b001e009c016846708c218f43218a53022e1bb435d86b90d7a15ac08f804d040a154400f870b000a000c02a8019004205bc24285dd009e1ecc2d4878f0022009420684e30029008600f805500061c2c30d82f3009202ec4f68aa500420afa00cc00f0e52007c1c5859d0fc20064255906e805b003c01680270c7a294c08b86ed023e0134394800500a2010401d801f00aa014a020c00f022e1ae400f878f0c361e5c02040558b1216344f140538e16007c1028ad303322b52028c00f000a009c31e8a530ad600042a88d69001e1afc01d870b0b0a007c08f8003022e00040e181a70f1e0c4c1ef89ed148a2a72011c01f00462b52016c00f00020f540138a53009a18f402586b90e5201440208039022e042c0164051801e00041ea8a530d7e069a018c1b70059009e0078001009a154400f802702960f544cd85230ace002c018404f801e159c19980010e52069c2f1400b8666002a013c001001e154400f80270296159c00f80071082145402e404d801e1ca42b386248093007c5374047803e2af400f85ab159d011629681950f0100f649a80ab016635a201bc649001d00c646b8026805b) (ReplayFast.packedGroup 0 0xdc0148001001e001c002801f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36068 : (runProg 6 (evenMask 217) (s36068,get4 s36068 0) p36068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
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
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h74 h79 h94 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s36068 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R Z7811 u104 104),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R (R Z4936 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),(R (R Z5502 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2602 116),Z6524,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4120 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 Z1009 116),Z5085,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5761 u109 109),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2878,Z6938,Z2878,Z2878⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4640 u109 109),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1177,Z5229,Z1177,Z1177⟩,⟨(R u74 Z2177 74),(R Z5858 u117 117),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u116 Z3105 116),Z7287,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z615,Z4811,Z615,Z615⟩,⟨(R u28 Z1403 28),(R Z5386 u117 117),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2318,Z6212,Z2318,Z2318⟩,⟨Z3458,(R Z7480 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3784,Z7837,(R u65 Z27 65)⟩,⟨Z902,(R (R Z4965 u63 63) u127 127),Z902,Z902⟩,⟨Z1743,(R (R Z5558 u63 63) u127 127),Z1743,Z1743⟩,⟨Z2665,(R Z6636 u104 104),Z2665,Z2665⟩⟩,⟨⟨Z292,(R (R Z4250 u63 63) u127 127),Z292,Z292⟩,⟨(R Z1072 u117 117),Z5139,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1972 u104 104),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2941 57),Z7021,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u74 Z483 74),Z4733,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R Z1232 u96 96),Z5283,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2228,Z5890,Z2228,Z2228⟩,⟨(R u126 Z3205 126),Z7339,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z678 u10 10),Z4869,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1461,Z5406,Z1461,Z1461⟩,⟨(R u126 Z2391 126),Z6292,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3525,Z7584,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3854,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z942,Z5019,Z942,Z942⟩,⟨(R Z1789 u36 36),Z5584,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 (R u100 Z2708 100) 116),Z6725,(R u116 (R u100 Z2708 100) 116),(R u116 (R u100 Z2708 100) 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4313,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,(R (R Z5168 u109 109) u117 117),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2958 121),Z7198,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z529,Z4759,Z529,Z529⟩,⟨(R u121 Z1280 121),Z5310,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,Z5996,Z2254,Z2254⟩,⟨Z3333,Z7380,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z725 7),Z4892,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R (R Z5430 u63 63) u127 127),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2454,Z6368,Z2454,Z2454⟩,⟨Z3610,Z7701,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z973,Z5057,Z973,Z973⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5734 u117 117),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u126 Z2813 126),(R Z6869 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4420 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),Z5197,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),(R (R Z5833 u109 109) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3020 57),Z7262,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 Z566 28),Z4782,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1384,Z5366,Z1384,Z1384⟩,⟨(R u100 Z2282 100),Z6060,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3388,Z7454,Z3388,Z3388⟩⟩,⟨⟨Z811,Z4910,Z811,Z811⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5477 u117 117),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R Z2505 u104 104),Z6452,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3675,(R Z7777 u104 104),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3752,Z7819,(R u1 Z13 1)⟩,⟨Z875,Z4942,Z875,Z875⟩,⟨(R u65 Z1703 65),(R (R Z5508 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2626,Z6576,Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4152,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,Z5093,Z1023,Z1023⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5767 u63 63) u109 109) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6945,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u74 Z467 74),(R Z4660 u117 117),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u32 Z1197 32),(R (R Z5234 u63 63) u127 127),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2196,(R (R Z5862 u63 63) u127 127),Z2196,Z2196⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7298,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z623,Z4849,Z623,Z623⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5391 u109 109),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u62 Z2354 62),Z6236,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3489,Z7506,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,Z7850,(R u65 Z31 65)⟩,⟨Z908,Z4972,Z908,Z908⟩,⟨(R u100 Z1751 100),(R Z5563 u109 109),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u116 Z2696 116),(R Z6656 u104 104),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z296,Z4272,Z296,Z296⟩,⟨Z1076,(R Z5149 u109 109),Z1076,Z1076⟩,⟨(R Z1976 u104 104),(R Z5794 u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2945 57),Z7033,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u74 Z487 74),Z4741,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u57 Z1239 57),(R (R Z5288 u109 109) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2237,Z5918,Z2237,Z2237⟩,⟨(R u126 Z3302 126),(R Z7348 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u74 Z685 74),(R (R Z4875 u63 63) u127 127),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1472,(R (R Z5411 u63 63) u127 127),Z1472,Z1472⟩,⟨Z2401,Z6308,Z2401,Z2401⟩,⟨Z3545,(R Z7623 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z952,(R (R (R Z5035 u63 63) u109 109) u127 127),Z952,Z952⟩,⟨(R u100 Z1794 100),Z5710,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u116 (R u100 Z2712 100) 116),Z6755,(R u116 (R u100 Z2712 100) 116),(R u116 (R u100 Z2712 100) 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4356 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,(R Z5174 u117 117),Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z5817 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z7223,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z543,Z4763,Z543,Z543⟩,⟨(R u74 Z1322 74),(R Z5319 u109 109),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u100 Z2270 100),Z6016,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3352,(R Z7388 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u32 Z774 32),Z4896,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u62 Z1520 62),Z5459,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2463,Z6392,Z2463,Z2463⟩,⟨Z3620,(R Z7713 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4008,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u28 Z981 28),Z5066,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5742 u63 63) u127 127),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R Z2821 u117 117),Z6906,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4540 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),Z5201,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),(R Z7267 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z577,Z4790,Z577,Z577⟩,⟨(R Z1389 u92 92),Z5373,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u100 Z2286 100),Z6080,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3425,Z7460,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z825 1),(R Z4917 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5483 u109 109),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u57 Z2512 57),Z6472,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3691,(R Z7787 u104 104),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R Z7824 u104 104),(R u1 Z17 1)⟩,⟨Z883,(R Z4948 u117 117),Z883,Z883⟩,⟨Z1720,Z5542,Z1720,Z1720⟩,⟨(R Z2635 u52 52),Z6592,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z268,Z4171,Z268,Z268⟩,⟨Z1044,Z5099,Z1044,Z1044⟩,⟨Z1931,Z5772,Z1931,Z1931⟩,⟨(R u116 Z2922 116),Z6976,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4693 u117 117),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1212,Z5268,Z1212,Z1212⟩,⟨Z2206,Z5866,Z2206,Z2206⟩,⟨(R u62 Z3193 62),Z7306,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z4859,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u62 Z2362 62),Z6252,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3501,Z7518,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨Z913,Z5002,Z913,Z913⟩,⟨Z1755,Z5575,Z1755,Z1755⟩,⟨(R u116 (R u100 Z2700 100) 116),(R Z6676 u104 104),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u7 Z303 7),Z4288,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1081,Z5155,Z1081,Z1081⟩,⟨(R u7 Z1986 7),Z5800,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),Z7184,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u74 Z492 74),Z4745,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u121 Z1265 121),Z5296,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2241,Z5956,Z2241,Z2241⟩,⟨Z3318,Z7367,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z707 7),(R Z4880 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1496 u94 94),(R (R Z5416 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2426 u63 63),Z6328,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3566,Z7656,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z964,Z5045,Z964,Z964⟩,⟨Z1803,(R Z5717 u109 109),Z1803,Z1803⟩,⟨Z2735,Z6789,Z2735,Z2735⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4380,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1126 u94 94),Z5181,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2046,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2046,Z2046⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7241,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z551,(R (R Z4767 u63 63) u127 127),Z551,Z551⟩,⟨(R u28 Z1347 28),(R (R Z5326 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2274,Z6040,Z2274,Z2274⟩,⟨Z3372,Z7394,Z3372,Z3372⟩⟩,⟨⟨Z797,(R (R (R Z4900 u63 63) u117 117) u127 127),Z797,Z797⟩,⟨Z1590,Z5466,Z1590,Z1590⟩,⟨(R Z2477 u64 64),Z6416,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3644,Z7719,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4034 u117 117),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z993 u52 52),Z5073,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1879,(R Z5748 u117 117),Z1879,Z1879⟩,⟨Z2848,(R Z6912 u104 104),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z366 71),Z4568,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),Z5205,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u109 109),(R (R Z5846 u63 63) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3048 121),(R Z7273 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u74 Z585 74),(R Z4795 u117 117),(R u74 Z585 74),(R u74 Z585 74)⟩,⟨Z1393,Z5377,Z1393,Z1393⟩,⟨Z2297,Z6172,Z2297,Z2297⟩,⟨Z3443,Z7467,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z840 65),Z4922,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),(R Z5490 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6489,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3707,Z7793,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,Z7831,(R u65 Z22 65)⟩,⟨Z895,Z4955,Z895,Z895⟩,⟨(R Z1735 u36 36),Z5546,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u116 Z2646 116),(R Z6612 u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z287,Z4192,Z287,Z287⟩,⟨Z1051,Z5110,Z1051,Z1051⟩,⟨Z1955,(R Z5779 u117 117),Z1955,Z1955⟩,⟨(R u57 Z2936 57),Z7005,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u74 Z479 74),(R Z4716 u117 117),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1224,Z5275,Z1224,Z1224⟩,⟨Z2219,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2219,Z2219⟩,⟨(R u126 Z3198 126),Z7328,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z654,Z4863,Z654,Z654⟩,⟨Z1447,Z5400,Z1447,Z1447⟩,⟨(R u62 Z2368 62),Z6272,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3517,Z7553,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R Z5013 u109 109),Z917,Z917⟩,⟨Z1765,(R (R Z5580 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6700,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4307,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1098 u54 54),Z5160,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1993 7),(R Z5807 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),Z7191,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z515,Z4752,Z515,Z515⟩,⟨(R u121 Z1274 121),Z5305,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2246,Z5976,Z2246,Z2246⟩,⟨Z3322,Z7376,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z719 7),Z4884,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1507 62),(R Z5423 u109 109),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6352,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3585,Z7669,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3876,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,(R Z5052 u117 117),Z969,Z969⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5726 u109 109),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R Z2743 u54 54),Z6852,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4405 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5189 u63 63) u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u36 36),(R Z5829 u109 109),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7245,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z555,Z4775,Z555,Z555⟩,⟨Z1359,(R (R Z5339 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2278,Z6047,Z2278,Z2278⟩,⟨Z3382,(R Z7439 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z806 u79 79),Z4904,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z5472 u63 63) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2490,(R Z6432 u104 104),Z2490,Z2490⟩,⟨Z3651,Z7729,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z188,Z4060,Z188,Z188⟩,⟨Z1002,(R Z5080 u109 109),Z1002,Z1002⟩,⟨Z1894,Z5756,Z1894,Z1894⟩,⟨(R (R Z2873 u117 117) u127 127),Z6925,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4616,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R (R Z5221 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2159 u10 10),(R (R Z5851 u63 63) u127 127),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3069 u127 127),Z7279,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z602,Z4803,Z602,Z602⟩,⟨(R u28 Z1398 28),(R Z5382 u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2308,Z6188,Z2308,Z2308⟩,⟨Z3451,(R Z7474 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z849 65),Z4928,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1675 1),Z5494,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6508,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3713,Z7802,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,Z7812,(R u1 Z6 1)⟩,⟨Z859,Z4937,Z859,Z859⟩,⟨(R u65 Z1698 65),(R Z5504 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z6529,Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4124,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 Z1012 116),Z5086,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z1920 u117 117),(R Z5762 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2888,Z6940,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z424 65),(R Z4644 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,Z5230,Z1182,Z1182⟩,⟨Z2183,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2183,Z2183⟩,⟨(R u116 Z3114 116),Z7289,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z618,(R (R Z4812 u63 63) u127 127),Z618,Z618⟩,⟨(R u28 Z1404 28),Z5388,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2320,(R Z6216 u104 104),Z2320,Z2320⟩,⟨Z3471,(R Z7482 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,Z7839,(R u65 Z28 65)⟩,⟨Z904,Z4968,Z904,Z904⟩,⟨Z1744,(R Z5559 u109 109),Z1744,Z1744⟩,⟨(R u116 Z2693 116),Z6640,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z293,(R (R Z4252 u63 63) u127 127),Z293,Z293⟩,⟨(R Z1073 u117 117),Z5146,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1973 u104 104),Z5786,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2942 57),Z7024,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u74 Z484 74),Z4734,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R Z1233 u96 96),(R (R Z5284 u63 63) u127 127),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2232,Z5902,Z2232,Z2232⟩,⟨(R u126 Z3207 126),Z7340,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u74 Z679 74),Z4870,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1464,(R (R Z5407 u63 63) u127 127),Z1464,Z1464⟩,⟨(R u126 Z2393 126),Z6296,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3527,Z7601,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,(R (R Z5020 u63 63) u127 127),Z943,Z943⟩,⟨(R Z1790 u36 36),(R (R Z5585 u63 63) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u116 (R u100 Z2709 100) 116),(R Z6726 u104 104),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4316,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,(R Z5169 u109 109),Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z5814,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),Z7199,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z535,(R Z4760 u109 109),Z535,Z535⟩,⟨Z1288,(R (R Z5311 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2255,Z6004,Z2255,Z2255⟩,⟨Z3335,Z7382,Z3335,Z3335⟩⟩,⟨⟨Z758,(R (R Z4893 u63 63) u127 127),Z758,Z758⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5454,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2456,Z6376,Z2456,Z2456⟩,⟨Z3613,Z7702,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z162,Z3918,Z162,Z162⟩,⟨(R u28 Z975 28),Z5058,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5736,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u126 Z2815 126),(R Z6874 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4524 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),Z5198,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3021 57),Z7264,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u74 Z573 74),(R (R Z4783 u63 63) u127 127),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1385,(R Z5369 u117 117),Z1385,Z1385⟩,⟨(R u100 Z2283 100),Z6067,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3390,(R Z7456 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z814 1),Z4911,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5479,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R Z2506 u104 104),Z6460,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3677,Z7778,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3754,Z7820,(R u1 Z14 1)⟩,⟨Z877,(R Z4944 u109 109),Z877,Z877⟩,⟨(R u65 Z1704 65),(R Z5534 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2630,Z6580,Z2630,Z2630⟩⟩,⟨⟨Z247,Z4156,Z247,Z247⟩,⟨Z1028,Z5095,Z1028,Z1028⟩,⟨Z1924,Z5768,Z1924,Z1924⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6953,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u74 Z469 74),Z4668,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u32 Z1200 32),Z5261,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2198,(R Z5863 u117 117),Z2198,Z2198⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7300,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z625,Z4852,Z625,Z625⟩,⟨(R u28 Z1409 28),(R (R Z5393 u109 109) u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 Z2356 62),Z6240,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3495,Z7508,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z910,Z4973,Z910,Z910⟩,⟨(R u100 Z1752 100),(R Z5564 u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u116 Z2697 116),Z6660,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z297,Z4276,Z297,Z297⟩,⟨Z1077,Z5150,Z1077,Z1077⟩,⟨Z1977,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z7173,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u74 Z488 74),Z4742,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u57 Z1242 57),(R Z5290 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,Z5926,Z2238,Z2238⟩,⟨(R u126 Z3304 126),Z7349,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u74 Z689 74),(R Z4876 u109 109),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1484,(R Z5413 u117 117),Z1484,Z1484⟩,⟨Z2402,Z6315,Z2402,Z2402⟩,⟨Z3547,Z7629,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3862,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z954,Z5036,Z954,Z954⟩,⟨(R u100 Z1796 100),Z5711,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2714 116),Z6760,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4364,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1115,Z5175,Z1115,Z1115⟩,⟨(R u71 Z2023 71),(R Z5818 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z7227,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4764 u117 117),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5320,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2271,Z6020,Z2271,Z2271⟩,⟨Z3353,(R Z7389 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4897 u63 63) u127 127),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1553,Z5462,Z1553,Z1553⟩,⟨Z2465,Z6400,Z2465,Z2465⟩,⟨Z3632,Z7714,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4012,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z982,(R Z5069 u117 117),Z982,Z982⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5743 u117 117),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2825,Z6909,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),Z4548,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),Z5202,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z5841,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),Z7268,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z579,(R Z4791 u109 109),Z579,Z579⟩,⟨(R Z1390 u92 92),(R Z5374 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2287,(R Z6084 u104 104),Z2287,Z2287⟩,⟨Z3427,Z7462,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z827 1),Z4919,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5484 u109 109) u117 117),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6476 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3692,(R Z7788 u104 104),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R Z7826 u104 104),(R u1 Z18 1)⟩,⟨Z885,Z4950,Z885,Z885⟩,⟨Z1729,(R Z5543 u109 109),Z1729,Z1729⟩,⟨(R Z2637 u52 52),Z6597,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z269,(R Z4176 u117 117),Z269,Z269⟩,⟨Z1046,Z5100,Z1046,Z1046⟩,⟨Z1937,(R (R Z5773 u63 63) u127 127),Z1937,Z1937⟩,⟨(R Z2928 u104 104),Z6978,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u74 Z476 74),Z4704,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1215,Z5270,Z1215,Z1215⟩,⟨Z2207,(R (R Z5867 u63 63) u127 127),Z2207,Z2207⟩,⟨(R (R u62 (R Z3194 u54 54) 62) u64 64),Z7308,(R (R u62 (R Z3194 u54 54) 62) u64 64),(R (R u62 (R Z3194 u54 54) 62) u64 64)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4860 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5397,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u62 Z2364 62),Z6260,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3503,Z7519,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z914,Z5005,Z914,Z914⟩,⟨Z1756,(R (R Z5576 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u116 Z2701 116),(R Z6680 u104 104),(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4292,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R (R Z5156 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R (R Z5801 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2950 121),Z7185,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z493,Z4749,Z493,Z493⟩,⟨(R u121 Z1268 121),(R (R Z5297 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,Z5964,Z2242,Z2242⟩,⟨Z3319,Z7369,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z710 7),(R Z4881 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1497 u94 94),(R (R Z5417 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2427 u63 63),(R Z6332 u104 104),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3569,Z7659,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z966,(R (R Z5046 u63 63) u127 127),Z966,Z966⟩,⟨Z1805,Z5723,Z1805,Z1805⟩,⟨Z2738,Z6802,Z2738,Z2738⟩⟩,⟨⟨Z334,(R Z4390 u109 109),Z334,Z334⟩,⟨(R Z1127 u94 94),(R (R Z5182 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2052 u36 36),(R Z5826 u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7242,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u28 Z552 28),Z4768,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1349 28),Z5330,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2275,Z6041,Z2275,Z2275⟩,⟨Z3373,Z7419,Z3373,Z3373⟩⟩,⟨⟨Z799,Z4901,Z799,Z799⟩,⟨(R (R Z1600 u79 79) u96 96),Z5468,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2478 u64 64),Z6420,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3645,(R Z7723 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z184,Z4044,Z184,Z184⟩,⟨Z997,Z5077,Z997,Z997⟩,⟨Z1885,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1885,Z1885⟩,⟨(R Z2849 u63 63),Z6913,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4584,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),Z5206,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R Z5848 u117 117),Z2136,Z2136⟩,⟨(R u121 Z3058 121),Z7274,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z590,Z4796,Z590,Z590⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5378 u117 117),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2299,Z6176,Z2299,Z2299⟩,⟨Z3445,(R Z7469 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z843 65),Z4923,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1668 1),Z5491,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2548 121),Z6492,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3708,Z7795,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R Z7833 u104 104),(R u65 Z23 65)⟩,⟨Z897,Z4956,Z897,Z897⟩,⟨(R u100 Z1739 100),(R Z5547 u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u116 Z2648 116),Z6620,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z288,Z4200,Z288,Z288⟩,⟨Z1054,Z5112,Z1054,Z1054⟩,⟨Z1957,Z5781,Z1957,Z1957⟩,⟨(R u57 Z2938 57),Z7006,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u74 Z480 74),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R Z1229 u96 96),(R (R Z5276 u63 63) u127 127),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2220,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2220,Z2220⟩,⟨(R u126 Z3200 126),Z7334,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z675 u10 10),(R Z4864 u117 117),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1450,Z5401,Z1450,Z1450⟩,⟨(R u126 Z2386 126),(R Z6276 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,(R Z7557 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,Z5014,Z926,Z926⟩,⟨Z1779,(R Z5581 u117 117),Z1779,Z1779⟩,⟨(R u116 Z2705 116),Z6705,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4308,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1100 u54 54),Z5163,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u7 Z1995 7),Z5809,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z7193,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z518,Z4753,Z518,Z518⟩,⟨(R u121 Z1276 121),(R (R Z5306 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,Z5980,Z2248,Z2248⟩,⟨Z3323,Z7377,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z720 7),Z4887,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1509 62),Z5426,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6356,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3589,Z7672,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z970,(R (R (R Z5053 u63 63) u117 117) u127 127),Z970,Z970⟩,⟨(R u100 Z1848 100),(R (R Z5728 u109 109) u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2744 u54 54),Z6855,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4408 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),Z5190,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z5830 u109 109),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7247,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u28 Z556 28),Z4777,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1378,Z5363,Z1378,Z1378⟩,⟨(R u100 Z2279 100),Z6048,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3384,Z7440,Z3384,Z3384⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z4905,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5473 u109 109),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R Z2501 u104 104),Z6436,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3663,Z7731,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4080,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 Z1003 116),Z5081,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1895,Z5758,Z1895,Z1895⟩,⟨(R (R Z2875 u117 117) u127 127),Z6926,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4618 u63 63) u127 127),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u71 Z1172 71),Z5224,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2161 u10 10),(R (R Z5852 u63 63) u127 127),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3071,(R Z7283 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z603,Z4804,Z603,Z603⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5383,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2310,Z6192,Z2310,Z2310⟩,⟨Z3452,Z7475,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z851 65),Z4931,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z5497,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6512,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3716,Z7804,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,Z7814,(R u1 Z7 1)⟩,⟨Z864,Z4938,Z864,Z864⟩,⟨(R u65 Z1700 65),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6532,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4128,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 Z1015 116),(R (R Z5087 u63 63) u127 127),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5763 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6941 u104 104),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1193 32),(R Z5231 u117 117),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2189,Z5860,Z2189,Z2189⟩,⟨(R Z3120 u92 92),Z7291,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z620,Z4824,Z620,Z620⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5389 u63 63) u127 127),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2348,Z6224,Z2348,Z2348⟩,⟨Z3472,Z7485,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R Z7843 u104 104),(R u65 Z29 65)⟩,⟨Z905,Z4969,Z905,Z905⟩,⟨(R u100 Z1749 100),(R Z5561 u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u116 Z2694 116),Z6644,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z294,Z4256,Z294,Z294⟩,⟨(R Z1074 u117 117),(R (R Z5147 u63 63) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1974 u104 104),(R (R Z5787 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2943 57),(R Z7027 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u74 Z485 74),Z4735,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R Z1234 u96 96),(R Z5285 u109 109),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2233,Z5906,Z2233,Z2233⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7342,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z680,Z4871,Z680,Z680⟩,⟨Z1469,Z5409,Z1469,Z1469⟩,⟨(R u126 Z2394 126),Z6300,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3531,Z7602,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3859,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z945,(R (R Z5032 u109 109) u117 117),Z945,Z945⟩,⟨Z1791,(R (R Z5586 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u116 Z2710 116),Z6727,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4328,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R (R (R Z5171 u63 63) u109 109) u127 127),Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R (R Z5815 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),Z7201,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4761,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u28 Z1290 28),(R (R Z5312 u63 63) u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2258,Z6008,Z2258,Z2258⟩,⟨Z3341,(R Z7383 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u32 Z770 32),(R Z4894 u117 117),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u62 Z1518 62),Z5455,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2459,Z6380,Z2459,Z2459⟩,⟨Z3615,Z7704,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3980,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z976,Z5059,Z976,Z976⟩,⟨(R u100 Z1859 100),(R (R Z5737 u63 63) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2816 126),Z6880,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4528,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),Z5199,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2102 57),(R Z5835 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3022 57),Z7265,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 Z574 74),Z4788,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1386,Z5371,Z1386,Z1386⟩,⟨Z2284,Z6068,Z2284,Z2284⟩,⟨Z3422,Z7457,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z817 1),(R Z4913 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1614 32),(R (R Z5480 u63 63) u127 127),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2507,Z6464,Z2507,Z2507⟩,⟨Z3689,Z7781,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,Z7822,(R u1 Z15 1)⟩,⟨Z879,Z4945,Z879,Z879⟩,⟨Z1706,Z5540,Z1706,Z1706⟩,⟨Z2631,(R Z6584 u104 104),Z2631,Z2631⟩⟩,⟨⟨Z259,Z4164,Z259,Z259⟩,⟨Z1030,Z5096,Z1030,Z1030⟩,⟨Z1925,Z5769,Z1925,Z1925⟩,⟨(R u116 Z2911 116),Z6955,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u74 Z470 74),Z4688,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1205,Z5266,Z1205,Z1205⟩,⟨Z2200,(R Z5864 u117 117),Z2200,Z2200⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7302 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z631,Z4857,Z631,Z631⟩,⟨(R u28 Z1410 28),(R Z5394 u109 109),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u62 Z2358 62),Z6244,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3498,Z7516,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3818,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z911,Z4977,Z911,Z911⟩,⟨(R u100 Z1753 100),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6664,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z298,Z4280,Z298,Z298⟩,⟨Z1078,Z5151,Z1078,Z1078⟩,⟨(R u7 Z1981 7),Z5796,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z7179,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z490 74),(R Z4743 u109 109),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u57 Z1248 57),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,Z5930,Z2239,Z2239⟩,⟨(R (R Z3315 u96 96) u127 127),Z7364,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u74 Z691 74),(R Z4877 u109 109),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1487,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1487,Z1487⟩,⟨Z2423,Z6316,Z2423,Z2423⟩,⟨Z3550,Z7636,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3863,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z958,Z5040,Z958,Z958⟩,⟨(R u100 Z1797 100),Z5715,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2731,Z6775,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4366 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1123 u94 94),Z5176,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2024 u104 104),(R (R Z5819 u109 109) u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2964 121),Z7239,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4765,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1341,(R Z5323 u117 117),Z1341,Z1341⟩,⟨Z2272,Z6028,Z2272,Z2272⟩,⟨Z3355,(R Z7391 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z780,(R Z4898 u117 117),Z780,Z780⟩,⟨(R u32 Z1554 32),(R (R Z5463 u63 63) u127 127),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2472,Z6404,Z2472,Z2472⟩,⟨Z3633,Z7715,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z181,Z4024,Z181,Z181⟩,⟨(R u28 Z984 28),Z5071,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1871,Z5745,Z1871,Z1871⟩,⟨Z2826,Z6910,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z363 71),Z4556,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z5203,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),(R (R Z5842 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3046 121),Z7271,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z581,Z4792,Z581,Z581⟩,⟨(R Z1391 u92 92),Z5375,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u100 Z2288 100),Z6092,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3428,(R Z7463 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4920 u63 63) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1659,(R Z5486 u109 109),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6480,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3694,(R Z7790 u104 104),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,Z7827,(R u65 Z20 65)⟩,⟨Z891,(R (R Z4951 u63 63) u127 127),Z891,Z891⟩,⟨Z1732,Z5544,Z1732,Z1732⟩,⟨(R u116 Z2643 116),Z6600,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z270,Z4184,Z270,Z270⟩,⟨Z1047,(R (R Z5101 u63 63) u127 127),Z1047,Z1047⟩,⟨(R Z1945 u54 54),Z5777,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u57 Z2933 57),Z6985,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u74 Z477 74),(R (R Z4707 u63 63) u127 127),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨Z1220,Z5271,Z1220,Z1220⟩,⟨Z2208,(R (R Z5868 u63 63) u127 127),Z2208,Z2208⟩,⟨(R u126 Z3195 126),Z7309,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4861,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u28 Z1414 28),Z5398,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u62 Z2365 62),Z6264,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3505,Z7535,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z915,Z5010,Z915,Z915⟩,⟨Z1757,(R Z5577 u117 117),Z1757,Z1757⟩,⟨(R u116 (R u100 Z2702 100) 116),(R Z6688 u104 104),(R u116 (R u100 Z2702 100) 116),(R u116 (R u100 Z2702 100) 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4296,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1087,Z5158,Z1087,Z1087⟩,⟨(R u7 Z1990 7),Z5805,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z7187,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z503,(R (R Z4750 u63 63) u127 127),Z503,Z503⟩,⟨(R u121 Z1270 121),Z5301,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,Z5968,Z2243,Z2243⟩,⟨Z3320,Z7370,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4882 u63 63) u109 109) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1498 u94 94),Z5420,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2432,Z6340,Z2432,Z2432⟩,⟨Z3570,Z7660,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z967,(R (R Z5050 u63 63) u127 127),Z967,Z967⟩,⟨Z1817,(R (R Z5724 u63 63) u127 127),Z1817,Z1817⟩,⟨(R Z2740 u54 54),Z6814,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4392 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1128 u94 94),(R (R Z5186 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2053 u36 36),(R (R (R Z5827 u63 63) u109 109) u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7243 u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z553,Z4770,Z553,Z553⟩,⟨Z1352,(R Z5332 u109 109),Z1352,Z1352⟩,⟨(R u100 Z2276 100),Z6043,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3375,Z7436,Z3375,Z3375⟩⟩,⟨⟨Z802,(R (R Z4902 u63 63) u127 127),Z802,Z802⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z5469 u117 117),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R Z2480 u64 64),Z6424,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3647,(R Z7726 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4046 u63 63) u127 127),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z999,Z5078,Z999,Z999⟩,⟨Z1888,(R (R Z5752 u63 63) u127 127),Z1888,Z1888⟩,⟨(R Z2850 u63 63),Z6918,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4586 u63 63) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1167 71),(R (R Z5207 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2138,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2138,Z2138⟩,⟨(R u121 Z3059 121),Z7277,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z597 u92 92),Z4797,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1396 28),Z5380,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2304,Z6180,Z2304,Z2304⟩,⟨Z3446,Z7470,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z845 65),Z4926,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),Z5492,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2556 u117 117),Z6500,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3710,(R Z7798 u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3782,(R Z7834 u104 104),(R u65 Z24 65)⟩,⟨Z899,(R Z4958 u109 109),Z899,Z899⟩,⟨(R u100 Z1740 100),Z5549,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u116 Z2649 116),Z6628,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z289,(R Z4240 u117 117),Z289,Z289⟩,⟨Z1060,(R (R Z5114 u63 63) u127 127),Z1060,Z1060⟩,⟨Z1959,(R (R Z5782 u63 63) u127 127),Z1959,Z1959⟩,⟨(R u57 Z2939 57),Z7008,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u74 Z481 74),(R (R Z4730 u63 63) u127 127),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R Z1230 u96 96),Z5278,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2222,(R (R Z5872 u63 63) u127 127),Z2222,Z2222⟩,⟨(R u126 Z3201 126),Z7336,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z676,Z4866,Z676,Z676⟩,⟨Z1455,(R (R Z5402 u63 63) u127 127),Z1455,Z1455⟩,⟨(R u126 Z2388 126),Z6280,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3521,Z7561,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z938,Z5015,Z938,Z938⟩,⟨(R Z1787 u36 36),(R Z5582 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6708,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4309 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1101 u54 54),(R (R Z5164 u63 63) u127 127),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1996 7),(R (R Z5810 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z7195,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z519,Z4757,Z519,Z519⟩,⟨(R u121 Z1277 121),(R Z5308 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2249,Z5984,Z2249,Z2249⟩,⟨Z3326,(R Z7378 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4888 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1510 62),(R Z5427 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6359,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3595,(R Z7678 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,(R (R Z5055 u63 63) u127 127),Z971,Z971⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5730 u109 109),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u126 Z2809 126),Z6857,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4416,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R (R Z5191 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7260 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u28 Z563 28),Z4778,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1379,Z5364,Z1379,Z1379⟩,⟨Z2280,Z6052,Z2280,Z2280⟩,⟨Z3385,Z7441,Z3385,Z3385⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z4906,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z5474,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R Z2502 u104 104),Z6440,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3665,Z7772,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4116,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 Z1006 116),Z5083,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1897,Z5759,Z1897,Z1897⟩,⟨(R Z2876 u127 127),(R Z6927 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4624 u109 109),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u71 Z1174 71),Z5225,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2162 u10 10),Z5855,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7284 u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z606,Z4807,Z606,Z606⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5384,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2313,Z6200,Z2313,Z2313⟩,⟨Z3454,Z7478,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z853 65),Z4932,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),(R (R Z5498 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2585 u54 54),(R Z6516 u104 104),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3733,(R Z7808 u104 104),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R Z7818 u104 104),(R u1 Z12 1)⟩,⟨Z871,Z4941,Z871,Z871⟩,⟨(R u65 Z1701 65),(R (R Z5507 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2625,Z6572,Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4148,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1017 u92 92),Z5092,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5766 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6942,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1195,Z5233,Z1195,Z1195⟩,⟨Z2194,(R (R Z5861 u63 63) u127 127),Z2194,Z2194⟩,⟨Z3124,Z7296,Z3124,Z3124⟩⟩,⟨⟨Z621,(R (R Z4825 u63 63) u127 127),Z621,Z621⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5390 u109 109),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u62 Z2351 62),Z6232,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3488,Z7497,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R Z7845 u104 104),(R u65 Z30 65)⟩,⟨Z907,(R Z4971 u109 109),Z907,Z907⟩,⟨(R u100 Z1750 100),(R (R Z5562 u109 109) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6652,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z295,Z4260,Z295,Z295⟩,⟨(R Z1075 u117 117),Z5148,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1975,(R (R Z5788 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u57 Z2944 57),(R Z7030 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u74 Z486 74),Z4736,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1235,(R Z5286 u109 109),Z1235,Z1235⟩,⟨Z2236,Z5910,Z2236,Z2236⟩,⟨(R u126 Z3301 126),Z7346,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u74 Z683 74),Z4874,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1470,Z5410,Z1470,Z1470⟩,⟨(R Z2396 u109 109),Z6304,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3534,Z7604,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z948,(R Z5034 u109 109),Z948,Z948⟩,⟨(R u100 Z1793 100),(R Z5709 u109 109),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u116 (R u100 Z2711 100) 116),Z6749,(R u116 (R u100 Z2711 100) 116),(R u116 (R u100 Z2711 100) 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4340 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1109,Z5172,Z1109,Z1109⟩,⟨(R u71 Z2021 71),(R (R Z5816 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z7211,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4762,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1313 u10 10),Z5317,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2261,(R Z6012 u104 104),Z2261,Z2261⟩,⟨Z3351,Z7384,Z3351,Z3351⟩⟩,⟨⟨Z771,Z4895,Z771,Z771⟩,⟨(R u62 Z1519 62),(R Z5456 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2461,(R Z6384 u104 104),Z2461,Z2461⟩,⟨Z3619,Z7708,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3988,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u28 Z978 28),(R Z5065 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5741,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u126 Z2818 126),Z6902,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4532,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R Z5200 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),Z7266,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u74 Z576 74),Z4789,(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R Z1388 u92 92),(R (R Z5372 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u100 Z2285 100),Z6076,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3424,Z7458,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z823 1),Z4914,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5481 u109 109),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u57 Z2509 57),Z6468,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3690,Z7786,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R Z7823 u104 104),(R u1 Z16 1)⟩,⟨Z882,Z4947,Z882,Z882⟩,⟨Z1712,(R (R Z5541 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2632,Z6588,Z2632,Z2632⟩⟩,⟨⟨Z267,Z4168,Z267,Z267⟩,⟨Z1032,(R Z5098 u117 117),Z1032,Z1032⟩,⟨Z1928,Z5771,Z1928,Z1928⟩,⟨(R u116 Z2917 116),Z6975,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u74 Z472 74),(R (R Z4690 u63 63) u127 127),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1209,(R (R Z5267 u63 63) u127 127),Z1209,Z1209⟩,⟨Z2202,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2202,Z2202⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7304,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z4858 u63 63) u127 127),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5395 u109 109),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u62 Z2360 62),Z6248,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3500,(R Z7517 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3821,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z912,(R (R Z4978 u63 63) u127 127),Z912,Z912⟩,⟨(R u100 Z1754 100),(R (R Z5571 u63 63) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u116 Z2699 116),Z6672,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4284 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1079,(R Z5153 u117 117),Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z5799,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2948 57),(R Z7183 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z491 74),Z4744,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1256,Z5292,Z1256,Z1256⟩,⟨Z2240,Z5942,Z2240,Z2240⟩,⟨Z3317,Z7366,Z3317,Z3317⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4879 u109 109) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1495 u94 94),Z5415,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2425 u63 63),Z6324,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3559,Z7639,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z961,(R (R Z5041 u63 63) u127 127),Z961,Z961⟩,⟨(R u100 Z1799 100),(R (R Z5716 u63 63) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2732,Z6784,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4368 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1124 u94 94),(R (R Z5177 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2044,(R Z5821 u109 109),Z2044,Z2044⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7240,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z546,Z4766,Z546,Z546⟩,⟨(R u28 Z1346 28),Z5325,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2273 100),Z6036,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3357,Z7392,Z3357,Z3357⟩⟩,⟨⟨Z795,(R Z4899 u117 117),Z795,Z795⟩,⟨(R Z1579 u63 63),Z5464,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2475 u64 64),Z6408,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3642,Z7717,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4028,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u28 Z987 28),(R (R Z5072 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1876,(R (R Z5746 u63 63) u127 127),Z1876,Z1876⟩,⟨Z2837,Z6911,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z365 71),Z4564,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),(R Z5204 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),Z5845,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3047 121),Z7272,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u74 Z583 74),Z4794,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R Z1392 u92 92),Z5376,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2291,Z6100,Z2291,Z2291⟩,⟨Z3430,Z7464,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z830 1),Z4921,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u1 Z1663 1),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z6484,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3696,Z7791,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,Z7829,(R u65 Z21 65)⟩,⟨Z892,Z4952,Z892,Z892⟩,⟨(R Z1734 u36 36),Z5545,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u116 Z2645 116),Z6604,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z271,(R (R Z4186 u63 63) u127 127),Z271,Z271⟩,⟨Z1049,(R Z5107 u109 109),Z1049,Z1049⟩,⟨(R Z1949 u54 54),(R (R Z5778 u63 63) u127 127),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u57 Z2935 57),Z6988,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u74 Z478 74),(R Z4709 u117 117),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1221,(R Z5273 u117 117),Z1221,Z1221⟩,⟨Z2210,(R Z5869 u117 117),Z2210,Z2210⟩,⟨(R u126 Z3197 126),Z7316,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z652,Z4862,Z652,Z652⟩,⟨(R u28 Z1418 28),(R Z5399 u117 117),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u62 Z2367 62),Z6268,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3509,Z7538,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z916,(R (R Z5011 u63 63) u127 127),Z916,Z916⟩,⟨Z1763,Z5578,Z1763,Z1763⟩,⟨(R u116 Z2703 116),Z6692,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4305,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,Z5159,Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R (R Z5806 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z7190,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z514,Z4751,Z514,Z514⟩,⟨(R u121 Z1271 121),(R (R Z5302 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2245,Z5972,Z2245,Z2245⟩,⟨Z3321,(R Z7372 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z716 7),Z4883,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5422,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6348,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3582,(R Z7668 u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z968,(R Z5051 u117 117),Z968,Z968⟩,⟨(R u100 Z1846 100),(R Z5725 u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2741 u54 54),Z6835,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 Z336 7),Z4402,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R Z5188 u117 117),Z1129,Z1129⟩,⟨Z2054,(R (R Z5828 u109 109) u117 117),Z2054,Z2054⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7244,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u28 Z554 28),Z4774,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1358,(R Z5336 u117 117),Z1358,Z1358⟩,⟨(R u100 Z2277 100),Z6044,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3380,Z7437,Z3380,Z3380⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R Z4903 u63 63) u127 127),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z5471,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2487,Z6428,Z2487,Z2487⟩,⟨Z3649,Z7727,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z4048 u63 63) u127 127),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u116 Z1000 116),Z5079,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1893,Z5754,Z1893,Z1893⟩,⟨(R (R Z2872 u117 117) u127 127),Z6920,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z387,Z4596,Z387,Z387⟩,⟨(R u71 Z1169 71),Z5216,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2157,Z5850,Z2157,Z2157⟩,⟨(R u121 Z3060 121),(R Z7278 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z599,(R (R Z4798 u63 63) u127 127),Z599,Z599⟩,⟨(R u28 Z1397 28),(R (R Z5381 u63 63) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2306,Z6184,Z2306,Z2306⟩,⟨Z3449,Z7473,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z847 65),Z4927,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1674 1),(R (R Z5493 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2560,Z6504,Z2560,Z2560⟩,⟨Z3712,Z7799,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3783,(R Z7836 u104 104),(R u65 Z26 65)⟩,⟨Z901,Z4964,Z901,Z901⟩,⟨(R u100 Z1741 100),(R (R Z5550 u63 63) u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2658,Z6632,Z2658,Z2658⟩⟩,⟨⟨Z291,Z4248,Z291,Z291⟩,⟨Z1070,Z5138,Z1070,Z1070⟩,⟨(R Z1971 u104 104),(R Z5784 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2940 57),(R Z7017 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u74 Z482 74),(R (R Z4732 u63 63) u127 127),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1231,Z5279,Z1231,Z1231⟩,⟨Z2224,Z5886,Z2224,Z2224⟩,⟨(R u126 Z3202 126),(R Z7338 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z677 u10 10),(R (R Z4867 u63 63) u127 127),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1459,(R Z5404 u117 117),Z1459,Z1459⟩,⟨(R u126 Z2390 126),Z6284,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3522,Z7563,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3839,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z940,Z5016,Z940,Z940⟩,⟨(R Z1788 u36 36),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2707 116),Z6723,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4310 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1102 u54 54),(R Z5165 u109 109),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1997 7),(R Z5812 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),(R Z7197 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z522,Z4758,Z522,Z522⟩,⟨(R u121 Z1279 121),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2252,Z5988,Z2252,Z2252⟩,⟨Z3328,Z7379,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),Z4889,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5429,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6360,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3596,(R Z7700 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z972 28),(R (R Z5056 u63 63) u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u100 Z1853 100),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 Z2812 126),(R Z6858 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4418 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R (R Z5192 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R (R Z5832 u109 109) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z7261,Z3018,Z3018⟩⟩,⟨⟨(R u28 Z565 28),(R Z4780 u117 117),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1381,(R Z5365 u109 109),Z1381,Z1381⟩,⟨Z2281,Z6056,Z2281,Z2281⟩,⟨Z3386,Z7443,Z3386,Z3386⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4907,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1608 32),Z5476,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2504 u104 104),Z6448,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3670,Z7775,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4118 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1008,(R Z5084 u117 117),Z1008,Z1008⟩,⟨Z1898,(R (R Z5760 u63 63) u127 127),Z1898,Z1898⟩,⟨(R (R Z2877 u117 117) u127 127),Z6931,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4636 u109 109) u117 117),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u71 Z1175 71),(R Z5227 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u74 Z2171 74),(R (R Z5856 u63 63) u127 127),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u116 Z3102 116),(R Z7286 u104 104),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z609,(R Z4809 u117 117),Z609,Z609⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5385,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2316,Z6208,Z2316,Z2316⟩,⟨Z3456,(R Z7479 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z854 65),Z4935,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R Z5499 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6520,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3735,(R Z7809 u104 104),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36068 ok36068)
