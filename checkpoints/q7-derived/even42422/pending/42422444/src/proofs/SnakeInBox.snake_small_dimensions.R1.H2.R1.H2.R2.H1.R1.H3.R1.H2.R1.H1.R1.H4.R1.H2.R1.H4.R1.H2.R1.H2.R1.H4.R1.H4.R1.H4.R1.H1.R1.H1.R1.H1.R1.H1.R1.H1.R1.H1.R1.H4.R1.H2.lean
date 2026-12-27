import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s19122 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1144026463994478644) (lf 548869) (lf 548869)) (node (lf 129207314784459) (lf 16442392624) (lf 129207314784459) (lf 129207314784459)) (lf 1007675) (lf 1116978477548142616)) (node (node (lf 14631002258) (lf 16643981370) (lf 14631002258) (lf 14631002258)) (node (lf 104576584825608357357895706) (lf 909831583300042764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3211553) (lf 1026906483658653724)) (node (node (lf 10847144907794660253702) (lf 14227783764) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15772442787) (lf 999881586957287446) (lf 15772442787) (lf 15772442787)) (lf 3440993) (lf 8486484144393913319452)) (node (node (lf 12416508055) (lf 128658162139236) (lf 12416508055) (lf 12416508055)) (lf 69826438291535) (lf 1008892084880637963) (lf 15435874344))) (node (node (node (lf 352267) (lf 1117018059967332404) (lf 352267) (lf 352267)) (node (lf 7449747535) (lf 138003608223824) (lf 7449747535) (lf 7449747535)) (lf 1941693) (lf 139646432870424)) (node (node (lf 12617752724) (lf 1144019866924793920) (lf 12617752724) (lf 12617752724)) (node (lf 6510321741) (lf 738671705165398036) (lf 6510321741) (lf 6510321741)) (lf 3326257) (lf 918820090991247388)) (node (node (lf 15704883371) (lf 126458065109076) (lf 15704883371) (lf 15704883371)) (node (lf 61029808136231) (lf 122052099637280) (lf 61029808136231) (lf 61029808136231)) (lf 3539307) (lf 954857684640038952)) (node (node (lf 12953559213) (lf 138000118136844) (lf 12953559213) (lf 12953559213)) (lf 1007667) (lf 11543085067) (lf 105564659515436))) (node (node (node (lf 12013756563) (lf 1008918473160097850) (lf 12013756563) (lf 12013756563)) (node (lf 14698569923) (lf 909808493555515404) (lf 14698569923) (lf 14698569923)) (lf 17249067201) (lf 981901273039798296)) (node (node (lf 10625612834976808796184) (lf 8486457149184428113996) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 69825364418639) (lf 81369766690836) (lf 69825364418639) (lf 69825364418639)) (lf 3350935) (lf 10469457948)) (node (node (lf 129754989961386) (lf 15301640278) (lf 129754989961386) (lf 129754989961386)) (node (lf 59930564976683) (lf 999903577189777470) (lf 59930564976683) (lf 59930564976683)) (lf 3506553) (lf 123151745237032)) (node (node (lf 175926223028256) (lf 137999044706330) (lf 175926223028256) (lf 175926223028256)) (lf 991349) (lf 954868679756480523) (lf 8412697176895033917484))) (node (node (node (lf 10256777031044749778950) (lf 139646433148986) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 103367511432038939215151126) (lf 909811792090447884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244303) (lf 15301640216)) (node (node (lf 1351717) (lf 8486511192379956658252) (lf 1351717) (lf 1351717)) (node (lf 1843422) (lf 82469277925398) (lf 1843422) (lf 1843422)) (lf 3260753) (lf 9150503880653881835548)) (node (node (lf 1369129474381430828) (lf 9371972930014716657754) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 1941613) (lf 3539327) (lf 1008922871206674472)) (node (node (lf 1876163) (lf 1130496976098770982) (lf 1876163) (lf 1876163)) (lf 2040055) (lf 14630469639) (lf 116553870164020)))) (node (node (node (node (lf 548899) (lf 14227767348) (lf 548899) (lf 548899)) (node (lf 1053962173263995074) (lf 1130514569895690302) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1007725) (lf 327704)) (node (node (lf 51129505521691) (lf 8265060184905422045248) (lf 51129505521691) (lf 51129505521691)) (node (lf 122610245066907) (lf 122052099637260) (lf 122610245066907) (lf 122610245066907)) (lf 3211559) (lf 774704901707366428)) (node (node (lf 26940786663461) (lf 119860995244116) (lf 26940786663461) (lf 26940786663461)) (node (lf 13134604257418583777378) (lf 84668301180954) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3391845) (lf 8412724189696705167388)) (node (node (lf 1107989974287270054) (lf 128658296356966) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 140203773485287) (lf 1144000075715018763) (lf 1144050653250650152))) (node (node (node (lf 9887797112474035109892) (lf 1144042956669141044) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 6375989319) (lf 138004682096728) (lf 6375989319) (lf 6375989319)) (lf 14093884496544902529118) (lf 128649974464536)) (node (node (lf 6375612447) (lf 123158187999296) (lf 6375612447) (lf 6375612447)) (node (lf 6241755165) (lf 81368558338068) (lf 6241755165) (lf 6241755165)) (lf 3473717) (lf 1008892084880834588)) (node (node (lf 26941055131685) (lf 139652204838996) (lf 26941055131685) (lf 26941055131685)) (node (lf 135805726941351) (lf 999900283352629284) (lf 135805726941351) (lf 135805726941351)) (lf 3309935) (lf 1053936877918584872)) (node (node (lf 35738356244527) (lf 1103472078591655956) (lf 35738356244527) (lf 35738356244527)) (lf 111830139851395718072385586) (lf 5771788299) (lf 112161729380396))) (node (node (node (lf 29139004465171) (lf 116554004594746) (lf 29139004465171) (lf 29139004465171)) (node (lf 51132995624981) (lf 81370839941132) (lf 51132995624981) (lf 51132995624981)) (lf 3187075) (lf 1144030862041055256)) (node (node (lf 2617548835) (lf 981896874993303628) (lf 2617548835) (lf 2617548835)) (node (lf 139653010940122) (lf 693636808134836246) (lf 139653010940122) (lf 139653010940122)) (lf 3522881) (lf 8633941003393546321948)) (node (node (lf 3288719399) (lf 1144040757645852758) (lf 3288719399) (lf 3288719399)) (lf 109412288176133265261609002) (lf 3375485) (lf 136347495383080)) (node (node (lf 140750441922748) (lf 138000118136864) (lf 140750441922748) (lf 140750441922748)) (lf 2040053) (lf 12885426187) (lf 123156845821996))) (node (node (node (lf 48929945346069) (lf 14630469690) (lf 48929945346069) (lf 48929945346069)) (node (lf 66526963769431) (lf 1071941381091704844) (lf 66526963769431) (lf 66526963769431)) (lf 3162391) (lf 1144042956669141016)) (node (node (lf 55528357437477) (lf 9371972922318135263308) (lf 55528357437477) (lf 55528357437477)) (node (lf 1859683) (lf 999881586956959766) (lf 1859683) (lf 1859683)) (lf 3424597) (lf 8265096193911231774748)) (node (node (lf 3557187603) (lf 139652607492186) (lf 3557187603) (lf 3557187603)) (lf 7315693645) (lf 123151744958475) (lf 1144030862041055272)) (node (node (lf 1876173) (lf 137999850078246) (lf 1876173) (lf 1876173)) (lf 2039929) (lf 1144037459110920203) (lf 475188)))) (node (node (node (node (lf 1597603) (lf 136347495612468) (lf 1597603) (lf 1597603)) (node (lf 59928820162635) (lf 138002265882694) (lf 59928820162635) (lf 59928820162635)) (lf 2105595) (lf 94563771711512)) (node (node (lf 10478164982626875817996) (lf 8043735284817523802176) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1126021967331868826) (lf 675621311187435540) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3195179) (lf 8043555121041219354652)) (node (node (lf 1400875) (lf 8486511196778003169364) (lf 1400875) (lf 1400875)) (node (lf 13134604257418583777316) (lf 104459510726688) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3539301) (lf 9371972895929856196636)) (node (node (lf 16711688377) (lf 136355146301546) (lf 16711688377) (lf 16711688377)) (lf 17047609574) (lf 5771689995) (lf 1008900880973856812))) (node (node (node (lf 1543675923) (lf 105558888153146) (lf 1543675923) (lf 1543675923)) (node (lf 184724396580942) (lf 81366008102924) (lf 184724396580942) (lf 184724396580942)) (lf 140204310388959) (lf 105558888153112)) (node (node (lf 4228112407) (lf 9371999937318829768768) (lf 4228112407) (lf 4228112407)) (node (lf 53332690034767) (lf 81370840039444) (lf 53332690034767) (lf 53332690034767)) (lf 3391803) (lf 10469408796)) (node (node (lf 11068262641749675245580) (lf 14630469718) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1108016365720846502) (lf 5906235440) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391859) (lf 5771788328)) (node (node (lf 69823216705567) (lf 1130494776001740822) (lf 69823216705567) (lf 69823216705567)) (lf 2056439) (lf 105557411708939) (lf 8265096202707324796972))) (node (node (node (lf 46732801187861) (lf 1035944469373550650) (lf 46732801187861) (lf 46732801187861)) (node (lf 12544308438262509879316) (lf 101165136265228) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3449251) (lf 139646433148952)) (node (node (lf 11208532131) (lf 1117004865827684428) (lf 11208532131) (lf 11208532131)) (node (lf 53332690018385) (lf 693636811356061718) (lf 53332690018385) (lf 53332690018385)) (lf 3227975) (lf 7822338307344378200092)) (node (node (lf 4228243499) (lf 1144050653250650198) (lf 4228243499) (lf 4228243499)) (lf 131407546245291) (lf 3473789) (lf 1008918473160097832)) (node (node (lf 5570617411) (lf 16844980256) (lf 5570617411) (lf 5570617411)) (lf 8523817079) (lf 981901273039798283) (lf 126455380754476))) (node (node (node (lf 1269787) (lf 15033172026) (lf 1269787) (lf 1269787)) (node (lf 53332287332377) (lf 5368971276) (lf 53332287332377) (lf 53332287332377)) (lf 3408153) (lf 85765396955164)) (node (node (lf 125905692565667) (lf 136353133035596) (lf 125905692565667) (lf 125905692565667)) (node (lf 15504023779) (lf 855766397270605846) (lf 15504023779) (lf 15504023779)) (lf 3359067) (lf 9371900838335818137628)) (node (node (lf 1387172460461703204) (lf 9371972933313251541088) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 15906726093) (lf 85765396856839) (lf 704552)) (node (node (lf 12027664488512300269574) (lf 138000118366250) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1693419988130267224) (lf 16643981323) (lf 105558888153140)))) (node (node (node (node (lf 319495) (lf 14630469684) (lf 319495) (lf 319495)) (node (lf 15839371466) (lf 1130525565817438282) (lf 15839371466) (lf 15839371466)) (lf 2105581) (lf 5771788312)) (node (node (lf 10537353364) (lf 9150539929242110165056) (lf 10537353364) (lf 10537353364)) (node (lf 6241869909) (lf 7010456383720266088468) (lf 6241869909) (lf 6241869909)) (lf 3522861) (lf 8633850931400998748188)) (node (node (lf 90068884532267569981440010) (lf 8486529211176512684116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1892455) (lf 5906153504) (lf 1892455) (lf 1892455)) (lf 3309929) (lf 9371999917527620468764)) (node (node (lf 11585104751532957909034) (lf 134700106678284) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 974931) (lf 94561892663307) (lf 981879282807029804))) (node (node (node (lf 14161191059) (lf 1116998268757737530) (lf 14161191059) (lf 14161191059)) (node (lf 6107619411) (lf 81367081844748) (lf 6107619411) (lf 6107619411)) (lf 9445881521099734106302) (lf 112155958018072)) (node (node (lf 35736342732825) (lf 954875276960628812) (lf 35736342732825) (lf 35736342732825)) (node (lf 69825498701911) (lf 909808493555925012) (lf 69825498701911) (lf 69825498701911)) (lf 3522875) (lf 981870486714007580)) (node (node (lf 130303739125925) (lf 15033172054) (lf 130303739125925) (lf 130303739125925)) (node (lf 66527500738601) (lf 12348883032) (lf 66527500738601) (lf 66527500738601)) (lf 3408249) (lf 136347495333928)) (node (node (lf 17047224511) (lf 1130496975293464602) (lf 17047224511) (lf 17047224511)) (lf 1859795) (lf 475143) (lf 1035922479141011500))) (node (node (node (lf 14228357269) (lf 123151745466426) (lf 14228357269) (lf 14228357269)) (node (lf 52232775721031) (lf 82469277843468) (lf 52232775721031) (lf 52232775721031)) (lf 3195149) (lf 14630469656)) (node (node (lf 11476983971) (lf 8634058123372137234508) (lf 11476983971) (lf 11476983971)) (node (lf 12986944728738600517712) (lf 855766396733489174) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342667) (lf 8412634117704157593628)) (node (node (lf 35737416622121) (lf 9150593986731289870426) (lf 35737416622121) (lf 35737416622121)) (lf 129207851638955) (lf 3383707) (lf 1117004865827602472)) (node (node (lf 14161633475) (lf 138004682096672) (lf 14161633475) (lf 14161633475)) (lf 8523800663) (lf 125351037157387) (lf 139649520484396))) (node (node (node (lf 85232590957989897410068490) (lf 1053968763756265530) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 52233044189211) (lf 909820588183601164) (lf 52233044189211) (lf 52233044189211)) (lf 3391773) (lf 954848888546983964)) (node (node (lf 15302230181) (lf 1008922871206690900) (lf 15302230181) (lf 15302230181)) (node (lf 15772475619) (lf 8191210135125922136086) (lf 15772475619) (lf 15772475619)) (lf 3178845) (lf 10469687324)) (node (node (lf 12416606375) (lf 136354475212896) (lf 12416606375) (lf 12416606375)) (lf 15906480301) (lf 954848888546885639) (lf 1026943867054456872)) (node (node (lf 1663051) (lf 138000118644778) (lf 1663051) (lf 1663051)) (lf 2056315) (lf 954848888546885656) (lf 981896874993221684))))) (node (node (node (node (node (lf 155659) (lf 1008922871206674484) (lf 155659) (lf 155659)) (node (lf 129207314768067) (lf 138004682096688) (lf 129207314768067) (lf 129207314768067)) (lf 2089211) (lf 1144000075715018776)) (node (node (lf 1286173) (lf 17046683706) (lf 1286173) (lf 1286173)) (node (lf 104576584816600607743361050) (lf 111055641034764) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244321) (lf 1053928081825529884)) (node (node (lf 10847144907794593103878) (lf 1144030862041071700) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1876069) (lf 855768595756744730) (lf 1876069) (lf 1876069)) (lf 3490145) (lf 8634058096983858167836)) (node (node (lf 12819259559) (lf 9371999957110039068772) (lf 12819259559) (lf 12819259559)) (lf 69826438291503) (lf 1026906483658555399) (lf 15704342568))) (node (node (node (lf 614411) (lf 1144039658134208564) (lf 614411) (lf 614411)) (node (lf 5302214727) (lf 138004682096720) (lf 5302214727) (lf 5302214727)) (lf 1153058959936815292) (lf 5771837464)) (node (node (lf 2214846491) (lf 8265123235300205346880) (lf 2214846491) (lf 2214846491)) (node (lf 6510321693) (lf 747678904554356756) (lf 6510321693) (lf 6510321693)) (lf 3375413) (lf 954848888547082268)) (node (node (lf 128654404575394) (lf 128657088397396) (lf 128654404575394) (lf 128654404575394)) (node (lf 108203214782563847118798886) (lf 6980042784) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162479) (lf 94563771711528)) (node (node (lf 12953559197) (lf 138001460477964) (lf 12953559197) (lf 12953559197)) (lf 811091) (lf 1144008871808172043) (lf 9150449846254446313516))) (node (node (node (lf 14161240211) (lf 1053954470104891450) (lf 14161240211) (lf 14161240211)) (node (lf 14698569875) (lf 81369229328396) (lf 14698569875) (lf 14698569875)) (lf 17249018081) (lf 1026937269984591896)) (node (node (lf 10625756950164884652056) (lf 8634031101774372962380) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 105784551419033653416149022) (lf 1071938082557263892) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408193) (lf 7527136358968959959068)) (node (node (lf 1062952877763674276) (lf 1144039658134208598) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61030076604459) (lf 999903577189843006) (lf 61030076604459) (lf 61030076604459)) (lf 3539321) (lf 125351036928040)) (node (node (lf 175926222913568) (lf 1130525562596212762) (lf 175926222913568) (lf 175926222913568)) (lf 958565) (lf 105558888153099) (lf 119858310889516))) (node (node (node (lf 10256777031044682629126) (lf 1008926169741606970) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 53332287348821) (lf 84667764260876) (lf 53332287348821) (lf 53332287348821)) (lf 3260687) (lf 1144039658134208536)) (node (node (lf 29139809902627) (lf 123158993305676) (lf 29139809902627) (lf 29139809902627)) (node (lf 17181712606) (lf 999881586956828694) (lf 17181712606) (lf 17181712606)) (lf 3293521) (lf 9371864809538799108124)) (node (node (lf 1369129474381430824) (lf 126458467762266) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 7315742821) (lf 94560952975371) (lf 1026937269984591912)) (node (node (lf 14295867587) (lf 1130507971215212582) (lf 14295867587) (lf 14295867587)) (lf 17114783975) (lf 14630469643) (lf 123151745237044)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144030862041055284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128657491845314) (lf 138001460625470) (lf 128657491845314) (lf 128657491845314)) (lf 1007709) (lf 94561490010136)) (node (node (lf 15944730714125) (lf 112163071557696) (lf 15944730714125) (lf 15944730714125)) (node (lf 122610245001371) (lf 6980042764) (lf 122610245001371) (lf 122610245001371)) (lf 3227943) (lf 7527046286976412385308)) (node (node (lf 57727649128487) (lf 9150566961834990714964) (lf 57727649128487) (lf 57727649128487)) (node (lf 107598678076773038304280612) (lf 999883785980084250) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424613) (lf 123155772080156)) (node (node (lf 1107989974287270038) (lf 136354877866086) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 139654017663206) (lf 94560953106439) (lf 954857684640104492))) (node (node (node (lf 647215) (lf 16643981364) (lf 647215) (lf 647215)) (node (lf 7449731143) (lf 138004682096744) (lf 7449731143) (lf 7449731143)) (lf 14093884496544902529086) (lf 475160)) (node (node (lf 2080595991) (lf 125357211287616) (lf 2080595991) (lf 2080595991)) (node (lf 105180088500219139439820828) (lf 909808493555613716) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3506485) (lf 1026906483658752028)) (node (node (lf 26941055131661) (lf 1008926169741606998) (lf 26941055131661) (lf 26941055131661)) (node (lf 135255904018658) (lf 8191264186018032074788) (lf 135255904018658) (lf 135255904018658)) (lf 3342703) (lf 11543085096)) (node (node (lf 35738356244511) (lf 81372115566612) (lf 35738356244511) (lf 35738356244511)) (lf 2023669) (lf 119852807651339) (lf 9150503889449974857772))) (node (node (node (lf 29139004497941) (lf 981901273039798330) (lf 29139004497941) (lf 29139004497941)) (node (lf 12544308438262711230546) (lf 1071938082556772364) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3195139) (lf 125351037157400)) (node (node (lf 2885984291) (lf 1008918473160179788) (lf 2885984291) (lf 2885984291)) (node (lf 17047486687) (lf 693636809208578070) (lf 17047486687) (lf 17047486687)) (lf 3547567) (lf 105563585773596)) (node (node (lf 4228259887) (lf 1144042956669141078) (lf 4228259887) (lf 4228259887)) (lf 109412288167125515646877738) (lf 3391869) (lf 12885426216)) (node (node (lf 140750441906360) (lf 138001460477984) (lf 140750441906360) (lf 140750441906360)) (lf 2007269) (lf 1144019866924613643) (lf 125355869110316))) (node (node (node (lf 48930482233367) (lf 1144034160575987770) (lf 48930482233367) (lf 48930482233367)) (node (lf 53332287348761) (lf 93461307195404) (lf 53332287348761) (lf 53332287348761)) (lf 3227927) (lf 16643981336)) (node (node (lf 29139809902597) (lf 126457528238156) (lf 29139809902597) (lf 29139809902597)) (node (lf 6913040483) (lf 909828289865531414) (lf 6913040483) (lf 6913040483)) (lf 3490133) (lf 8412670146501176623132)) (node (node (lf 3959840803) (lf 8486529217773582450784) (lf 3959840803) (lf 3959840803)) (lf 7315693613) (lf 128649974185995) (lf 123151745466408)) (node (node (lf 1876181) (lf 1130534359494672422) (lf 1876181) (lf 1876181)) (lf 13872496543863466164312) (lf 15301640203) (lf 136347495383092)))) (node (node (node (node (lf 13020446866) (lf 139646433148980) (lf 13020446866) (lf 13020446866)) (node (lf 44535388921869) (lf 138003608223814) (lf 44535388921869) (lf 44535388921869)) (lf 2056429) (lf 1008900880973791256)) (node (node (lf 10478164980977407000588) (lf 8265096213702441074752) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126021967331803290) (lf 7010438369321756573716) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3440941) (lf 8264916049926136627228)) (node (node (lf 58827831877675) (lf 123159530176596) (lf 58827831877675) (lf 58827831877675)) (node (lf 15369789605) (lf 999903577189629984) (lf 15369789605) (lf 15369789605)) (lf 3457383) (lf 126454307012636)) (node (node (lf 16644571321) (lf 139654620758136) (lf 16644571321) (lf 16644571321)) (lf 139654017663206) (lf 123151745089547) (lf 11543150636))) (node (node (node (lf 1812127763) (lf 981890277923356730) (lf 1812127763) (lf 1812127763)) (node (lf 1728595) (lf 738671705165299724) (lf 1728595) (lf 1728595)) (lf 140204310388927) (lf 12885426200)) (node (node (lf 6375596055) (lf 136352327729216) (lf 6375596055) (lf 6375596055)) (node (lf 69825498701915) (lf 765693306419363860) (lf 69825498701915) (lf 69825498701915)) (lf 3440955) (lf 1144000075715215388)) (node (node (lf 11068532859376786292772) (lf 1144034160575987798) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 66527500755045) (lf 6980042800) (lf 66527500755045) (lf 66527500755045)) (lf 3424627) (lf 119852807651368)) (node (node (lf 11732696719620923834398) (lf 1130534358420930582) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 2023651) (lf 116553870163979) (lf 8412670155297269645356))) (node (node (node (lf 117108525670547) (lf 1053958868151468090) (lf 117108525670547) (lf 117108525670547)) (node (lf 12544308438262711230484) (lf 855766396733407244) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3514795) (lf 1008926169741606936)) (node (node (lf 11476967587) (lf 1144026463994560588) (lf 11476967587) (lf 11476967587)) (node (lf 53332690018337) (lf 693636811892932630) (lf 53332690018337) (lf 53332690018337)) (lf 3260743) (lf 918820091662532636)) (node (node (lf 7449468971) (lf 8412724223781565628506) (lf 7449468971) (lf 7449468971)) (lf 131407411962059) (lf 3506557) (lf 1026932871938015272)) (node (node (lf 1663171) (lf 16442392608) (lf 1663171) (lf 1663171)) (lf 8121147495) (lf 14227767303) (lf 128654404042796))) (node (node (node (lf 50031738724379) (lf 1053967664244621370) (lf 50031738724379) (lf 50031738724379)) (node (lf 66526426865689) (lf 5905842188) (lf 66526426865689) (lf 66526426865689)) (lf 3277083) (lf 85765799608348)) (node (node (lf 11544076450) (lf 139651667968076) (lf 11544076450) (lf 11544076450)) (node (lf 15772459235) (lf 7453340372176197894166) (lf 15772459235) (lf 15772459235)) (lf 3391835) (lf 981870486714236956)) (node (node (lf 1387172460461703188) (lf 126458870415456) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 15906726061) (lf 85765396856843) (lf 136347495612456)) (node (node (lf 12027736546106338197510) (lf 1130514568553513002) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 140754200477940) (lf 17046683659) (lf 12885426228)))) (node (node (node (node (lf 581639) (lf 1026943867054456884) (lf 581639) (lf 581639)) (node (lf 5436465227) (lf 138002266128458) (lf 5436465227) (lf 5436465227)) (lf 2105533) (lf 123151745187864)) (node (node (lf 103364630364308) (lf 9371900858127027437632) (lf 103364630364308) (lf 103364630364308)) (node (lf 6241869901) (lf 693635711173345300) (lf 6241869901) (lf 6241869901)) (lf 3178801) (lf 94568469331996)) (node (node (lf 129204227498147) (lf 8634103163766457532500) (lf 129204227498147) (lf 129204227498147)) (node (lf 61029942616135) (lf 111056043720736) (lf 61029942616135) (lf 61029942616135)) (lf 3359083) (lf 136349911810076)) (node (node (lf 11585104751532957909018) (lf 81372115009548) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 974899) (lf 954857684640038923) (lf 11543199788))) (node (node (node (lf 10403111059) (lf 1144019866924613690) (lf 10403111059) (lf 10403111059)) (node (lf 14698586323) (lf 101165002031116) (lf 14698586323) (lf 14698586323)) (lf 9445881521099733975230) (lf 1008918473160097816)) (node (node (lf 53328528777241) (lf 8043735291414593568844) (lf 53328528777241) (lf 53328528777241)) (node (lf 53332690001951) (lf 81369229738004) (lf 53332690001951) (lf 53332690001951)) (lf 3244351) (lf 1008892084880883740)) (node (node (lf 103365704237220) (lf 1117015860944044118) (lf 103365704237220) (lf 103365704237220)) (node (lf 1621353597059760168) (lf 104458973921342) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3424633) (lf 139646432870440)) (node (node (lf 1581121) (lf 137999044444186) (lf 1581121) (lf 1581121)) (lf 1859763) (lf 475147) (lf 11543429164))) (node (node (node (lf 1237015) (lf 125351037157434) (lf 1237015) (lf 1237015)) (node (lf 52232775720983) (lf 765696601867108364) (lf 52232775720983) (lf 52232775720983)) (lf 3260685) (lf 1026943867054456856)) (node (node (lf 12013887651) (lf 119860458373196) (lf 12013887651) (lf 12013887651)) (node (lf 12986944728738600517664) (lf 82468069965846) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3490125) (lf 8486421093999130017820)) (node (node (lf 35737416605737) (lf 9371954915616207143002) (lf 35737416605737) (lf 35737416605737)) (lf 9224444023324234498250) (lf 3408255) (lf 1144026463994478632)) (node (node (lf 15235375299) (lf 1130507971080994852) (lf 15235375299) (lf 15235375299)) (lf 7986798679) (lf 704523) (lf 9372062976718496792620))) (node (node (node (lf 120407060603027) (lf 15435874362) (lf 120407060603027) (lf 120407060603027)) (node (lf 52232909840411) (lf 999892582073188364) (lf 52232909840411) (lf 52232909840411)) (lf 3440925) (lf 85767678656540)) (node (node (lf 56628003282983) (lf 1026937269984608340) (lf 56628003282983) (lf 56628003282983)) (node (lf 15504007363) (lf 999881586957139990) (lf 15504007363) (lf 15504007363)) (lf 3277151) (lf 1144000075715493916)) (node (node (lf 12819308711) (lf 139653010145376) (lf 12819308711) (lf 12819308711)) (lf 1957999) (lf 954848888546885643) (lf 15033172008)) (node (node (lf 58829979623499) (lf 1130534359763107882) (lf 58829979623499) (lf 58829979623499)) (lf 1040507) (lf 85767678558232) (lf 1008918473160097844))))) (node (node (node (node (node (lf 286731) (lf 1026937269984591924) (lf 286731) (lf 286731)) (node (lf 119860459299010) (lf 138003608961118) (lf 119860459299010) (lf 119860459299010)) (lf 2056427) (lf 94560953106456)) (node (node (lf 18143888236565) (lf 1144050653250650170) (lf 18143888236565) (lf 18143888236565)) (node (lf 104576584825607806998102042) (lf 111056580591628) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3277089) (lf 10469310492)) (node (node (lf 15503515811) (lf 8265123246295321624660) (lf 15503515811) (lf 15503515811)) (node (lf 57731139264549) (lf 84667093221402) (lf 57731139264549) (lf 57731139264549)) (lf 3514795) (lf 119857237147676)) (node (node (lf 12013854871) (lf 136354743648356) (lf 12013854871) (lf 12013854871)) (lf 13503516619794991923246) (lf 1053928081825431559) (lf 16643981352))) (node (node (node (lf 42334217805837) (lf 15435874356) (lf 42334217805837) (lf 42334217805837)) (node (lf 6375989323) (lf 134705073340504) (lf 6375989323) (lf 6375989323)) (lf 2089087) (lf 123151745237016)) (node (node (lf 2214846487) (lf 119859653066816) (lf 2214846487) (lf 2214846487)) (node (lf 6241820749) (lf 81367081943060) (lf 6241820749) (lf 6241820749)) (lf 3391797) (lf 85767678754844)) (node (node (lf 15704875170) (lf 9371999948313946046548) (lf 15704875170) (lf 15704875170)) (node (lf 108203214755541699262988326) (lf 101166076002340) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3244399) (lf 981879282806915112)) (node (node (lf 12684992669) (lf 138003608223756) (lf 12684992669) (lf 12684992669)) (lf 811059) (lf 3892740107) (lf 7822338316140471222316))) (node (node (node (lf 7748434236364146507923) (lf 13690830906) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 981901281160872082) (lf 81369766199308) (lf 981901281160872082) (lf 981901281160872082)) (lf 17249018049) (lf 1053958868151468056)) (node (node (lf 10625756967207516225564) (lf 116561923440716) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 140202833862875) (lf 999880487445659668) (lf 140202833862875) (lf 140202833862875)) (lf 3440961) (lf 7822284264148849655836)) (node (node (lf 129754989961380) (lf 1053968763756265558) (lf 129754989961380) (lf 129754989961380)) (node (lf 58830516477995) (lf 111056580591686) (lf 58830516477995) (lf 58830516477995)) (lf 3187075) (lf 128649974464552)) (node (node (lf 106115691421881) (lf 1130534358689366042) (lf 106115691421881) (lf 106115691421881)) (lf 958549) (lf 981890277923356683) (lf 9150566939844758159404))) (node (node (node (lf 1237138) (lf 1026940568519524410) (lf 1237138) (lf 1237138)) (node (lf 66526426882133) (lf 84668301131788) (lf 66526426882133) (lf 66526426882133)) (lf 3293455) (lf 15435874328)) (node (node (lf 55528894275619) (lf 9150593979034708475980) (lf 55528894275619) (lf 55528894275619)) (node (lf 17181712606) (lf 909809593067372566) (lf 17181712606) (lf 17181712606)) (lf 3342673) (lf 954848888681562140)) (node (node (lf 1466419) (lf 128657491050586) (lf 1466419) (lf 1466419)) (lf 7315742797) (lf 105557411430411) (lf 1053958868151468072)) (node (node (lf 15369674947) (lf 137999849930790) (lf 15369674947) (lf 15369674947)) (lf 2089207) (lf 1144034160575987723) (lf 125351036928052)))) (node (node (node (node (lf 1335443) (lf 125351037157428) (lf 1335443) (lf 1335443)) (node (lf 1679437) (lf 1130525565012131902) (lf 1679437) (lf 1679437)) (lf 893021) (lf 864785690750451736)) (node (node (lf 18143888187405) (lf 9371864829330008408128) (lf 18143888187405) (lf 18143888187405)) (node (lf 120410684874907) (lf 5682272796012252938260) (lf 120410684874907) (lf 120410684874907)) (lf 3309863) (lf 7822194192156302082076)) (node (node (lf 57727649128485) (lf 9371927890719907987540) (lf 57727649128485) (lf 57727649128485)) (node (lf 13134604255219359170596) (lf 738675008263716890) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3457381) (lf 8486529180390187106332)) (node (node (lf 1107986675349635222) (lf 139653412798566) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 16040935654) (lf 94560953106443) (lf 94563771777068))) (node (node (node (lf 9961593105864873558022) (lf 17046683700) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 7449862223) (lf 675621309442588684) (lf 7449862223) (lf 7449862223)) (lf 14093884496544902398014) (lf 918839882200645656)) (node (node (lf 4228112411) (lf 126456722931776) (lf 4228112411) (lf 4228112411)) (node (lf 1826911) (lf 81369229426708) (lf 1826911) (lf 1826911)) (lf 3522869) (lf 1035913683047710748)) (node (node (lf 59926403964965) (lf 1026940568519524438) (lf 59926403964965) (lf 59926403964965)) (node (lf 1108016365720846502) (lf 90166933520420) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3482023) (lf 1116987273641295912)) (node (node (lf 69823350956091) (lf 134700107366420) (lf 69823350956091) (lf 69823350956091)) (lf 2056437) (lf 425995) (lf 9371864818334892130348))) (node (node (node (lf 46731190542357) (lf 1008922871206674490) (lf 46731190542357) (lf 46731190542357)) (node (lf 102762974726248130400632852) (lf 765694402843820044) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3252619) (lf 128649974693912)) (node (node (lf 2886000675) (lf 1053954470104973388) (lf 2886000675) (lf 2886000675)) (node (lf 17047478490) (lf 828747003898052630) (lf 17047478490) (lf 17047478490)) (lf 3162439) (lf 9150449837458353291292)) (node (node (lf 7449485359) (lf 16643981398) (lf 7449485359) (lf 7449485359)) (lf 109412288176132714901618730) (lf 3416479) (lf 1116998268757737512)) (node (node (lf 1597507) (lf 138002265882656) (lf 1597507) (lf 1597507)) (lf 2007253) (lf 13690830855) (lf 9150611975841031946284))) (node (node (node (lf 48930482233365) (lf 1026943867054456890) (lf 48930482233365) (lf 48930482233365)) (node (lf 66526426882073) (lf 104457765650444) (lf 66526426882073) (lf 66526426882073)) (lf 3277079) (lf 17046683672)) (node (node (lf 55528894308389) (lf 128656551526476) (lf 55528894308389) (lf 55528894308389)) (node (lf 7181475939) (lf 101165136740374) (lf 7181475939) (lf 7181475939)) (lf 3539285) (lf 8634031075386093895708)) (node (node (lf 1466531) (lf 8634103170363527299168) (lf 1466531) (lf 1466531)) (lf 7315497005) (lf 196619) (lf 125351037157416)) (node (node (lf 15369674957) (lf 138000118186026) (lf 15369674957) (lf 15369674957)) (lf 1693419988264583272) (lf 15435874315) (lf 139646432919604)))) (node (node (node (node (lf 1409392645) (lf 1008926169741606964) (lf 1409392645) (lf 1409392645)) (node (lf 59928820162573) (lf 16845176902) (lf 59928820162573) (lf 59928820162573)) (lf 2056381) (lf 11543085080)) (node (node (lf 10478164982626875768844) (lf 8412670166292385923136) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1126020317460381850) (lf 675621313334919188) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3457325) (lf 8412490002516081475612)) (node (node (lf 58827831894059) (lf 9150593983432754987092) (lf 58827831894059) (lf 58827831894059)) (node (lf 15906676901) (lf 111055641034784) (lf 15906676901) (lf 15906676901)) (lf 3178857) (lf 9371981903129110954012)) (node (node (lf 34638576050203) (lf 138001460928574) (lf 34638576050203) (lf 34638576050203)) (lf 1007735) (lf 327691) (lf 1116987273641361452))) (node (node (node (lf 10403094675) (lf 1026926274868150330) (lf 10403094675) (lf 10403094675)) (node (lf 5839167571) (lf 747678904554258444) (lf 5839167571) (lf 5839167571)) (lf 140203773386943) (lf 1116998268757737496)) (node (node (lf 18144022470681) (lf 139650862661696) (lf 18144022470681) (lf 18144022470681)) (node (lf 53332690034719) (lf 81369766428692) (lf 53332690034719) (lf 53332690034719)) (lf 3473723) (lf 918820090991296540)) (node (node (lf 11068532857727317475340) (lf 1026943867054456918) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57731273498665) (lf 12348751952) (lf 57731273498665) (lf 57731273498665)) (lf 3252619) (lf 123151745187880)) (node (node (lf 11732696719070832476190) (lf 137999044313114) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 2023635) (lf 5771837451) (lf 8634031084182186917932))) (node (node (node (lf 10470203538) (lf 14227767354) (lf 10470203538) (lf 10470203538)) (node (lf 14295916693) (lf 909809593067159564) (lf 14295916693) (lf 14295916693)) (lf 3383707) (lf 1026940568519524376)) (node (node (lf 12013838499) (lf 8265123241897275113548) (lf 12013838499) (lf 12013838499)) (node (lf 53332689952801) (lf 82466593570838) (lf 53332689952801) (lf 53332689952801)) (lf 3293511) (lf 8043699236229295472668)) (node (node (lf 4228243495) (lf 8634085152666482901082) (lf 4228243495) (lf 4228243495)) (lf 131407411962027) (lf 3539325) (lf 1053954470104891432)) (node (node (lf 1728707) (lf 134705073340448) (lf 1728707) (lf 1728707)) (lf 8121147479) (lf 14227767307) (lf 9150638997438796218412))) (node (node (node (lf 85231410240267290920763402) (lf 15301640250) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66526963769369) (lf 101166478606348) (lf 66526963769369) (lf 66526963769369)) (lf 3326235) (lf 864776894657396764)) (node (node (lf 125355869642914) (lf 9372062994310682837068) (lf 125355869642914) (lf 125355869642914)) (node (lf 15369789635) (lf 855766397941694486) (lf 15369789635) (lf 15369789635)) (lf 3490139) (lf 1026906483659030556)) (node (node (lf 1387172460461588500) (lf 128657893703776) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 15906676941) (lf 85765799510027) (lf 1008926169741606952)) (node (node (lf 12027736550504854511622) (lf 138000118448170) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1153058410315284664) (lf 774704900767711256) (lf 954875276826345524)))) (node (node (node (node (lf 106507) (lf 15033172020) (lf 106507) (lf 106507)) (node (lf 5436465223) (lf 1130534361910591562) (lf 5436465223) (lf 5436465223)) (lf 2007277) (lf 128649974415384)) (node (node (lf 12617752730) (lf 12885606464) (lf 12617752730) (lf 12617752730)) (node (lf 6241869853) (lf 693635711844433940) (lf 6241869853) (lf 6241869853)) (lf 3211569) (lf 85765799706652)) (node (node (lf 11544125602) (lf 125358553464916) (lf 11544125602) (lf 11544125602)) (node (lf 61029942616103) (lf 111056580591648) (lf 61029942616103) (lf 61029942616103)) (lf 3391851) (lf 139648446742556)) (node (node (lf 11585104751532957843482) (lf 137998641561612) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1007715) (lf 94563771711499) (lf 1116987273641410604))) (node (node (node (lf 12013723795) (lf 954875276826345530) (lf 12013723795) (lf 12013723795)) (node (lf 14295916739) (lf 855765297221763084) (lf 14295916739) (lf 14295916739)) (lf 17249067257) (lf 1053954470104891416)) (node (node (lf 53330676293661) (lf 8265096220299510841420) (lf 53330676293661) (lf 53330676293661)) (node (lf 69825498701855) (lf 999880487445512212) (lf 69825498701855) (lf 69825498701855)) (lf 3277119) (lf 1026906483658801180)) (node (node (lf 1062952877763674276) (lf 1144037459110920278) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1621361843598311464) (lf 909831583702794302) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3449251) (lf 112155286781992)) (node (node (lf 35738356162593) (lf 1130507970409906202) (lf 35738356162593) (lf 35738356162593)) (lf 1728691) (lf 139646432919563) (lf 1116987273641639980))) (node (node (node (lf 10256524826167014998022) (lf 704570) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 48934106488855) (lf 855768595756695564) (lf 48934106488855) (lf 48934106488855)) (lf 3162383) (lf 15033171992)) (node (node (lf 15235113123) (lf 9371927886321861476428) (lf 15235113123) (lf 15235113123)) (node (lf 12986944728738600452128) (lf 909809593067241494) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178833) (lf 8633995046589074866204)) (node (node (lf 11215908654132681343016) (lf 8634103167064992415834) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 9224444023324234498218) (lf 3441023) (lf 116554004594728)) (node (node (lf 1679555) (lf 134701180977188) (lf 1679555) (lf 1679555)) (lf 17114800375) (lf 139646433148939) (lf 105557411708980))) (node (node (node (lf 10470252690) (lf 15704342586) (lf 10470252690) (lf 10470252690)) (node (lf 104576584825608357357961290) (lf 111055640854540) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3490077) (lf 981870486713860124)) (node (node (lf 10846892702916925472774) (lf 1035944469373567060) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15504007331) (lf 909809594007109654) (lf 15504007331) (lf 15504007331)) (lf 3318163) (lf 8265123215508996046876)) (node (node (lf 12819308695) (lf 9372063005305799114848) (lf 12819308695) (lf 12819308695)) (lf 69826438324327) (lf 85767678558219) (lf 15301640232)) (node (node (lf 99739700883462732043010058) (lf 138001460478000) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1007723) (lf 1053928081825431576) (lf 13690830900))))) (node (node (node (node (node (lf 548875) (lf 1053958868151468084) (lf 548875) (lf 548875)) (node (lf 128656552321218) (lf 138004682702958) (lf 128656552321218) (lf 128656552321218)) (lf 2056411) (lf 3489988632)) (node (node (lf 18143888236557) (lf 7822338327135587500096) (lf 18143888236557) (lf 18143888236557)) (node (lf 122610245066955) (lf 999910174259494924) (lf 122610245066955) (lf 122610245066955)) (lf 3326241) (lf 774704901304713244)) (node (node (lf 15436406946) (lf 8412697198885266473044) (lf 15436406946) (lf 15436406946)) (node (lf 59930430971941) (lf 84667764310042) (lf 59930430971941) (lf 59930430971941)) (lf 3539297) (lf 9371927859933582409756)) (node (node (lf 12819161239) (lf 139653278580836) (lf 12819161239) (lf 12819161239)) (lf 13503584176538181550126) (lf 10469212171) (lf 17046683688))) (node (node (node (lf 9887652997285959254020) (lf 15704342580) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7449731147) (lf 16442523736) (lf 7449731147) (lf 7449731147)) (lf 69826438225983) (lf 125351036928024)) (node (node (lf 4228128799) (lf 8412724209487914467392) (lf 4228128799) (lf 4228128799)) (node (lf 6241820701) (lf 855765297221861396) (lf 6241820701) (lf 6241820701)) (lf 3424565) (lf 981870486713958428)) (node (node (lf 1417261) (lf 136353669906516) (lf 1417261) (lf 1417261)) (node (lf 131407143526567) (lf 90166933192740) (lf 131407143526567) (lf 131407143526567)) (lf 3285391) (lf 1008900880973791272)) (node (node (lf 1564735) (lf 138004682096652) (lf 1564735) (lf 1564735)) (lf 679987) (lf 105557411659787) (lf 8043699245025388494892))) (node (node (node (lf 1220629) (lf 1117004865827602490) (lf 1220629) (lf 1220629)) (node (lf 1744981) (lf 999880487445102604) (lf 1744981) (lf 1744981)) (lf 17248821441) (lf 14227767320)) (node (node (lf 10625756967207516225560) (lf 9371900864724097204300) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 15034212570) (lf 81370840498196) (lf 15034212570) (lf 15034212570)) (lf 3506497) (lf 8412580074508629049372)) (node (node (lf 3288719403) (lf 15435874390) (lf 3288719403) (lf 3288719403)) (node (lf 109412288176133265261609034) (lf 122052770775128) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3219847) (lf 475176)) (node (node (lf 141300197744825) (lf 137999849668640) (lf 141300197744825) (lf 141300197744825)) (lf 958517) (lf 1008911876090232843) (lf 8412724198492798189612))) (node (node (node (lf 18143619768341) (lf 1053962166686400570) (lf 18143619768341) (lf 18143619768341)) (node (lf 48934106603545) (lf 999883785980035084) (lf 48934106603545) (lf 48934106603545)) (lf 3326223) (lf 15704342552)) (node (node (lf 29140078370853) (lf 125358016593996) (lf 29140078370853) (lf 29140078370853)) (node (lf 2097377) (lf 82468741185558) (lf 2097377) (lf 2097377)) (lf 3391829) (lf 8043735265026314502172)) (node (node (lf 3959857203) (lf 136354072559706) (lf 3959857203) (lf 3959857203)) (lf 7315742765) (lf 119852807421963) (lf 14227767336)) (node (node (lf 1745101) (lf 1130514568285077542) (lf 1745101) (lf 1745101)) (lf 2023655) (lf 15033171979) (lf 128649974464564)))) (node (node (node (node (lf 1597587) (lf 704564) (lf 1597587) (lf 1597587)) (node (lf 51132727140427) (lf 1130534361105285182) (lf 51132727140427) (lf 51132727140427)) (lf 1711434936395595868) (lf 954857684640038936)) (node (node (lf 10478164982626875818004) (lf 954868679890862144) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1126021967331868874) (lf 675621310113693716) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3457321) (lf 774704903586414620)) (node (node (lf 10920940892388331929636) (lf 8412724220483030745172) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13134604257418382426148) (lf 104458973855776) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3506533) (lf 125354795368476)) (node (node (lf 1107989973884518550) (lf 9372063008604333998182) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 17047609578) (lf 116553870016523) (lf 981879282806980652))) (node (node (node (lf 1204243) (lf 918839882200645690) (lf 1204243) (lf 1204243)) (node (lf 184723389923404) (lf 693635708220506124) (lf 184723389923404) (lf 184723389923404)) (lf 141304358887647) (lf 954868679756480536)) (node (node (lf 6375596059) (lf 128655746220096) (lf 6375596059) (lf 6375596059)) (node (lf 53332690034775) (lf 81369766297620) (lf 53332690034775) (lf 53332690034775)) (lf 3359035) (lf 1053928081825628188)) (node (node (lf 26941055082509) (lf 1053962166686400598) (lf 26941055082509) (lf 26941055082509)) (node (lf 135255434215590) (lf 5369282608) (lf 135255434215590) (lf 135255434215590)) (lf 3359091) (lf 1144008871808172072)) (node (node (lf 69823350956063) (lf 137998642249748) (lf 69823350956063) (lf 69823350956063)) (lf 2007267) (lf 139646432870411) (lf 954857684774584364))) (node (node (node (lf 46732801155093) (lf 1026937269984591930) (lf 46732801155093) (lf 46732801155093)) (node (lf 12544308436063486623764) (lf 82466593488908) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3318163) (lf 704536)) (node (node (lf 3422871587) (lf 13690912844) (lf 3422871587) (lf 3422871587)) (node (lf 1843297) (lf 7010456384819777716246) (lf 1843297) (lf 1843297)) (lf 3211591) (lf 9371810766343270563868)) (node (node (lf 3154468903) (lf 17046683734) (lf 3154468903) (lf 3154468903)) (lf 131407546245323) (lf 3441021) (lf 954875276826345512)) (node (node (lf 5033746499) (lf 16442327072) (lf 5033746499) (lf 5033746499)) (lf 2023543) (lf 13690830859) (lf 9371972904725949218860))) (node (node (node (lf 1261056276323049492) (lf 1035951066443415610) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 66526963769429) (lf 4697882636) (lf 66526963769429) (lf 66526963769429)) (lf 3326231) (lf 774704900767809564)) (node (node (lf 55528894341157) (lf 9371999943915899535436) (lf 55528894341157) (lf 55528894341157)) (node (lf 7181492323) (lf 999900282413105174) (lf 7181492323) (lf 7181492323)) (lf 3490135) (lf 116558702215196)) (node (node (lf 1466515) (lf 125359358771296) (lf 1466515) (lf 1466515)) (lf 15906726117) (lf 139646432641035) (lf 126450683002920)) (node (node (lf 125358554316994) (lf 1130507971483648042) (lf 125358554316994) (lf 125358554316994)) (lf 1693419988264583256) (lf 15704342539) (lf 918839882200645684)))) (node (node (node (node (lf 188423) (lf 1026940568519524404) (lf 188423) (lf 188423)) (node (lf 12249124504285601153036) (lf 138004682096710) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2105589) (lf 112155286732824)) (node (node (lf 103914386186389) (lf 116561118134336) (lf 103914386186389) (lf 103914386186389)) (node (lf 6510321755) (lf 8191029990041315360788) (lf 6510321755) (lf 6510321755)) (lf 3506477) (lf 8486276978811053899804)) (node (node (lf 90068884478223274941366282) (lf 9371954912317672259668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1099008066820260004) (lf 5369282592) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3228009) (lf 128653330300956)) (node (node (lf 32439015923739) (lf 81371712356364) (lf 32439015923739) (lf 32439015923739)) (lf 974947) (lf 139646432772107) (lf 1144008871808237612))) (node (node (node (lf 12013707411) (lf 12885426234) (lf 12013707411) (lf 12013707411)) (node (lf 6107603027) (lf 765693303332175884) (lf 6107603027) (lf 6107603027)) (lf 9445881521099734106334) (lf 954875276826345496)) (node (node (lf 53330676293663) (lf 9372062987713613070400) (lf 53330676293663) (lf 53330676293663)) (node (lf 53332690001999) (lf 101165002522644) (lf 53332690001999) (lf 53332690001999)) (lf 3506491) (lf 954848888547131420)) (node (node (lf 103915460059301) (lf 1035951066443415638) (lf 103915460059301) (lf 103915460059301)) (node (lf 66527500754985) (lf 122058139484248) (lf 66527500754985) (lf 66527500754985)) (lf 3375481) (lf 426024)) (node (node (lf 17114341567) (lf 1130494776270176282) (lf 17114341567) (lf 17114341567)) (lf 2056419) (lf 119852807700491) (lf 116559775957036))) (node (node (node (lf 14228299922) (lf 1144030862041055290) (lf 14228299922) (lf 14228299922)) (node (lf 134154714497172) (lf 82468740972556) (lf 134154714497172) (lf 134154714497172)) (lf 3178765) (lf 1053962166686400536)) (node (node (lf 15235063971) (lf 8412697194487219961932) (lf 15235063971) (lf 15235063971)) (node (lf 53332287299617) (lf 101165136347158) (lf 53332287299617) (lf 53332287299617)) (lf 3342663) (lf 8265060165114212745244)) (node (node (lf 7449600047) (lf 123159932829786) (lf 7449600047) (lf 7449600047)) (lf 131407411765419) (lf 3359103) (lf 13690830888)) (node (node (lf 1859779) (lf 138003608223776) (lf 1859779) (lf 1859779)) (lf 8523800679) (lf 1144030862041055243) (lf 136350985551916))) (node (node (node (lf 85232590831888008332066826) (lf 1144039658134208570) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1794139) (lf 93463186325516) (lf 1794139) (lf 1794139)) (lf 3375389) (lf 918820090991149084)) (node (node (lf 15302172834) (lf 981901273039814740) (lf 15302172834) (lf 15302172834)) (node (lf 15369789603) (lf 855766398478565398) (lf 15369789603) (lf 15369789603)) (lf 3539291) (lf 1053928081825906716)) (node (node (lf 12819308723) (lf 9371999954911015813216) (lf 12819308723) (lf 12819308723)) (lf 15906676909) (lf 864776894657298443) (lf 14630469672)) (node (node (lf 98531217821735768159698950) (lf 1130525563669954602) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 136905708437688) (lf 85765396856856) (lf 112155958018100)))) (node (node (node (node (lf 221195) (lf 15301640244) (lf 221195) (lf 221195)) (node (lf 6376005711) (lf 134705073340496) (lf 6376005711) (lf 6376005711)) (lf 2007229) (lf 426008)) (node (node (lf 103364630364308) (lf 1116998268757917760) (lf 103364630364308) (lf 103364630364308)) (node (lf 6510321749) (lf 693635712381304852) (lf 6510321749) (lf 6510321749)) (lf 3244337) (lf 864776894657495068)) (node (node (lf 128654404575394) (lf 9371972926716181774420) (lf 128654404575394) (lf 128654404575394)) (node (lf 57731273252903) (lf 5906235424) (lf 57731273252903) (lf 57731273252903)) (lf 3457387) (lf 94561892663336)) (node (node (lf 11585104749883086422042) (lf 16844587020) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1007699) (lf 981879282806915083) (lf 1144008871808286764))) (node (node (node (lf 14161207443) (lf 981896874993221690) (lf 14161207443) (lf 14161207443)) (node (lf 14295916691) (lf 81368558239756) (lf 14295916691) (lf 14295916691)) (lf 17249067233) (lf 13690830872)) (node (node (lf 53330676293657) (lf 8412670172889455689804) (lf 53330676293657) (lf 53330676293657)) (node (lf 69825364451415) (lf 909808493958610964) (lf 69825364451415) (lf 69825364451415)) (lf 3309887) (lf 1053928081825677340)) (node (node (lf 129753983303844) (lf 1053967664244621398) (lf 129753983303844) (lf 129753983303844)) (node (lf 1925227) (lf 104459510874174) (lf 1925227) (lf 1925227)) (lf 3473785) (lf 116553870164008)) (node (node (lf 175926223028272) (lf 1130514567479771162) (lf 175926223028272) (lf 175926223028272)) (lf 9224480056518695862450) (lf 918839882200645643) (lf 1144008871808516140))) (node (node (node (lf 84023517438318590189256710) (lf 136347495612474) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 52232641372183) (lf 84667093172236) (lf 52232641372183) (lf 52232641372183)) (lf 3211535) (lf 1053967664244621336)) (node (node (lf 8338730055520019054755) (lf 8412724216084984234060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17181712606) (lf 82468741054486) (lf 17181712606) (lf 17181712606)) (lf 3244369) (lf 112160655638556)) (node (node (lf 1369121227842879528) (lf 125358956118106) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 9224435015574619766954) (lf 3506559) (lf 981901273039798312)) (node (node (lf 1745091) (lf 1130534359360454692) (lf 1745091) (lf 1745091)) (lf 16712130791) (lf 1008926169741606923) (lf 112155286782004))) (node (node (node (lf 14631010459) (lf 1144042956669141050) (lf 14631010459) (lf 14631010459)) (node (lf 104576584825608357357961242) (lf 111063023042572) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522845) (lf 1008892084880736284)) (node (node (lf 88859811084653856798556166) (lf 1053958868151484500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772442819) (lf 82469278318614) (lf 15772442819) (lf 15772442819)) (lf 3408225) (lf 8412697168098940895260)) (node (node (lf 16577454265) (lf 126459138850916) (lf 16577454265) (lf 16577454265)) (lf 61030076833871) (lf 981870486713761803) (lf 1117018059967332392)) (node (node (lf 99740291233317385788735498) (lf 138002265882672) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1007707) (lf 10469212184) (lf 1117004865827602484))))))
set_option maxRecDepth 524288 in
private def p19122 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27bc0668343022e284c3c1408993c6281c4e580a3003e27f400c8149141a089401684630a4e13ec22e854509f209ec1bd8411132a101c1fc840314160b944aa82d510c6256c16183d90856155c2ad85590a9a15242588531011206640b3881481130d041a28197081e0ea4044820f046a0aaa25ec413082a101425e851d024112f64cf89f3032a27fc20a8407080610440e489cd037a0b342038833080620ec25e8a18934b118c016499f882210540e484070806104c10c809d059a10542098141080e104417289c9032a269413d86b9107e218c4198799004a02f44cf49c988220b944f689a1139227dc4fa8213037a0b5444449a39416282420a8413080a268c10c809d0426021c36e49a5934a275c510808704261ad24aaca0d1396101c208840505ca282c16a895488c3118401943f5805a0fd422e4a0f880e1014105412b8256283a4e2c405024a0044203820a88cf119c016446188c227125dbc45d00592ed60ca81b488cb119407f48318a9a14c41d444bd857e20c2246c2d50461112e29384bc8017002c016848d08952ece069814089af130426b4bb181a603ca5d7c45f00592db6016823116da11725d6c29704720abc13f4bab855e25c24e3c3c1138d286e0ad81c29427056c45749f9835a06fa4f8c4050d5d27ae2ad89e98a9a12c205ac9b3090500ce4da89bb082a1044202809d0662199c38b80b9016a22bc0e580330391201e29d84c48d5f0364092461d93ce1874403804d0d5d279e4f3804b009e1bb24f3c64500a217f24f2c3ed13c3103c29c854d0a95123e296848e87df0f0411b827305320fba229c45309d5277e28082da93b704244ed49c787a20fb2279c54d09e514ee29e853a936f13bc282855e89cf153427349b1878e059c0b9442d87b20ae4216470d82ce05c2113ca09044e283a2c6c5590aae2e5a230c9b9068626fa226c03514510ec606880f2863b0f1c18e4331880610141c7431d82ce27aa080c11701fb00b424684908067277c1d883b7025600cc08089b100320534011802d06621184226848b0b1a276407e810b063a1c344fc49b18066277c0958407080a0edc1d883311362074c10549b193ce1e040858a1a8203101c201822d04560b3450940fd803203f4080832113e111ae29a848a806705f44ef846b136200cc05289c688d7101400f8021136e280c4f0403393be26c400b812b13ca05340168461089a11ac4e3803300d627a2019c033142b005c02e49e5845627923dcc017005a1ee40314033805e00cc5d549eb82e22e2c0cd44af8ab212ba18ec31d06422852386c70d13d52eae51489b694230f1c0b88b9507d91276248849d02bd279e4f38321142111662a38458889311240af4ba988aa10b25d3c3c108aa2e5a5d2c02d08c2113424581009447151c2484a1d8032288a386c405143a2622356c6970d5a03bc3864ba388c200b2268c53509a1288e06680fe943b044c43d41f7839e097c0fb4a07880e100c1664a03945227ee006812493d7101420187d10fa60df43ec49df82f60eb224ec54709391ca6394802c936714d423549a7880a100c45a88af06fa22b23dcc46b0a6a1182394c46308da0172234c54508d11c7e076879288e7149c239412b8256163620a8413080a162e0a0851d828a034c09244cd8a8a1332246c54708bd0eb620a841108061ee20aec40700fd04ae50189d913f6057409589a682bb281c501815d075a03e44ef810902f627aa227c44f09190576201815d037106ee2a6851c82bb06ec20287290e3e27644fd81150b1616344d98a0302ba288a232c48d005a113c23249d9880a04824d9c9d9080e028c05289c5142e26ca07ec0cd01f9285e01d8080889300b424d854508b905760ae849b08921174016821d142d1f5606881068f7f0f543df47b9839606e21d6c7b907591f1600880f288ab155c22a83f38a92103a1d6c411080e10141d883ad07e607a40f087d50f8a1eac10481fb14391ee65d187b89453101c04047b9974a28a41db83b1136628ac19687b904ba285a3dcc7b9066e1c8a5acc3d116b12e960bd8a06974705f45034b8b971612ba5d0c1a301392e7e1e483f287df093427583ef08a7114c2a04b9d879a108a5cdc2a301760b6a5ccc073011d2e5e1e88b8e96ff2dfc2574b958a7212962a684a488a314ec22884c5037d0fd622484dd045d06461f083c9088a06441fa4b93817e07025c8c4e70a9a13fa5c7c3fb0859129e25381c108a213125c6c557171715642514b8982e6035e20780d7094d2e1e1e083ee8a6714cc1d444e98a7a13a2278c4f10ab211da5c2c40307ba10e25c1c4f50a0a12da5c0c55909e12dfe2ac853688f711ec5bec53d094d2dee06e811e96f30b64280c53b0a7a140209bc0d3026e04725bbc40308822dd60d0842296e7134c236c52708d92dc6207850b01af14f42a740d581aa035c1df4b6f807209121fbc3df07ed2db62a284dc96d7103c0df854b0a9a130a5b4c1a508452d9e0d1842296cb0a6c1ff81fb06ca09f420784f10ab215221a8c35102412d8e06c811c96c30f041f6830b16bf14e4284c54d0a112d7620784950a5a15425adc29704fd2d661f6842b0a6e2d5e2ac855696ab0f041ea826d07dd2d4e5a78b519226099449c4b4f84d209bc4804b4d847a08fc0094b4b87820fbc1cd817096930a5c1ff82af047209f21f5c3c107d5) (ReplayFast.packedGroup 6 0x302611a824f09ce13fc603c29f05b52f4e1b58bd288b311640144c0586ee108a601c235049530065e1817097ff13242b04bfd834a02825fdc4a502e52fe65d289b097ef0bc41974bf5809e279a5f9c35706b20caa5f8c1d304092fbe1f2843885130a240404bed84f601e20edc1db077d218e43183f097d7069404e80a1006a02025f4c35303b6081a16fc2c505bd2f9e21f82e497cb10fc1734be38982128a5f0c5390a120c22278c4f101212dd62238b7497bf0bb41844bdd87320e6c5d44aa787ca06dc5534bdb87a20faa4edc29f13b504de09b853097b306941bc814097af07840094bc1878e2f02546c04d15192f56153804d17592f4e07483109413282416d4bd189d6092a5e7c37b08552f3629c8bcb894a26c25e4c173178f12b42a18b86978b0c2c5e1c4d909512f0606b845e977f14e45dec4a508bd2eee176830a977307ec13e4bb784e22a3e11b824c951b2a345168087151d2eb611a826704992ea61268ba782e62e9625684ec954f110421d4a6d88c613641844a218802122a509ca2114262a9c0458a6c944328845814a73895a29ca5adc16717112d66229824c94c702340428a628a17142c2ae4995932a118254cc9cb049529ce2a183ec94432a640468a5c942702140438a3c941b022c53940dd81b2041a06dc0db01ba0efa2c6c58d0a6d282e5af83ec941313ec2484a0786e20d724ffc041010127f626181c093ef10fc21b49f585f627ce1f383be93e308ac18d81f2898b2df426249ef90561cdc19c881e93db0bac18549e7846a098c12649db846a276a4f1c2b9085a157e16d84fb0abd276e131842d049a13a42ae49d7888a108a4e6c03500f90c3e1d2830e939713ac24849c9852e0b6a4e1c23b04ad27061b184688747139c28483090746092a4dec2bf050926ee0d6819c8697118c27c834a896712cc5be89b0933f09944cf824c936b0bcc1ad49a385660a024cfc4eb0a822e1a4cac4e90499256e1e88b8685eb0bdc17a8012899f0a8c267495584de092a444c23b051d113e14c844e90c7201c0e0483384720a12386c0510125126624c81348ab309942a6455789f2118a2aac4af08ed154e2078395170d15464f083ea8a9f059c0cf446980460084234454d93c22e1a267c01f003a120605e809088d30bb41a5444f846e0a0a002c01909aa13442278ba3000a03fa013c0c10902009a22cc459099d07de00b825f03ee2dcc0314457802a005c2a6805d08d2115a2a6c08d004d152e1e580f68a930be41ad454786360e12298c36f0a61151603e807f00860a3a17fc30105fd00ce0108151032a00ca29ec23704f914d61b8835e8a670a5c230448188b21202298c2f306bd14be0b381988a5b0b5c06141c7838e108a09fc25f00c504ee09f8421027514ae21a82ca8a530dc4211452796e20c3a291c373028112760a3849c83af103c26481c083ab075c0ea83be8a3f051c094849d8196127408b451d892213ec16c44658032119228dc019174914661fd8ba8891b087c24641f7844a07da28bc3fb174d144e1fd8b5880bb029402e431d88020c721a6c3fd06990d2e1fe834a86930ff41a4434787fa0d1a142c3ff05090a061ff828084fb0ffc13e430d87860c32187c3c3061d01d600f8074822f008408b4077803e01da03cc01f00f107ce00d81f2804f007401341f1803607c20fac01b03e9040e00c810281ff006407f4063802e018a02fc01700bd018600b806083fb008c0fe4029803a00a20b9c3c702e505d61e38174849f0f141274253878a094a128c3c504a109361e2824c82e30f1c0b84119804204620ffc02303fd0fb61e083ec88530fec214419988020662141c3ff050509fe1ff827e8a1b0ffc5ad419f8802067a0cec4010339066e200819a87e30f041f8424b878a092a215c3fb08550c461e1831086130f0c184430b87860c2a285c53d0a65141629e850a8917153424544798a9a11e2281c5350a2d13f62a28bb68997151429144c98996132225cc4cb097112b626584ac8933132c24c447f899611fa27dc5050a0513d628284f489df141427744eb8a0a13aa26dc50509b511f6282847c89f314b428f44e58a5a144a26cc52d0a190ea62ac83a88983156428d44bf898214aa25ec4c109c912ee27e8528896313f428c44958a4e13ea242c5270909103e2aa840e8923154c207448b8a96103a231c551081d11862a7840e875314bc1d4445f878e1c3222ec3ff175910b61fd842c889b0f7c5cf43f787920fda18bc3cb062d0d76202835c8873100c21c4437880610da21dc4030875095e1e682568523101c148435f880a0d7a149c40705250a562038294851f101c147435b880a0d6a20ac43f084510461ba8422868b049c07942ff85fe004a1a1c4a9068314b424a42ab834204f2113c9e70fcd083e27e84be832f122c29a84ba82bb130426c402d805a03f6226841501f90176018806700b904ae01a801281fb02840ae402d805a27c407e833108c103f625e8a09005a27c44f7833102560d0c4d189ca81eb034407b408981a203d2019c0fd023100b6503802d137a104420a81c9137626d40de89c3136a26fc01984070822104c4e082e505aa228c0fd8219111100b625e8a09003e272c0518089044e27f44f18019029204ac2088415039210140168121024a049c06989db089100b600c8149005a117c2a38491080a)) (q (ReplayFast.packedGroup 6 0x27ce1e582f113e515362a984ad02e20e841cd854c99a30ab46484ccf92460d9c3db4ccd84962d2e27684eb095a15045a54917922e09d43244c25984a093a4acc29f05322562665c15b037d228e14f82991145242e14b890a96870ae4159893096830f042454619903a09d4134861896271cdc19b882493c30f044f04b0f961e2d0416b8b12961f0b4c1688b0e96232c4459f82d516852e261e38b88999309a413a864e8aa7150c2a947d38fa60d941b387a8998f039c0b84c37857e30da662c3670f91330e06a80f29983122c26181c29813098c6044cbf85722e6a3e9c8ed06da1f4a65ec0bb141132ee0e98208990710f46414cb993020dac3e94cb784d209d43264bf597ea0e541d08bc8996b271c659cb610a720e946074cb187363002657cc4907e132b605d808e99572f0c4f64ca9847209f2633c2b318cd329e07780ed0e4d32961f382fd077d328e07780ed0e5924ee15f82b312752fd61e08bf499430f042a6493387a20f544994c9f87a60f544a4455187821542623c0bd188d31de5af83ea97eb31dc230839b17e932765c380e11891326e0738778978b2f140ba48df91be0a8415186d88cff0aa433f48df91be0aa43844c9999321fec15486a899330a8415186a0921b243414d88c697bf0f1c245445188a20fb2505c36314162f7a5e8c36b0915143e5e8850e96e32dc45ef4c9785320a943fc4c95809e0932647c4ad191d237614c82a511b9324e1e98c7699230df41eb8428926b0afc49a4c8f873605c240ac299053e2052646c299054a0a7c46a493d84ca24f262ac04f18a9188602686209917039c3b14c89857210a2643cbc302e932161fd83d118ed286e2648a1a95330f1454c461b817a02e430d4c8387ba10da640c43706f60d1a63cc3d318f1076e0ec81da9847308c2074b5d85de0df41a3413596ba04d263fc26f00a23152374cc7f19021b4415086e899030a8c15488bc98ff0a9414f82a70dad1b1644382a90d8931565ee8c548df70f441ea86fa97b730a45af8bda91430f544504b95972a0faa63ec05117ba31ba63dc0ed13d931e619983ec8ecb03b43b24251895612b4275840f073e0942512ca2504a131de1e3854c98130ae46044c7585722822639c363091531c65b8830a869716b41a585ea98df31245c34c6d87b20afc28c4c6b83a6004a280c2db0a020faa095c25703a604aa634c00f0415319e15c892c98cb06844eb4c6387820f0c41049d5887a27525c2c3d517093186038854e92ab09bc4aa83f098bf0f24221842287df013c1f74c5d808e3146038809e92ab14e4273895490630ff417783d31062314262dc05118752e2e5c5852e98b310045adc3c716b52dfe0d689c716fe14ba61dc9b1172a271a5c6c1250022082a2aecc3b0ab910ae5c6842a98af09944074c55970e2ed629c84a509ce2ed2629c3a704992fbe1fd8bee98a314e41f6405f8916118429c8b7d00be0fb24e5c9cb04a1313e1be8972989b0acc15c88f68c070144027860298970df44124c49960a14e2623c1c3100e0fb24cfc235133d275e1e489d6988b14041f84c438a9e2e2c22f458d8b1a2e1a1a6c2ef06fa0d3242ec1ad10b9310615c82da987f0f54409499f80a20f544cf4c3d895a05ca61dc53b138d30e638d8051124d2fd65be817297df122c29c89c6863b06b418e4bed8a720faa5f0c253176f2e940ba434b878e0d2a2fbc0bf0bed27561ee843a8e2f1c5c1b1870e93a7274c16882d713a90d2e1fe836306952b165578ac105aa2b125dac24d144b0e9c0b9434b85da0d2a4f0c9e107e11f9e20083fd0fcd274e4e982d5144920a61fd83fd10512e16134854c806702b40194b7b86662f820fbc0b303ed2a3e0a88bb48a8f08ac2a349e7853e2fd24e2c299176d26fe0578bec937b0d8c5ef49b9847226f24d1c2971345144e1e08512936b00ec03245cf853e279a02ec01700b9165600f8023137e00844e289b88aaf11045f744db86de26d224cc43d151d125e1aa8b7a88d310f45c2421788d20dbc2f585ad09320074011836100420dcc2d080ef026a125c26d82168a43007c010854e88d317bc2d683c708d20ff41b085a108c600740108341026a039c2ca446987fa0d841bb85eb0aae11a224cc49906ea173a24cc5eb06c200740108c390b9e0dc42f785a108d203bc24c852098730de42e74bad809e2eb261bc3d908512fbe0db8bee986b003407b4c3385e60dbc18b4c31887e10ea532c29914c930be617898106d223b2617c36506c6239a532c2a7054a1b52506ca65141a2c224c7c3db07aa0f644c74c2d87ce0bc4195428980860a22615c23b05212e6614e8b988d2b0bf4009411f81b2047a146c043051a0202338c67118561a1c07686949857039c07486aa8ce319bc34080ef0ce12db60a58b6c98530da41844be187a60bac5f083ec846f0a6411b824a984f0a441054a65811a02145324c2588a60fc2611c4ad02e930861ea8b86983f0fb45ca8172983b03342324a1d97860c420a7c14f1439306e2c689c6978f04bc2244a8f87ba2e7a269c299151d11b65e389b080bf0e6c0b9400389a613442368ba30006017a60cc2ed06c60c2a60bc2f1062d30561758308960b12940ba4a6f814a28b252fca5f160a022c5374a5f811a021452f4c1387a210a2608c1ad172d303e2528170981b03b422f4bcd979a0fc2605c4a71361) (q (ReplayFast.packedGroup 6 0x1e2a2fac60f0bea01443054729879603d2030c0a504ba0182310c0310e51180e30186210d650106020807c96d70f045b5424d846a09941264a9f941a2a7a5fac04b17e90cb6196873896d30de45b44b8397060a0a554c16719cd297e52f8aa89b070f8c17c8d829b030ce40768c49138d329e1fe83650552122a61ec9bd141614441cd8c3c993701f414a4c7798ee26f2607c40d17db0ce46c044158806105235dc2a105521aea024c169009205ca50fc40d0495206e1e483cd1056363c493430d8a12303c1d2830c819f0da465840c98192033c0b847358e6a206c07487908f8f329c64d87c693a70e940b849cf86d62fb2169c9d3139e0b4c16b8a1e88b307c410984589b270bac5364b7186c62dc26c8c2730c95363e027866a9b1b0dcc17c835c9b1703b464f4d8987120d726c3c3cd16d136164e6829497db03bc65843a387462fb26c1c389065536060768cb09aff0e242ab4d7d86ee0c5a6bdc3e307120cb26bcc0ab014602bc5714cb587a20dac65a4d77879a283e2038422936f08d41ec842d0572098c4db402d941e074c0164bb987a2282a557c2391771217644e885d129d2aa65548a3e953f291454f8087155d2aa6554808715351ce66bc8d770f091cb63bf873901de1cb2410c0e701d220826bccd790efa0ccc3c04d79866e0ce44bf4d77930a0cd44c54d7580d635ce12e85fa81b7036c08e4acf814e2b3a6b8c1650335296e010801f14b52c460d2837318bd2c3e5878b10800b00140f98007001211921c2c367070935be0e9820685b308b411082d89ac30dbc6b04d6d84020a52659c2c5052132c66598397196132ce65983ec93930abc4e447b1808e095a285c50b171d184e3d8861304de183a3d8c27504e61ec24ebc40506e2275a6b5c203051d35a61e082a917dd337e1568cdf0381359e1328d5112b535963c18d6386ca1d5a0f8c223039e07c209fc0b3027d3586179835c9abf26c45d2cba50b9d32360d38c8c9abb03b41884bff97fe349a6adc2a109151176039845c9ab3059c0cd4bc984ea2f226abc9e903353556200816707512d665ac83ea9aa70a946014d518a72139c6014d4f81b604926a6c14d02c52a3e0568a8e868f0d8c1a34d4b888e0b925c6c357171934e61bb8d389a670fec6994c63878e318a394c0170e51000e00b800297a30f0c5e84d498536118216fc43f05bd2e9e5d68167174d351e02589b0973301444d8447b973211ec4d84d4582ce2f260258bc899cf339c6934d43817a0a8c16d4d4193220d9447844a782ce06b42534d3f86520efa69ec1a301410cbe1f3832e9a770a845c24d3985ee03c418b4d378142263e04e803500ad24364c7890c8a3b0ae428e442b835a10ac22f4be3822604ca1a4c1131a2e2f8c1a44d3582ce34aa075c0eb08bd34960738d249a6710041fe887e9a6310043f6486b87fe10044354d2f822214ba696c41b014134ae0d6819a8e7b1cf4152873e978b01ec5e2412381a6048a694c00d01e528a60068a28941f283c01641d983b208120c6c0650319129e25381709a4f06b40e04d259996131422f4d238406136a690c24300f6347e10382949a3b0f9c62683be9a37039c6214d1981ce043a68bc0e708bd3456179835f17620c5a626c16d189920c61e08830989b05bc00948f9989a23e24f5c07b052918c60d68b8f13d60672317c62f0c6124165a6801300a6095a0ccc1ad033123e647c82bf120900de01b8039077d344e0278c089a23117c0d68b8a993f2efc4e34033819a00ca46ec2f306e60d7c46e80f117b2074c64f82049a1b0a6c6364c9f834a004c03d809c978b090c148494987da271c64f490d87a6252246ec1a5028515762ae8c1291330dcc2028b748c6b237448646318c6a2262317c62f04ca18bc13986308c831934320489f8482081a447c0ef1789193613289308c8b191413282730c9918be447826d0c5d1906320826d11ed1ebe493866b04ce253231ac89f04ce18d2308c7af04ca09cc30847af8f5e09b430748ff9a1e3432322c8ff04da1912686cd0d1201343e13282730c9d34361368646943b28740b84d0b87a234261ea894e996b03bc65a434785da0d1a683c1a7039134161f3832c9a070ce43a54d018fae03bc4154ce199c20fca67fc0e90ecd0f7e1ef8cfd88862e7a67dc44305cd33e613482750c952e161e08b84996332c4185469584da197217dc2fb0d2926de4db826084ff0e9c13f4cf786d61412243c4bd090d33d6628845c8b1b0f442c6475f853e1d7a679c29f10112eee134826f0f5d14161e180ef061f0c3c2304437855a10da187c50516fa0c3c0b8449587e22d7c5dd42c3934a12541614cf192ae0a644894c4f989e25ea677c2af129d157e2af8b8e99db03bc0ad813298a709c40278461171213a46294cb999720d9c1b187ca99d70a7c3db4b7187fa2dc266ec29f19b9241e14f8297120d181e0748606980303bc6008bba99d30ffc1fe896492bb0ffc1fe895c99cf13140b94ba7809e2e9a672c04f17c1338e1f18438943702fc50d840e99c32e0413f4cdf834e27524e2c04f174e271266ec2971211336e006801104893366150829f0fe910a6245855b0851335e15288e299ab0a844624c81855a320221bc37b086d334e1398c548ab30f542ac4c8d855a10ea45ecc8d11792de65bc8b86917b22f41508297117522f645e829b1209) (ReplayFast.packedGroup 6 0xa6c55744818672362a23ac1a30289119e153870c88cb0a8c240445b859e04d2225c2f91af510d62028b10867b0fa419e4431803a296a1d1c3c50ab10e760d0814487270f1c2a643878782154a128c3c504a10e161538c7c86ab0d9c600433d87a2243219dc16d19490cce1538c7e86430a2c163431f80a60bea18dc2a104de0e8a184c275188a2e6a16ac9df18410af61e1851884ff0a740398ce084a70de46c3423187822fba117c3cb180908a64038d2684470a946b3421f93160df44c8421981ce03a440f421385f20bf4092420d920609cc328410180420402105c2a3197907fe64389ec83fb0f144ca41f3878227920e7c0ed078e118c20784d9095a274c18541cd85d20e5c5e7835c835f2efc4ad419b853e0f1c629419584d230820c4c1ad085905e611a83d516b1058e036852c82c3059c50e415f86660f4c508415d972e156c4f484f304fe066a0a8c461073a0c220a7c30100f105260768167142104fe1ce8b60826b24cc5f28956825304a4026804f0d6104a6377804b1011047e38d804b1055046646d836912bd03664ab8b4312d103361da83bd031502de153805117f2094a012c36d004a0aa409a408982620d0c0b84079840214d203bc95912162452032c379043100f61dd83b3031100a6566808714a100660d181c88003087c109827b00ee11d4239815d08b607f4000802880130dc42a4400781a20af2002c01303c203da001c03d00f2292c5248009133a266451c8005146a0ca4001810d146628ec06881790579000e00180191459000e0028a35148628fc10e803d0632006c5188009014a000c11884df09ba13440f98007039e13f452080d918d5000e01e80791496290c51c8319147e2924518899b059e0b545238003029614ac51e4003814a087400d8003099a13f400381f28007029410e849b09ba14540b1815f045e0cf405f836d1a76000c0fa4005947e2924521821d147200f418c8a3102a20524002403d947e2924518803d146a0c7c0a88a391486052410e8005803229bc002403d946203743ea831b146e28cc0108a3f0036292451c8a43028e04a4086821d089100ae10e80c7090e08c200cc065001328fc08f8009145a00ac017801900f2292c01e87b9014a28c203cc0791485006651f8009003228b203cca3f1492022451c403d801a00840118a37039a2902019c4350599006612e8a448013002405b8a3c80130c84239813f007628bc056820d146a007c01f803d005600344ce899900320c6451f8a4902a201e451b812500660cfc1ab8a47148208a413d800880f302b4015802f001e03340ca81af029e01e4111848904ee2904511820b067e04620a8c10b147100ce092835506ae0efc14a838680330c84239813f007628bc056820d146a00fc01e802f001e00340a8801914820584092820b146e09dc19d4019827e0e1451f803b145e007c01580ad041a28d400c803d007e0544233815d0642112c00681cf006604941c98a37084a2a3a019c019133a266419f81ff04ee0e1c1df835500650e1e21882cc870b04fc01d8a2f003e00ac056820d146a0064007803d007e0544233815d064211cc017800d148e0e14520827b137e065451b8125067e07fc0e78a3e870b28bc613816180320cfc1ab8033806628da0a8c16102a2291a0b0c99d133228fc0b0822314810c8601d8a2f015a083451a8019003e00ac4d28a43043a28fa0e6c357024905861c6839106a610c41df4151843e290a09fca4b027e28fc1068a35064200ec517801f005602b428d8161147104fe1158a3e805707345258a3f02a21194015802f133a26640b7838506320e24235803f048628b41668a47027e11bc26b8386870b11940068106839b055c51e81cd08c9018e0318b7303e10546232800d024a28dc0a8838488d70c9c69f4465946a052451c443388660d541df406180d601821fac46f09ae07d21c3c25f03e9036606c8a37028e28e21c2c1cd14790cee0ca80788637029451680a7030e28f215ec1d5002508360c08a3a839b05ec51d40098032119c232815d001207fa0d7c021183905860858a48823f087452140ff96a61e1205bc17d147502260a6821d0036127c0448d4d021628ec51a817b146228f405380b713e2073400381cf08ce0fd452084bf041a151c19f8206816f127c0448d4d147628c40858a3502f628f4053814d02c2049c10e801b09aa134425d8ba30a8e008419f811f146d0226044810b147628d40bd8a31037a28f2044c49f0636053410e801b132e266c0af808903e6135426884b10976137c19d833d0a8e0e1c1c2822f04620a845e883f30ab613044e08ba3035e0af45cb4089829a127c0af831b043a006c003808903ea135426884b10976137c5d1833d070e0e141178231035e0af415085168113001c0a6849f02be0c6c10e801b132e022426f8525174608bc1188387070a0a8415d83d9035e1462044c009000e053424f815f024e0c6c10e801b132e266c235850301fe0cec19e8a3506060dac0448a33025228dc08f833f0a8e12fc265846709ba08bc11882a1016e0aec1348a08893f053410e849f0936128426884cb097a27c42a3822f039a073c19f820d040e29026c7c4b31ab1339e66584c5198d1eb61b583690f5919261398275121d0b4656f82d115c5183e30186488beb17d4307868d009e1a1a307c04b009a)))) (q (q (ReplayFast.packedGroup 6 0x2eb20c1c2af05a906061628cb3113e0a4a0b1c0b90096302a0a1c37916ed05060888bd881fb2a641cc8ca081eb0de4632405b854a016c1cb83990a1e30a206ec3711b11031e1b8854c818b0de40a140c38a8a0a4a060c0051ad6004a05ac2c513ed02ce1b984228163041468240ad846a07f2055c4470346072a051c04f08d902661b9835c811b0ffc0f940878462198a036c277040901ae1bb8d8680d30ffc6a4406384d20b52030c1a506f2051202ec43f19c5016e1b4831a808b0da40f9403381b60d7a018c25102e60e841d389ca805f010c04d402d8f8e1cd2015c01d00462982014c28703b1009e13289288037056c3eb4017804200740118a78802b02ac3774007880e0efc002c2430482004a000c72901a21f541f3800500d6001c03180170faa0f9c39480d1000a01ac003802f03aa009c043801501ea062c1898c2d00c2240c420803315ae2b345758a5115de00a40518000802b1f540438027002e0f9c39480d1000a01ac003802d133600544b8846b04860b34163842f05cd00560bd801b15f22a4c56c8af115ee2bcc529825b002a023422c401b85c205ec017872912e211ac0218243015a006c018802b153e2b4c52c8afd00022c02018ca4f15d22b945658031152100ae16b81bd008a2a5c57d806d005501160de814b091a138c270820f090a06cc06280c7151a23e200dcad515b62b8456e8ae31592052c00d82d104b20892016c0d103d603da00bc7d501a200b43ea80d1000a0f9c0358069004e016c3948007005e0cac1df8841047e010c1218017031600cc04c805d0089026602d80a51af202cc585404580660c6404c8a9f008a297a04cc09905c21c2c17083f701321be43828915055e2cda00bc0d1000a1f541f3872900d6001c00b806906560efc021824301ea0c543ea817b142602641f380d101620494060404581fa0112058c389059a0b84587870a80d70edc198832a80d31f541f3872901a2001c031c037005b0bc407b401781a200143ea83e70e52069c0168007002e00dc17880f4802f034439487d507ce00140d3802d03aa030c06e8007005e02c418c8027016a05041dc804304860cac04c812507120b3400b8a5f00c617fc03380691631018e0018a9b1572000455e401781622d8c09380630006007400b406381fa28340318a8503ee2a22031c45716122c740008b20802f02c400b8045158a2db455a4045808a0974035806282831ca41098d1c80c7018c55540fd80d2011206ecbf3024902d63ea8027018602c406e805d8436087455c8a83168a2c540468163016a0172061c1a70faa0f9c068800500b6062c07a831501830ec40a0841b03421332002c16f000902ae53282a91189022e36886e10da629941d1406181fa265a022c3f5142900ee132826f0ed500c60428000804f00ec04c8061010e009c01880ad008a01740338a631366120c06085fb01162cfc0de8b3081170ca412e81bd165d01165838b1f162e29c404580691ae500c601d8061010e009c018809907ce1ca40bd8183075a0fdc0038045077208fc195884101862c1c58f8b17163602ac4ac40c3814a017403389b30906298c59a8601169e030a013c0d115a22bfc5738a5715be028c0368027037a2bd40bd8aec810f0f9c39480d1030e06140168007007e2652030c099153a2ab4001808700c22a540c08ab680c32aec6ba8ac0807700ec1938a9515822aec12e87d506322ab4030846f09ae07c40fa8abf0456210456143278e52034419380f7062607845eb804313a234743ea432995ea097459d43278e52034419481a70faa00b44b88327132e03da194c03b133221041948af516762cfc59e8031014a2562194c0d1020e0c9c194872903060cc41df8043000d0d164558d03116500ee068803b0009009e0428015068a009a4cdc841133303444b881069083074c0688c6b0e520cc4626884103d203d24cbc1e117ae010c68e43f584ba0fd24cac9f301ed25c661680f492b30974031467f854219fa49ac26d179924ce1fd8401110924565a98979129a098c493490d86e60c0408d835c815b02b405580a501622c0a056c90d014602b456c490d959e2b22485cc4f12e913f627e86df0546238a481c013020e090c4f94841820e2fc4121846a81bb03741f38bf30d5d202e49a8970900f2efc1f5479781d203b43cb47b9825217fc028861e857b0aa415e421f843e264a3d4c021003a29da12dc25904b62bc2386c36b06d21ea2328c0ed181a0cd4655460f81c2117a301c1a50e3516361f282c51861002610080088197032c080455b87862dc22accb951361017e1e0805e8aa70e6c5fd454d871215220aec1ad02b9151e1e9833707d914ae0d6852a8a6b248c1b288c485b713fc26180bf05b62e4a296c10d13f10b6e64682da8a57070440389c68a4b0d943fe451b8c06183c378804b1015145e43e836510890b0e422836910e909ee09a8c1e82bb01cc14e815c844b007c13d8225058514565fc84d28a07210415186b4823f047c33544fd85420aa438544df854e01445ad44dd92520a7c4bd44d581722aa2268c16f17ad13365cf8192816f18ac30f85ff016e191a114c22912b5132e42a86c100a21fa225fc66106c6199a1acc359077d12f632e8633017a17fa25dc0e1063912c65f4828e89430214693449f835a163224dc3d9191112261b38be2890f) (ReplayFast.packedGroup 6 0x125634082a90ea5123634283370e251216154870e88df203c136861e88db1dec134877088af32dc4ba444b99f225ba217c42f0dde0a8c489442f853e0a9c3854421903a09bc40440fd81fa231415486ee8763319c1d8441b922e09bc49e4027804e21821dbc8a7053e225218bc317076e1baa1d9c64908350e4e66c8803054a1fea1c3c8e9054a247a1a2c3450de20a943714345854e0aa4463432b8d8a0a9c15286c2865319fc3a882a30ced0c5e15382a50db10bde42c826d0c4908be23782a708ad03461d980d083ef0eb44e141f186f22e720e3c1c70dbe0a6c38241c785520a7446d41af8dfe0a6c36c418b853a235a083c40107fa21f207ec2a7054a1b7a079c1af002903461dc82c5096202d2051c1a5045d00560518be5002900f62658174802b062c0fb803d1a72028c5a9801501c2100c6c180d1104e1f9c0f484d1056614944f98233038d03460518d8301a207dc178803d1a72028c1f283cb03d2134400388bc81a307dc01e8d3901462d4c00a80e1080603440f484d10a6a27cc1198ccc81a32d4c00a80e1072500f60518b53002a03841f2840303ee0f2c07980d5046600f4589842f1696092c066c767066e248201ec01501e603440fb80a301c2112c0f487d307822d4c01e87e70566122c29c8c21101d02de0d081c8807f1494413403d96a60acc1c94015802a2c4c01e81f7014630cc0f481a7036e12345f2848508da0d141c98387099206fc08687670f060ff464983a30edd00f600a81f71866028c1f2803d083207c201ec01503ee0fa418b82f7007e064c083803c807f07dc00a80a318660f9422081f0802b07dc61980a307ca100c1e583e905e2305c6be836108420dd40f08d1d189a00fc0d381b706522f5c0028037008633a404d80b70906343c308862f002a056c5b5403f83ee0f2c17880a30806078468e8c4d182e10646be8c3307ca0fa421d832b048a00fc066819305c20b1a05bc0b719d212544048c9701f9125624a801517ea32841ea86e4892b299407e432b87ca0cac003448d8e960cdc4564485890a0cdc6b2448593120d94475430583ca0c1222ac2a108aa126a229c44716cd0b4633383670c290ace1598cd512250ace14f8cd68147028c0d7c1eb03ed028e1598337035e24844c683d1066e209433280a310f506be15981f705a20d84209836f06ea0ddc0d78809105a20a43fe8c5707a2114a0d7c4850c8e24a448087b704da039c0d7448583ee343c17883cb03c2123468e804f0466093c27684eb095a15044d8895b11050b460fb848503ee305c17880e103d20b443238929120209b40d7c1af10a90b466858d0f091a013c168448d8c9e19b4111863e890b2024416880f03d2088c3fe42d1993a0c5a159c2b309060cf424280e10ece1cdc0fb81e9170e14e425284e702e20e9c50f82d0890b07dc61981e90f06358c168c48305a100e601c805689071d9c132877088df1d3c154867888af0a9433b42d18e6e1d5c3c38767054a32120c5c46d05a21dec39b86090ece062c3b8442f871e0cdc490829f12e50b4619b8665104a24841688972871f1dec14f876685670f9c0fb8457185a30cc1c7403b80760aca0e3c393153220220e2c1c5038d0c161788304868b0d14217829f05420cdc3a7434588de0d14152833711c111b6241846d04d211ba241c26f04ca24dc19b876a88df244419b876088db23f419b875c88d7100442b4459909209a4426445780022fda18ac3151b2223ea229c2a5194110e60d68c6c885f0a7c15088c08837196c137864287ef077c48243f586d2356a1dbc2a9117d0976200825c8763202c4a943ad847636121a2c29f054a1d42198c29b0dcd0cae17e8329820a048406f431f879a101c11d83be860b0f345a68d1c85671d74134876084b70ee418f8256841f0f4414b82b316f10836013820c83ef096c1f4820f13de0ce43b8860916aa14e4252853704da0b54182876703ee1d1a0aec2bf02b90c1e15f8c1085ab2f9468541f7878211b40fb82d4860b08d40278c210a72139c12742d588be0c146aa420f87d2083c39c4183852e060a107c25b06720fa4107831b0ef61dc430482a307aa27bc0258bf5060e31ba107c25b06720fa43bd86850ee2182416a83290ece27bc19c820f0f0e1d1c1fd8269067206bc183832a841f100c2208557041e0e241b0878307fa0cae69d81e70ead0b5612d83390ef6182413483e9068a2d5405f854109f627243bb832b05aa1d9a195c25b06721dec304832987d209a416889ee864f10045e8431b99921a5449c431584da09943214313854e267a16bc45f098a27e212dc25b17ca250412d82d705c3111c17342d78efa19845aa8543099209b4455898710ea207c29681ae84b725bc40f877d04b625041ea8269032a21d429c816708da12940238cc717fa1f2a16ac3cd080e08ec19d81e703be004c68e82f91a410b4614f8c54859b0fec1fe898284b725bc3878875103e059c4a083d504b509761fe887284b72f243304259829a1122128c20306b509060d2809c814709cc051422b855a01c46154225888e006210ec1110399086e1b58a1a8427012c2ac420f879a2d9a0c1c269030507de11987b083eb13c414141f1871a10e20ecc167183d072e0db8018837b011c5fe40c78402031a0d9c495104d03160d280c48317279c2298194830f0f540f94185976e)) (q (ReplayFast.packedGroup 6 0xbfa18bc2a50e110b9e1988039062e1cbc173879186d21b94439472f91be08c43d687a704ea0f441618d450e1d0b9e11882e706511a8e37483690f221b7c1f588c48c6b1d5c24080ed1832210a18bc33105fe00e418b83cd113230bc31a86a317da1d5a351cbed04620aa4342463591ce0f3444c84850c690c5e1988039062e1a8c0948d808e130da45ef431780720c5c1e883fb03e61e9c669891c8dcb120442246a390e6184a31ac3d107f630bc0f9461397da08bc1184331866220b22a8c3cd11310e4e61f81f2866300e41f489ef06620e4c5dc882688eb1c2429c439385fe0cc41c9841386e611d21c9c3930ffa3264372439387260f3444c88270d46271a1c9c4c50dca1ff2198c039103d0bfe01c83310726104c17f80f3139e2fb4397441b827e21340f94413905a0e4e198803907261c340798cb50e56271c29c83ad8a1235721c9c3310e6e1e4c07989c70a7214245e943318072261c01c87cb103e00e407989c70a7212943be83059a2e21d217acc0f09890b9e1188bed193108960d18a0e807307ac01c41e18796101c11d833b060900e601c80f311fe0fa40c98b388393039c592417f83ca313431282f5063d05ee42287fd09421b7a097c40107fa214a082c0c30661037e11a8254807701641fe861d135500a6014835a807304bc01d8c170826078417881a30796347401c80a0815704140c7403b83d600ec1bb8475025d00ee0e481b7186603cc19e803b18661f4c0db8d330242069c09780f307960fa422380ab05ce352c0bd817702fe0ab460d85510c6a189406f41c9825e068c1128441039108960978225186603cc19e803b875a34cc3e9841b08b2184c01d839310d90eb669987d3056615421cec2c7154d04be0f588ff03d604bc1bb839c825f03cc02c8b33165a2b1c545812f0be9074e0fb89c303a60eb23b7c0571a791b16362892887270e4c0738c9e839711040e544d789ae1dbc1328638816f111c0db80b68e7708c439d48c7854208c2460c77b05421d5a034c8bf103201a43fe48bf8f260db43fe43eb80a22f745da83ea917b329c41348b986ee0f2c5bb4675855219d2456c447141d1aee1358cbe8a071aec2814895912a1e6a393cceb0f911c86393829f0e41006e00d87849093100442a40df85ea037c00347298e521e0a3f0c75d0fc22124137891c914f0e246b0401b803622ca44fc8c506da1eda44ac36d108921ce439877c911b100c6a7462391d60da44bf4531822207e429843e3847603441f142f78c460bda43ec369118921ee1b48844830702f40c1462384ea09a4311487386d21d5a436cb5319412186395836d0ead1f3e1ff84010f3104de10081368dab1f3c3eb44f189e21b523f0c7e112dd149e1e1852690b32ec41af47cf86da23c23d6c96f06d2238a17fc7ad0f9d094617f8251002521361cb820290931f841b58bba908321d41b5879a88b31164132826f10b120c642282a510a920a614f886c902721c414f8854901733746784803845a11223fcc369081d1f3e474836d0f9d1f8e1e18d928f5f23fc3d7475d8eba1f5a3f0c36b0f911f1e14c82a70de51ee63dc898488530fec21447b986d223c23d3c63f06d21982294c4050a511e9615188d484070f0c638400f801e080a3c8c8e304de23123bccbab12c1080e1018c9a8edf09cc26b476b880221da386c70d0f960db447347518ea218523aec36b13091d4e136827511951d461b58660827704ec0a283731a9d1cd61b8835c8e530d8c3be435d87220d7206cc729127225ec15f80d88e532d0c67780d88da7232414e86d28dfb0a8414d82a90df91a9e34682a90f491a464a1826d0cc5156635382a90ab10b1616282a905361a42162c68b053a1e9a0c0c18105520a6c35c4181907e0a7435a40c3858a030c1038181001e01f205ac3e501691c2628489bc8e071c3c039895e8de308ec33c81d305291b5e14e829b0dad0bee4fa82fb1a391bb61e88812894334d425089b08dcb0da411846e187da054629c853b0a12054236cc36713c10cc6206833089c30bc427044ed89da241c14c89528dab254c14e87088d8b0a9447946a98f160a7c3c846a38d4614e2353c6a105361a9a351c3c10d62329c3fe46958fc20a7c3f143e3880e0f8c340c041077d19fe1fe83c118e519e611d8d1e8cef02e4317465b82b61eea324c36705462782094c7b90252191a321cc99091518de1b2863e8c3708d441845f78c3617da266c4cd0da918be36580bf0e150bf61e38ca684ab0f1c6aa405b84de016a09fc395027d00e612a803881630bf40584625801e3482015c01f0055142e14f895482a30f0c0a8433987f6142a0a4c339029110ce2018432827f102409f40db93b2036a308c401178118061b78d148bf70dac67645f78bee1aa22acc29d0ff10eb610383ac80830ef40208cb28a8b1b3c154888c8a5b00745e3452592ee0a7c492450f8dca0a7447b44f1852e0a8c37f42e785ce2452276c907121d00de01b870305361b7201bc29d05522362017c037005d138e14f877889c30f8c00344d78c6e09b445c427f92720a8446741af84720afc13f4107820e122a0c5c1af0552062a19bc947066e1dc2198ca6506620aa414e88ba899b0a5c36b44c5898a1a8c15286a0898b0a9c15487f4896312c437682a50db912c615382a911850cc62058a650662022a126c0510499) (q (ReplayFast.packedGroup 6 0x1034007808b01e600e416187ad0b9a233c05e83d5032a09a40318c470a72201c43182ad05760adc23c80ed035230ac296807108c9030e01c808c806f003c01b822e816b351c3d340378116003c0798019007200dc6178231138e150c264853913d212941e880c3053a02d40a384a103a620fa061ca0b0db900de079800f01860cfc07980190d42273c01b40c3938e150c264853913d2129400c817b016b1fbc4178c3b009618b2045c08b0dd203cc109808b01e600e4351808c81170fa405a80e5011604141a2408b81ca02d400780f307d205ac0db86e30dba030c1fe8363011506de0db8bed00be01443a741b786c6230c18988cc82d71fd441383fd06c60962072c0b5001e03cc072840d0c261312072c9c70a72139c252823106c6209c46181810db902d600780f300320394262832b139e06dc1b9816b068a02d414e82a705be22ea05ac40d0da2299405a838916f61b6a0b5c9c70a86132429c89e9094a05ac15384a1107905ae4e3853716ae0f4420583c10d6a1b440b38c3b02d609241d440e5801e0394117425987461fda117cbe511e5039619f80e48303014451240e581e6271c2a184c90a7227a4252823106d6003c00c803702f603920a3c7df0c2e02e429540e5910e1fbc62d882e806f271c2a184c90a72129436186b50d4227e45bf8481093a117a007c00f01ca051c24a829b006e074c37e403781e6030c22d8a0b006d05660258934828f0394007849505520a6c15286e901861b9a08ac39907ca0f04167843f018604d40fd8c8116c903960a3800f06d203cc00c811502b212544e78cb1055203940c0822f0df6282a117c0f30e3216145bf81ad0a561bdc60d851301520b040a981008303074c0c041598032003c0798159055215145dc86c882b334cc1b480f3046222840f9411586d203cc0ac8bed092a273c15482a509620d1435b85790af60f445bf81ad0a56045460d851308a202a4401415986d20cac118883b0d9e226c45889bd17862e620a3c00f01e6209c0a381591932030c2ac415981e6156a0a3c36909a2155c17381d30ab1003e1b4815917da003c24a82a9053608bc19483e5080a19f4020c3cd0081045e1e681810a06010611d80d10d01003e0ac80f306d2133465880e517da0104093833f092a0aa414d82a5022e051c5bd800f0e0e1c045bf81ad0222144c1bd8d8c801f0da45f6814716f60f34154840501e608ec0078257008e30ec38a821d85f234720b5cb7f035a08720a3c2a90ce5045e1a286b70af215ec1e88b7f035a14ac2288147022e306c2898a23045a02a45d741598082049c266833f01e60964162836909a2155c17382a90ab215cc2b886b30476271c0d6852b0a72150c60d851313d21324156822d015227e4148815900e22ebc69589bb144605ac08b42e7880208c41c942598082133412c82c5892a326416f855884b3049c1b480f309a20b1415485730ae21acc4e381ad0a56150c60d8513099208b4054825913f10b161b480f30e7501061b480f3058a2fb41f183e505ea0b9c64c855901a2010418f42e786d22fb417342f586d20bd410943e386d22fb431186b30f2e0aa420d42c586d203cc01c8737139e32c431a8663079a2dec20982a105520b1434983e30d59198e07989cf06d206dc109463581e60da44e786350802198c154866e8cc7273c11887bf03e518d63448d690f3d188e1b48d690d61155e1b484c50425134634e8d690fd9133600c84cd06d203cc5f6869f0fba0aa420081f307aa1fc2266c01901e619d4209449586d203cc109441386d2084a1d6c1110331084e1e086e1072e0e54536408d811a207a0fac7110cc61a441098876836f1a9c15282a70d15017e02f83950742307a0c2c04f0309003e11d800e82bf1bf426640dd85f2037205bc2970dad00ce202803281370a740fa407f82da134200cc09b088206dc0798019007202dc439807f06520bfc0f983d50ee102de04d855700720eb405b8bed013601fc55382ad103a1ac4184861e816f30bc04682c3071203b40b3815f0c4501fe04d80b700fd0eb604d807f007202dc46f83ad08260e5422589e0882707cc2008874875b1eb455382ad0e1e0c243d342ff88021d1a046c3690ff901fe01c807f011a1c3417f8bed0663273c39542ff99321cdc38682e6811b026c0db807f00721634386808d05fe273c16287230f9e061a17fc09b00fe06dc2c6808d00721c345f6408d80721c342ac841b05fe1cc41ea808c85ff03a43c942e78f2603a420d408d8ab20234399407f807201fc3be80390e1a237c40f88750c22039c3e5407f80721c3403f8743092a10040f983d50ed901fe01c809b103e06dc2c6807f10ea1f2c38180e7161901761c4805c841f1af4427885b04ca0faa04dc0f3041e026c198821117da1e1a108c36911e5083e04d8039130d026e198803901361e4410788c70dca1d5a107c33101360eb443884810ef5026e01c88e70c6a0a841738413138e14e427984a506620bfc0d0803910ea26c411880470f4e09d4397895f041e084404d807113451cbe02389c28c6b0eb401c896e875b0b9c4e38539094a0cc417f803908260f3444c8c2f0c6a21d41d687468c6b26c40238d3c8827271c29c850907f60cc43978413109a0c5c31a484d8ece12040768c1910a51cbe01c8413185e1c264738231054a2472209c2e70826) (ReplayFast.packedGroup 6 0x58640f8069103208ec0f380f302c21fcc1f8853913d205ec41680d1196616341f28071034e0c7c6b887e882f703cc034881903ce1ff45ed83a50fd2127c1158d2a82c303cc40f81e7011a0f3400c80f901c222640d9406983ce1ff41ff829b17ca20b41e88069011a3282034cbe5105a256c034816103ce0f443fe829b07fe0d74079803f03e501a65f2882d12b614ec29c827703ce1ff41e086b102f601a42a888bc82f71ac45f2882d0fe6187c05c82290fd1058629b8b570fe6203c18387e8826702e430f409f834a027c06240ff835a0e8a00dc0f900361f2c40f81930265006e0b0801b01d203fc3c9817b061a14e20bdc3ed07aa1eea07fc01b02c205ec07480f9030e1fcc14880fe830f006c0b089ce82f70cc439b416181e6006a099c39903921df200dc01b01f214b407fc193164903d66a8819481bb33144ba406f88e201ba063c9af135a108a03cc1e7035101de0708c32805b01e44058813071e063406380dd00ee056c1598127071200b426e82d70575037603b8525035a349441340c781ba0aea03cc07901e6126416640798576031c40980f5071e0bcc159842f00ee10340738d1709520d044058079022204cc0ad82b681eb0e3c07a80dd885e01dc1a182b6818f031c15d854f01fe01da063c2bb00ee103416280ef018e05840bd40c7902601dc077845f09520d040b38355056610bc07a80c701ba061c16181110bf50b16159842f00ee0edc27684e3018e0b141c98343072d063621782b6805b01dc093818d005a0a7c20d442f885e202c5d0807b0edd138e4b5829f12310e5e2718762872725b414f891a82f7214414f886e81ff03bc20689ed0a2212b422f881281eb248c14f897480ef03d407f8077085e0acc393853102f613b207fc0ff0e4e0acc1c98379072d0e4e159872700cb080403242c59052213a07ac727056603fc07a880a81ff03fc159409f813e044463040ff8726157c16280fe8abf03fc2af872682f710340bd431187e22d7c188455f8ac20a7c206880917da0e3a07fc39301fe25e20bdc17b17da0b0a07fc7270ac2103407f869517da1d0207fc3930e4e1584217855f081a20745f680ff0ae10c4620683108ae306f45e64561885e14c42a7455f81e60b322adc00513d6004a2acc0f318350e4e1c987268aaf01ec1218d6c872710bc1598393085e069415b88130aae0a7c4bd84bb1039155e0d28809097624a22a7c91d053e25ba25ec0f9164d114e22984bc8a6306940f68d368a5f2e642518b81095e113c298854e82832ff402389b1094612bc0a0852e897702740308071097500c61e2803086bb0f2c1ae4555852e124427a8cf48a8b0f1c51042c984ee0b22296c72d0a5a208465187948a5b1dfc41087cc8a571554233451d83460f2c20184410821144e2078c8f03e513465c589b0899b02fc68944c1853e013c13882db0943129427384a080d7100c21e806a83132ffc0c44181854e06021a4c367069112c60708018894305cc1d38c948687056c1a1449d8a7212560708bbc891303cc65a448581e608c21a1c0e709120d0c68b4399873222aa055c3bd076a02aa0afc15f0cc111ae1b28b5c88cb1d343a481ad0f11114e31780bb0cee22a220dc7b3191620120d9ccb103650ec620d83b11285114607983d103e507361d283ad039910b61e38c2288370ec43bc440b881618340ad86148817056c31943f984d61dc21fac65b11390f8e0ed8204874703cc28943998efa056c3e543978342162a07ac40701e90e4e1e48403087a2da2126c2a704990e26100860086bb10141b78452850f0a1c163434585e60d72195c3d70abd0ca611d8407079a330a189c7111046014448f42f587860fd2173c56108590b364bc82c5853e249a161c2c30ec20a643ba42c3852e1d7a160c5cf17221aea15dccf310390ade454829f112d0a460ad8792831b0c0c016829f19fe1c8407686a881d303a438f872a81d303a4077873682df1f540c6416d877a05b40b7825707ee015212cc3fb18e9057e0af860501da182a124c1db041108be4bc82a111e1087620083fd0c51084e1fd846a841f0fec28e40b78dfa02da0afc0ef0c0d02de0af80b70f49061e451818683ef312c41341f5880a0872059c405016506de25289e9022906a60d2898f17f9061e4488297112503065e280c0830731a4040417b902a20220b5c01101ed051e15c880e822b26c462e8d58820b03e400c40c3840207da05ac69d02261a1a043c71712ea0ccc491405f81da1a0a020c041052e0a74385404192ae0a8c382400f8072003c4738039001e010446f80f3016a207c387805f00c7012c3304041801e00e42428063008203cc05a8187010d0106007803908020fe4166804112b9021e07980b50462003c01c83c1128624fc1fe83f303e613041cb811480c700e400784850072003c20280f3016a030c08283d503e60ffc20087e500be012c043895f00830f94079800f00720104031410581e6203402f804b0c95030e07986f507aa07cc20086bc816b00e400780f301861c3c08283d507da14e425280b510e904160078039128103964a183d503e9022e29c8543094a27a426484a080c7083c3f2403787f61daa007c00f006e018c079808b17da0ca4109408b8fbe32643fd8401170a1fda031c00f006e030c36f800f003200e444580630f5a04640c188ce80c7))))) (q (q (q (ReplayFast.packedGroup 6 0x270c07e86f1006a011c11d83cd038e101c07989bd189a0bec28884d9095a14fc0e9861913620bda0e9c2df1291071e07e84570c8a0b7c0f581d3038e19a4136894a83a724fc136865e838f270c378803503d6077c023823b079a101c07989c7189a0bec29c8509094a209c4d88c2f182a21e207ec0fd03ce0fa448a82df041a0e4c1fe806904e503f60f3864480d323fc13a81c705be03cc4e1804700d203f41f68539094a074c0f581d904da187c4d8862a83b3216c61d880c83a707ac34840fd87a20cf40f0869080d3071c4e1804704ea0b7c20680f316f6074c07e8069187a1bb207ec0fd038e08ec203894504b608aa0e9c26d07aa187c0ec862a838f071c1cb81d3053609d41cc826d119a01a41e88be511a50e66079863d0c720f5450541c783ce071a1cbc1c703ce071c0f581d30536239a0e9c1d304ea116c0348389925e09b432b41d3838e07ac496826d0ca9071e320829b053223141c9864504ea03cc0e3829908b6282a0e3c90107aa01a207ec1c701fa074c13683d5071201a42fe4389853a09b432c41d381fa074c14e893083a7071c3528c0f0cf5071e07e81c703a60e2437986f5053607b4369438983a60aa414e88c903da24b20e9c7c70a1d071e07e826503a60a74484829d038e07b44af41d38dde071c0f6870e81fb074c1c480fd072707a418a4389881a120c5f6802484eb00b407982750712270c023881d08ae07ac61e844a871300b413a838904da24ac14d81e70ea50e2601686530536079c31d435d936221c213ac275054209a40f3863886ab056c3e44343895a274a183c45f10e10bfe6ac8085136106ee1e484430a52270c11d81bb01850b760d280b284570f341f3822a83a7079c0e942c58586187a09ec3c70c22103c07084b91a5e04f2161c0ed012909ce1b18450842b0da415081ce82bf057c22f4095811e06440e4408f80d60b12039c06b0d0a09cc3bd807301761822039c7370712011c1618389008e09cc3bd84ab09d601cc1a1876680e712b42a18095060e12b4255873700d61a14139877b05460f1c007878500e621cc17f840e80e707242228389008e01ac34282730ef60a8c23e808f03420ddc6bb8072812b0e24023806b0d0a09cc3bd82a3095611f40478071012a12b42a184fb060e1d5c1aa821505ba0ab461580738eee01cc3a3435581c21cdc035868504e61dec15186110e8d0c1e1e681c903421cdc035868504e61dec1518389008e050c3c383fb060e07b439489d704c21e120e4c1c900d71d1c139835511820e2402387370802059c1cb874b13622e24251887310c2358c257878300d61e1c1d688dc80d70d743c2835504e623041c480470e6e059c200877b17122184439806b07250e5e1ae81910f090e4e3b38d5f0ee107263a586090d0a072439b438f817e06221c4c355061a07ac439877d13861ddc13988c10e8e1cdc30880e907122ff4342438986aa0c340f5887304e623043a384010e6e0f1c3bd83f3170211743b8435d86aa1d1c1ae827311821cdc079840113c20fc44398539092a00e21aec27308d90d560f3830d84e600b418687668687173c3b842c5858a18221a0c3cd16e90cc614c853c863f0094415417984ca05e2188c3cb09c106be1ff81ae859b0fec22a42738c121cdc029868505c21d2c0e4c04b0599014e188860900a61d9c0e480f304e61dc411a8c248393013c39b405399f61e141e6831f0eee101c11d81e7138607ac43980530efa2dec0e48780863f1dc45f28787057e0b843a58be50f0e1824136849f0e8d0c363048771061a1cda188ccfb0f090c365d38746860f2e240b38746859b1a1405c82cd0e8e2aa423d878705be1dda166c77b058a0f843a38685054602e41628aa913621e1c252843d07f20b6a162c6850f0a1cdc02580f3058a1dec13a8bcd0e8d0b163c282c50a72271c5f28786858b1cdc25282c393621d1a15dc04b054632b215bc0e1100d07360d681cc85670f04289429188be0384105426181e6271a127c073170626ea11bc4e7046d08ae0b683be8453102c3044185922600b40c24223932606b44594221976e093a107c1a10165082e0f68038839305b417d41bb812e35b20b7c3b5077a08fc0b741a980e614ba0c3c79d0fb606b43d1417b854e0faa056c3c70415029e1ec82b9046a098c1fd83c518ea02b410784910852146405384ef0442055c310826082c303cc1f640f583d200e2012c02502c203d441688090ffa088c40740f597ca203c0128421103a20240b087fd054a03d20b0c1e901a7203c012880904ca207c610853909ce354c3fe80f30c3e2f5435880790f261fa40748311064d009601281eb103d009640781e70ffa009440e8269184214e43f4840105e90346413806981e6282a012c46f03ce01a440c8161007203cc068882d02f607840128c2b055a15741bd81f71a4635840698013030e1fcc0c6c1ad0fd1061e2a88d28804b0f040f387fd00d220640b0803901a220b44ad8539037614dc5ab817b104a0e4401284db11123344413402587f603840fc828b08d6209c6b0811101a6030435887e9004a06b43c985510fe505ee068882d12b614e44f48069103205841d1855906f60ab4615807102f607dc6b08111033a1fa20bdc069103207840b040d181e601a440c823b03ce0344659858d07ca0fc403881a7063e1fa429c81651aad) (ReplayFast.packedGroup 6 0x342a380e106ee305c2f640938006010c13080970136024c2d7409b808617240018d7f18f217b2049c01f0042024c2cb40978006010c01140938b7a02460768c428103000c02180f301020f542ec408187da000a032c9e900060fa42dd8521063d010e2dd853913d214840128002804703cc02283f080070b542e4802300061682011c0230b5a00ce0738094804716b4011802b82b60252011c043003a0084098849316fa05d4025856c8007000c0118033010200ac2bf85810ae615f40488b488057020401982d5012600ac2ef85c5099e11dc257806480570b542e4802b010217c42f3829d003e008c26780bd08ee11f45c084c719be0a02049c01f004600742d585a7103a16a405e82390135024627b84b90a4215d2040c033000602040498091012e15fc14c857a812f0a7415385d0812716ac14e8572812300ac0408be7055a00cc00180910aea0a742db40918006007c0118521047e12dc02384f504ae08cc14280910afd020601580330006007c0118be7055a020427b82810afe16ac2db823f0123012c2b3408180060b5400f801d08fe12e409d80810a4215cc09980908103007c00e857501020242032c5210b6d00ae01580030b120b542e580330bca007c011801d0bba08e404d80b90add00ae0158043003e008c00e802100ca0a7404b80b30b6a26ec12784b7046611f4049804704ae1752059c065003e008c00e844f09ee11fc23385ac812f007c0118239053a0074010824f0136020605c862a80cb178c019c0330be6019416f88710be210f41ee808100ca0b5415185b50b62133c23c862b04d60b6a040c065000615d2032c0430066020403280971386011c09c409785be207411f82df103a012c2b440658102007c00e809705be20740328912812f00cc00f801d0bae025c25b847d08ce16ba04bc033051502060198081003e00842678477095e14840ce81a7006617c42d784cf08fe141c4ea82ad0b52350c135861e810309dc00182d5003e08f42bb85a70a4212dc23e82bb0ac900ce16a80330b910196295852080a70f0c3fc4033803e00840198043099e11dc25789bb0b75010e0018586806700cc2f8800305aa007c00e80430aee171c2d885a70a4212dc23e84670b82270c0dd80470b7e0aa404940438b7606b42d680030b0e058c2b640338bde0b540198043003e00842d289bb0b4d010e01985210b7500ce0118021096a13e44e0834d0bda16b42dd85eb003e00841bb8c1701c2310a015c2d50b91000e2f882d500a6000a00bc04f1225003600f80210b4616bc68d85968007000c00f8021001a17cc2e485bb0c620f642ed400d8006179c2f982b90bb5000e0068017000600ac641843106ae0482015c003002e003421883dd07920a1c06d4003802e0f7400683c9000604841ab8c830512036a001c017001a00ac190843d07ba100c1e4801d00422754641837b051a29d40be8177149a0efc17483530306283c04b800314d6019c2b1862b0ad6187c1a480948057005c19084030792007401089d519060d3c146818300f629d40bb82fb0719005e00683dd0792008c00e802114f200ac090801713aa11a41448351092e00ca00bc3dd003a008c0108a7900560f2406d8289150e29fc0be8a8314aa097c53e83f50b2100361e48023003a008400b806503b629e401580b313aa320c04089ff001a010c21981248167007401181db005606e45408017142e29540328a870166097c54141db83b610c400e80211342005c0d283c913fe2f6429183e10491076e1f08065002e2e3464183c90372076c4ff828d060e10141ac41db80ca320c00b801f003a299c5348a5d084e02cc2f482af0bc901961638017834a005c1bc806503c6027403d822b002504e611f85ae80cb00b400b8065002e17bc298802300420d2a00bc1a50792005c0168139087a085c50740b38b8617740d685b4802f069409c823b080e0f2400e802107ba10f4059888d0862005c19082070876076c0bb8a74851714842d7413b8b6214842d341398bce007c01085c90be616ec4dd81ad0bb612e4173405380a60f24221843505ee2da400e8021027210c400b87a902760a2c53d89b5149a097c2ed413b9976005a09cc44305c60d7401581a5086a0bdc62f813907920a241f0813a86bb10d417b83c908862da46b7430793f6020217bc01d0042165450189a080a716b418382f700a6007c011859d0b32148411f84b7008e13d44e1859f106626e41568be70b45014e2dd801f0042310c0738052860f16b42b6804f047e16ea17bc01f0042166c2d98c4301ce163a16ac1910be108fe2598520847b17142e582df0b8d004611f823b047a004400942d187d2006a13ac3e901e6273c18f425b86ba2072115cbb30289004600883730602046c102c20506bd083664f883e8177207430f85f701761a7a0ffc0e90f9507664f083a103b107ce183881c83c3333c66982d083b305c401241d38cca0cd433041c79a6e016207ec0e701da1f2a034c0ed066a07fa022c8ff03d60114330826d128101160e388ff03ce03f41c483ff00d203cc0e9826d07aa011431e41d3838e23fc0f3806901e6104c46641c786360d8c1fe806901e60b540f940fd83a60fa448a82df041a071c07e84d706ca01a424241d383d6074c22582df0d22270c02380f303b2271c13685390c3e2f2c31341d383be)) (q (ReplayFast.packedGroup 6 0x14dc29c80f5094a048c0708d7d05d21b0438980df0df1048e22f86c081f701140bd407d80fa010c06d8539094a30cc070803d004903d604d807c81bb10241fe813b104d021e01683e90782122c1b18087063d02ce20083a107fa1f9c113817281072f94079804300c901f606d8539094a2f9400f804300ea00940e480ed181a132c582407581e601961d9807c80b7207443887ad0a89010e06e805b008614c4091801f05e60dc45f280db0a86132429f848f0a7213cc25280f3010600b4212802501ea038442c81f308be05c40fc82010b7220dc3cd83a702d221a41988283056a0ac403a830d08e6056c68c8ccb00ca03ec059412381b614e425280250f6e041c42a40438086048c06d8539094a009442a81bd1361048e3db82751239010e1f4831f17ca016c02180e100c2048a021c0db0a7212940f980db0a721294079804302e1016e09b80db0a7212945f2805b01c207cc13784e7005a00940b883a70495016e09b8be5005a00e402d8131011a334c3d34131880204c202dc03910e22114079805b10e904de5f289131092036c29c84a507d20c7c42a845f01c200e446282f5123904c606d8539005a2d02097c25d0915041e68b809481bb2f9408380db0a7200b41f480dd063e036c29c84e701e607844f0839f025e325410e40dd805a108406e854508b1041e5f283e9122a2f940168137020e1024098410781b614e41e08106826f2f9406d8539094a03cc01685310072038401f81d88263036c29c80f307d20f04245831f097e01742b8885480330b7c00c412585be2faa064c0db0a721294079803901c20322091c01f05a1032602b80c8807f00fc22f851681bb03741378cce824314e440e8bbd10e1030e4a982371225007e5f2801e816b023422f887a8143003c07084a50782122c046845f10e9007e00f839c80fb1c3c012817b1239007e16f83e90882100c05081a101e6007c0f88143122a289a00fc0a10396007c220800f186a05ac03e81ef079a083c33c40a18396007c0828aa7055a0b7c07980db0a72129405080c3008a32e44e18125008e096c184867102ea06cc35540a185be03cc06d8539094a0fa40508841004a1f8409881ff08bd028601680db0a72139c07983c109160544200839f0766092c4274057917e117c44a403b80761afc1b386888077059c01d8cc706ce1a0a01dc04502421a3c346861b0d2d007e0ac83cb0882007c0d1851d044a0dbc31280570141007e0ac812901e605641f4801f00b226ac45c803b01ea038416f802d13c232bc45f403b82b2016407a80e105be00b41e583e90882100c0a18411003e04dc07981230076057c5598161016a32bc3c581790f1902d60798163104e192405a416381e632ba0b0c02d103a244c4388bdd100d057e079802d0bea1b6430e4159841608ec45c83cb07ca04ca06fc3db01bd0556252840108be190a09dc0f3019104e61ff8532826b2e241d381fc8267100c6614131881a0c9c48e817b0e1d049630f815f0c55048634c817b0f69046606d810f8a72129401ec45f0079040e06d853901e60f04245823110d5036e06d80f307e22f9418d40db81e6271c684816081930acc1ca83a11421000e0018620814f000c053400b8006002a059c0031349027e001844881370bc4197800101e9025e0278b048127345c434409188be21a2044c969003300644b38cfb087a0f7440c89570112257c0f58659121213040c888a4811310f4048844d12c602244344091812225941b18ce912ae242440c819b0cb102460c88d8312c6255c43480891212229421e83dd1032130432c408990320c0c3bb865103ce046200cc019011101e619989088033006455380f3055a01e44ab80910e0a0c2432c409190321104201851d12be19643bb8275181e334c3e18253121101e60798819003221a422d8659126209b40ac8777100e1c1407380790f85006643480910032255c04b8818812321a422d881901e624c432c801904da0ada044c40301122064434809308b610fc04d809f12be024440c409f8072038422f84ad0a86058204dc45b11b604641b680390f8603840f580a301e601fa049c8691032255c04981190072025e070845f095a150c0ca89308127236c4ab82a10c22038401c895f01232fb40e4408983d22064434808902ce03cc0f3890901221c14326857081230ccc028827a811303cc40c87c3139e257a040c07f03da020203fc3ed0a72129422f86b900fe212a040c0f307da14e4252845f0d72219c17e883e80ff01441998175026a29ca032c10f08be03240aa81b5032e040a02ec04f0941010e1d3850a80472e940ba4021866a31ea00fc2df12290076023809e801b011c216400380060fa418f80230006019429c800d02c20f4c2f680970086130c03f81bf034e017400f80f307e20e6c00e802101120384073820b0b2609bc2c7407f801a00ac021c043003f000c032853902c20f5400f80210b6a16442ec80910b51008e00180650a72008a021c00300ca14e40b083d504c2010c2ee809706de0f2c00180650a7205841e985ed079e1014453854d023601fc0f4831107c5010e00180650a72010c0b0402384c2008c0b0404387aa1672011c3d50bb90036001804304c2008c00685ae8047000c07980430b92008c6bf83ed07a617b2006c0930102000c0218261003e00842cb85bd1886) (q (ReplayFast.packedGroup 6 0x1fe013800f093a036a039c0e900e60dcc01280f3004e069406388cf11c60f5413482c3100d01ce079802701b614e428489bd11d9010e0798043067e027c01289c70902059c03f8c9e8087109401380c501e6271c29b8b570a7227a41fd8043004e09cc42281310049010e0798043019e01cc04fc027108901ce0748073080a0dcc04f80a901b614e425280270606030425880b48183036c29c83c1144102a605b802c813f100402180db0a72129400580270782027c108848b054a200422f80ed0eb5027e02180f3019e01cc0218027013e103414c8041111603a41b980db0a6e2d5c29c89e90a1203cc0138c1101fe0734156837b0616243407080c1001d027e20080db0a86132429b8b570a72129401380e9024e0c0c1e0888b1822349c4fc80ff091608b4054814d0b9a027c606808c80e710040218027021a0f44068807311d9034606d8539062e0342086c027001603cc021807311de033e15284128087009c462802710fa002c06d85390782084c245880917da1cf406d8539094a27a406780e90016084c17a891305c2225c013887d10122fb40d280430ed1033e013800f01c203cc09f80db0a72009c1e08369019e0432062c843104e23bc240875480e703cc23a80da804f03a4039802501b614e401381bd1609009e06d853901e603a403981e7004a27a4252801d004e0f44505862b01c203b4062813d0e7e0fbc02081dd0236155c0094027804a036c29c89e9094a03a4039801d0c56079c00584e701e6215c013804f0aa6134c505804110fe0774100813b0ab501ce0f38129004a036c29c8b0501da01cc074413d81da1d1209dc11b029d04de09c804081bb068c06e40e984ea036c29c84a501d21e6c22f802482670a3c02041319a6a304403882ad04f204b6615804082470f0424582311a610436262848a82131844070806082070de405b4101893223cc152866d129e2e9c44140fd8f2601443db401d88be26c4070801c80bf017c09940fb80be083a07ac05f05b903ae02f81f481bf017c45640dd80be14a206cc05f0389035602f8142800f017c00340cb80be3472063c05f082902f602f8b688173017c19d40b780be2dd2057c05f13e9024e02f81d48123017c06a408f80be0efa044c3c30435021e628850c810b017c22381a106f22da41208a2901ee0512020c085114a06440204085810a255c32c80bf011224c40c48868810b33ec02040819a4a025203cc1ad027901ae4e3853716ae14e44f48d3516fe304407f80af02a608b4080404180f2257c020806b12ce036c29c84a50a6200e40708091103101ae3e1896701b601ac29c84a50392024c40c407980f201ac0e480ed103101e640c896701b614e4252809080d701e44b3801f12d2010440c806b10d101e64af808112ce007c4b480f3138e14e42528079103102064b38819008214c401c80e1003e25a40798c9f10d1014e1b483fb0a4e0d0c029402f80be0f9c01781f480ff150c264853913d227e428f81988083196438288190096022402088a501722aa44344041903201040c8896701b614e425280798f86024c04740418322259c00f896901e601fc03c8041001e0384067820c80f301fc03c819112ce007c4b480f310ca1bfc61d804b0ca9010602f80410342111c294819112ce007c4b483d101e625940228c7680ff0644012896680f306444b3804103d2003c070801f12d20f4407980810aa201fa020c9570322259c06d853716ae007c4b482cf00820cfc05b8c91010e258c04d895e80830b3c0c88967003e03640c8896701e6007c4b4855d0ab2055c03c8127059e036c2a084fb0a7227a41e8881910d21c142f089310082059c61d8c9f036209a428082d9010a032c0cf40b7859e06444b3801f01b101e6167819112ce036c29c84a5003e02f403c800f016e038402b8102817b06444b3801f12d202f406387c10f32120439240c7859e06444b380db0a8213ec29c89e9003e25a4079848909e2219437f892d0206059c61d8c9f04d23104042812d033d02f63c78275102d01e640c81ed0322259c03c87048167017427f408787f62594020827280bf0f3402f83c90f5d017e5008a27010e289c02f83cb075e0eac1e480010659021e4ee810d0129017e1e5841f083a017c07c8bb30a95017e02f80871035017e20f83cd038e107420f8145010e0f2c1e4805e810f0f34005837b010e0ab405e80f30aba02cc28d40bd81e602cc06e841f082e107406340b3879a107c69b4087810e02cc16980bc81bb0f3402c40bd879a2d42059c0f3144d021e20b82e481070c7c07e809480fb26041be898680d71204035405f8a5a26a2026c04d058101260b38338808706b408a403b834a12ea005c07d01b614e425284e70076010c0058181104d002e5f2800b01b614e4016867e80872f94021800b00fa00b402483fd01ba017c413404997ca010c005830300fa036c043853880772f94021800b060601f406d8539005a021c1fe80dd0eca209a005c07d01e6020c01d800b01f60092005c3e9063e01f406d854309922f9400f88970076244c05e81c10386052c29f84e50a72129429b80f301ea012449181c91242174c17783d310aa117c07581ab04aa038c0848323064a0dfc0e8800a8077010c01286ef17ca010c03e80db0a72129407980f5005a0f0406f80b30076122a06fc04301b6) (ReplayFast.packedGroup 6 0x23d202dc0051109015e0028950809700144be4045800a211a01fc005110100f600286cc807300143ac4037800a1ef2017c0050ee5009e0028926804b00146a0401f809e316200ac0050fad002e03e897e801308ec020400791ce0a844b74005804a002c0038009000a14c401c80f107ed00260048015003e001c00580050a6200e40708c9f10a90026002800b000e14c401c80e10012011200fc0db0a7212940798247000a001c00585310072038400f802519a6018a002c02f001600240038005004e0fa439c898710ea030418f402f804e001c00581a5001200141f48739130e21d418f88ab129206b40db8538801f018407b83911219002e0078005007e30cc004800b05e62ec439a400b807e002461980e1001603cc02b801f801220c40128c9f0d89002e005800f805e0092005c009000a00fc1b7820b17620d12004c03f07d2007c005800907ca006c1b782f3041601cc3e28bb106520812004c00b03d6001c01f801f034a0fa40c980f306e6031c013844b1671001e012800901b614e42528247000e027c0128037001e038406d8539094a05d40258062801300140058037001e0384012803d091a002201ec00b000a0cf401b800f01c2009401e805b095a0e142a18265066e0fb202dc005006e003c0708025019a002c4a48539177a215201bc1e9000d00260878948800f001c00581e701b614e42528025001e183c02f4007800e00fc0048373080a009c06d8539006e016c1a081e711be028202dc027000e00fc012800906e61014054805b0e221bac6b386f480b7036c29c84e7094a03cc202802700b6213c22f80e1001e040c032405b804e09345cc885a800f016c06d853909ce0094013800700d61af4126885a80d7036c0038539094a009401389b117320c4c03586c680b7036c29c84a501e6009c012805b00ea20d422f80e103ce003a03ac0db004e0094035808b10e901ae06d8539094a03cc0128009024e00fc19f8095004e160c35e845f01c601aa02dc025004e0392004c025001200be06d8539094a025401383050f95002604a800901ce00bc0f680db0a72129422f88450d820aa4064402f812a00240738118801300fc0028095001230cc3e8869b03da03842a380fd1891002600780e1000a02543e8869b0a8e14e4252817500961852002c09b005e002404d8005007e00bc0b280db0a721294069817101c2003c07a8173008e34b2017c00503ba3132003c027123e225c40280b50dd5001604d8007000a00261f48105003500160f3800b007e001c17c83e7080a023c06d853716ae026c013800906f6261c0028c1280130be4503800919b60472002c2ad0136079c0058027007e0be41f38405011e261c1d181a712820afc0208201052600144da80aa800f01d40f3803f00b601d404d800b080a040c01382f907ce023c0ee80070082091401789870e1e2504455815d10e900be17c8405034a00ba03ac07f00ea026c0138087062901fe079809b004e1034043800b00fe0e1a03ac075010f021c01f4075804e026c02d803f05f20f9c202808f0466036c29c800b015e00dc1b980db0a7227a407982f9080a009c05b89e100ea02641bd887501fe22aa03ac0b7004e0444046887502ce0664455405b807e036c29c809b004e01d4043802d0766024c02d803f05f20f9c202808f0466036c29c84e70136009c05782b9049623ea057c00b0136009c273824b123d024e01f80750136036c17c83e7080a023c1198373010e002c01680930486009c1b9853716ae261c609837b121a0942049c53716ae14e4279802700820ec413e81f90a920dec6098986810f0be41f384050022023a03ac03f0136079c17c83e7080a023c11980db0a7213cc013800b076601d40d28093015e01041d880c316de021a057c2f9000f04ec0034075804e01d202bc0db0a72129401c80e100ae03cc064812280c718ac22f861e807f018c0f4803e808b036c29c84a5015d00fe1f4831f01b614e4252806300720384022803f015f117c441409f8d820a44377404580c607ac04f803901c203cc0228025193e145c4188c84813f07a4031c09f004e21d4057802701e6271c29c84a507d21c3c18f8063136102d6045884e815f02bc05a40c1938e14e44f484a5193e007425840b5812a027c07989c70a721294013805f103e345c3e5409f807e009c4c3407f804e1c2202fc02710e900fe02f803f00fe007c1f4801b024a009c4b7405f807e01fc013896f001600fc06d853905be079c01383c1185e062c097403f8016017c04f80e100e602d416f803e816b002c02f809f01c201fc09080da807f01041ff800b01b614e425283e508060f0401f802508be045c245409f83da003a02fc07f0016082c070800b01b614e425283e5003e100c1f481f3087e026c051819302de017a03fc0db0a721294005804500fe07b401c80e1007e027c00580db0a760f941e0813902fe010204fc0db0a72129401f82cf01e60f040aa850303b101fe03f809f015f01140798027103e15c443a409f804e1c3c013800b01b614e4151825d03ce028203fc01f07d2006c06d853b07ca002c1e0807300721f4c194813680e707b40054027804e0da40128bed0129010e20280af01d5009e0218027108a23cc01284810129010e0218027003e222a021c09f0086009c012807f00e6234c1ea81490eb5)))) (q (q (ReplayFast.packedGroup 6 0x114017808a8023007400a80210026007c01c801b07f6004400283c318da10e406d850500e5008600f8039002a006c00e8027002200140438031006e028404f829b01de184200fc31f004a00e400a801f000a0f0c0098011004a00e400e83fb003603cc23184d907e62e045ab8015006200f415f8c371952121c1bd81f900d60dcc2a480d300420342012c1a5002a009c00c831f004a0dcc1fb81df0602046c0364025802a00740138005078601ac17680250536021c01e804507b208e415f8048804b00e400d801d000a0f0c019803e802b009c062801500320094079804707ee006400480ff0171011e069803f000a0c7c3288094804b00fc00d801d000a0f0c1fd83f316ae00940d28033063d009600c800904ae007400d81ad139a0094054403d8036009c008805f035a011201cc027018900c602b81ad0141007e00880c101e600141e1803100ea007c02d8c6d014100c600880050786004c44e803d00c606bc04d402f8032117c2518b5702ce06b418e8ce700e200bc012c3d9171e0ab415f812c803f103c25c846116fa0bfc0eb401d8022018200dc0130131005600d801380260046013801080270b8404a8013002a0dd41bb80e301820d8418f83c7006100560098361004e0c7c07180468027030400c8027004a318c0628013003e00741198009009601f401c80690032002403e80c518c60052023c065015d007e07f804b0592281200ec013004a007405c801f00960b2407b80651651007e00e80b90032007c165812b0259007e00c82cb003d004e0138025018a318c0608013009601f401c804704660054034cb6500d5011e0128027018a004c03e803900320b24025801d03be011c05c80f701d601ac08281fb165601960558094808f1014035810503f6286200ac01d018e0fca009c019004a002407f801d017203dc06c8027063e001406083e703be011c1dd82f90082004c4da807b031e03cc3578cf705560052023c0090195009e0f38018803b0074012c1eb0031007e0048132803b1ce400f801101aa020c18f80d3000a0bac00880d50186007200fc06107f601a439c831f000a00640328095042a079c03f401d86161444256845f007d006618f803f004e006403a84010146137a00cc03f08020064016801f004e0f14051840f095a12e4012801d063d009600c8025000a00fc01680a3063e033c30840258146009c1e2801f007e0064016853108020c7c20784ad0049006600f808100320c7c0138375007e037c02380a88103007c00c8027007e0204079808f0151020618f8447023202140d180dd002a00fc03581131a0e134200fc019004e01fc15280a30022018418f82e1007e019400f80a7015100c620784ad002a345c01f4019863e0064066802701e6028c0184033835a0fec20784ad0972045200cc0a3004e0204030801100320c7c01f81090102018418f80270032028c308831f00660052040c31f0132109401380a3007e0394040807f054a007c0744081807e05040408014803300b414c8018814702a401f8027081a023e18f8047974e03a2012c1070029004601282cf007e1004008831f01c60f1c23084e9008e009c05489151805011e0238025059e0c7c01f80e3002210040b381171711011e01282cf063e00fc07180110802059c5c48047078e0fcc5c080a908ba01d408780b701f90096054807f00ca006414d831f078e00fc200801101ae009400a831f020e00fa012c065003208e421f803f063e059c1e3807f0802100c01280f5014601ac00281fb05da023c4d884a9094613e45c083a9068e121c1e78436811f06f4012c065003201fc14d803f063e004405a8c58802300fc18f8011004a0064032811f011e009a008c31f002203ea047c009011d0096008802701920094062831f020610fc07a8075035200fa081c31f007e059c0328103002300940648011011f009406282f308060794047411f9abe02a2020c207008104761b288ae821f038c0648015012a039c0574103804e2714074408f87ca313404740fb804e013c07440398072022c02280ab0c2101b6036835e81df0dac1e180ef01e2343404f40c797022d5c17c80650152043c0fc835b0a9a0dec24d8060815f184401f4069888e01a439c811d0342040c06380fb015e0e2c515411d8e72034c002811901860472034c005018a0254069811900d20c7a08ec2eb002a223c18f4119808e34f40c880b4822f00243d8410f80ca2d24054410d87860c3a055c00501da0c7a025c0ab00960abc02b407d852e0a6c03e410584ee0822020c295008103fe203804081bf091c06f40fd87fe1552053c29f014d037e079802d0532068c06f804081e703f40f380f281fb01fc154807481e7009c153807480530ee40144091812203da063c379018d03c604580ef012501ee03d8040800b00144c240e9800a19aa072c0050445038e002822e81b700140c340d3800a262a068c00508c9033e0028d00819b001461c40c9800a1b52062c0050f71030e002875c8183001449940b7800a180a05ac005023d02be002821e8157001449d40a9800a2532050c00510bd027e00288108137001441c4099800a22ca049c0050f55022e00287fe810f0014468407f800a23c203ec00511c901d6002871a80e700143f5406b800a2642032c00512f1018e00288b680c300144c9405f800a) (q (ReplayFast.packedGroup 5 0x98c00181ad0c5500260148007005a002418c84250016242c49c80770309002604a800f066a0022007c0070052247402d881f006a1984016896f001702fc138803d00ba109c4fe4009806e02540038009103a1974076801e801300a4003802d0012002c30f8809017e09c40a3818d0655002e04a802907f6001c016831901da073c00587510f4e1094315800f0072129a005c0bf094e002c42a803d817e09c40598c068017109c15c8b931202025c2614009800e0254014837d06321094005892300b607dc01a866701da013c4858b05017e09c426184ff180e109c5c94007812a00a41be8319084a0fec1bd8037000e07ac0f3800903ee002c485806711d900260f58037012a0c644868009066a074c4a0801512dd002601b81eb07ee00e400481e7012a00f40228b23128209ac4b74045812a00dc0f581e7007a01143d6865110e1011604a80ed07f602fc10a84a7108900f61fd86610c3e197410a863e800f00a41fd8037012a07ac0f3870d007a207c33087cb12de001c1e38a1a807b025403980f90e1a0c6419a806f097a2cb413f806b04d60d52014c09506fa0c641bd805b006a01940228011008e01040318419007a07ac0f3803100920ae4135833501da2d1c5968029012100f602d803500ae00b40238031174e00f2033c3350429000e4db89e313b6029403380028103015c0158cc080ff215407684a680fb20740468259101d01ee02b8809094e24a2015c05700561eda03ac025125100065588aa50002042c5514023804600c200ec0bf003901ce10c81fe80df080c0e782eb1049002600486b08043008408e400582020012036c021045101ae010840a80d3008442e40658042269a031cb9f0009018621e800480bf110c002405b87c2001202bc021112d0156010888a809700843654049804222aa023c0210c65011601088ae808700843d04041804222a201fc021116900f6010883680730084229403799f6001201accfd0009009e01386ee8067009c2fc403180422272004c009105a009624c8004802300843f9400983ce002412b81df004a00440b68055008600d4020402583d6079c04683fb103e1ff4412809505520cd43f14009804207ac0f3800900221fcc012880f057e06340184011800a008421283df103a0b2430f80bb0022203a018c08d103e0af43fe4027800a008444b8499004e2022017caa910a9009e09489290c8e135442a402587ae0f644a34017802e2072010c1910009007e0c28938803b013c02e806e80370e3c3f44019871e215200ac38f10e9004e5d38870802309ac1578b20800b00640f58005004e006c00e8015003e004414d80f10126) (ReplayFast.packedGroup 4 0x384672400f8006002c02b800d04e200b4021809501ce2f82006c0410017000c01b802d001a002c0098938801b000c0028027001a069442a81ad1b1e01c404e400d8006025401587b701ce0b5c42a400b800a002c00182cf005a0014012827100ba133426180691725002e00180bf005d001600180251252002c012800d00be003c11a8267000a00544418515174e03fc15380bd0e39005604a87d901ce0882007c025129d00364a78003005a099c00e897a8017009401f4009826a0e7c1d08ba8800f00cc001c00300b6018a001c1e7012a07ac030805f000623cc416898712f6084415080ed0c22220a001c009000e02540f5805f07f6000c008804900820154076826b05720da415080ad0096003469640038012001c0f5805f0006207440f87fd017e09ac1e182a100f900260308031101e000c4a7400780c2187c023866d0007000c0f5894100be25bc00a8660800702541fd80ed0012000c1fd809501da001c004c05f119e09fc1b4810c800f0254076800680070fec1bd800300160da4004400b80be18fc471838f1089002602f810d09fa0a844b980b107ed001e1ec842b108a0da41e3805f059a21c2001c029006e001c001861f103a006c4074007806e001c01486471226006448040038052001c01b802d07020e0c004865d0c9e))) (q (ReplayFast.packedGroup 3 0x6002861f000e002402886610006001402c805b012a0b1401a803900022a82004c5ff000b016c01a800300160fec0048005009e015c1e3802d002e02fc04a800d0f6e0204044889f03d22472006c003000a04a4004804f00ae005c05f802d00160fec01281a5001a24741bb853110aa01ec03c80e1186614d2006c003012a01fc02b400b80060024002804f00e900263f48025105a004402d8035103a0e3c4074005800600140128037103a20b44048011017e30244074005806e000c0058057001a0254002804901da008a002c0030016015c0068271005a002400780050026008402a85310096013401840139866) (q (ReplayFast.packedGroup 2 0x1432e8647004a19b401c81291812193a004c001000a009433680070c3e30cc070862b094e344401c811111b9001e00280468003000c01280050c3e19b43238661058a000431f82a500a5000600180050cc2187c012866d058a016c1fd80010ea200d4016810c8003001430f8025000219b4023803b0c55) (ReplayFast.packedGroup 1 0x37000e0094002861f0cda000430a809500da039c16b862a8003000c0008005004a19b432e86470012199c00585310c6e029c327400b8006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19122 : (runProg 6 (evenMask 217) (s19122,get4 s19122 0) p19122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h68 h76 h84 h90 h91 h93 h98 h107 h110 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u72 := (R (R (R u68 (R (R Z188 u66 66) u67 67) 68) u76 76) u84 84)
  have u100 := (R (R (R u68 (R (R Z191 u66 66) u67 67) 68) u76 76) u84 84)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u100 (R u98 (R u68 Z1848 68) 98) 100)
  have u108 := (R u100 (R u98 (R u68 Z1859 68) 98) 100)
  have u116 := (R u100 (R u98 (R u68 Z1860 68) 98) 100)
  have good : Claims4 f s19122 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5372 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1905,(R (R Z6518 u88 88) u108 108),Z1905,Z1905⟩,(R u62 (R u57 Z3131 57) 62),(R Z4749 u76 76)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z5584 u56 56) u93 93) u120 120),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z2319,(R Z7003 u70 70),Z2319,Z2319⟩,Z3470,(R Z4915 u84 84)⟩,⟨⟨(R Z942 u27 27),(R (R (R Z5758 u56 56) u107 107) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u121 Z2551 121),(R Z7287 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3760,Z5031⟩,⟨⟨(R u91 Z1375 91),(R (R Z5857 u56 56) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2842,Z4095,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5406 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1987 7),(R Z6680 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3208 126),(R (R Z4798 u76 76) u90 90)⟩,⟨⟨(R (R (R Z704 u70 70) u80 80) u110 110),(R Z5624 u107 107),(R (R (R Z704 u70 70) u80 80) u110 110),(R (R (R Z704 u70 70) u80 80) u110 110)⟩,⟨(R u62 Z2362 62),(R Z7068 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3551,(R Z4941 u90 90)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R Z5780 u56 56) u120 120),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨Z2632,(R (R Z7483 u80 80) u108 108),Z2632,Z2632⟩,Z3809,(R Z5063 u84 84)⟩,⟨⟨(R u126 Z1541 126),(R Z6056 u70 70),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z2944 57),(R (R Z4243 u56 56) u120 120),(R (R Z5244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5535 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z2126 121),(R Z6895 u70 70),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3294 126),(R Z4860 u76 76)⟩,⟨⟨(R Z779 u8 8),Z5712,(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z2418,(R (R Z7163 u104 104) u108 108),Z2418,Z2418⟩,Z3613,(R (R (R Z4976 u56 56) u93 93) u120 120)⟩,⟨⟨(R (R Z1126 u70 70) u88 88),(R (R (R Z5804 u56 56) u107 107) u120 120),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2729,(R Z7788 u104 104),Z2729,Z2729⟩,Z3863,(R (R Z5108 u84 84) u93 93)⟩,⟨⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6276 u104 104),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u62 (R u57 Z2966 57) 62),Z4431,Z5286⟩⟩,⟨⟨⟨(R Z518 u27 27),(R (R Z5558 u93 93) u107 107),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z2212,(R Z6926 u70 70),Z2212,Z2212⟩,Z3385,(R (R (R Z4891 u56 56) u76 76) u120 120)⟩,⟨⟨Z864,Z5733,Z864,Z864⟩,⟨(R (R (R (R Z2502 u80 80) u104 104) u108 108) u110 110),(R (R Z7198 u80 80) u108 108),(R (R (R (R Z2502 u80 80) u104 104) u108 108) u110 110),(R (R (R (R Z2502 u80 80) u104 104) u108 108) u110 110)⟩,Z3692,Z5010⟩,⟨⟨(R (R Z1206 u8 8) u56 56),Z5827,(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,Z2772,Z3886,(R Z5150 u84 84)⟩,⟨⟨(R u100 (R u98 Z1741 98) 100),Z6404,(R u100 (R u98 Z1741 98) 100),(R u100 (R u98 Z1741 98) 100)⟩,(R u121 (R u91 Z3048 91) 121),(R (R Z4637 u56 56) u120 120),(R (R Z5330 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1922 u69 69),Z6580,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u62 Z3181 62),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120)⟩,⟨⟨Z656,Z5601,Z656,Z656⟩,⟨Z2334,(R (R Z7031 u70 70) u108 108),Z2334,Z2334⟩,Z3500,(R Z4923 u93 93)⟩,⟨⟨Z971,(R (R Z5765 u56 56) u120 120),Z971,Z971⟩,⟨(R Z2581 u34 34),(R (R Z7303 u80 80) u108 108),(R Z2581 u34 34),(R Z2581 u34 34)⟩,Z3776,Z5036⟩,⟨⟨(R u91 Z1389 91),(R (R Z5863 u56 56) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2862,Z4119,(R Z5192 u84 84)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z5414 u90 90),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u7 Z1995 7),(R Z6700 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3232 u64 64),(R (R Z4822 u76 76) u93 93)⟩,⟨⟨(R u7 Z714 7),(R (R Z5635 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z2368 62),(R (R Z7075 u80 80) u99 99),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3568,(R Z4945 u90 90)⟩,⟨⟨Z1077,(R (R Z5787 u56 56) u120 120),Z1077,Z1077⟩,⟨Z2657,(R Z7528 u28 28),Z2657,Z2657⟩,Z3824,(R Z5069 u84 84)⟩,⟨⟨Z1555,Z6114,Z1555,Z1555⟩,(R u57 Z2948 57),(R (R Z4279 u90 90) u107 107),(R (R Z5265 u56 56) u120 120)⟩⟩,⟨⟨⟨Z446,(R (R Z5542 u93 93) u107 107),Z446,Z446⟩,⟨Z2143,(R (R Z6899 u70 70) u116 116),Z2143,Z2143⟩,Z3318,(R Z4867 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5717 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z2450 u79 79) u107 107),(R Z7173 u80 80),(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,Z3619,Z4987⟩,⟨⟨(R u7 Z1135 7),(R Z5810 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2741,Z3873,(R (R Z5113 u84 84) u93 93)⟩,⟨⟨(R (R Z1656 u80 80) u88 88),(R Z6304 u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4459 u56 56) u120 120),(R (R Z5295 u56 56) u120 120)⟩⟩,⟨⟨⟨Z550,(R (R (R Z5563 u56 56) u93 93) u120 120),Z550,Z550⟩,⟨Z2248,(R Z6931 u70 70),Z2248,Z2248⟩,Z3422,(R Z4900 u76 76)⟩,⟨⟨Z877,Z5742,Z877,Z877⟩,⟨Z2507,(R Z7245 u88 88),Z2507,Z2507⟩,Z3710,Z5014⟩,⟨⟨(R u57 Z1245 57),(R (R Z5836 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u62 Z2789 62),(R Z4023 u76 76),(R Z5156 u84 84)⟩,⟨⟨(R u100 (R u98 Z1750 98) 100),(R Z6436 u108 108),(R u100 (R u98 Z1750 98) 100),(R u100 (R u98 Z1750 98) 100)⟩,Z3071,Z4671,(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5388 u90 90) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1927,(R Z6632 u99 99),Z1927,Z1927⟩,(R u126 Z3195 126),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R Z676 u30 30),Z5609,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z2344 u110 110),(R Z7042 u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3519,Z4929⟩,⟨⟨Z1023,Z5769,Z1023,Z1023⟩,⟨(R Z2586 u34 34),(R (R Z7457 u80 80) u108 108),(R Z2586 u34 34),(R Z2586 u34 34)⟩,Z3783,Z5046⟩,⟨⟨(R u91 Z1427 91),(R (R Z5869 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R (R Z2876 u87 87) u103 103) u120 120),(R (R Z4155 u84 84) u107 107),(R Z5201 u90 90)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5512 u93 93) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R Z6886 u70 70) u80 80),(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56)⟩,Z3254,(R (R Z4829 u76 76) u107 107)⟩,⟨⟨(R u7 Z722 7),Z5649,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2403,(R (R Z7080 u80 80) u116 116),Z2403,Z2403⟩,Z3591,(R (R (R Z4949 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z1097 u30 30),(R (R (R Z5793 u56 56) u107 107) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2665 u99 99),(R (R (R Z7723 u88 88) u104 104) u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3835,(R (R (R Z5079 u84 84) u90 90) u107 107)⟩,⟨⟨Z1569,Z6184,Z1569,Z1569⟩,(R u121 Z2954 121),(R Z4371 u93 93),Z5270⟩⟩,⟨⟨⟨Z459,(R Z5546 u93 93),Z459,Z459⟩,⟨(R Z2161 u34 34),(R (R Z6907 u28 28) u70 70),(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z3333,(R (R Z4875 u76 76) u107 107)⟩,⟨⟨(R u65 Z840 65),(R Z5723 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2459,(R Z7183 u104 104),Z2459,Z2459⟩,Z3645,Z5002⟩,⟨⟨(R u7 Z1143 7),(R Z5816 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2749,Z3877,(R Z5141 u84 84)⟩,⟨⟨(R u1 Z1674 1),(R (R Z6332 u80 80) u104 104),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 Z3019 57),Z4559,(R (R Z5304 u56 56) u120 120)⟩⟩,⟨⟨⟨Z599,(R (R (R Z5569 u56 56) u93 93) u120 120),Z599,Z599⟩,⟨Z2255,(R (R (R Z6941 u70 70) u80 80) u104 104),Z2255,Z2255⟩,Z3433,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z897,(R (R Z5750 u56 56) u120 120),Z897,Z897⟩,⟨(R u121 Z2535 121),(R Z7258 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3733,Z5020⟩,⟨⟨(R (R Z1310 u28 28) u30 30),Z5842,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u126 Z2806 126),(R Z4057 u90 90),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120)⟩,⟨⟨(R Z1787 u36 36),(R Z6468 u99 99),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z4723 u56 56) u120 120),(R (R Z5343 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u110 110),Z6664,(R (R (R Z1974 u70 70) u104 104) u110 110),(R (R (R Z1974 u70 70) u104 104) u110 110)⟩,(R u126 Z3201 126),(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨(R (R (R Z700 u70 70) u80 80) u110 110),Z5615,(R (R (R Z700 u70 70) u80 80) u110 110),(R (R (R Z700 u70 70) u80 80) u110 110)⟩,⟨(R u62 Z2354 62),Z7059,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3534,Z4933⟩,⟨⟨Z1049,Z5774,Z1049,Z1049⟩,⟨Z2613,(R (R (R Z7470 u80 80) u99 99) u108 108),Z2613,Z2613⟩,Z3799,Z5053⟩,⟨⟨(R Z1469 u30 30),(R Z6030 u70 70),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u57 Z2940 57),(R Z4199 u93 93),(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z5519 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z2095 57),(R (R Z6890 u70 70) u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3259,(R (R Z4850 u76 76) u107 107)⟩,⟨⟨Z770,(R Z5708 u107 107),Z770,Z770⟩,⟨Z2407,(R Z7152 u99 99),Z2407,Z2407⟩,Z3596,(R Z4971 u93 93)⟩,⟨⟨Z1109,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1109,Z1109⟩,⟨Z2681,(R (R (R Z7764 u28 28) u108 108) u116 116),Z2681,Z2681⟩,Z3859,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R (R (R Z1603 u79 79) u87 87) u93 93),Z6248,(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R (R Z1603 u79 79) u87 87) u93 93)⟩,(R u121 Z2961 121),(R (R (R Z4409 u56 56) u93 93) u120 120),(R Z5280 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z492 u66 66) u76 76) u90 90),(R (R Z5552 u93 93) u107 107),(R (R (R Z492 u66 66) u76 76) u90 90),(R (R (R Z492 u66 66) u76 76) u90 90)⟩,⟨Z2194,(R (R Z6913 u70 70) u108 108),Z2194,Z2194⟩,Z3373,(R (R (R Z4880 u56 56) u76 76) u120 120)⟩,⟨⟨(R u65 Z849 65),Z5728,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2475 u64 64),(R Z7193 u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3670,Z5006⟩,⟨⟨Z1187,Z5821,Z1187,Z1187⟩,Z2764,Z3881,(R Z5146 u84 84)⟩,⟨⟨(R u65 Z1703 65),(R Z6348 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3030 57),(R Z4599 u107 107),(R (R Z5311 u56 56) u120 120)⟩⟩,⟨⟨⟨Z625,(R Z5577 u93 93),Z625,Z625⟩,⟨Z2299,(R Z6976 u70 70),Z2299,Z2299⟩,Z3452,(R Z4911 u84 84)⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R Z5754 u107 107),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R u121 Z2544 121),Z7262,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3742,(R (R (R Z5026 u56 56) u107 107) u120 120)⟩,⟨⟨(R u91 Z1369 91),(R (R Z5850 u56 56) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u126 Z2818 126),Z4081,(R Z5172 u84 84)⟩,⟨⟨Z1871,(R Z6488 u116 116),Z1871,Z1871⟩,Z3124,(R Z4741 u76 76),(R Z5365 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5375 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1914,(R Z6532 u88 88),Z1914,Z1914⟩,(R u126 (R u121 Z3151 121) 126),(R Z4750 u76 76)⟩,⟨⟨Z652,(R (R (R Z5585 u56 56) u93 93) u120 120),Z652,Z652⟩,⟨Z2320,(R (R Z7016 u70 70) u99 99),Z2320,Z2320⟩,Z3471,(R Z4917 u84 84)⟩,⟨⟨(R Z943 u27 27),(R Z5760 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2560,(R Z7298 u80 80),Z2560,Z2560⟩,Z3762,Z5032⟩,⟨⟨(R u91 Z1378 91),Z5859,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2843,Z4097,(R (R (R Z5187 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5407 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1990 7),(R Z6688 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R Z3210 u110 110) 126),(R (R (R Z4817 u76 76) u93 93) u107 107)⟩,⟨⟨(R u7 Z707 7),Z5625,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z2364 62),(R Z7069 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3563,(R Z4942 u90 90)⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R (R Z5783 u56 56) u120 120),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z2635,(R (R (R Z7484 u80 80) u108 108) u116 116),Z2635,Z2635⟩,Z3818,(R (R Z5064 u84 84) u107 107)⟩,⟨⟨(R u126 Z1542 126),(R Z6068 u70 70),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z2945 57),Z4251,Z5245⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z5538 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z2128 121),(R (R Z6896 u70 70) u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3302 126),(R Z4862 u76 76)⟩,⟨⟨(R Z780 u8 8),Z5713,(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z2423,(R Z7166 u104 104),Z2423,Z2423⟩,Z3615,Z4980⟩,⟨⟨(R Z1127 u70 70),(R Z5806 u107 107),(R Z1127 u70 70),(R Z1127 u70 70)⟩,⟨Z2735,(R Z7791 u108 108),Z2735,Z2735⟩,Z3864,(R (R Z5109 u84 84) u93 93)⟩,⟨⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6284,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4435 u107 107),(R (R Z5289 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z519 u27 27),(R Z5559 u93 93),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z2243,(R (R Z6927 u70 70) u104 104),Z2243,Z2243⟩,Z3386,(R Z4893 u76 76)⟩,⟨⟨Z866,(R (R Z5735 u56 56) u120 120),Z866,Z866⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z7199 u80 80),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,Z3694,Z5011⟩,⟨⟨(R (R Z1207 u8 8) u56 56),(R (R Z5829 u56 56) u120 120),(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,(R u62 Z2777 62),(R Z3983 u76 76),(R Z5151 u84 84)⟩,⟨⟨(R u98 Z1743 98),Z6416,(R u98 Z1743 98),(R u98 Z1743 98)⟩,(R u121 Z3055 121),(R (R Z4639 u56 56) u120 120),(R (R Z5333 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5381 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6584 u104 104),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u62 Z3182 62),(R (R Z4768 u76 76) u90 90)⟩,⟨⟨Z657,(R (R Z5605 u56 56) u120 120),Z657,Z657⟩,⟨Z2336,(R (R (R Z7032 u70 70) u108 108) u116 116),Z2336,Z2336⟩,Z3501,Z4926⟩,⟨⟨Z977,Z5766,Z977,Z977⟩,⟨Z2582,(R Z7304 u80 80),Z2582,Z2582⟩,Z3778,(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R u91 Z1390 91),(R (R Z5866 u56 56) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2872 u103 103) u120 120),(R Z4121 u84 84),(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1996 7),(R Z6712 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3233 u64 64),(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120)⟩,⟨⟨(R u7 Z716 7),(R (R Z5640 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2370,(R Z7076 u80 80),Z2370,Z2370⟩,Z3569,(R Z4946 u90 90)⟩,⟨⟨Z1079,(R Z5789 u107 107),Z1079,Z1079⟩,⟨(R (R Z2660 u99 99) u116 116),Z7554,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3825,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩,⟨⟨Z1556,(R Z6155 u108 108),Z1556,Z1556⟩,(R u121 Z2949 121),(R Z4283 u90 90),Z5266⟩⟩,⟨⟨⟨Z452,(R Z5543 u93 93),Z452,Z452⟩,⟨(R Z2157 u34 34),(R Z6900 u70 70),(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z3319,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u1 Z817 1),(R Z5718 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u107 107),(R Z7177 u88 88),(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107)⟩,Z3620,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R u7 Z1137 7),(R Z5813 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2744,Z3874,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z1658 u80 80) u88 88),(R Z6316 u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u126 (R u121 Z2996 121) 126),Z4467,(R (R Z5300 u56 56) u120 120)⟩⟩,⟨⟨⟨Z553,(R Z5565 u93 93),Z553,Z553⟩,⟨Z2249,(R (R Z6934 u70 70) u80 80),Z2249,Z2249⟩,Z3425,(R (R (R Z4901 u56 56) u76 76) u120 120)⟩,⟨⟨Z878,(R (R Z5744 u56 56) u120 120),Z878,Z878⟩,⟨(R u57 Z2509 57),(R Z7251 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3713,Z5015⟩,⟨⟨(R u57 Z1253 57),Z5838,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u62 Z2790 62),(R Z4035 u76 76),(R (R Z5158 u84 84) u107 107)⟩,⟨⟨(R u100 (R u98 Z1752 98) 100),Z6448,(R u100 (R u98 Z1752 98) 100),(R u100 (R u98 Z1752 98) 100)⟩,(R Z3092 u64 64),(R (R Z4683 u56 56) u120 120),(R (R Z5338 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z5389 u90 90) u107 107),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1928,(R Z6644 u99 99),Z1928,Z1928⟩,(R u126 Z3197 126),(R Z4777 u76 76)⟩,⟨⟨(R Z677 u30 30),Z5610,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z2345 u110 110),Z7044,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3530,Z4930⟩,⟨⟨Z1032,(R (R Z5771 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u98 Z2596 98),(R Z7458 u80 80),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3789,(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5872 u56 56) u120 120),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R (R Z2877 u87 87) u103 103),(R Z4163 u84 84),(R (R (R Z5205 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5513 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z2083,(R Z6887 u70 70),Z2083,Z2083⟩,Z3255,(R (R (R Z4835 u56 56) u76 76) u120 120)⟩,⟨⟨(R u7 Z723 7),(R (R Z5650 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2404,(R Z7114 u108 108),Z2404,Z2404⟩,Z3593,(R Z4951 u90 90)⟩,⟨⟨(R Z1098 u30 30),(R Z5795 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2668,(R (R (R Z7728 u88 88) u108 108) u116 116),Z2668,Z2668⟩,Z3837,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R Z1578 u27 27),Z6232,(R Z1578 u27 27),(R Z1578 u27 27)⟩,(R u121 Z2955 121),(R Z4383 u93 93),Z5271⟩⟩,⟨⟨⟨Z473,(R Z5547 u93 93),Z473,Z473⟩,⟨(R Z2162 u34 34),(R Z6908 u70 70),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3337,(R Z4876 u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5724 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2461,(R Z7184 u108 108),Z2461,Z2461⟩,Z3647,(R Z5003 u107 107)⟩,⟨⟨(R u7 Z1145 7),Z5817,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2757,Z3878,(R Z5142 u84 84)⟩,⟨⟨(R u98 (R u65 Z1692 65) 98),(R (R Z6334 u80 80) u108 108),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R u57 Z3020 57),(R (R Z4577 u56 56) u120 120),(R (R Z5307 u56 56) u120 120)⟩⟩,⟨⟨⟨Z609,(R Z5573 u93 93),Z609,Z609⟩,⟨Z2258,(R (R (R Z6942 u70 70) u80 80) u108 108),Z2258,Z2258⟩,Z3446,(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R Z5751 u56 56) u120 120),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u121 Z2538 121),Z7259,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3735,(R Z5021 u107 107)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R (R Z5844 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u126 Z2807 126),(R Z4059 u90 90),(R (R Z5163 u84 84) u107 107)⟩,⟨⟨(R Z1788 u36 36),Z6472,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z3118 u108 108) u116 116),(R (R Z4727 u56 56) u120 120),(R (R (R Z5349 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5397 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1981 7),(R Z6668 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3203 126),(R (R Z4792 u76 76) u90 90)⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5616,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u62 Z2356 62),(R Z7061 u99 99),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3545,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨Z1056,Z5775,Z1056,Z1056⟩,⟨Z2619,(R (R Z7474 u80 80) u104 104),Z2619,Z2619⟩,Z3801,(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R Z1470 u30 30),(R Z6031 u70 70),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u57 Z2941 57),Z4215,(R (R (R Z5232 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5520 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z2115 121),(R (R Z6891 u28 28) u70 70),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3260,(R Z4852 u76 76)⟩,⟨⟨Z771,Z5709,Z771,Z771⟩,⟨Z2408,(R (R Z7153 u99 99) u104 104),Z2408,Z2408⟩,Z3609,(R Z4972 u93 93)⟩,⟨⟨(R (R Z1123 u70 70) u88 88),(R Z5800 u107 107),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨(R (R Z2689 u36 36) u56 56),(R (R Z7777 u99 99) u104 104),(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩,Z3860,(R (R Z5087 u84 84) u90 90)⟩,⟨⟨Z1606,(R Z6252 u88 88),Z1606,Z1606⟩,(R u121 Z2962 121),(R (R (R Z4411 u56 56) u93 93) u120 120),(R (R (R Z5282 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨Z493,(R (R Z5553 u93 93) u107 107),Z493,Z493⟩,⟨Z2196,(R Z6920 u70 70),Z2196,Z2196⟩,Z3376,(R Z4883 u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R Z5729 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2477 u64 64),(R (R Z7195 u80 80) u99 99),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3677,Z5007⟩,⟨⟨Z1193,Z5822,Z1193,Z1193⟩,Z2766,Z3882,(R Z5147 u84 84)⟩,⟨⟨(R u65 Z1704 65),Z6368,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3032 57),(R (R (R Z4611 u56 56) u107 107) u120 120),Z5312⟩⟩,⟨⟨⟨Z632,(R (R (R Z5578 u56 56) u93 93) u120 120),Z632,Z632⟩,⟨Z2310,(R Z6979 u70 70),Z2310,Z2310⟩,Z3454,(R (R Z4912 u84 84) u107 107)⟩,⟨⟨Z924,(R Z5755 u107 107),Z924,Z924⟩,⟨(R u121 Z2547 121),(R Z7275 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3754,(R Z5028 u107 107)⟩,⟨⟨(R u91 Z1372 91),(R (R Z5851 u56 56) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2825,Z4083,(R (R (R Z5175 u56 56) u84 84) u120 120)⟩,⟨⟨Z1879,Z6492,Z1879,Z1879⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4742 u76 76) u107 107),(R Z5366 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5376 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6560 u28 28),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨Z653,(R Z5586 u93 93),Z653,Z653⟩,⟨Z2321,(R (R Z7023 u70 70) u108 108),Z2321,Z2321⟩,Z3472,(R (R (R Z4918 u56 56) u84 84) u120 120)⟩,⟨⟨(R u91 Z958 91),Z5761,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2564,(R (R Z7300 u80 80) u99 99),Z2564,Z2564⟩,Z3763,(R (R Z5033 u56 56) u120 120)⟩,⟨⟨(R u91 Z1381 91),(R (R Z5860 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2848 u56 56),Z4105,(R (R (R Z5190 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5409 u56 56) u90 90) u120 120),Z267,Z267⟩,⟨(R u7 Z1992 7),(R Z6690 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3211,(R (R Z4819 u76 76) u93 93)⟩,⟨⟨(R u7 Z710 7),(R (R Z5629 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z2365 62),(R (R Z7071 u80 80) u88 88),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3564,(R (R Z4943 u90 90) u107 107)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u93 93),Z5785,(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨Z2637,(R (R Z7512 u28 28) u88 88),Z2637,Z2637⟩,Z3821,(R Z5065 u84 84)⟩,⟨⟨(R u126 Z1546 126),(R Z6092 u70 70),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2946 57),(R (R Z4259 u90 90) u93 93),Z5258⟩⟩,⟨⟨⟨Z436,(R (R (R Z5539 u56 56) u93 93) u120 120),Z436,Z436⟩,⟨(R Z2131 u107 107),(R (R Z6897 u70 70) u108 108),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3303 126),(R Z4864 u76 76)⟩,⟨⟨(R Z782 u8 8),(R (R Z5714 u56 56) u120 120),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z2430,(R Z7167 u108 108),Z2430,Z2430⟩,Z3616,Z4981⟩,⟨⟨(R (R Z1128 u70 70) u88 88),(R Z5807 u107 107),(R (R Z1128 u70 70) u88 88),(R (R Z1128 u70 70) u88 88)⟩,⟨Z2738,(R (R Z7819 u99 99) u108 108),Z2738,Z2738⟩,Z3866,(R (R Z5111 u84 84) u93 93)⟩,⟨⟨Z1633,Z6292,Z1633,Z1633⟩,(R u62 (R u57 Z2971 57) 62),Z4439,Z5290⟩⟩,⟨⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R Z5560 u93 93),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z2245,(R (R Z6928 u70 70) u108 108),Z2245,Z2245⟩,Z3388,(R (R (R Z4895 u56 56) u76 76) u120 120)⟩,⟨⟨Z873,Z5736,Z873,Z873⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R Z7242 u88 88),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,Z3696,(R Z5012 u107 107)⟩,⟨⟨Z1235,(R (R Z5832 u56 56) u120 120),Z1235,Z1235⟩,(R u62 Z2780 62),(R Z3999 u76 76),(R Z5153 u84 84)⟩,⟨⟨(R u98 Z1746 98),(R Z6424 u99 99),(R u98 Z1746 98),(R u98 Z1746 98)⟩,(R u121 (R u91 Z3057 91) 121),Z4647,(R (R Z5334 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5384 u90 90) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1924,Z6592,Z1924,Z1924⟩,(R u62 Z3191 62),(R Z4771 u76 76)⟩,⟨⟨Z663,Z5607,Z663,Z663⟩,⟨Z2339,Z7037,Z2339,Z2339⟩,Z3505,Z4927⟩,⟨⟨Z983,Z5767,Z983,Z983⟩,⟨(R Z2584 u34 34),(R Z7318 u116 116),(R Z2584 u34 34),(R Z2584 u34 34)⟩,Z3780,Z5042⟩,⟨⟨(R u91 Z1391 91),(R (R Z5867 u56 56) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R (R Z2874 u87 87) u103 103) u120 120),(R Z4123 u84 84),(R (R Z5199 u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R (R (R Z5416 u56 56) u90 90) u120 120),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u7 Z1997 7),(R Z6884 u70 70),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3234 u64 64),(R Z4827 u76 76)⟩,⟨⟨(R u7 Z719 7),(R (R Z5644 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2401,(R (R Z7077 u80 80) u104 104),Z2401,Z2401⟩,Z3570,(R Z4947 u90 90)⟩,⟨⟨Z1083,(R Z5790 u107 107),Z1083,Z1083⟩,⟨(R Z2661 u116 116),(R (R Z7562 u108 108) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3830,(R Z5071 u84 84)⟩,⟨⟨Z1557,(R Z6162 u116 116),Z1557,Z1557⟩,(R u121 Z2950 121),(R (R (R Z4303 u56 56) u90 90) u120 120),Z5267⟩⟩,⟨⟨⟨Z453,(R Z5544 u93 93),Z453,Z453⟩,⟨Z2159,(R Z6905 u70 70),Z2159,Z2159⟩,Z3322,(R (R Z4872 u76 76) u107 107)⟩,⟨⟨(R u1 Z823 1),(R Z5721 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),(R Z7178 u28 28),(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107)⟩,Z3642,Z4989⟩,⟨⟨(R u7 Z1139 7),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2745,Z3875,(R Z5125 u84 84)⟩,⟨⟨Z1659,(R Z6328 u80 80),Z1659,Z1659⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4541 u56 56) u120 120),Z5301⟩⟩,⟨⟨⟨Z559,(R Z5566 u93 93),Z559,Z559⟩,⟨Z2252,(R (R Z6937 u70 70) u80 80),Z2252,Z2252⟩,Z3427,(R (R (R Z4902 u56 56) u76 76) u120 120)⟩,⟨⟨Z879,(R (R Z5747 u56 56) u120 120),Z879,Z879⟩,⟨(R u57 Z2512 57),(R (R Z7252 u28 28) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3715,Z5017⟩,⟨⟨(R u121 (R u91 Z1276 91) 121),Z5839,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u62 Z2792 62),(R (R (R Z4039 u56 56) u76 76) u120 120),(R (R Z5159 u84 84) u107 107)⟩,⟨⟨(R u98 Z1755 98),(R Z6452 u88 88),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4699 u56 56) u120 120),(R (R Z5339 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5390 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1940,(R (R Z6648 u99 99) u116 116),Z1940,Z1940⟩,(R u126 Z3199 126),(R (R (R Z4781 u56 56) u76 76) u120 120)⟩,⟨⟨(R Z678 u30 30),Z5611,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z2346 u110 110),(R Z7048 u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3531,Z4931⟩,⟨⟨Z1038,Z5772,Z1038,Z1038⟩,⟨(R u98 Z2605 98),(R (R Z7468 u80 80) u99 99),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3793,Z5050⟩,⟨⟨Z1461,Z5918,Z1461,Z1461⟩,(R u57 Z2938 57),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5515 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z2086 57),(R Z6888 u70 70),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3257,(R Z4836 u76 76)⟩,⟨⟨Z759,(R (R Z5651 u56 56) u120 120),Z759,Z759⟩,⟨Z2405,(R (R Z7124 u88 88) u108 108),Z2405,Z2405⟩,Z3594,(R Z4968 u93 93)⟩,⟨⟨(R Z1101 u30 30),(R Z5796 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2670,(R (R (R Z7759 u28 28) u104 104) u108 108),Z2670,Z2670⟩,Z3854,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R Z1579 u27 27),(R Z6236 u80 80),(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R u121 Z2956 121),(R (R Z4387 u93 93) u107 107),Z5273⟩⟩,⟨⟨⟨(R (R (R Z487 u66 66) u76 76) u90 90),(R (R (R Z5548 u56 56) u93 93) u120 120),(R (R (R Z487 u66 66) u76 76) u90 90),(R (R (R Z487 u66 66) u76 76) u90 90)⟩,⟨(R u98 Z2171 98),(R Z6911 u70 70),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3341,(R Z4877 u76 76)⟩,⟨⟨(R u65 Z845 65),Z5725,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2463,(R (R Z7191 u80 80) u88 88),Z2463,Z2463⟩,Z3649,Z5004⟩,⟨⟨(R u7 Z1146 7),Z5819,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2758,Z3879,(R Z5144 u84 84)⟩,⟨⟨(R u98 (R u65 Z1694 65) 98),(R Z6338 u80 80),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R u57 Z3021 57),(R (R Z4579 u56 56) u120 120),Z5308⟩⟩,⟨⟨⟨Z620,(R (R (R Z5574 u56 56) u93 93) u120 120),Z620,Z620⟩,⟨Z2261,(R (R Z6972 u28 28) u70 70),Z2261,Z2261⟩,Z3449,(R Z4908 u84 84)⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z5752,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u121 Z2541 121),(R Z7260 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3739,(R Z5023 u107 107)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R (R Z5847 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u126 Z2815 126),(R Z4067 u93 93),(R Z5165 u84 84)⟩,⟨⟨(R Z1790 u36 36),(R Z6476 u104 104),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z3120 u108 108),(R Z4734 u76 76),(R Z5363 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1984 7),Z6672,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3204 126),(R (R Z4795 u76 76) u90 90)⟩,⟨⟨(R (R (R Z702 u70 70) u80 80) u110 110),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R (R Z702 u70 70) u80 80) u110 110),(R (R (R Z702 u70 70) u80 80) u110 110)⟩,⟨(R u62 Z2358 62),(R Z7063 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3546,(R (R Z4938 u90 90) u93 93)⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R Z5776 u56 56) u120 120),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2620,(R (R Z7475 u80 80) u108 108),Z2620,Z2620⟩,Z3803,(R (R Z5055 u56 56) u120 120)⟩,⟨⟨(R Z1471 u30 30),(R Z6032 u70 70),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u57 Z2942 57),(R Z4219 u107 107),(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z5532 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z2117 121),(R Z6892 u70 70),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3291 126),(R Z4855 u76 76)⟩,⟨⟨Z774,Z5710,Z774,Z774⟩,⟨Z2411,(R Z7155 u99 99),Z2411,Z2411⟩,Z3610,(R Z4973 u93 93)⟩,⟨⟨(R Z1124 u88 88),(R Z5801 u107 107),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R (R Z2691 u36 36) u56 56),(R Z7782 u104 104),(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩,Z3861,(R (R Z5104 u84 84) u93 93)⟩,⟨⟨Z1614,Z6260,Z1614,Z1614⟩,(R u121 Z2963 121),(R Z4419 u93 93),(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R Z514 u27 27),(R (R (R (R Z5556 u56 56) u93 93) u107 107) u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z2198,(R Z6923 u70 70),Z2198,Z2198⟩,Z3382,(R (R (R Z4886 u56 56) u76 76) u120 120)⟩,⟨⟨(R u65 Z856 65),Z5731,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2478 u64 64),(R Z7196 u80 80),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3689,Z5008⟩,⟨⟨(R Z1203 u8 8),Z5824,(R Z1203 u8 8),(R Z1203 u8 8)⟩,Z2767,Z3883,(R (R Z5148 u84 84) u107 107)⟩,⟨⟨(R u100 (R u98 Z1739 98) 100),(R Z6386 u108 108),(R u100 (R u98 Z1739 98) 100),(R u100 (R u98 Z1739 98) 100)⟩,(R u121 Z3045 121),(R Z4619 u107 107),(R (R Z5327 u90 90) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z5581 u56 56) u93 93) u120 120),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z2316,(R (R Z6986 u70 70) u88 88),Z2316,Z2316⟩,Z3456,(R Z4913 u84 84)⟩,⟨⟨(R Z938 u27 27),(R Z5756 u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u121 Z2548 121),(R Z7279 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756,Z5029⟩,⟨⟨(R u91 Z1373 91),Z5852,(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2836,(R Z4087 u107 107),(R (R (R Z5180 u56 56) u84 84) u120 120)⟩,⟨⟨Z1893,(R Z6500 u88 88),Z1893,Z1893⟩,(R u62 (R u57 Z3129 57) 62),(R Z4747 u76 76),(R (R (R Z5370 u56 56) u90 90) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5378 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z6568 u28 28),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩,⟨⟨Z654,Z5598,Z654,Z654⟩,⟨Z2332,(R Z7024 u70 70),Z2332,Z2332⟩,Z3475,(R Z4921 u90 90)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5762,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2573,(R (R Z7302 u80 80) u104 104),Z2573,Z2573⟩,Z3764,Z5035⟩,⟨⟨(R u91 Z1384 91),(R (R Z5861 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2850 u56 56),(R (R Z4111 u56 56) u120 120),(R (R (R Z5191 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R (R Z5412 u56 56) u90 90) u120 120),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u7 Z1993 7),(R (R Z6694 u108 108) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3231,(R (R Z4820 u76 76) u93 93)⟩,⟨⟨(R u7 Z713 7),Z5632,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z2367 62),(R Z7073 u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3566,(R Z4944 u90 90)⟩,⟨⟨Z1076,(R (R Z5786 u56 56) u120 120),Z1076,Z1076⟩,⟨Z2652,(R (R Z7520 u88 88) u116 116),Z2652,Z2652⟩,Z3823,(R Z5066 u84 84)⟩,⟨⟨Z1553,(R Z6100 u70 70),Z1553,Z1553⟩,(R u57 Z2947 57),(R Z4263 u90 90),Z5260⟩⟩,⟨⟨⟨Z440,(R Z5540 u93 93),Z440,Z440⟩,⟨Z2136,(R Z6898 u70 70),Z2136,Z2136⟩,(R u126 Z3306 126),(R (R (R Z4865 u56 56) u76 76) u120 120)⟩,⟨⟨(R Z783 u8 8),Z5716,(R Z783 u8 8),(R Z783 u8 8)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R Z7168 u108 108) u116 116),(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,Z3618,Z4985⟩,⟨⟨(R u7 Z1132 7),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2740,(R (R Z7849 u108 108) u116 116),Z2740,Z2740⟩,Z3868,(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120)⟩,⟨⟨Z1639,(R Z6300 u80 80),Z1639,Z1639⟩,(R u62 (R u57 Z2972 57) 62),Z4443,Z5292⟩⟩,⟨⟨⟨Z547,(R Z5562 u93 93),Z547,Z547⟩,⟨Z2246,(R Z6929 u70 70),Z2246,Z2246⟩,Z3390,(R (R (R Z4898 u56 56) u76 76) u120 120)⟩,⟨⟨Z875,(R (R Z5740 u56 56) u120 120),Z875,Z875⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u108 108) u110 110),(R (R Z7243 u88 88) u104 104),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u110 110),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u110 110)⟩,Z3708,Z5013⟩,⟨⟨(R u57 Z1242 57),(R (R Z5835 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u62 Z2781 62),(R Z4019 u76 76),(R (R (R Z5154 u56 56) u84 84) u120 120)⟩,⟨⟨(R u100 (R u98 Z1749 98) 100),Z6428,(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,(R u121 (R u91 Z3059 91) 121),(R (R Z4663 u56 56) u120 120),(R (R Z5336 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1926,Z6600,Z1926,Z1926⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4774 u76 76)⟩,⟨⟨(R Z675 u30 30),(R Z5608 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z2342 u110 110),(R Z7038 u80 80),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3512,(R Z4928 u107 107)⟩,⟨⟨(R Z992 u28 28),Z5768,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2585 u34 34),(R (R Z7456 u80 80) u104 104),(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3782,(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u91 Z1393 91),Z5868,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R (R (R Z2875 u87 87) u103 103) u120 120),(R Z4151 u84 84),(R Z5200 u90 90)⟩⟩,⟨⟨⟨Z387,(R Z5510 u93 93),Z387,Z387⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),(R Z6885 u70 70),(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,Z3245,(R Z4828 u76 76)⟩,⟨⟨(R u7 Z720 7),(R (R Z5647 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2402,(R (R Z7078 u80 80) u108 108),Z2402,Z2402⟩,Z3589,(R Z4948 u90 90)⟩,⟨⟨Z1088,(R Z5792 u107 107),Z1088,Z1088⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R (R Z7713 u88 88) u99 99) u104 104),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3833,(R Z5072 u84 84)⟩,⟨⟨Z1563,(R Z6164 u116 116),Z1563,Z1563⟩,(R u121 Z2951 121),(R Z4311 u90 90),(R Z5268 u107 107)⟩⟩,⟨⟨⟨Z456,(R Z5545 u93 93),Z456,Z456⟩,⟨(R Z2160 u34 34),(R (R Z6906 u70 70) u88 88),(R Z2160 u34 34),(R Z2160 u34 34)⟩,Z3326,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120)⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2454,Z7179,Z2454,Z2454⟩,Z3644,Z4990⟩,⟨⟨(R u7 Z1141 7),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2748,Z3876,(R Z5138 u84 84)⟩,⟨⟨(R u1 Z1672 1),(R (R Z6330 u80 80) u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3018,(R (R Z4543 u56 56) u120 120),Z5302⟩⟩,⟨⟨⟨(R (R Z572 u4 4) u28 28),(R Z5567 u93 93),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z2254,(R (R (R Z6939 u70 70) u80 80) u99 99),Z2254,Z2254⟩,Z3430,(R Z4904 u84 84)⟩,⟨⟨Z882,Z5749,Z882,Z882⟩,⟨(R u57 Z2518 57),(R Z7254 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3722,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5840 u56 56) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u126 Z2803 126),(R Z4047 u76 76),(R (R Z5160 u84 84) u107 107)⟩,⟨⟨(R u98 (R Z1763 u66 66) 98),Z6460,(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4711 u56 56) u120 120),(R Z5341 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5391 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1949 u34 34),(R Z6652 u99 99),(R Z1949 u34 34),(R Z1949 u34 34)⟩,(R u126 Z3200 126),(R (R Z4788 u76 76) u90 90)⟩,⟨⟨Z684,(R (R Z5614 u56 56) u120 120),Z684,Z684⟩,⟨(R u62 Z2351 62),Z7050,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3533,Z4932⟩,⟨⟨Z1046,Z5773,Z1046,Z1046⟩,⟨(R Z2608 u116 116),(R (R (R Z7469 u80 80) u99 99) u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3795,(R (R Z5051 u56 56) u120 120)⟩,⟨⟨Z1464,(R Z6029 u70 70),Z1464,Z1464⟩,(R u57 Z2939 57),(R Z4187 u84 84),(R Z5207 u90 90)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z2089 57),(R Z6889 u70 70),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3258,(R Z4849 u76 76)⟩,⟨⟨Z768,Z5652,Z768,Z768⟩,⟨Z2406,(R (R Z7132 u28 28) u104 104),Z2406,Z2406⟩,Z3595,(R Z4969 u93 93)⟩,⟨⟨Z1107,(R Z5797 u107 107),Z1107,Z1107⟩,⟨Z2675,(R (R Z7763 u28 28) u108 108),Z2675,Z2675⟩,Z3858,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩,⟨⟨(R u91 Z1586 91),Z6244,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2958 121),(R Z4391 u93 93),(R (R Z5274 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z490 u66 66) u76 76) u90 90),(R Z5550 u93 93),(R (R (R Z490 u66 66) u76 76) u90 90),(R (R (R Z490 u66 66) u76 76) u90 90)⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z6912 u70 70) u104 104),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3372,(R Z4879 u76 76)⟩,⟨⟨(R u65 Z847 65),Z5726,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2472,(R (R Z7192 u28 28) u80 80),Z2472,Z2472⟩,Z3651,Z5005⟩,⟨⟨(R u7 Z1149 7),(R (R Z5820 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2761,Z3880,(R (R (R Z5145 u56 56) u84 84) u120 120)⟩,⟨⟨(R u98 (R u65 Z1695 65) 98),(R Z6340 u80 80),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R u57 Z3029 57),Z4587,(R (R Z5310 u56 56) u120 120)⟩⟩,⟨⟨⟨Z621,(R Z5576 u93 93),Z621,Z621⟩,⟨Z2295,(R (R Z6975 u70 70) u99 99),Z2295,Z2295⟩,Z3451,(R Z4910 u84 84)⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5753 u107 107),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u121 Z2542 121),(R Z7261 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3741,(R Z5025 u107 107)⟩,⟨⟨(R u91 Z1368 91),Z5849,(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u126 Z2816 126),Z4071,(R (R (R Z5169 u56 56) u84 84) u120 120)⟩,⟨⟨Z1791,Z6484,Z1791,Z1791⟩,(R (R Z3121 u108 108) u116 116),(R (R Z4735 u76 76) u90 90),(R (R Z5364 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1986 7),(R Z6678 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3206 126),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120)⟩,⟨⟨(R (R Z703 u70 70) u110 110),(R Z5623 u107 107),(R (R Z703 u70 70) u110 110),(R (R Z703 u70 70) u110 110)⟩,⟨(R u62 Z2360 62),(R Z7064 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3547,(R Z4939 u90 90)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5778,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2623,(R (R (R Z7479 u80 80) u104 104) u108 108),Z2623,Z2623⟩,Z3806,(R (R Z5059 u84 84) u93 93)⟩,⟨⟨(R Z1472 u30 30),(R (R Z6044 u70 70) u80 80),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u57 Z2943 57),Z4223,(R Z5234 u93 93)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z5534 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z2119 121),(R (R Z6894 u70 70) u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3293 126),(R (R (R Z4856 u56 56) u76 76) u120 120)⟩,⟨⟨Z777,Z5711,Z777,Z777⟩,⟨Z2413,(R Z7158 u104 104),Z2413,Z2413⟩,Z3611,(R Z4975 u93 93)⟩,⟨⟨(R (R Z1125 u70 70) u88 88),(R Z5803 u107 107),(R (R Z1125 u70 70) u88 88),(R (R Z1125 u70 70) u88 88)⟩,⟨Z2719,(R (R Z7787 u104 104) u108 108),Z2719,Z2719⟩,Z3862,(R (R Z5105 u84 84) u93 93)⟩,⟨⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6272,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2964 121),Z4427,(R Z5284 u107 107)⟩⟩,⟨⟨⟨Z515,(R (R Z5557 u93 93) u107 107),Z515,Z515⟩,⟨Z2207,(R (R Z6925 u70 70) u99 99),Z2207,Z2207⟩,Z3384,(R Z4890 u76 76)⟩,⟨⟨Z859,Z5732,Z859,Z859⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R Z7197 u80 80) u104 104),(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,Z3691,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R (R Z1205 u8 8) u56 56),(R (R Z5825 u56 56) u120 120),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,Z2770,Z3885,(R Z5149 u84 84)⟩,⟨⟨(R u100 (R u98 Z1740 98) 100),Z6400,(R u100 (R u98 Z1740 98) 100),(R u100 (R u98 Z1740 98) 100)⟩,(R u121 Z3046 121),Z4623,(R (R Z5329 u90 90) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z5583 u93 93),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z2318,(R (R Z6995 u28 28) u70 70),Z2318,Z2318⟩,Z3458,(R Z4914 u84 84)⟩,⟨⟨Z940,(R Z5757 u107 107),Z940,Z940⟩,⟨(R u121 Z2550 121),(R (R Z7283 u104 104) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3759,Z5030⟩,⟨⟨(R u91 Z1374 91),(R (R Z5854 u56 56) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,Z2837,Z4091,(R Z5181 u84 84)⟩,⟨⟨Z1897,(R Z6512 u88 88),Z1897,Z1897⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4748 u56 56) u76 76) u120 120),(R Z5371 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19122 ok19122)
