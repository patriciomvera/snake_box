import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s12304 : Store4 := (node (node (node (node (node (lf 155659) (lf 66527500738601) (lf 5771804696) (lf 9372062984415078187066)) (node (lf 57727649128487) (lf 1007725) (lf 1026906483658752028) (lf 139653278580836)) (node (lf 175926222913568) (lf 3424597) (lf 126450682740776) (lf 118753161674772)) (node (lf 66526426767385) (lf 11543085067) (lf 589876) (lf 4698177572))) (node (node (lf 46731190542357) (lf 7315693613) (lf 126450682920984) (lf 14630469704)) (node (lf 11068262641749675245580) (lf 3211535) (lf 8412580074508629049372) (lf 5368872972)) (node (lf 48933703852101) (lf 3506533) (lf 15033172008) (lf 127550328700948)) (node (lf 6241869901) (lf 1144016568389681163) (lf 139646433148980) (lf 118753162035238))) (node (node (lf 1261056276323049492) (lf 1859795) (lf 1026943867054456856) (lf 15301640268)) (node (lf 11437512780695877238806) (lf 3457321) (lf 8265123215508996046876) (lf 5368971276)) (node (lf 6107619411) (lf 3441021) (lf 94563100704812) (lf 104465953177622)) (node (lf 17047478490) (lf 1144037459110920203) (lf 139646433034294) (lf 118759604551760))) (node (node (lf 1286298) (lf 16712130791) (lf 1026906483658653724) (lf 15033172054)) (node (lf 1581229) (lf 3506491) (lf 1026915279751708712) (lf 3221405716)) (node (lf 48934106603593) (lf 85765396856843) (lf 8634103141776224976940) (lf 4698013728)) (node (lf 107598678076773038304280612) (lf 4832165912) (lf 1144039658134208566) (lf 107598678076773038304280612)))) (node (node (node (lf 188423) (lf 136355080093924) (lf 105558888153112) (lf 12885606464)) (node (lf 58827831877675) (lf 2089087) (lf 1144000075715215388) (lf 8254783500)) (node (lf 55531042054213) (lf 3359067) (lf 12482723880) (lf 118753161691156)) (node (lf 16644833497) (lf 5771788299) (lf 123151745384500) (lf 5369282596))) (node (node (lf 47830433718291) (lf 1007735) (lf 1008922871206674456) (lf 15435874376)) (node (lf 7449468967) (lf 3277079) (lf 981870486714155036) (lf 3221405708)) (node (lf 1786059) (lf 3375481) (lf 15435874344) (lf 111056043720724)) (node (lf 6510321693) (lf 12885426187) (lf 15301640244) (lf 4698177584))) (node (node (lf 14631010459) (lf 958565) (lf 1144039658134208536) (lf 1117009263874195540)) (node (lf 2031801) (lf 3391797) (lf 123155772080156) (lf 909820588183601164)) (node (lf 102762974726248130400632852) (lf 3359103) (lf 102266124582956) (lf 101165404782618)) (node (lf 12986944728738600517664) (lf 85764591550488) (lf 622646) (lf 127550328717380))) (node (node (lf 53330676293661) (lf 1693419988264583272) (lf 7822194192156302082076) (lf 15435874390)) (node (lf 35738356244535) (lf 3440961) (lf 1144008871808172072) (lf 84664811470868)) (node (lf 66526963769431) (lf 85767678558219) (lf 136350985551916) (lf 104465953177632)) (node (lf 15571132642) (lf 864785690750451736) (lf 864793388137316410) (lf 15571132642)))) (node (node (node (lf 221195) (lf 16644907236) (lf 116553870278680) (lf 136352327729216)) (node (lf 15704998059) (lf 140204243271870) (lf 981870486713974812) (lf 2147647500)) (node (lf 98530627489893313900199942) (lf 3408225) (lf 123151745384488) (lf 12348588052)) (node (lf 104576584825608357357895706) (lf 119852807667723) (lf 116554004594740) (lf 127550328799268))) (node (node (lf 84023517438318590189256710) (lf 1007715) (lf 1117009263874179096) (lf 1026937269984591948)) (node (lf 3959857203) (lf 3522841) (lf 8412670146501176623132) (lf 84666958954508)) (node (lf 42336231399437) (lf 3473785) (lf 94561624293420) (lf 4563714070)) (node (lf 1826911) (lf 14227767307) (lf 16643981364) (lf 118753161953328))) (node (node (lf 18143888236565) (lf 8121147495) (lf 85765396955164) (lf 123159530176596)) (node (lf 11585104751532957909034) (lf 3522869) (lf 94561490010152) (lf 12348686348)) (node (lf 14497259730) (lf 3506559) (lf 1026915279751970860) (lf 101165404815386)) (node (lf 1843422) (lf 954848888546885656) (lf 119852807929910) (lf 118753162035270))) (node (node (lf 55528357437477) (lf 136905708339416) (lf 94568469331996) (lf 125358956118106)) (node (lf 69823216705591) (lf 3547567) (lf 116553870114856) (lf 84667764260884)) (node (lf 66526426882073) (lf 1144000075715018763) (lf 5771804724) (lf 1044953867785797664)) (node (lf 1108016365787996386) (lf 3624304664) (lf 1144016568389828666) (lf 1108016365787996386)))) (node (node (node (lf 1206988891270258698) (lf 7315742821) (lf 589848) (lf 14227767368)) (node (lf 24741897609229) (lf 3514795) (lf 10469425180) (lf 12348194828)) (node (lf 57729259987013) (lf 3539297) (lf 125351037157416) (lf 4698177556)) (node (lf 122060489244874) (lf 954865381221548043) (lf 14227767348) (lf 12348686374))) (node (node (lf 48930482233365) (lf 811059) (lf 704536) (lf 14630469708)) (node (lf 11363716796102272647188) (lf 3490077) (lf 981870486714236956) (lf 3221487628)) (node (lf 12396644407632502292552) (lf 3219847) (lf 1008900880973856812) (lf 4563795990)) (node (lf 69825364451415) (lf 1008926169741606923) (lf 105558217064502) (lf 111063023042628))) (node (node (lf 10478164982626875818004) (lf 8523800631) (lf 85767007567900) (lf 136353669906516)) (node (lf 105015911276699) (lf 3522871) (lf 94563100622888) (lf 5369282572)) (node (lf 48934106488855) (lf 119852807421963) (lf 11543429164) (lf 127550328438816)) (node (lf 15504023779) (lf 10469212184) (lf 1008926169741606966) (lf 15504023779))) (node (node (lf 56628003282983) (lf 1040507) (lf 85767007666204) (lf 136354475212896)) (node (lf 17047224511) (lf 3260743) (lf 139646432870440) (lf 4697882644)) (node (lf 66526426865737) (lf 837764092583575563) (lf 864793387331960884) (lf 12348588068)) (node (lf 57731273498665) (lf 126450682724376) (lf 123157785346106) (lf 57731273498665))))) (node (node (node (node (lf 548875) (lf 57731139051561) (lf 119852807667736) (lf 12885491776)) (node (lf 57727649128485) (lf 1007709) (lf 1035913683047710748) (lf 136354877866086)) (node (lf 4765294659) (lf 3490133) (lf 442408) (lf 12348342292)) (node (lf 136904298930389) (lf 102258474123275) (lf 139646433034292) (lf 5369266212))) (node (node (lf 46732801155093) (lf 7315497005) (lf 622616) (lf 15033172040)) (node (lf 11068532859376786243596) (lf 3244303) (lf 105563585773596) (lf 118753161543692)) (node (lf 57729796874309) (lf 3285391) (lf 15301640232) (lf 5369282580)) (node (lf 6241869853) (lf 954868679756480523) (lf 14630469684) (lf 101166478655530))) (node (node (lf 1269787) (lf 1728691) (lf 15033171992) (lf 16643981388)) (node (lf 1573049) (lf 3457325) (lf 8412697168098940895260) (lf 12348325900)) (node (lf 14698586323) (lf 3473789) (lf 981879282806997036) (lf 12348686358)) (node (lf 1843297) (lf 15435874315) (lf 123151745384502) (lf 1044953873154637912))) (node (node (lf 2214846487) (lf 17114783975) (lf 10469310492) (lf 1117015860944044118)) (node (lf 1581213) (lf 3522875) (lf 1035922479140667432) (lf 12348211220)) (node (lf 66526426882133) (lf 837755296490422283) (lf 125355869110316) (lf 5369102368)) (node (lf 107598678058756990325784612) (lf 116553870016536) (lf 15704342582) (lf 107598678058756990325784612)))) (node (node (node (lf 319495) (lf 136355080093924) (lf 1026926274868150296) (lf 119859653066816)) (node (lf 129205167038635) (lf 14093884496544902529086) (lf 85767007682588) (lf 8255045654)) (node (lf 55531042086981) (lf 3391835) (lf 12885426216) (lf 12348424212)) (node (lf 1794139) (lf 119852807651339) (lf 125351037075508) (lf 118753161953316))) (node (node (lf 47830836387863) (lf 974947) (lf 1026937269984591896) (lf 15704342600)) (node (lf 35737416605737) (lf 3408153) (lf 1026906483658948636) (lf 84664811470860)) (node (lf 1917131) (lf 3408249) (lf 16643981352) (lf 118753162035220)) (node (lf 6241820749) (lf 1144019866924613643) (lf 1117018059967332404) (lf 5369266224))) (node (node (lf 119859250954395) (lf 958549) (lf 15704342552) (lf 1144030862041071700)) (node (lf 16644571321) (lf 3424565) (lf 125354795368476) (lf 12348424204)) (node (lf 102762974726246480931749908) (lf 3383707) (lf 105564659515436) (lf 84666959003674)) (node (lf 12986944727638820388896) (lf 774704900767711256) (lf 139646433067062) (lf 118753162035268))) (node (node (lf 53330676293657) (lf 1693419988264583256) (lf 8043555121041219354652) (lf 16643981398)) (node (lf 69823350956091) (lf 3473729) (lf 3624304680) (lf 101165404733460)) (node (lf 53332287348761) (lf 981870486713761803) (lf 105557411676212) (lf 12348686368)) (node (lf 1876194) (lf 94563100622872) (lf 9150449853951027707962) (lf 1876194)))) (node (node (node (lf 352267) (lf 131407411962059) (lf 5771952152) (lf 9372062987713613070400)) (node (lf 1417261) (lf 140204243140798) (lf 1008892084880850972) (lf 2416082956)) (node (lf 98531217785703672605851654) (lf 3440993) (lf 125351037075496) (lf 12348604436)) (node (lf 104576584816600607743361050) (lf 123151745204235) (lf 981901273039798324) (lf 12348424230))) (node (node (lf 18143619768341) (lf 1007699) (lf 119852807929880) (lf 14227767372)) (node (lf 3959873587) (lf 3375389) (lf 8486457122796149047324) (lf 84667093172236)) (node (lf 44535388872717) (lf 3506553) (lf 864785690750517292) (lf 4697931798)) (node (lf 53332690034775) (lf 1144030862041055243) (lf 102259682132022) (lf 127550328717360))) (node (node (lf 18143888236557) (lf 8121147479) (lf 85765531172892) (lf 9150593983432754987092)) (node (lf 11585104751532957909018) (lf 3359031) (lf 94561624227880) (lf 4698177548)) (node (lf 1745106) (lf 3539327) (lf 1053936877918847020) (lf 2550431776)) (node (lf 1843416) (lf 85767678558232) (lf 123151745466422) (lf 127550328799302))) (node (node (lf 55528894308389) (lf 136905708339384) (lf 85765531271196) (lf 136354072559706)) (node (lf 140200686117051) (lf 3195205) (lf 123151745187880) (lf 2416181268)) (node (lf 53332287332425) (lf 4832165899) (lf 119852807667764) (lf 12348342308)) (node (lf 135255501365474) (lf 116553870114840) (lf 116560715481146) (lf 135255501365474)))) (node (node (node (lf 9961593105864873558022) (lf 7315742797) (lf 136347495497752) (lf 123151745466440)) (node (lf 26941055082509) (lf 3547567) (lf 8412553052910864777244) (lf 4563566604)) (node (lf 48933703852103) (lf 3391845) (lf 704552) (lf 111055641018388)) (node (lf 122060489244826) (lf 102260353220619) (lf 1117009263874179124) (lf 127555697704998))) (node (node (lf 10330573015638421454868) (lf 679987) (lf 136347495612440) (lf 1026943867054456908)) (node (lf 1387172460461588500) (lf 3522845) (lf 1035913683047989276) (lf 12348293132)) (node (lf 1728595) (lf 3375485) (lf 11543150636) (lf 4698013718)) (node (lf 69825364418639) (lf 14630469643) (lf 12885426230) (lf 12348686404))) (node (node (lf 10478164982626875817996) (lf 7986798647) (lf 954848888546983964) (lf 139652204838996)) (node (lf 1581243) (lf 3359035) (lf 954857684640038952) (lf 127550328717324)) (node (lf 103367511432038939215151126) (lf 123151744958475) (lf 1116987273641639980) (lf 3221536800)) (node (lf 15772459235) (lf 1116978477548142616) (lf 14630469686) (lf 15772459235))) (node (node (lf 56628540153895) (lf 1007723) (lf 954848888547082268) (lf 139653010145376)) (node (lf 1581121) (lf 3211601) (lf 105557411676200) (lf 5368971284)) (node (lf 48933972287513) (lf 954857684640038923) (lf 102259682132020) (lf 12348686372)) (node (lf 66527500755017) (lf 426008) (lf 8634103149472806371386) (lf 66527500755017))))) (node (node (node (node (lf 548883) (lf 66527500509225) (lf 442392) (lf 1144019866924712000)) (node (lf 10920940892388331929636) (lf 893021) (lf 10469408796) (lf 136355146301546)) (node (lf 46734412161093) (lf 3539285) (lf 864793387331960872) (lf 4563714068)) (node (lf 15034163412) (lf 105557411659787) (lf 116553870311476) (lf 118753161936932))) (node (node (lf 46732801187861) (lf 1957999) (lf 116554004594712) (lf 1117015860944044104)) (node (lf 1417386) (lf 3195157) (lf 10469572636) (lf 127550328307724)) (node (lf 57730333745221) (lf 3482023) (lf 1117018059967332392) (lf 118753161953300)) (node (lf 6510321749) (lf 981890277923356683) (lf 1026943867054456884) (lf 12348686384))) (node (node (lf 50031738724379) (lf 135255098540210) (lf 1117015860944044056) (lf 1008922871206690900)) (node (lf 16644571321) (lf 3211569) (lf 119857237147676) (lf 127550328438796)) (node (lf 1744981) (lf 3506557) (lf 1026915279751790636) (lf 127555697704982)) (node (lf 53332689952801) (lf 16643981323) (lf 125351037075510) (lf 5369282628))) (node (node (lf 35736342732825) (lf 2039929) (lf 774704901304713244) (lf 15301640278)) (node (lf 1417373) (lf 3375425) (lf 11543085096) (lf 4697800724)) (node (lf 48934106603545) (lf 864776894657298443) (lf 9150611975841031946284) (lf 118753161773088)) (node (lf 107598678076773038304034852) (lf 327704) (lf 16643981366) (lf 107598678076773038304034852)))) (node (node (node (lf 581639) (lf 15638249700) (lf 12885426200) (lf 8412724209487914467392)) (node (lf 12483657899) (lf 14093884496544902398014) (lf 954848888547098652) (lf 12349038624)) (node (lf 11953868503918762827842) (lf 3490139) (lf 589864) (lf 118753161773076)) (node (lf 104576584825608357357961290) (lf 425995) (lf 622644) (lf 127550328717348))) (node (node (lf 47832447000599) (lf 974931) (lf 1035944469373550616) (lf 16643981384)) (node (lf 11215908654132681343016) (lf 3424537) (lf 10469605404) (lf 765696601867108364)) (node (lf 44535388921925) (lf 3424633) (lf 17046683688) (lf 127550328799252)) (node (lf 6241820701) (lf 116554004594699) (lf 1144039658134208564) (lf 127550328700976))) (node (node (lf 14631256219) (lf 958517) (lf 16643981336) (lf 119860995244116)) (node (lf 16644571321) (lf 3473717) (lf 128653330300956) (lf 12348588044)) (node (lf 102762974726248130400518164) (lf 3408255) (lf 11543314476) (lf 84667093221402)) (node (lf 15101313240) (lf 85765531074584) (lf 981901273039798326) (lf 127550328799300))) (node (node (lf 10625756950164884652056) (lf 1693419988130267224) (lf 8264916049926136627228) (lf 17046683734)) (node (lf 35738356211743) (lf 3506497) (lf 102258474123304) (lf 84666958954516)) (node (lf 66526426882121) (lf 1008892084880637963) (lf 5100716084) (lf 127555697704992)) (node (lf 1892455) (lf 954857684640038936) (lf 12482838586) (lf 1892455)))) (node (node (node (lf 614411) (lf 130857656139978) (lf 123151745351704) (lf 622664)) (node (lf 26941055131685) (lf 3195139) (lf 1026906483658768412) (lf 2550300684)) (node (lf 44535120453701) (lf 3490145) (lf 622632) (lf 12348686356)) (node (lf 104576584825607806998102042) (lf 442379) (lf 1026937269984591924) (lf 12348588070))) (node (node (lf 48929945346069) (lf 1007667) (lf 123151745466392) (lf 136347495612492)) (node (lf 1387172460461703204) (lf 3391773) (lf 116558702215196) (lf 84667764260876)) (node (lf 5436465223) (lf 3539321) (lf 94563100688428) (lf 5369020438)) (node (lf 69825498701915) (lf 704523) (lf 981886979388424246) (lf 118753162035248))) (node (node (lf 15944730714125) (lf 8121147447) (lf 837755296490520604) (lf 125358553464916)) (node (lf 11585104751532957843482) (lf 3408183) (lf 837764092583575592) (lf 5369266188)) (node (lf 1769685) (lf 3624075275) (lf 11543347244) (lf 3221520416)) (node (lf 6913040483) (lf 1026906483658555416) (lf 125351037157430) (lf 1044953867785797702))) (node (node (lf 55528894341157) (lf 136905708208312) (lf 837755296490618908) (lf 139652607492186)) (node (lf 12886466746) (lf 3211591) (lf 426024) (lf 12348293140)) (node (lf 66526963769429) (lf 116553870016523) (lf 125351036895284) (lf 101166478606372)) (node (lf 1908841) (lf 119852807651352) (lf 9150539925943575281722) (lf 1908841)))) (node (node (node (lf 1543675923) (lf 7315742765) (lf 116553870311448) (lf 704584)) (node (lf 59926672416805) (lf 3195149) (lf 102265050841116) (lf 4697784332)) (node (lf 57729796874311) (lf 3424613) (lf 14630469672) (lf 5369266196)) (node (lf 6510321755) (lf 981886979388424203) (lf 119852807929908) (lf 118753161936934))) (node (node (lf 1261056275853262868) (lf 2023651) (lf 1008926169741606936) (lf 15033172044)) (node (lf 11437512784544503578662) (lf 3178785) (lf 1116978477548617756) (lf 4563664908)) (node (lf 5839167571) (lf 3391869) (lf 1116987273641361452) (lf 5369102358)) (node (lf 140202833862875) (lf 1144034160575987723) (lf 1116998268757737526) (lf 12348686406))) (node (node (lf 10478164980977407000588) (lf 7986667575) (lf 85767678656540) (lf 1008926169741606998)) (node (lf 1532077) (lf 3391803) (lf 981879282806915112) (lf 118753162035212)) (node (lf 1777753) (lf 196619) (lf 119858310889516) (lf 127550328455200)) (node (lf 15772475619) (lf 94560953106456) (lf 1035953265466703926) (lf 15772475619))) (node (node (lf 26940786663461) (lf 1007707) (lf 981870486713958428) (lf 126459138850916)) (node (lf 175926223028272) (lf 3244369) (lf 119852807667752) (lf 127550328406036)) (node (lf 53332287234073) (lf 94563771711499) (lf 12482723892) (lf 122058139484196)) (node (lf 66527500754985) (lf 136347495333912) (lf 125356808634426) (lf 66527500754985))))) (node (node (node (node (lf 9518817198302440800262) (lf 136904835916005) (lf 12482723864) (lf 116561118134336)) (node (lf 1333122667527872548) (lf 1711434936395595868) (lf 1116978477548339228) (lf 139654620758136)) (node (lf 55530505183301) (lf 3490135) (lf 1026922976333217832) (lf 5369020436)) (node (lf 16644776148) (lf 116553870114827) (lf 119852807847988) (lf 127550328700964))) (node (node (lf 10182981046451145187346) (lf 140203773485287) (lf 981901273039798296) (lf 15301640264)) (node (lf 3288719399) (lf 3227927) (lf 954848888547278876) (lf 2550317068)) (node (lf 57730333810761) (lf 3252619) (lf 1144039658134208552) (lf 127550328717332)) (node (lf 6510321741) (lf 1008911876090232843) (lf 15033172020) (lf 127555697705008))) (node (node (lf 12483526811) (lf 991349) (lf 15301640216) (lf 14227783764)) (node (lf 16644571321) (lf 3375413) (lf 8412724189696705167388) (lf 101166478606348)) (node (lf 102762974726248130400632900) (lf 3539325) (lf 11543167020) (lf 84664811520026)) (node (lf 12986944728738600517712) (lf 17046683659) (lf 126450682921014) (lf 118753161953348))) (node (node (lf 53328528777241) (lf 13872496543863466164312) (lf 774704902915325980) (lf 1144039658134208598)) (node (lf 1564735) (lf 3408193) (lf 1116987273641295912) (lf 118753161560084)) (node (lf 53332287348809) (lf 954848888546885643) (lf 9371972904725949218860) (lf 127550328537120)) (node (lf 15571132642) (lf 94561490010136) (lf 1144050653250650166) (lf 15571132642)))) (node (node (node (lf 106507) (lf 16644907238) (lf 5100863512) (lf 125357211287616)) (node (lf 15704883371) (lf 140204243271902) (lf 85767678771228) (lf 1476558860)) (node (lf 56630687899719) (lf 3539291) (lf 116553870311464) (lf 104465953177620)) (node (lf 104576584825608357357961242) (lf 139646432870411) (lf 136347495530548) (lf 118753162035236))) (node (node (lf 47832447049751) (lf 974899) (lf 14227767320) (lf 17046683720)) (node (lf 3691421747) (lf 3490073) (lf 8043735265026314502172) (lf 101165404733452)) (node (lf 44535388921869) (lf 3449251) (lf 1144050653250650152) (lf 2550398998)) (node (lf 6241755165) (lf 981901273039798283) (lf 15704342580) (lf 5369282608))) (node (node (lf 1286173) (lf 8523817079) (lf 774704900767809564) (lf 8412724220483030745172)) (node (lf 1531963) (lf 3506485) (lf 136349911810076) (lf 111063023042572)) (node (lf 14497259730) (lf 3441023) (lf 981879282807177260) (lf 84667764310042)) (node (lf 15101313240) (lf 85767007469592) (lf 14227767350) (lf 1044953867785797700))) (node (node (lf 29140078370853) (lf 136904835801273) (lf 8412490002516081475612) (lf 123159932829786)) (node (lf 69823350956087) (lf 3522881) (lf 5100699688) (lf 84667093172244)) (node (lf 48934106505241) (lf 10469212171) (lf 116553870131252) (lf 118753162035232)) (node (lf 57731273252903) (lf 11543085080) (lf 1026922976333365306) (lf 57731273252903)))) (node (node (node (lf 42334217805837) (lf 130857656139946) (lf 125351037042712) (lf 1008922871206674504)) (node (lf 26941055131661) (lf 3449251) (lf 1035913683047727132) (lf 3221389324)) (node (lf 48933166964805) (lf 3514795) (lf 14227767336) (lf 127555697704980)) (node (lf 122610245001371) (lf 864793387331960843) (lf 1035944469373550644) (lf 12348604454))) (node (node (lf 48930482233367) (lf 811091) (lf 125351037157400) (lf 1026940568519524428)) (node (lf 1387172460461703188) (lf 3440925) (lf 9150539909450900865052) (lf 2416181260)) (node (lf 53331750395977) (lf 3187075) (lf 954857684640104492) (lf 118753161691158)) (node (lf 69825498701911) (lf 139646433148939) (lf 1116994970222805046) (lf 127550328799280))) (node (node (lf 18143888187405) (lf 8523800663) (lf 864776894657396764) (lf 126458065109076)) (node (lf 11585104749883086422042) (lf 3424567) (lf 864785690750451752) (lf 127550328700940)) (node (lf 52232775720983) (lf 105557411430411) (lf 116559775957036) (lf 12348325920)) (node (lf 7181475939) (lf 1035913683047514136) (lf 704566) (lf 1044953867785797712))) (node (node (lf 56627600613411) (lf 136904768684216) (lf 864776894657495068) (lf 125359358771296)) (node (lf 139650863194298) (lf 3227975) (lf 136347495333928) (lf 4563664916)) (node (lf 53332287332377) (lf 327691) (lf 442420) (lf 12348424228)) (node (lf 66527500755045) (lf 125351036878872) (lf 119859250413626) (lf 66527500755045)))) (node (node (node (lf 29139004497941) (lf 7315693645) (lf 125351037075480) (lf 136347495612488)) (node (lf 59926403915789) (lf 3162383) (lf 864776896133988380) (lf 111055640625164)) (node (lf 57730333745223) (lf 3457381) (lf 1026943867054456872) (lf 118753161936916)) (node (lf 6241869909) (lf 12482723851) (lf 704564) (lf 118753161953318))) (node (node (lf 1261056276323049494) (lf 2023603) (lf 14630469656) (lf 1053967664244621388)) (node (lf 11437512784544503578646) (lf 3211553) (lf 1144000075715493916) (lf 4697882636)) (node (lf 6107603027) (lf 3416479) (lf 1144008871808237612) (lf 118753161773078)) (node (lf 15034212570) (lf 15033171979) (lf 589878) (lf 111063023091786))) (node (node (lf 10478164982626875768844) (lf 17114800375) (lf 1008892084880736284) (lf 14630469718)) (node (lf 1532061) (lf 3440955) (lf 1008900880973791272) (lf 127550328799244)) (node (lf 53332287348821) (lf 139646432641035) (lf 8412724198492798189612) (lf 4563796000)) (node (lf 107598678076773038304280644) (lf 3489988632) (lf 15301640246) (lf 107598678076773038304280644))) (node (node (lf 57727112241189) (lf 1007675) (lf 1008892084880834588) (lf 136354743648356)) (node (lf 175926223028256) (lf 3391829) (lf 125351036895272) (lf 12348325908)) (node (lf 66526963769369) (lf 981879282806915083) (lf 12885426228) (lf 127555697704996)) (node (lf 66527500738633) (lf 116553870131224) (lf 136351925076026) (lf 66527500738633))))))
set_option maxRecDepth 524288 in
private def p12304 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x217e03a885f0fb121ee18182fc908f20ac17e474d84a221ea31fc0af016915863a68286843b086410e45538ac2088410f85528ac31584111863e843b087410d8550866f01a419b4801908e2002385c0ef0e1521ee0fb826890e3093419e431d863a078242fc0af10bd110603480650881202643884a08617094c40441c78616071a05cc0af01710a2e12c80ef05151ffe13f824d0ffd21d6181832082c7058c0bc861c90d7058c2cf480184d60cac16482f710d51c2e1658834882709e443a417782ee104a381c70b0e0601f437f40d781ae2004161432382120c8a43cc4cf004a196243bc7ef016d21d6178832b064d21ce195826690e3019c205486f905202ea436c25f052505ce0b9817502be187a209c17302be104a435c14910d308ec05b486784f2093c19e482f865a09b2404c169067907560fb81d4900f067440345d781de0c5a254c0110026035a17ec023105d0bee0cf81ad035612a217ac14303350bce0d18808827304e4179846500e611ba179c06f00e2120209cc44f08c201d4228410d824204cc09a810305f6175c17a80ad05e60bf4086817702710bee090813302ca05ac08682fb027121960b2816b02e2194a425c21f03bd075612881d5109609a218ac3150395218e06d804690c309040a9474d85a202ea17cc31f03c90aa612f82708063037c024400185f202b4154829d000200c235fc1d903cd1ace359874d00aa1afa359c05700a21aca42fc32b10bb0b2405a485b80e60b0a42cc2cb05b5215e12f8272829b008c0a64855827a051a429c31f01692146077831701fa0d4e1778352909f0b2405b41f383b207ca426c2e501fd175e08181170221084e109812a8b2b094c12a85d687ef0fdc2ca83d5004612c22cac01f004a10aa1fbc3f7090200842ca484b86560c6c0ef43098612016a424c263051d211e116822f1059211607780fe90630934418484384c209ca420c1ad004220ba363c09b0d8d20fe18a81c8907b0c0c0a346eb8dea1bac029869890770b2416d4839816e0b4419a826a863f0c7c1664837815e007c05b4835815e02da419c6f300a61a4a418c7e90585075e0eb81e08ffb09743fe482f827a05940a4482d829220ae05b882985a20c121a0c341063e077a14dc0bf053609a2413c27f05e11fce3f9834e90470b44411429b85360cd23ffc0b10ffd209619780be8d6b015c02886b4902f205c0a34823866a09a204fc24d05920bc404f80ba904304bc096869a903f030c13a4315862a0d0a00dc009003520763f782e8903716c427a82010b5120660c18814902f0c0c1a148158286053a409c2f70636077c11b81469023050c0a9480f81d60352406c2df0fde0b6a0e3c311038d201e0da819085f70bcc17d433983520ce209fc19f027d0d1e0a08194868b009402e433f82c60cf210bc2a30565022e045821681af02c406b433d865a09aa19cc011001e01a402d413f827e064a10ac1dd04290af60c581be852b0a5415e41138206044a19bc28705de03fa197c2d3058d0c961a18315038d0066053807d01360062107c26f041d00660078018862f09e4403419584fa06520c8c27d0321078e12481e2822700340894111801a0442018c009006102e612680b8816f093405b40bb849a02ea0a6c24b0299052e125814a8293092c0a440b5849a02d2134c24704d1064e13e8192831f09f40c740d784fe035a06ac27f01a9034e13f80d284db091c13641478496051a145c2790515079612481e483bf09240ef41e18492078216bc32f05ad0ab619782ac85e30cfc19e42b5867e0ad214ac33705290bbe17882ee85c70bc417142d185e20b4215dc2f105750ac617882b0862b0c5c18a430d862e0c32181c31706050ae618b82b8863f0c9418f42f386720bca143c347050d0d0e1a28286867b0cf4143434186860a1a162c341050d0b0e12682c4854f09f4406428d84f20a32150c2cd053f0c94161401b80360a9c0184295853e006a003c00700360a8414a480d833a05040d9818e864f091c1934351815604021a5c34d05bb0cfc16e433b84d20cb6143832b067e0cf2160c32505810c9e127826886170cfc1854307865e0cb217fc307062e0d4217bc33f05fd0b6e12680b1016d0a3612b81b705190b1605880b485470d2c16d429d8546006a056c32705ed006600c80ad053a0ce416242a7854e0c9c15142bf80e614ea150c33905410af615e806c854b0afc19c82a485b30cec143429b85360b62400c80105b5202e0d480670391202602280588feb1fd416d42c9867e0b2214bc32d052e0ba407e4299862a0a6417680fe900f0964146480580d603fa172c2e505a70d2c169480384f20a32165c2cb01fe0a5c1744349869220061a582c68fff02dc3f4c2870fd20b2a135c24704d51ff601680be8ff702bc03d80bc86030cbc180430986120d2c159429184be0a42157c299055d1fe6186831705c11fde1a583088feb0d2c19447f3852e0b5c05f47f1856e1fbe19782ca8fdb060c13847eb84b203bc05e43238496058409e814685530c8c154431d850e0c743f4c32f06811f9e2b480dd0bfd1f9612f82748fc7091c13481e106560c6e19f831a8fc30a1c161832506851f7e1a583488fbb091c129817104d51f6e0b186608fb3091c12a826a81a309fc05980e901a106360ce827d036605040c6408580f60212133c24704cd) (ReplayFast.packedGroup 6 0x9a20e4c31105ce01ac0e488048853039425241c98ca607221fac4a30afe007c206429d808a009414e418f808a063c16d415782ae109c01283f480b3068c02c82b705661fbc3fb886887fb0b6c032885287b70f6c25b8021003e166a1edc43107b600941fe411382261132209c0650d650a76442829c84271c3c3b480330e810666109819887f301442de428d81e20a321a2c1ad06890cfe007849e8497092c19f41bf832e06fa1f0c1a7021605d427b437381d20cee05987fc863f060c0a742a1848e104a14ec025035a0162051c017035e1f84051421580de01c42d4417b844e08520bbc17702f6185c214816f0c8900ee016803a8523089c148423984aa08c6123833a83c3088403a831b059208e40f0420f80c2037c4014097812e1b1a0f7c48303de008401283f883df10b400f859683bf0b1411881de8077007c01d861b106907b643e863883c701cc0f180ba83cf08c43f141e3863e078a0acc1590042008c2424159896a007c2cc415782ae12bc00f859282af0084011847c8227133c00f85b0801b002400686e4822319bc0da8674815b038c43140a7815e20e2031c0a1054202d2002c0bf02ae0c5a001c0ef0871000634e8697014e1a84348868f00c6002409a80010d46000c0f3869b0d260454002829d015a044c0888694800b0dcc03e869480071a5c00183e108d21a52001c6130d41000609a8063006e046c0ac800100060012000c0370236018c0ac8000822704d408a811283b7076c0f5411183da07bc10786a48003000408840a7814e1a52309c1150d3511a603e869287db10e440e887083f307e4375416982d2184a1e5c3cb07da11a4011846487db007c010853687970fb41e5802507cd12ce410871c87bf0f7c39481310d410f7e099812d0d3d006e1ef83e3004a0f22002c01b00020014088448387ae12cc01184828ddb048c3e842f380d20bca374c7d90fea034235ec01f024d0d4e1a985d68d771fe40c9433783520cda35bc25d005a2092359c0b1103d169641986e88aeb1adc3a380550de5157e3598574804f098c0ee8026843709ec10d81af05e10fc614281f1840207c21e6c3f107fe00941e6453984aa208c31f44f389e6169403885388a3f1c2c28f855e847308e405a432d865a1d32357c2210d5d12de25b8023090d1ac610086648d5f01d411744f7902621ca0f8c073045d009e11381f0803b0074031802683f31abc0fc84f68d5f015c27b46838d061dfc3d3807d0f351a0e341808300fe1e4a341c77701021dca1a9c353108919f633e805500a21af233ec6b100ae1d2a2bac5750d3916ae37680530ded15d637c80530ddd13de35d80510d5d07e602a874883ef07dc0fc852a89cf149427b807509cd151603780710b5507de33e81f70a4514c6298857500de1512298c07300e214c20fbc1f70a5119f60fe82010cf907e633f81f90d05224e101867e8d5b062c024469984ca0842069c0b301a5127e00980110d59079e019869883b3076410381e688131024035806907a510262048067093d066e0de819a909f008c42748538fe20bca117c853045608ba429c85304d1200601281ad100120fe0d4883e9123091c0d78412908f06c442380fe8fe709643f983168ca7039c329488f83ba022a446c2570fe60a32153c045054d222e0128834911302c4069488790c207aa000c009000120f6124883c882b0bf40588414910b1fc416d4839803e20e2441c1bd03a1207e40f85bc90ff01a40d481c885ff069c17f480382860132309c8030c251e8e058887e8eeb0cd413340fd812a03f2363c7a30d8e1dd218ac223026e069c18a487f81d6034a165c2cb0169200e30080e90bcd16f607580fe82d3220c2de406d80da05a22f5c06f058516f62f580f10b790d2e0758803069603520bbc17710fd220e07780eb0b6d0d3e16b834e9103030c13946478b1a04dc2c0416d8b3e05b42c0416382c6191c0b8842e90eb07fc2a6430b83fe080428642ff848e0c2a117c22f03c1056e12b802d0bae0bfc0ad466d840214b20c7c18f058d06ce0d9866c8693175c1a4863e83af01cc0eb482b80e20f7a0ebc63f063e075a40fc81d016d186e16482aa8aa7097c40f421d843a154a0f2c87503c91056011882a82f705ec30d81650829219e1238866831f1fdc0c7417b82c205ec21a415f82be187243fc64702ce1862432c1b1108f039c436482f8046211a31ec1ab0c791f6e0d38632867f094c19f465383620a4a324c0af04aa02f221cc0ab01f905ce21c817300da10c443286488873194c3ed84388ca71914329816d0c2d071e0ce81c6887318940b08662836b06dc0da865e838f0a9c0d981c6854b091c417416982d205c40c0861a82d310540b6843480db05a40bf8438804f009c152806c90fb04dc310486990d2063a43bc15d02a921c603780b490bb01bc31f480b836e202a093c127045208d441c48538fc60cac11c885c845f08bc42947c580ce0162385c07500e6137a31dc01f00ca1c2a19ec07500e6139a093c2470c750496123833c823f049c092811f0f8918ee43882c5045e21da28fc06f0a3d162e0ae88148b1316240d381a90955117e0d7845e8b1318ec0d784c688ff162c2c481af08fd162e0d381a908f112062c581af09010a5e14b8268907b08841784321907a0c8243dc0af027202d240bc24b102d0d0e125887b0685)) (q (ReplayFast.packedGroup 6 0xcac16484210b5d06ae039863e810f06ac202821b035616ec2bb818f0a06151c1368331058202ac03780868437063c10d80e5035615dc1368333055e1264032801f0081086e2dd81ab835602240c7825504ce0cac12383d90436108a0d5c243011206ac0c7825504ce0ccc157832b05920f3c14b883710ba11c2121c089031e0cb20d5c089031e0954133832b059206ac1e78333055e0ca41698243052f1214032803f005a167a121c837052e03a412143cf88c620dc27a40898112063c12a826706560b241f280e507de21741fd429784aa18fc14b807d0c91022622083cf031e0954133832905a60cac164845901ca037c044445990ba03942ac837301be1522220c3cf031e0954133832905a6146c1b983f581be14221e7c18f04aa099c19582c90a1615fc42e80e50a950cb612a826706560b240d541598946056421741ab8afe0fd441a4147844606ac0828146850706b41e7424381ba127211fc24308822024306417582ea0a0a0f3c22903cd011e11f8046800b095c0024281849a0cb20efc24903bd079e14081e6814f095405343d584fe20c2121c4a107aa01ac263419b8346161a023c243008e066a225c109020e107214cc6b10a350a4614c81af05210f3e0d583ce8843133441b844a87e70fcc23d81ab08f10fce0d681af0b090cee23081af0a250c862e281af09290c262ef82010a050bce12982550ba90a3e1ea81af083d094612a82510bb905fe147817f09610aa630280e90be107ee0fd81a9035e170a152c45f0a2206a422c428f835a06ac25541fb8916069c24941d783f606b40eb418f851e063a149c1af0841066611e8198816b099405a4047837a011a044c5af0a7615fc044857c808f011c1494299898606842554291834618da147c30b03ea1afa116c06f0a19051e0a3822c84670b1c16987ea828f08cc0a3408981121ba20ccc241037a0664147421984321f6c3284219834a18f20fec1ab0c7107ee28781af08b5075e0d58458831f063c28681fd0c51063e10281fb0a5105fe0d7863081e709fc079413190d60fcc0b88590825f050409740a38446028a097c1a3031d03ce13d85fa816b185c2df801d01e60cac16486270b0202bc05a80730a19034e07887df0546034c18b4127805a2232069c1b101a6010c17a40f384d20c9c12a85c080b30c240c9401d8b7e0074252841900b2188c2c0861d0077019c0b5803a80b3189c098832100b2049c20c801d094a16fc12f81830fda0aa40fa850d0b02075c07982910c55049e02c801d0642189c093862d094a068c31080e1102a15340ae85bf10be1602079c61d01ce03cc2f6833b05aa0b740698043008a04bc31041278c4e04c400e862d094a049c2c04131854a0162093c4190d7a05c430e40cb805a1d1202cc0cb0aa60164065801d024e189c252862d0a7e188c20c817f0532189410c822703ee08243b8412780b2032c2d281310c4e186431684190b021874310801f02e2068c09340598c06032c00e832100b217b43118419094a160417988150c410166065801d064220542f68419094a160431081cf00ca007c02281b100b10cde0d881ce8197180c19080cb0c4e185430c8183003a09240ae815f026214fc19b86228533188c0d4862d0c2e0a6230ac1310c4e032c0ae815f0c5a165430c8125035e185230cc0dd0c49032e3018321019600740c1825f02ba12942f68623083206a42c081c9003e20ea065c0cb0262180c30b841900ca08443b64131803a1292097c1430335032e19080cb0306180c2f6861d0c4610640a285be803b038c00e412d82621864097812d0d9918663dc81330d9d04c636887bf02621eea00ec0df0c06007431385ed0b021064311806b01ca153403a82c305920b9c1a8850c803b0074190840f8306154a0a2c0e900d6213419d401d803a031c20d81890422185c3e1401d8642031c10881c3009e051430b87170e8a1db4019801c866f20fc43283368643186430f83210c4e12940d68581004a03742a6861d00ea106417ec86f05f9042e085840e8433086431546258442153230fc0df0641127e032801f10b10f86016861c864317b430c86150356187420c84150b010a9611080e10a990a660af82a4845b205c1168124850706ac08583e1045608b4190884a804f0844013415f84f218bc141815d0c3e169424f862302be1862141c49f0c320a6406f8283046a08cc2528581004a20b224fc8110c3d089e113888e851f06f4147441b8836127a30fc27d0c41186e11388488b4b06f40e7429984fe17b20e5c29903950aa610682a8817320a405c41c58eae1df40e2877a8aeb06bc1184501815e20ba07ec0e901fa03421f0c21f07c101260a1804889e7094412a8500865f0cbc06040558a3e13ca029c5750b490146028805500a61bea028c00100a21b022bac57500ae014435546178c2e0c2e1858627040a148a30bc62d112614aa04ac0950d85184e08c86ec8c031f3c3ea81150fad165e05585688ac3179430880e90bfd117e0d3845e8827113408985ff0c2216c420986868aab09e413f86008a7f180c25280690c45036612681ad004a1582023c0d9008d13de03880730a7d12de0d7841c894705641ec802507f5106e036862502d6106a24fc06d0876187c0be86628907088410f855488d3039426742f3803e2214179443182fa0102216c25103fa) (ReplayFast.packedGroup 6 0xafc27240cb80e201d427a40b5816a0f7403983e6818f19e40d38642817f19e40da862c816b01d441540a7814e06740d184c8814f19bc0d484c4808f04c40238641008e04c405a80cb017e057c0988047014e0bfc33b40bf819604c4013804705e602d42c480a704ca02fc063823f0d1902fe12582ff024a162c32740b5814e011c0138131016a06bc05f80d3042203cc0a5815f84fa19c20a5c247058a1fbc0bf40f3810e09940de861b03ed034e098804703ad02fe05a81af0262011c05f80a7048e09e443382d90b52199406980af01de0012069c131008e177a065c04702621992002c7df05a60012053c131008e02d407985df0cca029c14b40bf804e04c4023860e816b011c09884ca808f02d405f83f1008e163205fc047016a080405f825504d20cac16481ab01960374100853503f6052a065c131048e03cc0b140bf8ada0f3c0f84047816a080410f81f102f2034c122847f017e011c06540d382f206bc10f80b502be07c41008245017e11cc244832701de0ca419a80d305de11d421c80dd08c905e610f80b5040205e408382a103e204c40ef415f816a009c0af83f1035e11da0afc21f016a07c40af8255016a087c100802703ce08c4038827f0a6603742bc415f843e02d401381f10ad502d628a813102be07fc05a415f843e04c40ea8209045e057c0d784530272037422a80e907921174016819882bf087c1508179020e065c0af8238832f04c40cb4209804e075427d802708ae06bc10f86af0472135c13f80dd0a09075609881d5035e11420eac21f02f2041c15081de832f00742e04179848e065c11582290681032e0d7821f004e04c413280b50412041c0ea84970976031c065817881e703cc2d4420b850612dc1e8410b8896042a0fdc221043e14d2053c171014d075e179844702fe199416881710ee905fe22384cb0b5220dc2ef417985260f5a0bac02305f901660d1805882af013c0ab4027831e038c0134163904e15ea079c21f0b19009e070802680971abc2724027804e04c4025826702c607c415286af09be134c26c825502ea03cc40884da82c713d423f853b029701c40f3404b804e05e409880db04ce05fc02581fb02c6011c35782370295058e0eb86af029713540a584d2809704c413380db009613b427584ef08a209fc0b1404b82f205fc098826701b60994013853b00e2082c02385a3009615f4242804501921d42105c3f303cd05fe098826701b6009c0bf820b0d5e135427184d9089e09fc0d78280841705fc0fdc13104ce07c4013417f8262099c06d817f09e613b4277845104fe15d20bfc2650262082c013853b00e203243bf40f38d5e08c413e84dc804f04c401382f30a4616a413381fb0ac5009e09881790b52009c10e80db01e6086c0bf822301e6087412785fc82ff05fc0238290849f08e429883d4843704c4128821b067608c2013c13104ce036c0138507067609fc111c23104a61462013c13102f216a41328027043704c4132820b0262158c32084cb00de005c362417981c205e20f3c1e704da08c20bcc131061605e2108c66d0d01078643a856282f305e4098822301c607820bcc1790262099410d84f7019208443bf421b82f204c42d685e107be159a0bcc0e302f204c4132821b00e2032434c877e82f3038c193832b059204c41278179051d093e2a8826701c62244237424587e20fca111c4e90a4e1abc27c41e184460c9c19582c904f2093c19081e109de0914228432187ba113c268883709a50a3e0f882a108ca06bc29a421b81b6086a127c32706560b241508321051e120441b887a82f30884127821f035614d20a3c06f0eed04c60ed813101c6021a098c131110e051c2df849902f2173a0a3c57702630fe40708131031e0954134832b0592221c0a3885d0aae222c23841478a2e222c231413184aa0fe40708887031e09a4195813105ee16042c6853b028e16620fdc26906560b2442e887103f608d411844118a1a140c27a84630302029a1fcc1db010d0f7e0378538849f087c110854084370c9c194824f04f2086c133823084370a4410d817f01a60c82111c48304450f660b5880a844713841118512853714ac2cb861083330954059829a808f050c0cc8046879f087c2e443318ab6005c31a42fb85f615a2196c105083d0c8e0c187e4863b19f42d5800085f7088c321416f82de1062136c22b04d9066e17d819a82171044085841686370c6c07880ef0bd10c6e2d980eb0b710aae18d867e823f0aac01e411b8646047c18e87cd02361f22191c6010c261f2c08e87c6863b048408b87d28637087c32142978846087c223426d84920c72133c4830ac6088c320426387be12cc38d4245835e20f20b7c16f088501b6036841a82df04dc211406d80da05ba0d9c79f0f3a04543d0416f82de05f40b3843a82df11140b78662822306cc0884243840e210a0dac1370c850446330867b037204420d9c1b5036604420f2c10903ca0c8a0cdc64d034612d205fc0bf035e066a11bc237035e0684235423788ce068c2a7421b8bde06bc24d41df803a160a0e0c7a307f20b6a0bcc1791001065e134832b060e0c6c0ef414b84fe08e2076c237029502fe23c81a108f900be076802f017d011e13180470489058e0d782388113065c0e040878112058c043408990ee021e04385e30112021c0c7825504ce))) (q (q (ReplayFast.packedGroup 6 0x1c6072800f002a004c04686c880bb045400e404989520e3a01cc39709520e1201ac0e5071a012406f803901be00d402e8011002a0df41bc84a905c20c3440c837f066e0d1a02ec0df073e004400980d700de03da024c18301be00e401a838680730e341ae802300560e7a01ac01100260dec1cc80d700de0dd2010c1ad0022003c1a2802100b900ae40684a88053036c1cf838d095202c416f87ef01c20e04438837680330e941d58883074d00360658562800f02d41fb83cb00e203c2000c0e3000200d4130827103ea074c0aa817701e6027408680e100fa00e403a4001806a074c0aa80190092027407180d300021b9c39587090e3e1c94006800f005600b40148133026a040c2e3807700f2001a00cc15503a603ec0bb801d023606cc0b781710dba1e3c3da876f00ae00620a6c0dd080d04860b3801c80ab015405a8067027104361fd801d052e04340a6812107fd05360b0871f08960cb2090c41d029a10aa086c20b07f60fdc01b807303ca053420e40d3806e07bc03d802d0e6e1ccc39886a7021a1cd201cc531005a034c00080390dc2059404d853681a70f2c03883f680fb03cc03a8139016a14c401d851e80eb0564380404982ca05ac32840398dce1c040168074806b02742cf803500e618740aa81d302ee1e2c3c281150f1d00d601a826104e2081c3324037879a034c246802308e500d601a84010cd201ec01b81210c3900de01a80e307a60fec30e8025084a05440248050806b187433480e3006e01f403d81b3007200d4397407d8ae2007c24740378cd2074c30e8037024201ec03e85d302fa1c02090c7070e120484382402180420fea041c073088d020625f81ad0c9500de01b87650e7e00cc386407f810201fc3ad80830eb901fe03f807d0ecd02063aa875301021d6205ec0af069203bc428807d017905d612a8307031e09a2085c0db080d030603980bb03c6030416740f181e200840118450820f0fdc08381090216129c00f8584813b05d406f84f5013a14840ea83e482eb142404e85210a06146c0ba850b028a0f920bac5030a3613d404e852107ca00ec0718462809b220c026415b819a16c2082c413099d00be12e802e813b0f9427a80f708c60414285801f013903de0ad852d020a03dc285415b820a056c29580e5026304c4025415b910614740ad83230a2e067c1f2851b09ea1404281415b820a030a07bc50301ee0f92082c0e307ca056c0e64101820a007204ec1cd08c603ec0eb809d0a2e103c296863b0a0502760eb846300ca027428486b3053a14b4441851c813b118c08082e7035a02740ba851a8203118c17b88410a35027623180650202146c0d681ab013a037427241d78a42075623185030076146a0e6c4110a55070600f81a90f89056e281846309ea146c41b82cf0606210428b818302a903de0ad806508c603bc07d82890a3600b4061874101be03da0adc51b01de0704290816b036e049c11d815a8383146c0e083f50b7a0b941b941c18a36118c422835305ce0ba40d882f7060e21043ee85170a56060c0e641bd808a1aec407417f82fe0f920d5c82f046a0d0a0b8c71504de1caa0a6c107043e080c03982f9035502e601180b9029905b608e86f882bf0cc425e40f3840e03ca03ac53109d6134c03a84fe828f0f6c00040d38042007c2b740cd82da15dc01380470afe1f6419482d307f6037c2cf83730af9031607180e50095021603283fa8097012c2b185a9019a051a025c0c5010a032c025853b0a72151a025c085018a012c065815f0afe034c0de415f810a0314357404b809613d2062c08503c2206c0628309028e080442f83e502e20a620a3c15f028e148a042c29b010a06f60668776826f04dc00e41b5815e08cc41a41a7803a1e643cb81150f29067613787b0833309840c340f384c209c2078c45b09e2007c1f140ed8352007c41b806701e5030618180ec810b139c0428545067a14f2042c5250a8a1592027c2170689007600e862d031e02142f6801d0b02013c252862d01e2039406040f185860b4419a859504d103062a6822d0b0102160cc804f803a18b40278046803b021425285810b7e02bc00e8419106e0b1c16987fd0c3902ce01683370fe5021606f85ed0c3a16fc0598581003a0214313850d08321adc0d5401d803a18bc2df80ef01e2067430140bd84b202f41a78316810b18740ec8629003a18bc2df82590b02106401680850a9a1434057807b065e2172042c5bf083200b40ec8629003a18bc12c8581015e0214060807b0a19021620c85bf0b020b541648837085100760428603003a067606d85ec810b14340ce80850a99067600e80dd0bd9066606f84a4803b16fc00e81a7040e18a428685810832096c03d80b103320b1c169819c834f14342c080b104be00742df841903320b1c169861d04ba00b4060807b03e618a20cec3e10181021607d85bf0b02097c00e885d00de02ac44082cd03ea081c16080850c5106662f582db0a9a007c214415f82be183a05ac0b5088d065e17782d105c607020bfc19707d202ac1f74037806e1cec39e86a9021a1ce201bc03702fd065e055840c82ff1d8c35c875f021a1d820bcc4090869058e38a8711022a1c4a0afc5230156158a028c31d0abe0454028874f00a21ad4378414b84f20d0a092c20f02a503ce3f8805e81a702ac29d40cb8196) (ReplayFast.packedGroup 6 0x26c369402f910600c4026401b81e2006a014c0a51106097c09480dd01c202440bd81db041a220200ac7ad023a1ea2005c883000b002c07180048017182c2d1843f001600a42ed80af01de049c32f400b8bb6002c014843f002a02bc077866f030602cc32f400b8c9a00bc01e806f09fa10fc0118029036a002c001865e807b10fc011802901760b1c16985db015e03bc3fe865e805f00bc2ae403b87da0272014c029002b00bc2ae86730b46007404e806f040a0052017c0e50009007e084801c800b10fc00e802f0ce613142d1801f0b2a0604002806504d60ccc1578040800b0014305402f8076074c017403b800a00ec26280650c1500ee01781830b4600ec37a826f0dfa05b437d402f805e00a42ed80050512182c2d1809d022202f201dc01f004612ba002c005005f011c3394005800205740028183005e11f42b983fb0b2616740ab8841005a0c14158803c805f197c21f802f000200140c185db03361402017c001000a060c0ae84af0b9a109c0ab802e800b00ec0028028807700742ce85d10cba12e4219883700ce007c16782af08610016000815d00b2001423e857307f6019c1ec802d06260ab401f400580b2001421f801f098900160028403106a0b1c3ef828d02150016000815d007612440168005106900ee13c81a900ce00ec1ec8311056a0b2402f82db013e16d406e854280b300040ae85a70982176421e801f005f20dc0168005859e0abc01e400381de02bc09e80b7058e0b3c164800506060b9c0a480ff035a03bc16a834d0fd61ff401785d7051602a40dd8002809f191c2d340498ef2041c37f4027808e03941328027026100e60c480bf00da1f02009c6c700260254365403590ba20741a8400380060a52015c19d0f6500a633a85a3005210fc2ed80af005600d4000815d0306197c326802d0046213c08f40358bb610fc2d185530306197c280864c8057176c33a843f0052168c126825f003a19bc0be802b0c16072403582c9106e197c262802d01ca157431c81ed0d160c52015c66f0bb610fc2d1865f0076038c262402983fa193433a843f0bb600a40c18020805319bc05380e301be197c30581450bed00960c1800080431f9400080c2802b14e42ed40138d8e025c04c87768023045c00e400f8b1e121c00b853c8007027400a83c7001e01c4010832b072a004421683c303ba004c1a682e70516000c112808b070100560088071001e0084195842d0786004c11380cd070200541ca4013873e004c0078071072a03440ba82de80430e3416e84a9073e003c06f80468023003c03880fb010d003e01483a9001e00441c0400f813a003c037838c801f02ac03c800f00260284010806507f600541aa4021853e0bac1a8401980de027200ac0af001e004c055806f00c5004601a801500320084008836b06da0d841b4818d061e0b8c25480488023008400c8029001e009400883b9072203b41ac401180520ea40278021078a0efc0d18011002a0ce403482b305721fdc1768847032100960088015001e0e2c1c285a7071201a40a080588043006401a80210056009401c836b033e0d9a01cc1a3035a0eba015c38b03460d82012c3c50042060c0e781b1003200d401280dd06c6068c1ce4025878a00d40088015095200ac170830d063e04ec0ca803906d500861e28019006a004400a8021030603740e781b1004a0c3c0c8836b07160e740158039803e0d62012c0dd006a00a4008800f05760b8c01c802509520d84042805a804b0044007836300b6019420340218022005401082b705661fbc3fb8077003200d41b5838b075e009441a8390804300d4010836e80ef04fc0c981410759008601083b0809f013c01a837100520eac00c83bd0022005400783b702820164032835e809f01dc1df8071078a01e400a8013009e068c06580d300fa06f409d831f0761034e0278011002a003c09f830f05760d141c640cb802200540a081a3001e004c0de805900ca053203ec0dd073501de03c80290032004400a800f00ee0ef41d5806900b205041db407780220054038833905661fdc403804f87760066027801901ba0e0a027c0190052013c06e8396809f013c03e83c5019601dc00c833900d20adc15d82b90fde0c64176888b01fe039c43681b110fe057440a80dd073101f60658883003203742fc407780ee01f41e340cb803201dc06e83a080fb220c1c983c504be013c00c8029035203741cd839706720ad4203816b0391013e00c8035009303741b1401980f201dc1e280190092013c40c83c0809f220c2d3802b1106169c00f835a80930064008800f0092220c2d3804f0ca1012603b8011001e0ecc02482e105720d141c7404980ee012200cc07700320044009833905660a8c25480d501ce01dc1e2838f06720aec18c886d03620e2443f816b07f500660c580350052004400c8365070a12a417082b903820d5a03bc02900ee0ea2027c04f095101de008801300ee01e419c82b30546203c06e839e80f300d41b74077878a00d40148011001e01dc1b283a701ba0e5c1c284a905c20ae41a28819074501de06e839f01d60e3401a836f093e0d72038c029075100d61e28029006a01c203ac0230ca101c606f80710022004c03a83c707520e7c1a58257076901d603883bf078e06dc1da407180e20394046833e80e301c40df80f510d9)) (q (ReplayFast.packedGroup 6 0xe04e8009000e001400780e5000600340358756801300cc0028009024a00f2004c03500420694003803102ba0274007803b003e01cc05c4007802200140008029002e08340ed804f02de04ac011812d024a18ca002c001003200bc00886ad03f2002a001c0b5008e1dda000c0310386001c0158013001e006c371800900020fec04e84050dfe01cc01c84370856000c2244001806200ac000801300361b8c05b81f5001e001c01b8005003a1c4400f85de800b00b401380ef013a199c2d0864b0102001201bc01b000e010c387401b806200ac0008158802700c40158001002e00dc0f781a700f6006a000c00703a2018402180e501be0224046812d0026000410983ea801b08540064031807e0104018820d047a07aa01fc03f006100a6341809c8017132409b84ac8003000402285ca800f001c0054001800200a2023c00102fd0116000831a8087000407c404184ee002a01fc261001500f600086068077000430740398002102a01ac001081900ce00085ba806309d4005402b8306002a00ec01d0919009e00086088023009c3e087bd00221eea013c0310056009a018c00b0e2a00ac0c180310f7a1b443b58057024a00040bc80a907ad00c6005802b07f6090c041809c805700cc38a40278e2a1e94000817f01ca0562012c00101850086000857e803b000400e86510c0e01a42cc85cf013a00d42ab80270caa009401040278002181c2cc80350aae02bc03982cb004b03a406e85f2803b002c003865b0002181c00e859880430004005860701fe0ba416b81d9014e195a00ec42f0c76173a00cc159002d001600f80c08003002c000801904de00140c280bd00421c8438c801d0e3900860058001003200140c280bd001609bc010872701621c8a010c0ab00ba1cb200cc00b000a00040c280bd002f1c44389805d0e29005603a85a6800b002c00a88870009005600580e3004a00bc3568153048207a4070809d00fe015402980150166132a00ac7870f2201743c6400f8486002e005886103d6003c00b80c5010e011c047801502b6017c02480a50492005c0458287058a1fbc0cb8058802b0194007c01701c2006400780148033038c0ad8067002a01340dc8020802b032401c400b8016010405f80e3008e00ac033400b82b60054049800b008e00c404b87ff00d90056018800b0082017c0ad801500b609ec01e801901b100560ed804a8017037c005807102b6009c0728065007600f2005c04902b600c4020800b007e0194072803d04fe093400a400b8432067c00540318122019c01880e1010e012402082850057056c20a80a0802f056c0158077002e00ac02380310ffd00ae07180450386005c13f803100c6056c04f824d058a0c04015804100ce05cc08088548057014402281c302b6005c04f803104fe093405d815d005606c404a83248057014402281c302b6005c04f803104fe033c12682d9054600ac02180851111014602281c302b6005c04f803104fe093416c87f700ce0a9c03c809a808b018c028800b0342056c126801704fe00c43f48045007a056c00b85eb0139011607280510016018c0d0801702b600c403b87fe802f0114024806301b6037c01e815b013a017c126806f002d00c60488031008b037402440318122038403280cf0062002c0288285014201ac04c4031812200c406e8049008a01e2018c03101ca0242018c067012201f4028809500610266032806700a20254090808503950016000826f004a038407180db015a054c04681f9000a004c2368139057a0712041c0830ef5021e0ad80df0131005e00b80870145026e0488063049a00f404f809b013a021c03783d50092037c02f801701471a24051409b813a026c05fc0db0091026e01e806f013e02441ea407d81ba0384032815b00be012403e800b014201dc1fe409980ca013402f803f0c76028202cc85b00b100c609081c6801f036c05e80e3001600bc0074021817a036c02f8049025e019a007c0470122028404c8021001e00c404d40bd81c60564071802500ed00ce3a180330ed502ee002814e816f061c0cc8272803b047400e40b384060072058c123003902ae08c801c8153043c00e40a784b61fea023c063035e017a013c0b1015e011a010c02700410296013867e8073009c01c400f804e003a050c0270899027e01380c68137009c0af4099804e051a04bc02710f1025601380be8123009c17d408f804e0aaa045c0270aa9021e013829a810b009c2b0407d804e041203cc02708d101de013811280e3009c0b4406d804e1f9a033c0270cd50196013861080c7009c321405f804e133a02dc0270d090166013852e80a3009c33c404d804e1a1a024c0270bfd011e01385b68083009c32c403f804e179201ec0270ad100c601385010296179a002c143000900be408800480570bd4002402986360aa2010c5f50ffe166a00ac2f1050e0f5417382e301f9001e010801d030600a400a826f0056004c0b1802f011e076c0038048805f037c046402b804200541378021003a060c0148163007a0f2a00ac021003a060c0ae80291106215c00a802f0252018402883cb04c6119a00ac03f002a048c08a86db0f1a026c0154015802a00c408e86d701361e1a01fc03f008204643d5878301361b52020c7b70f22026c36f403f8db21ebc04d8788807b00bc03040318f02) (ReplayFast.packedGroup 0 0x25013a00040018005002204940b780150e05))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12304 : (runProg 6 (evenMask 217) (s12304,get4 s12304 0) p12304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h68 h76 h84 h90 h91 h94 h100 h107 h110 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84) u100 100)
  have u72 := (R (R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84) u100 100)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u75 := (R (R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91) u107 107)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u83 := (R (R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87) u91 91)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have u102 := (R (R (R (R (R Z1976 u70 70) u98 98) u104 104) u110 110) u118 118)
  have good : Claims4 f s12304 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z2681,(R (R (R Z4804 u76 76) u91 91) u107 107),Z5586⟩,⟨Z977,(R u62 Z3181 62),(R Z4946 u90 90),(R (R Z5861 u56 56) u120 120)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3710,(R (R Z5097 u84 84) u91 91),(R (R Z7091 u74 74) u82 82)⟩,⟨Z2262,(R (R Z4243 u56 56) u120 120),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),(R (R (R Z7539 u82 82) u98 98) u99 99)⟩⟩,⟨⟨Z453,(R u62 Z2790 62),(R (R Z4854 u76 76) u102 102),(R (R (R Z5684 u56 56) u100 100) u120 120)⟩,⟨(R Z1097 u30 30),Z3384,Z4985,(R (R (R Z6896 u70 70) u74 74) u104 104)⟩,⟨Z1829,Z3782,(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R Z7150 u74 74) u98 98)⟩,⟨(R u62 Z2356 62),Z4419,(R (R Z5389 u90 90) u107 107),(R (R Z7623 u83 83) u104 104)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R u121 Z2961 121),(R Z4883 u76 76),(R (R (R Z5740 u56 56) u102 102) u120 120)⟩,⟨(R Z1365 u28 28),Z3512,Z5029,(R (R (R Z6941 u70 70) u80 80) u104 104)⟩,⟨(R u57 Z2095 57),Z3876,(R (R Z5211 u91 91) u102 102),(R (R Z7248 u28 28) u75 75)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),Z4671,(R (R Z5453 u91 91) u100 100),(R (R Z7759 u28 28) u104 104)⟩⟩,⟨⟨(R (R (R (R Z700 u70 70) u74 74) u80 80) u110 110),(R u121 Z3046 121),(R Z4915 u84 84),(R (R (R Z5799 u56 56) u107 107) u120 120)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z3595,(R Z5067 u84 84),(R (R (R Z7042 u74 74) u75 75) u88 88)⟩,⟨Z2244,(R Z4059 u90 90),Z5299,(R (R (R Z7437 u80 80) u88 88) u99 99)⟩,⟨Z2582,(R (R (R Z4756 u76 76) u84 84) u100 100),(R Z5498 u91 91),Z2582⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2713 u100 100) u120 120),(R (R Z4829 u76 76) u107 107),(R (R (R Z5622 u56 56) u107 107) u120 120)⟩,⟨Z1032,Z3211,(R Z4951 u90 90),(R (R Z6059 u70 70) u88 88)⟩,⟨Z1726,Z3733,(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z7103 u74 74) u83 83)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R Z4279 u90 90) u107 107),(R (R Z5366 u90 90) u102 102),(R (R (R Z7547 u82 82) u99 99) u104 104)⟩⟩,⟨⟨Z497,(R u57 Z2938 57),(R Z4861 u76 76),(R (R (R Z5699 u56 56) u100 100) u120 120)⟩,⟨(R u7 Z1148 7),Z3427,(R Z5004 u102 102),(R (R (R Z6906 u70 70) u75 75) u88 88)⟩,⟨(R (R (R (R Z1919 u69 69) u97 97) u102 102) u103 103),Z3858,(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z7158 u74 74) u104 104)⟩,⟨(R u62 Z2364 62),(R (R Z4459 u56 56) u120 120),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R (R Z7705 u88 88) u98 98) u99 99)⟩⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u62 (R u57 Z2970 57) 62),(R Z4893 u76 76),(R Z5759 u107 107)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z3564,(R (R Z5039 u56 56) u120 120),(R Z6976 u70 70)⟩,⟨Z2159,Z3880,(R (R Z5232 u56 56) u120 120),(R (R Z7297 u28 28) u80 80)⟩,⟨(R Z2477 u64 64),(R (R Z4733 u76 76) u84 84),(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),(R (R Z7801 u98 98) u99 99)⟩⟩,⟨⟨Z774,(R (R Z3093 u28 28) u64 64),Z4927,(R (R (R Z5808 u56 56) u107 107) u120 120)⟩,⟨Z1554,Z3616,(R Z5072 u84 84),(R (R Z7054 u74 74) u82 82)⟩,⟨Z2248,(R Z4087 u107 107),(R (R Z5310 u56 56) u120 120),(R (R Z7444 u28 28) u80 80)⟩,⟨(R (R (R Z2610 u82 82) u98 98) u122 122),(R Z4771 u76 76),(R Z5510 u102 102),(R (R (R Z2610 u82 82) u98 98) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z4839 u76 76) u100 100),(R (R Z5650 u56 56) u120 120)⟩,⟨(R (R (R Z1075 u69 69) u81 81) u87 87),(R (R Z3259 u125 125) u128 128),(R Z4958 u91 91),(R (R (R Z6886 u70 70) u74 74) u80 80)⟩,⟨Z1787,Z3759,(R (R Z5141 u84 84) u102 102),(R (R (R Z7129 u28 28) u74 74) u98 98)⟩,⟨Z2319,(R Z4339 u91 91),(R (R Z5373 u90 90) u107 107),(R (R Z7559 u82 82) u104 104)⟩⟩,⟨⟨Z515,(R u57 Z2942 57),(R Z4866 u76 76),(R Z5711 u102 102)⟩,⟨(R u57 Z1242 57),Z3439,Z5015,(R (R Z6924 u70 70) u98 98)⟩,⟨Z1931,Z3862,(R (R Z5193 u90 90) u91 91),(R (R (R Z7219 u75 75) u83 83) u98 98)⟩,⟨Z2401,(R (R Z4579 u56 56) u120 120),(R (R (R Z5415 u56 56) u90 90) u120 120),(R (R Z7714 u88 88) u99 99)⟩⟩,⟨⟨Z653,(R u57 Z3020 57),(R (R Z4905 u84 84) u90 90),(R (R Z5771 u56 56) u120 120)⟩,⟨(R Z1469 u30 30),Z3570,(R (R Z5057 u84 84) u90 90),(R (R (R Z6996 u28 28) u70 70) u104 104)⟩,⟨(R (R (R Z2186 u74 74) u98 98) u122 122),Z3885,(R Z5262 u102 102),(R (R Z7310 u28 28) u82 82)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z4741 u76 76),(R (R Z5473 u91 91) u107 107),(R (R Z7823 u99 99) u104 104)⟩⟩,⟨⟨Z877,(R (R Z3118 u122 122) u128 128),(R (R Z4934 u56 56) u120 120),(R (R Z5825 u56 56) u120 120)⟩,⟨Z1566,Z3620,(R (R Z5078 u84 84) u90 90),(R (R Z7063 u74 74) u104 104)⟩,⟨Z2252,Z4119,(R (R (R Z5318 u90 90) u91 91) u107 107),(R Z7484 u80 80)⟩,⟨(R Z2661 u83 83),(R (R (R Z4784 u76 76) u90 90) u91 91),(R Z5541 u102 102),(R Z2661 u83 83)⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),(R u62 Z2777 62),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R (R (R Z5669 u56 56) u100 100) u120 120)⟩,⟨Z1082,Z3337,(R (R (R Z4963 u56 56) u91 91) u120 120),(R (R (R Z6891 u28 28) u70 70) u74 74)⟩,⟨Z1821,Z3764,(R (R Z5159 u84 84) u107 107),(R (R (R Z7145 u74 74) u98 98) u99 99)⟩,⟨(R (R Z2342 u110 110) u125 125),Z4383,(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R (R Z7592 u28 28) u83 83) u104 104)⟩⟩,⟨⟨Z559,(R u57 Z2946 57),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R (R (R Z5729 u56 56) u102 102) u120 120)⟩,⟨(R Z1312 u28 28),Z3456,(R Z5021 u107 107),(R (R (R Z6935 u70 70) u80 80) u88 88)⟩,⟨(R Z2052 u8 8),Z3868,(R Z5201 u90 90),(R (R (R Z7240 u75 75) u88 88) u98 98)⟩,⟨Z2413,Z4623,(R (R Z5432 u91 91) u102 102),(R (R Z7742 u28 28) u98 98)⟩⟩,⟨⟨(R Z675 u30 30),(R u57 Z3031 57),(R (R Z4910 u84 84) u102 102),(R (R Z5786 u56 56) u120 120)⟩,⟨Z1485,Z3579,(R (R Z5062 u84 84) u102 102),(R (R (R Z7017 u70 70) u99 99) u104 104)⟩,⟨Z2198,(R Z4019 u76 76),(R (R (R Z5282 u56 56) u107 107) u120 120),(R (R Z7409 u80 80) u82 82)⟩,⟨(R u121 Z2535 121),(R (R (R Z4748 u56 56) u76 76) u120 120),(R Z5481 u91 91),(R u121 Z2535 121)⟩⟩,⟨⟨Z924,(R u62 (R u57 Z3125 57) 62),(R (R Z4941 u90 90) u102 102),(R (R Z5850 u56 56) u120 120)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u91 91),Z3647,(R (R Z5087 u84 84) u90 90),(R (R (R Z7075 u74 74) u80 80) u99 99)⟩,⟨Z2256,Z4199,(R Z5327 u90 90),(R (R (R Z7523 u28 28) u82 82) u98 98)⟩,⟨Z2670,(R (R Z4794 u76 76) u90 90),(R (R Z5569 u56 56) u120 120),Z2670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2682,(R (R Z4805 u76 76) u91 91),(R (R (R Z5595 u56 56) u100 100) u120 120)⟩,⟨Z983,(R u62 Z3182 62),(R Z4947 u90 90),(R (R Z5866 u56 56) u120 120)⟩,⟨(R u1 Z1663 1),Z3713,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R (R (R Z7097 u28 28) u74 74) u83 83)⟩,⟨Z2280,(R Z4259 u90 90),(R (R Z5362 u90 90) u100 100),(R (R (R Z7541 u82 82) u98 98) u104 104)⟩⟩,⟨⟨Z456,(R u62 Z2792 62),(R (R (R (R Z4856 u56 56) u76 76) u102 102) u120 120),(R (R (R Z5690 u56 56) u100 100) u120 120)⟩,⟨(R Z1102 u30 30),Z3385,(R (R Z4988 u56 56) u120 120),(R (R Z6897 u70 70) u74 74)⟩,⟨Z1830,Z3823,(R (R (R Z5180 u56 56) u84 84) u120 120),(R (R (R Z7153 u74 74) u99 99) u104 104)⟩,⟨(R u62 Z2358 62),Z4431,(R (R (R Z5394 u56 56) u90 90) u120 120),(R (R Z7633 u28 28) u88 88)⟩⟩,⟨⟨Z599,(R u121 Z2963 121),(R (R (R Z4886 u56 56) u76 76) u120 120),(R (R (R Z5750 u56 56) u102 102) u120 120)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z3531,Z5030,(R (R (R Z6949 u28 28) u70 70) u82 82)⟩,⟨(R u121 Z2115 121),Z3877,(R Z5214 u91 91),(R (R (R Z7252 u28 28) u75 75) u104 104)⟩,⟨Z2454,(R (R Z4699 u56 56) u120 120),(R (R Z5457 u91 91) u102 102),(R Z7764 u28 28)⟩⟩,⟨⟨(R u7 Z710 7),(R u121 Z3055 121),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z5800 u107 107)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z3596,(R Z5068 u84 84),(R (R (R Z7043 u28 28) u74 74) u75 75)⟩,⟨Z2245,Z4067,(R (R Z5300 u56 56) u120 120),(R (R (R Z7439 u80 80) u88 88) u104 104)⟩,⟨Z2584,(R (R Z4758 u76 76) u84 84),(R (R (R Z5503 u56 56) u91 91) u120 120),Z2584⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2714 u84 84) u120 120),(R Z4832 u76 76),(R (R Z5629 u56 56) u120 120)⟩,⟨Z1058,(R Z3233 u64 64),(R (R Z4955 u91 91) u102 102),(R (R Z6215 u75 75) u104 104)⟩,⟨Z1729,Z3735,(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R (R Z7118 u28 28) u74 74) u88 88)⟩,⟨Z2295,(R Z4283 u90 90),(R (R Z5367 u90 90) u102 102),(R (R Z7548 u82 82) u99 99)⟩⟩,⟨⟨Z500,(R u57 Z2939 57),(R Z4862 u76 76),(R (R (R Z5702 u56 56) u100 100) u120 120)⟩,⟨Z1193,Z3433,(R Z5006 u102 102),(R (R Z6918 u70 70) u82 82)⟩,⟨(R (R (R (R Z1920 u69 69) u97 97) u102 102) u103 103),Z3859,(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R Z7163 u74 74) u104 104)⟩,⟨(R u62 Z2365 62),Z4467,(R Z5406 u90 90),(R (R (R Z7707 u88 88) u98 98) u104 104)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R u62 (R u57 Z2971 57) 62),(R (R (R Z4898 u56 56) u76 76) u120 120),(R Z5760 u107 107)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z3566,(R (R Z5044 u56 56) u120 120),(R (R (R Z6982 u28 28) u70 70) u88 88)⟩,⟨Z2161,Z3881,(R (R Z5244 u56 56) u120 120),(R (R Z7299 u80 80) u98 98)⟩,⟨(R Z2480 u64 64),(R Z4734 u76 76),(R (R Z5463 u91 91) u102 102),(R (R Z7808 u98 98) u104 104)⟩⟩,⟨⟨Z777,(R (R Z3094 u28 28) u64 64),Z4929,(R (R (R Z5814 u56 56) u107 107) u120 120)⟩,⟨Z1557,Z3617,(R (R (R Z5073 u84 84) u90 90) u91 91),(R (R Z7058 u28 28) u74 74)⟩,⟨Z2249,Z4091,(R (R Z5314 u90 90) u91 91),(R (R (R Z7448 u28 28) u80 80) u104 104)⟩,⟨(R (R (R (R Z2611 u82 82) u98 98) u118 118) u122 122),(R (R Z4773 u76 76) u102 102),Z5519,(R (R (R (R Z2611 u82 82) u98 98) u118 118) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z2757,(R (R (R Z4840 u76 76) u100 100) u107 107),Z5652⟩,⟨Z1076,(R (R Z3260 u125 125) u128 128),(R Z4959 u91 91),(R (R (R Z6887 u70 70) u74 74) u82 82)⟩,⟨Z1788,Z3760,(R (R Z5142 u84 84) u102 102),(R (R (R Z7130 u28 28) u74 74) u99 99)⟩,⟨Z2320,(R Z4343 u91 91),(R Z5374 u90 90),(R (R (R Z7578 u28 28) u83 83) u88 88)⟩⟩,⟨⟨Z547,(R u57 Z2943 57),(R (R Z4868 u76 76) u107 107),(R (R (R Z5714 u56 56) u102 102) u120 120)⟩,⟨(R u57 Z1248 57),Z3451,Z5016,(R (R Z6925 u70 70) u99 99)⟩,⟨Z1937,Z3863,(R Z5195 u90 90),(R (R (R Z7220 u75 75) u83 83) u99 99)⟩,⟨Z2402,Z4587,(R (R Z5420 u91 91) u102 102),(R (R Z7716 u88 88) u99 99)⟩⟩,⟨⟨Z654,(R u57 Z3021 57),(R (R Z4906 u84 84) u91 91),Z5772⟩,⟨(R Z1470 u30 30),Z3572,(R (R Z5058 u84 84) u91 91),(R (R (R Z7009 u70 70) u98 98) u99 99)⟩,⟨(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),Z3886,(R Z5264 u102 102),(R (R (R Z7398 u80 80) u82 82) u83 83)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R Z4742 u76 76) u107 107),(R (R Z5474 u91 91) u107 107),(R (R Z7825 u99 99) u104 104)⟩⟩,⟨⟨Z879,(R (R Z3119 u122 122) u128 128),(R (R Z4937 u90 90) u91 91),(R (R Z5835 u56 56) u120 120)⟩,⟨Z1583,Z3633,(R (R Z5081 u84 84) u90 90),(R (R (R Z7068 u74 74) u80 80) u82 82)⟩,⟨Z2253,(R (R Z4143 u84 84) u100 100),(R (R Z5319 u90 90) u91 91),(R (R (R Z7491 u28 28) u82 82) u83 83)⟩,⟨(R (R Z2663 u83 83) u99 99),(R (R Z4789 u76 76) u90 90),(R (R Z5548 u56 56) u120 120),(R (R Z2663 u83 83) u99 99)⟩⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R u62 Z2780 62),(R (R Z4847 u76 76) u100 100),(R (R Z5673 u100 100) u107 107)⟩,⟨Z1088,Z3339,Z4973,(R (R (R Z6893 u70 70) u74 74) u98 98)⟩,⟨Z1823,Z3776,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R (R Z7146 u74 74) u98 98)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z4387 u107 107),(R Z5380 u90 90),(R (R Z7595 u28 28) u83 83)⟩⟩,⟨⟨(R Z569 u28 28),(R u57 Z2947 57),(R (R Z4874 u76 76) u107 107),(R Z5732 u102 102)⟩,⟨(R (R Z1314 u28 28) u30 30),Z3458,(R Z5024 u107 107),(R (R (R Z6936 u28 28) u70 70) u80 80)⟩,⟨Z2083,Z3873,(R (R (R Z5205 u56 56) u90 90) u120 120),(R (R (R Z7241 u75 75) u88 88) u99 99)⟩,⟨Z2418,(R (R Z4639 u56 56) u120 120),(R (R (R Z5440 u56 56) u91 91) u120 120),(R (R (R Z7743 u28 28) u98 98) u104 104)⟩⟩,⟨⟨(R Z676 u30 30),(R u57 Z3033 57),(R Z4911 u84 84),(R (R Z5787 u56 56) u120 120)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z3589,(R Z5063 u84 84),(R (R Z7020 u70 70) u99 99)⟩,⟨Z2212,(R Z4023 u76 76),(R Z5283 u107 107),(R (R (R Z7412 u80 80) u83 83) u88 88)⟩,⟨(R u121 Z2538 121),(R Z4749 u76 76),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u121 Z2538 121)⟩⟩,⟨⟨Z926,(R u62 (R u57 Z3129 57) 62),(R Z4942 u90 90),(R (R Z5851 u56 56) u120 120)⟩,⟨Z1606,Z3690,(R (R Z5089 u84 84) u91 91),(R (R (R Z7077 u74 74) u80 80) u104 104)⟩,⟨Z2257,Z4215,(R (R Z5329 u90 90) u102 102),(R (R (R Z7526 u28 28) u82 82) u104 104)⟩,⟨Z2674,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z5573,Z2674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2686,(R (R (R (R Z4810 u56 56) u76 76) u91 91) u120 120),(R Z5607 u102 102)⟩,⟨(R Z992 u28 28),(R u62 Z3191 62),(R (R (R Z4949 u56 56) u90 90) u120 120),(R (R Z5869 u56 56) u120 120)⟩,⟨Z1723,Z3715,(R Z5102 u84 84),(R (R (R Z7099 u74 74) u83 83) u98 98)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z4263 u90 90),(R (R Z5363 u90 90) u102 102),(R (R Z7542 u82 82) u98 98)⟩⟩,⟨⟨Z459,Z2825,(R (R Z4859 u76 76) u107 107),(R Z5691 u100 100)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),Z3413,(R (R (R Z4999 u56 56) u100 100) u120 120),(R (R Z6899 u70 70) u74 74)⟩,⟨Z1832,Z3830,(R Z5181 u84 84),(R (R Z7154 u74 74) u99 99)⟩,⟨(R u62 Z2360 62),Z4439,(R Z5397 u90 90),(R (R (R Z7692 u28 28) u88 88) u104 104)⟩⟩,⟨⟨Z609,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4887 u76 76),(R Z5754 u107 107)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z3546,(R (R Z5033 u56 56) u120 120),(R (R Z6957 u70 70) u82 82)⟩,⟨Z2136,Z3878,(R Z5216 u91 91),(R (R Z7255 u28 28) u75 75)⟩,⟨Z2463,(R (R Z4723 u56 56) u120 120),(R (R Z5458 u91 91) u102 102),(R (R (R Z7798 u98 98) u99 99) u104 104)⟩⟩,⟨⟨Z770,Z3071,(R Z4921 u90 90),(R (R (R Z5804 u56 56) u107 107) u120 120)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z3614,(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R (R Z7046 u74 74) u75 75) u99 99)⟩,⟨Z2246,Z4071,Z5301,(R (R Z7440 u80 80) u88 88)⟩,⟨Z2586,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R (R (R Z5506 u56 56) u91 91) u120 120),Z2586⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z4835 u56 56) u76 76) u120 120),Z5632⟩,⟨(R (R (R Z1070 u69 69) u81 81) u87 87),(R Z3234 u64 64),(R Z4956 u91 91),(R (R Z6311 u28 28) u80 80)⟩,⟨(R Z1734 u2 2),Z3739,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R (R Z7124 u74 74) u88 88)⟩,⟨Z2316,(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R (R Z7550 u82 82) u99 99)⟩⟩,⟨⟨Z503,(R u57 Z2940 57),(R Z4863 u76 76),(R (R (R Z5705 u56 56) u100 100) u120 120)⟩,⟨(R Z1203 u8 8),Z3434,(R (R (R Z5009 u56 56) u102 102) u120 120),(R Z6920 u70 70)⟩,⟨Z1925,Z3860,(R (R (R Z5191 u56 56) u84 84) u120 120),(R (R Z7165 u74 74) u104 104)⟩,⟨(R u62 Z2367 62),(R Z4555 u107 107),(R Z5407 u90 90),(R (R Z7710 u88 88) u98 98)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u62 (R u57 Z2972 57) 62),(R (R (R Z4901 u56 56) u76 76) u120 120),(R (R Z5765 u56 56) u120 120)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z3568,(R (R Z5051 u56 56) u120 120),(R (R (R Z6993 u28 28) u70 70) u98 98)⟩,⟨Z2162,Z3882,(R (R (R Z5255 u56 56) u100 100) u120 120),(R (R Z7300 u80 80) u99 99)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z4736 u76 76) u91 91),(R Z5465 u91 91),(R (R Z7810 u98 98) u104 104)⟩⟩,⟨⟨(R Z780 u8 8),(R (R Z3097 u28 28) u64 64),Z4930,(R (R (R Z5815 u56 56) u107 107) u120 120)⟩,⟨Z1559,Z3618,(R (R Z5074 u84 84) u90 90),(R (R Z7060 u74 74) u98 98)⟩,⟨Z2250,Z4095,(R (R (R Z5316 u90 90) u91 91) u102 102),(R (R Z7451 u28 28) u80 80)⟩,⟨Z2613,(R Z4774 u76 76),(R (R (R Z5529 u56 56) u100 100) u120 120),Z2613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z2766 u118 118) u125 125),(R (R Z4842 u76 76) u100 100),(R (R (R (R Z5660 u56 56) u100 100) u102 102) u120 120)⟩,⟨Z1077,Z3319,(R Z4960 u91 91),(R (R (R Z6888 u70 70) u74 74) u83 83)⟩,⟨Z1819,Z3762,(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R (R (R Z7132 u28 28) u74 74) u104 104)⟩,⟨Z2321,(R (R (R Z4359 u56 56) u91 91) u120 120),(R Z5376 u90 90),(R (R (R Z7589 u28 28) u83 83) u98 98)⟩⟩,⟨⟨Z550,(R u57 Z2944 57),(R (R Z4869 u76 76) u107 107),(R (R Z5723 u102 102) u107 107)⟩,⟨(R (R Z1310 u28 28) u30 30),Z3452,(R (R Z5018 u56 56) u120 120),(R (R Z6927 u70 70) u104 104)⟩,⟨(R u7 Z1984 7),Z3864,(R (R Z5197 u90 90) u102 102),(R (R (R Z7222 u75 75) u83 83) u104 104)⟩,⟨Z2404,(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z5423 u91 91),(R (R Z7723 u88 88) u104 104)⟩⟩,⟨⟨Z657,(R u57 Z3022 57),(R Z4907 u84 84),(R (R Z5776 u56 56) u120 120)⟩,⟨(R Z1471 u30 30),Z3574,(R Z5059 u84 84),(R (R (R Z7011 u70 70) u98 98) u104 104)⟩,⟨(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122),(R (R Z3991 u76 76) u91 91),(R (R (R Z5265 u56 56) u102 102) u120 120),(R (R (R Z7400 u80 80) u82 82) u88 88)⟩,⟨(R u57 Z2509 57),(R Z4745 u76 76),(R (R Z5475 u91 91) u107 107),(R Z7828 u99 99)⟩⟩,⟨⟨Z882,(R (R Z3120 u122 122) u128 128),(R Z4938 u90 90),(R (R Z5836 u56 56) u120 120)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),Z3644,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R (R (R Z7072 u28 28) u74 74) u80 80)⟩,⟨Z2254,(R Z4151 u84 84),(R (R Z5321 u90 90) u91 91),(R (R Z7502 u28 28) u82 82)⟩,⟨Z2666,(R (R Z4791 u76 76) u90 90),Z5549,Z2666⟩⟩⟩,⟨⟨⟨(R u1 Z389 1),(R u62 Z2781 62),(R (R Z4849 u76 76) u102 102),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120)⟩,⟨Z1089,Z3373,(R (R Z4976 u56 56) u120 120),(R (R (R Z6894 u70 70) u74 74) u99 99)⟩,⟨Z1824,Z3778,(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R (R Z7147 u74 74) u98 98) u104 104)⟩,⟨(R u62 Z2351 62),Z4391,(R (R Z5382 u90 90) u107 107),(R (R Z7608 u83 83) u98 98)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R u121 Z2955 121),(R Z4876 u76 76),(R (R (R Z5735 u56 56) u102 102) u120 120)⟩,⟨(R Z1363 u28 28),Z3469,(R Z5027 u107 107),(R (R (R Z6938 u70 70) u80 80) u98 98)⟩,⟨(R u57 Z2086 57),Z3874,(R Z5206 u90 90),(R (R (R Z7243 u75 75) u88 88) u104 104)⟩,⟨Z2430,Z4647,(R Z5441 u91 91),(R (R (R Z7749 u28 28) u99 99) u104 104)⟩⟩,⟨⟨(R Z677 u30 30),(R u57 Z3034 57),(R (R Z4912 u84 84) u107 107),(R Z5789 u107 107)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z3591,(R Z5065 u84 84),(R (R Z7027 u70 70) u104 104)⟩,⟨Z2242,(R (R (R Z4039 u56 56) u76 76) u120 120),(R (R Z5289 u56 56) u120 120),(R (R Z7421 u80 80) u83 83)⟩,⟨(R u121 Z2544 121),(R (R Z4751 u76 76) u84 84),(R Z5494 u91 91),(R u121 Z2544 121)⟩⟩,⟨⟨Z971,(R u62 (R u57 Z3130 57) 62),(R Z4944 u90 90),(R (R Z5854 u56 56) u120 120)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3691,(R (R Z5094 u84 84) u91 91),(R (R Z7080 u74 74) u80 80)⟩,⟨Z2260,(R Z4219 u107 107),(R (R (R Z5337 u56 56) u90 90) u120 120),(R (R Z7528 u28 28) u82 82)⟩,⟨Z2675,(R (R Z4797 u76 76) u90 90),(R (R Z5574 u56 56) u120 120),Z2675⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2694,(R (R (R Z4823 u56 56) u76 76) u120 120),(R (R Z5614 u56 56) u120 120)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4950 u90 90),(R (R Z5872 u56 56) u120 120)⟩,⟨Z1724,Z3722,(R Z5109 u84 84),(R (R (R Z7102 u74 74) u83 83) u104 104)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z4275 u90 90),(R (R Z5365 u90 90) u102 102),(R (R Z7544 u82 82) u98 98)⟩⟩,⟨⟨(R Z462 u2 2),Z2862,(R Z4860 u76 76),(R (R (R Z5695 u56 56) u100 100) u120 120)⟩,⟨(R u7 Z1135 7),Z3425,(R Z5002 u102 102),(R (R (R Z6904 u70 70) u75 75) u83 83)⟩,⟨Z1835,Z3854,(R Z5182 u84 84),(R (R Z7156 u74 74) u99 99)⟩,⟨(R u62 Z2362 62),Z4443,(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R Z7695 u28 28) u88 88)⟩⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R u62 (R u57 Z2966 57) 62),(R (R (R Z4891 u56 56) u76 76) u120 120),(R (R (R Z5758 u56 56) u107 107) u120 120)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z3563,Z5036,(R (R Z6972 u28 28) u70 70)⟩,⟨Z2157,Z3879,(R (R (R Z5219 u56 56) u91 91) u120 120),(R (R Z7293 u80 80) u82 82)⟩,⟨(R Z2475 u64 64),(R (R Z4727 u56 56) u120 120),(R (R Z5459 u91 91) u102 102),(R (R Z7799 u98 98) u99 99)⟩⟩,⟨⟨Z771,(R Z3092 u64 64),(R Z4926 u102 102),(R Z5806 u107 107)⟩,⟨Z1553,Z3615,(R Z5071 u84 84),(R (R Z7049 u74 74) u75 75)⟩,⟨Z2247,Z4083,Z5302,(R (R Z7442 u80 80) u88 88)⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R Z4768 u76 76) u90 90),(R Z5508 u91 91),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z4838 u76 76) u100 100) u102 102),(R (R Z5640 u56 56) u120 120)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R Z3258 u125 125) u128 128),(R (R Z4957 u91 91) u107 107),(R (R (R Z6884 u70 70) u74 74) u75 75)⟩,⟨Z1773,Z3741,(R (R Z5138 u84 84) u102 102),(R (R Z7128 u28 28) u74 74)⟩,⟨Z2318,(R Z4311 u90 90),(R (R Z5371 u90 90) u102 102),(R (R Z7557 u82 82) u104 104)⟩⟩,⟨⟨Z512,(R u57 Z2941 57),(R (R (R Z4865 u56 56) u76 76) u120 120),(R (R (R Z5706 u56 56) u100 100) u120 120)⟩,⟨(R u57 Z1239 57),Z3437,Z5013,(R (R Z6922 u28 28) u70 70)⟩,⟨Z1928,Z3861,(R Z5192 u84 84),(R (R (R Z7189 u75 75) u80 80) u83 83)⟩,⟨(R u62 Z2368 62),Z4559,(R (R (R Z5412 u56 56) u90 90) u120 120),(R (R (R Z7713 u88 88) u99 99) u104 104)⟩⟩,⟨⟨Z652,(R u57 Z3019 57),(R Z4904 u84 84),Z5768⟩,⟨Z1447,Z3569,(R (R Z5054 u56 56) u120 120),(R (R Z6995 u28 28) u70 70)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z3883,(R Z5260 u102 102),(R (R Z7302 u80 80) u104 104)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R Z4740 u76 76) u102 102),(R (R (R Z5470 u56 56) u91 91) u120 120),(R Z7813 u98 98)⟩⟩,⟨⟨Z875,Z3117,Z4931,(R (R Z5820 u56 56) u120 120)⟩,⟨Z1560,Z3619,(R (R (R Z5077 u84 84) u90 90) u102 102),(R (R Z7061 u74 74) u99 99)⟩,⟨Z2251,(R (R Z4111 u56 56) u120 120),(R (R Z5317 u90 90) u91 91),(R (R Z7479 u80 80) u104 104)⟩,⟨Z2623,(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z5536 u102 102),Z2623⟩⟩⟩,⟨⟨⟨Z267,(R (R Z2767 u118 118) u125 125),(R (R Z4843 u76 76) u100 100),(R Z5665 u100 100)⟩,⟨Z1079,Z3333,(R Z4961 u91 91),(R (R (R Z6890 u70 70) u74 74) u88 88)⟩,⟨Z1820,Z3763,(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R Z7135 u28 28) u74 74)⟩,⟨Z2336,Z4371,(R Z5377 u90 90),(R (R (R Z7590 u28 28) u83 83) u99 99)⟩⟩,⟨⟨Z553,(R u57 Z2945 57),(R (R Z4870 u76 76) u107 107),(R Z5726 u102 102)⟩,⟨(R (R Z1311 u28 28) u30 30),Z3454,Z5019,(R (R (R Z6932 u70 70) u80 80) u82 82)⟩,⟨Z2041,Z3866,(R Z5198 u90 90),(R (R Z7223 u75 75) u83 83)⟩,⟨Z2407,(R Z4619 u107 107),(R Z5429 u91 91),(R (R Z7725 u88 88) u104 104)⟩⟩,⟨⟨Z663,(R u57 Z3030 57),(R Z4908 u84 84),(R (R Z5780 u56 56) u120 120)⟩,⟨(R Z1472 u30 30),Z3575,(R Z5060 u84 84),(R (R Z7014 u70 70) u98 98)⟩,⟨Z2196,(R Z3999 u76 76),(R (R Z5274 u56 56) u120 120),(R (R (R Z7401 u28 28) u80 80) u82 82)⟩,⟨(R u57 Z2512 57),(R Z4746 u76 76),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R Z7844 u104 104)⟩⟩,⟨⟨Z921,(R (R Z3123 u122 122) u128 128),(R Z4939 u90 90),(R (R Z5840 u56 56) u120 120)⟩,⟨(R (R Z1602 u79 79) u91 91),Z3645,(R (R Z5086 u84 84) u90 90),(R (R (R Z7074 u74 74) u80 80) u98 98)⟩,⟨Z2255,(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R (R (R Z7512 u28 28) u82 82) u88 88)⟩,⟨Z2668,(R (R Z4793 u76 76) u90 90),(R (R Z5563 u56 56) u120 120),Z2668⟩⟩⟩,⟨⟨⟨Z452,(R u62 Z2789 62),(R (R Z4853 u76 76) u102 102),(R (R Z5678 u100 100) u107 107)⟩,⟨Z1095,Z3382,(R Z4982 u107 107),(R (R Z6895 u70 70) u74 74)⟩,⟨Z1826,Z3780,(R Z5172 u84 84),(R (R Z7148 u74 74) u98 98)⟩,⟨(R u62 Z2354 62),(R (R Z4411 u56 56) u120 120),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R (R Z7614 u83 83) u99 99)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R u121 Z2957 121),(R (R (R Z4880 u56 56) u76 76) u120 120),(R Z5739 u102 102)⟩,⟨(R Z1364 u28 28),Z3470,(R Z5028 u107 107),(R (R (R Z6939 u70 70) u80 80) u99 99)⟩,⟨(R u57 Z2089 57),Z3875,(R Z5207 u90 90),(R (R Z7244 u75 75) u88 88)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R Z4663 u56 56) u120 120),(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),(R (R Z7754 u28 28) u104 104)⟩⟩,⟨⟨(R Z678 u30 30),(R u121 Z3045 121),(R Z4914 u84 84),(R (R (R Z5793 u56 56) u107 107) u120 120)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z3593,(R Z5066 u84 84),(R (R Z7029 u70 70) u104 104)⟩,⟨Z2243,(R Z4047 u76 76),Z5292,(R (R (R Z7436 u80 80) u88 88) u98 98)⟩,⟨Z2581,(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R (R Z5496 u56 56) u91 91) u120 120),Z2581⟩⟩,⟨⟨Z974,(R u62 (R u57 Z3131 57) 62),(R Z4945 u90 90),(R (R Z5860 u56 56) u120 120)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3708,(R (R Z5096 u84 84) u91 91),(R (R (R Z7085 u28 28) u74 74) u82 82)⟩,⟨Z2261,Z4223,(R (R (R Z5349 u56 56) u90 90) u120 120),(R (R Z7529 u28 28) u82 82)⟩,⟨Z2680,(R (R Z4803 u76 76) u91 91),(R (R Z5584 u56 56) u120 120),Z2680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12304 ok12304)
