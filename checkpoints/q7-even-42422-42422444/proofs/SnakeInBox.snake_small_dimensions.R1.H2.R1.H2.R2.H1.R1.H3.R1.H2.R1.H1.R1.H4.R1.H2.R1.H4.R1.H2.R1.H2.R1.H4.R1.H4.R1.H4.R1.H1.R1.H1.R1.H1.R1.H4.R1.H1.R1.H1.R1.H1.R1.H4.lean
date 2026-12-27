import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s31425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008923973335646294) (lf 57349) (lf 57349)) (node (lf 127005875298467) (lf 14228602964) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 828753600028393480) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563640382) (lf 12349472816) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 112161729937549) (lf 8043744270026546003992) (lf 112161729937549) (lf 112161729937549)) (node (lf 1450033) (lf 136354743648356) (lf 1450033) (lf 1450033)) (node (lf 52232909905995) (lf 8560145011103226118156) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326251) (lf 8560199086184591867974) (lf 3326251) (lf 3326251))) (node (node (lf 84023517546408279781031942) (lf 13690830888) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1630403) (lf 1117021362931564650) (lf 1630403) (lf 1630403)) (node (lf 61029942616103) (lf 8191246163922941165590) (lf 61029942616103) (lf 61029942616103)) (lf 3506539)) (node (node (lf 1302559) (lf 1117019159478976552) (lf 1302559) (lf 1302559)) (node (lf 128107132035271) (lf 1053959969005453398) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826572574827) (lf 7674638258362913259556) (lf 69826572574827) (lf 69826572574827)) (lf 1409035))) (node (node (node (lf 106663500726406) (lf 123153758814219) (lf 106663500726406) (lf 106663500726406)) (node (lf 57727649128457) (lf 126457259802696) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912858317001) (lf 8560081958509419560968) (lf 114912858317001) (lf 114912858317001)) (node (lf 3514795) (lf 8560289146082511536176) (lf 3514795) (lf 3514795))) (node (node (lf 5435957261) (lf 1409180) (lf 5435957261) (lf 5435957261)) (node (lf 30239992635415) (lf 981886985562701878) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701903) (lf 6493974571253223391252) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260743) (lf 8781695128555888640080) (lf 3260743) (lf 3260743))) (node (node (lf 13745439023113) (lf 1026920777309929512) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182403) (lf 1026930674659786824) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071984270166769830) (lf 114359544709146) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3408249)) (node (node (lf 12819095707) (lf 15302230116) (lf 12819095707) (lf 12819095707)) (node (lf 120410416455883) (lf 1117015861346893920) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080995317913796782) (lf 8781695104366632828964) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 15033491552))) (node (node (node (lf 1122439) (lf 1035913686403563544) (lf 1122439) (lf 1122439)) (node (lf 1053937981860438178) (lf 119860995244116) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8855446076609772716176) (lf 114358336749576) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3293455) (lf 13289062470) (lf 3293455) (lf 3293455))) (node (node (lf 14027202705) (lf 16644276344) (lf 14027202705) (lf 14027202705)) (node (lf 16644513974) (lf 9150566945342316298294) (lf 16644513974) (lf 16644513974)) (node (lf 193520556818464) (lf 8560172037099036901396) (lf 193520556818464) (lf 193520556818464)) (lf 3473749)) (node (node (lf 720660063086346376) (lf 954875276826345512) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 56630687883331) (lf 9150548943038434689100) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500738601) (lf 8781442900588476366880) (lf 66527500738601) (lf 66527500738601)) (lf 117656804573195)) (node (node (lf 1008894837821505680) (lf 981896880496263244) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 42336231399437) (lf 76974940848136) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192074449) (lf 8560145025396877279270) (lf 132507192074449) (lf 132507192074449)) (lf 918834384642424843))) (node (node (node (lf 106507) (lf 116558433779736) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 123159932829786) (lf 3154468903) (lf 3154468903)) (node (lf 14295793812) (lf 7010510422517748121612) (lf 14295793812) (lf 14295793812)) (node (lf 3244315) (lf 8560181067388035842110) (lf 3244315) (lf 3244315))) (node (node (lf 117108257235091) (lf 1035953269090599012) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015844126878) (lf 112162669314124) (lf 105015844126878) (lf 105015844126878)) (node (lf 1925315) (lf 87970996813846) (lf 1925315) (lf 1925315)) (lf 3490145)) (node (node (lf 120409073901723) (lf 117656200593448) (lf 120409073901723) (lf 120409073901723)) (node (lf 1646665) (lf 1117009264277127252) (lf 1646665) (lf 1646665)) (node (lf 1117024664621465828) (lf 8560226086891635212320) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 1277963)) (node (node (lf 10773348921001831055364) (lf 1117021361992040554) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436465227) (lf 7010483398720960593928) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 8560289140584953397286) (lf 8121147447) (lf 8121147447)) (lf 1035937874518523976)))) (node (node (node (node (lf 548869) (lf 1117010364392734806) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 15302344804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092566125297862) (lf 7674593206973476683784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2040033) (lf 8560145030894435418160) (lf 2040033) (lf 2040033))) (node (node (lf 1433745) (lf 981868290106933272) (lf 1433745) (lf 1433745)) (node (lf 7583703057) (lf 136354877866086) (lf 7583703057) (lf 7583703057)) (node (lf 1558297154224209946) (lf 108861046964236) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3350935) (lf 127556637229126) (lf 3350935) (lf 3350935))) (node (node (lf 118208171548823) (lf 15033172008) (lf 118208171548823) (lf 118208171548823)) (node (lf 55530505150531) (lf 918844283602698312) (lf 55530505150531) (lf 55530505150531)) (node (lf 13208400242012188368966) (lf 122055857782806) (lf 13208400242012188368966) (lf 13208400242012188368966)) (lf 3342703)) (node (node (lf 6375612447) (lf 128651317035048) (lf 6375612447) (lf 6375612447)) (node (lf 128106595131529) (lf 8486511200076538052698) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438324327) (lf 936849888569327652) (lf 69826438324327) (lf 69826438324327)) (lf 12214919222))) (node (node (node (lf 4630585349) (lf 1117019160485757030) (lf 4630585349) (lf 4630585349)) (node (lf 1342097980609806346) (lf 13422805064) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 132505178579145) (lf 936849886690279432) (lf 132505178579145) (lf 132505178579145)) (node (lf 3227913) (lf 909831590682116158) (lf 3227913) (lf 3227913))) (node (node (lf 3288604689) (lf 12215091254) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 8043681236124437119030) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025195735) (lf 8560009907512451268628) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195211) (lf 8781695136252470034526) (lf 3195211) (lf 3195211))) (node (node (lf 1261025489527668744) (lf 116560715481128) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 125908377247941) (lf 1080973870188331080) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498697) (lf 130852219371546) (lf 57731273498697) (lf 57731273498697)) (lf 3506553)) (node (node (lf 14966841503) (lf 16644407416) (lf 14966841503) (lf 14966841503)) (node (lf 129207314784459) (lf 9150666049822886068324) (lf 129207314784459) (lf 129207314784459)) (node (lf 1076488969238724782) (lf 7674638259462424887334) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 15704342535))) (node (node (node (lf 1122313) (lf 85772108546072) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 128657088397396) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933395) (lf 127552476479496) (lf 5704933395) (lf 5704933395)) (node (lf 3227925) (lf 13557497930) (lf 3227925) (lf 3227925))) (node (node (lf 1812111379) (lf 1116992773615976502) (lf 1812111379) (lf 1812111379)) (node (lf 105015911211163) (lf 8855464076158700388406) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321425) (lf 8781541973183208931348) (lf 15101321425) (lf 15101321425)) (lf 3490135)) (node (node (lf 828750302635262088) (lf 1035940071326973992) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 98531217821735768159698950) (lf 1035940072937799756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129453998121) (lf 12349341728) (lf 62129453998121) (lf 62129453998121)) (lf 9060728843)) (node (node (lf 2617548835) (lf 981902378054402134) (lf 2617548835) (lf 2617548835)) (node (lf 1495237412451287052) (lf 828744803935240200) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507191877809) (lf 107763280150566) (lf 132507191877809) (lf 132507191877809)) (lf 1080963975187660854))) (node (node (node (lf 1155085) (lf 125354526933016) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 131956025983066) (lf 7449468967) (lf 7449468967)) (node (lf 47834326425623) (lf 93467883945996) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195173) (lf 127556100358206) (lf 3195173) (lf 3195173))) (node (node (lf 116558434312338) (lf 1409064) (lf 116558434312338) (lf 116558434312338)) (node (lf 516129) (lf 117660227453014) (lf 516129) (lf 516129)) (node (lf 57731139018789) (lf 91269531746326) (lf 57731139018789) (lf 57731139018789)) (lf 3391845)) (node (node (lf 981886983952629915) (lf 1117012562409111592) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 57729796874311) (lf 9150566962934502342742) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 130852622024736) (lf 1925227) (lf 1925227)) (lf 100064618266664)) (node (node (lf 15302172834) (lf 116560447045686) (lf 15302172834) (lf 15302172834)) (node (lf 5302214727) (lf 87970057289736) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 855785095679164458) (lf 7986798679) (lf 7986798679)) (lf 109960223506504)))) (node (node (node (node (lf 548899) (lf 1053962166686400523) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 16644522104) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750395977) (lf 8781397851398063046664) (lf 53331750395977) (lf 53331750395977)) (node (lf 3187075) (lf 108863462883376) (lf 3187075) (lf 3187075))) (node (node (lf 1695879) (lf 8855473066865280729112) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 15704506474) (lf 97318457409680) (lf 97318457409680)) (node (lf 14899962010) (lf 8781559983183671934988) (lf 14899962010) (lf 14899962010)) (node (lf 3506497) (lf 8781695123058330501190) (lf 3506497) (lf 3506497))) (node (node (lf 118209782210711) (lf 16107044904) (lf 118209782210711) (lf 118209782210711)) (node (lf 55531042054213) (lf 8265105225299742343240) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638257831) (lf 7305631313796454940698) (lf 15638257831) (lf 15638257831)) (lf 3457393)) (node (node (lf 4228112407) (lf 12215222326) (lf 4228112407) (lf 4228112407)) (node (lf 8560226109437932765320) (lf 1026940570264436826) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 110621361578709332299202606) (lf 7674728330355460833316) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 13690830855))) (node (node (node (lf 2483200005) (lf 131949851967499) (lf 2483200005) (lf 2483200005)) (node (lf 129204361732267) (lf 123158993305676) (lf 129204361732267) (lf 129204361732267)) (node (lf 132505178579089) (lf 7231979435594699227144) (lf 132505178579089) (lf 132505178579089)) (node (lf 3244301) (lf 1071961177267748926) (lf 3244301) (lf 3244301))) (node (node (lf 10805715085) (lf 14228357204) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 8486421108292781178934) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245099679) (lf 8560036929110215540756) (lf 122610245099679) (lf 122610245099679)) (lf 3457357)) (node (node (lf 88520954929289) (lf 12483280936) (lf 88520954929289) (lf 88520954929289)) (node (lf 1026937276964839618) (lf 8486457149184428113996) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129454243881) (lf 8560027928508030550048) (lf 62129454243881) (lf 62129454243881)) (lf 3416479)) (node (node (lf 6509830169) (lf 1080963977670688822) (lf 6509830169) (lf 6509830169)) (node (lf 981897982156300482) (lf 1080990362862747750) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856716849) (lf 882806693175001126) (lf 62129856716849) (lf 62129856716849)) (lf 16107044875))) (node (node (node (lf 79791760533807327459983364) (lf 1035911484024356888) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 792728653582860428) (lf 119861129461846) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 6124994649384040972300) (lf 1744981) (lf 1744981)) (node (lf 3211543) (lf 1044949475108126800) (lf 3211543) (lf 3211543))) (node (node (lf 10134659219) (lf 963886878959517780) (lf 10134659219) (lf 10134659219)) (node (lf 12550750362) (lf 1080963974583681078) (lf 12550750362) (lf 12550750362)) (node (lf 123709957996704) (lf 8560226080294565445652) (lf 123709957996704) (lf 123709957996704)) (lf 3473755)) (node (node (lf 87421711769747) (lf 1035944469373550632) (lf 87421711769747) (lf 87421711769747)) (node (lf 118211393167559) (lf 8043744303011894837332) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835916005) (lf 107762877497376) (lf 136904835916005) (lf 136904835916005)) (lf 10201653272)) (node (node (lf 11208532131) (lf 117659287928918) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 6125012661583527231496) (lf 112713566560397) (lf 112713566560397)) (node (lf 16174948529) (lf 8560181054193896308774) (lf 16174948529) (lf 16174948529)) (lf 116560715481099))) (node (node (node (lf 1207006482650996746) (lf 136349643374616) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 12819243183) (lf 126458870415456) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672278) (lf 855785093665898508) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227943) (lf 7674737355146901635140) (lf 3227943) (lf 3227943))) (node (node (lf 30238247673875) (lf 123156845821992) (lf 30238247673875) (lf 30238247673875)) (node (lf 4765294659) (lf 1117015865373425760) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727093284) (lf 8191147084731138834454) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359079)) (node (node (lf 88521223397517) (lf 123153758814248) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535120437257) (lf 9150593984532266614870) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545428901930) (lf 7305658340891777351716) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 116557292929064)) (node (node (lf 56627600613411) (lf 125356540198966) (lf 56627600613411) (lf 56627600613411)) (node (lf 7449731143) (lf 6493992579054663139336) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161192) (lf 114360618450986) (lf 206716307161192) (lf 206716307161192)) (lf 1080976068271767563)))) (node (node (node (node (lf 1597575) (lf 1035951068658057312) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 117661166649416) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192777) (lf 7305703361494888349704) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293443) (lf 8560226095687728234544) (lf 3293443) (lf 3293443))) (node (node (lf 927837191354318982) (lf 125354795368488) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 131953275011216) (lf 900822192269885494) (lf 131953275011216) (lf 131953275011216)) (node (lf 1826911) (lf 8560289126291302236172) (lf 1826911) (lf 1826911)) (node (lf 3195205) (lf 8781695125257353756746) (lf 3195205) (lf 3195205))) (node (node (lf 7896026205551489900678) (lf 954863182198259752) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 117111478853827) (lf 8412724213885960978504) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040911047) (lf 936849887898239002) (lf 16040911047) (lf 16040911047)) (lf 3359091)) (node (node (lf 10805829783) (lf 14228488276) (lf 10805829783) (lf 10805829783)) (node (lf 1663051) (lf 8855464099248444571744) (lf 1663051) (lf 1663051)) (node (lf 132507192058063) (lf 122056797306916) (lf 132507192058063) (lf 132507192058063)) (lf 14362402902))) (node (node (node (lf 73735) (lf 102265051611160) (lf 73735) (lf 73735)) (node (lf 102816082649251) (lf 131955086458956) (lf 102816082649251) (lf 102816082649251)) (node (lf 8265082710607389065360) (lf 8560172030501967134728) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3162383) (lf 13154844740) (lf 3162383) (lf 3162383))) (node (node (lf 11879456905) (lf 15302099044) (lf 11879456905) (lf 11879456905)) (node (lf 101167352037526) (lf 9150539923744552026166) (lf 101167352037526) (lf 101167352037526)) (node (lf 1008928926440472734) (lf 8560081965106489327636) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3342673)) (node (node (lf 101715631349909) (lf 1026930672914726952) (lf 101715631349909) (lf 101715631349909)) (node (lf 56629748359235) (lf 954875279644983372) (lf 56629748359235) (lf 56629748359235)) (node (lf 66528037642341) (lf 828759099197227040) (lf 66528037642341) (lf 66528037642341)) (lf 3441023)) (node (node (lf 88521223381137) (lf 126456320852070) (lf 88521223381137) (lf 88521223381137)) (node (lf 1053962173398212802) (lf 1117021358905032810) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657386792661942320) (lf 1044936279760633894) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1106046))) (node (node (node (lf 900803498022609030) (lf 100065759117336) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 96768634421388) (lf 128657222615126) (lf 96768634421388) (lf 96768634421388)) (node (lf 1531270608053633044) (lf 6272586616372495335436) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326231) (lf 1071984267011932264) (lf 3326231) (lf 3326231))) (node (node (lf 1220629) (lf 1035951070067343456) (lf 1220629) (lf 1220629)) (node (lf 105015911309487) (lf 109963646058568) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876131) (lf 8560289130689348747284) (lf 1876131) (lf 1876131)) (lf 3375457)) (node (node (lf 120407060603027) (lf 1008923970718318632) (lf 120407060603027) (lf 120407060603027)) (node (lf 8486430125394151096454) (lf 9150611997831264501844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803301) (lf 8191246169420499304480) (lf 136905372803301) (lf 136905372803301)) (lf 1116976279532273688)) (node (node (lf 1368227) (lf 1080987067414872160) (lf 1368227) (lf 1368227)) (node (lf 114362968260748) (lf 6051252706886319079432) (lf 114362968260748) (lf 114362968260748)) (node (lf 203417570656306) (lf 8781587019075087368230) (lf 203417570656306) (lf 203417570656306)) (lf 954873081225707592))) (node (node (node (lf 112711552868493) (lf 8043681219631762702360) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 15033417824) (lf 16040452267) (lf 16040452267)) (node (lf 14430027926) (lf 12349177868) (lf 14430027926) (lf 14430027926)) (node (lf 3457321) (lf 122058944790596) (lf 3457321) (lf 3457321))) (node (node (lf 84022336846697872777953286) (lf 11543756840) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13356277955) (lf 125356808847460) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 7305793441184017317910) (lf 128108474179749) (lf 128108474179749)) (lf 3359083)) (node (node (lf 87971467575444) (lf 1117018059967332392) (lf 87971467575444) (lf 87971467575444)) (node (lf 12101532530700077006856) (lf 1026938371241181270) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15772246187) (lf 8560036937906308562980) (lf 15772246187) (lf 15772246187)) (lf 126452897726504)) (node (node (lf 88858040197222780681601030) (lf 136351656640566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966989007) (lf 8191093033839028895752) (lf 14966989007) (lf 14966989007)) (node (lf 16712016057) (lf 8560289142783976652842) (lf 16712016057) (lf 16712016057)) (lf 116556688949255))))) (node (node (node (node (node (lf 90117) (lf 1008923970718318603) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 14362820694) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972615) (lf 7010510420318724866056) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884563509310) (lf 1044936280431722544) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 81605370723245044590002182) (lf 8265105198911463276568) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7583703087) (lf 15301853284) (lf 7583703087) (lf 7583703087)) (node (lf 52232909840411) (lf 7305793435686459179020) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 114362497499206) (lf 3178801) (lf 3178801))) (node (node (lf 100615582834835) (lf 14227767336) (lf 100615582834835) (lf 100615582834835)) (node (lf 1663171) (lf 136351925125240) (lf 1663171) (lf 1663171)) (node (lf 57731273252903) (lf 8560181045397803286550) (lf 57731273252903) (lf 57731273252903)) (lf 3162479)) (node (node (lf 2214846491) (lf 126452293746728) (lf 2214846491) (lf 2214846491)) (node (lf 114912455614601) (lf 1080981566769725526) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574823) (lf 96768029491236) (lf 69826572574823) (lf 69826572574823)) (lf 109962706608200))) (node (node (node (lf 872488965) (lf 1035953267681312868) (lf 872488965) (lf 872488965)) (node (lf 10920940892388331929636) (lf 128656283091016) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 132505178595533) (lf 855785093397463048) (lf 132505178595533) (lf 132505178595533)) (node (lf 3383707) (lf 8781695110963702595632) (lf 3383707) (lf 3383707))) (node (node (lf 2214731785) (lf 12483657884) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 1026922981836488758) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701855) (lf 828750302298767380) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293511) (lf 127558247841886) (lf 3293511) (lf 3293511))) (node (node (lf 18143619768329) (lf 1035927976698888232) (lf 18143619768329) (lf 18143619768329)) (node (lf 117111747322053) (lf 9150620998433449492552) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 8560226083593100328986) (lf 1908841) (lf 1908841)) (lf 3424633)) (node (node (lf 14966579355) (lf 15436447846) (lf 14966579355) (lf 14966579355)) (node (lf 129206509478091) (lf 8855473108646722584676) (lf 129206509478091) (lf 129206509478091)) (node (lf 8855513644349823500462) (lf 828759099599880230) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 15301640203))) (node (node (node (lf 1237127) (lf 1053928084913078296) (lf 1237127) (lf 1237127)) (node (lf 1053944579064430763) (lf 123159530176596) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5839167571) (lf 8191291192222633558024) (lf 5839167571) (lf 5839167571)) (node (lf 3326223) (lf 1044943977549987910) (lf 3326223) (lf 3326223))) (node (node (lf 7674638256168252833928) (lf 1278078) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 136351858475160) (lf 8412724203990356328502) (lf 136351858475160) (lf 136351858475160)) (node (lf 1585320401457250336) (lf 7674737328758622568468) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490133)) (node (node (lf 828750302635278484) (lf 963882476215304232) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 98530627489893313900199942) (lf 8855446073854818779212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139051561) (lf 855785095008075808) (lf 57731139051561) (lf 57731139051561)) (lf 123154362793995)) (node (node (lf 1008894837821472912) (lf 1117004869317623884) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535388872717) (lf 828743704423596040) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192074417) (lf 8781505954281794551846) (lf 132507192074417) (lf 132507192074417)) (lf 963870384875814966))) (node (node (node (lf 221195) (lf 117657945423896) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 125358956118106) (lf 4228243499) (lf 4228243499)) (node (lf 14295793812) (lf 7453232280287582666764) (lf 14295793812) (lf 14295793812)) (node (lf 3277083) (lf 8781541996272953114686) (lf 3277083) (lf 3277083))) (node (node (lf 117108525670547) (lf 125354795581540) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015575691422) (lf 116560715825236) (lf 105015575691422) (lf 105015575691422)) (node (lf 1925283) (lf 8560009908611962896406) (lf 1925283) (lf 1925283)) (lf 3514795)) (node (node (lf 120409073868947) (lf 1008926169741606952) (lf 120409073868947) (lf 120409073868947)) (node (lf 44535120453701) (lf 8265123247394833252438) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992019110461640) (lf 8781587015776552484896) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 116558702215179)) (node (node (lf 1315106069256880132) (lf 131952939090032) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5436465223) (lf 7305631303900850290696) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 8781650069469870669862) (lf 8523800679) (lf 8523800679)) (lf 1053952273028038728)))) (node (node (node (node (lf 286731) (lf 117656804900950) (lf 286731) (lf 286731)) (node (lf 1035927981531652230) (lf 15436562534) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712209) (lf 91268592222216) (lf 1712209) (lf 1712209)) (node (lf 1974497) (lf 7305793455477668479024) (lf 1974497) (lf 1974497))) (node (node (lf 1695889) (lf 1008889887871205400) (lf 1695889) (lf 1695889)) (node (lf 11216124826914795094032) (lf 15436071014) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1558295504352788506) (lf 8560181039900245147660) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408193) (lf 130855172161606) (lf 3408193) (lf 3408193))) (node (node (lf 118209782161559) (lf 15301640232) (lf 118209782161559) (lf 118209782161559)) (node (lf 55531042021443) (lf 8486457146985404858440) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400242012188368934) (lf 127553416003606) (lf 13208400242012188368934) (lf 13208400242012188368934)) (lf 3375473)) (node (node (lf 2080595991) (lf 1117024657037197352) (lf 2080595991) (lf 2080595991)) (node (lf 128107132035209) (lf 9150593986731289870426) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438324303) (lf 12349374500) (lf 69826438324303) (lf 69826438324303)) (lf 1523847))) (node (node (node (lf 1409392645) (lf 1080992560946429963) (lf 1409392645) (lf 1409392645)) (node (lf 10994736874783047434250) (lf 116561923440716) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912724066449) (lf 12349145096) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293449) (lf 936853188446388286) (lf 3293449) (lf 3293449))) (node (node (lf 5436088337) (lf 1523868) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 9150485880549023481910) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195727) (lf 7674584206371291693076) (lf 123710025195727) (lf 123710025195727)) (lf 3342667)) (node (node (lf 88520954929301) (lf 117660227125288) (lf 88520954929301) (lf 88520954929301)) (node (lf 954875284611965122) (lf 1117002667207360584) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 57731273498665) (lf 6125057710773940551712) (lf 57731273498665) (lf 57731273498665)) (lf 3539321)) (node (node (lf 8191210140627843104918) (lf 1409150) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 120410416439491) (lf 1080989263351119972) (lf 120410416439491) (lf 120410416439491)) (node (lf 1974385) (lf 96768163708966) (lf 1974385) (lf 1974385)) (lf 15704580202))) (node (node (node (lf 40133852209157) (lf 94568200863768) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292621) (lf 131955623329876) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 130851011411976) (lf 6107619411) (lf 6107619411)) (node (lf 3277077) (lf 999910180299456586) (lf 3277077) (lf 3277077))) (node (node (lf 1812127763) (lf 136351925371000) (lf 1812127763) (lf 1812127763)) (node (lf 12752216234) (lf 1026920779055136822) (lf 12752216234) (lf 12752216234)) (node (lf 123710025113761) (lf 8560199058696801173524) (lf 123710025113761) (lf 123710025113761)) (lf 3359067)) (node (node (lf 1269787) (lf 1053954470104891432) (lf 1269787) (lf 1269787)) (node (lf 113812943986883) (lf 1053954471447314508) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500509225) (lf 1071957877122252832) (lf 66527500509225) (lf 66527500509225)) (lf 85772108619800)) (node (node (lf 2885984291) (lf 1026938374328189014) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920055308) (lf 7674521149379438624776) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175145169) (lf 7674737338654227218470) (lf 16175145169) (lf 16175145169)) (lf 100064618856502))) (node (node (node (lf 1206973497100812292) (lf 126454038577176) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449600047) (lf 136354072559706) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 8560054939110678544396) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309861) (lf 130854635290686) (lf 3309861) (lf 3309861))) (node (node (lf 116558702747794) (lf 116559775957032) (lf 116558702747794) (lf 116558702747794)) (node (lf 4228259873) (lf 1117012566838542426) (lf 4228259873) (lf 4228259873)) (node (lf 195720049893444) (lf 828759098526138390) (lf 195720049893444) (lf 195720049893444)) (lf 3424613)) (node (node (lf 981886983818403986) (lf 119855223881768) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 44535120453641) (lf 8412724221582542372950) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 8781695102167609573408) (lf 61030076604459) (lf 61030076604459)) (lf 100059182333963)) (node (node (lf 125355869642914) (lf 117659958689846) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989323) (lf 8191075019440519381000) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 12349423658) (lf 7986798647) (lf 7986798647)) (lf 109959619084299)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080983764853276683) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 1523838) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843418185) (lf 93467615510536) (lf 62127843418185) (lf 62127843418185)) (node (lf 3195139) (lf 8560181059691454447664) (lf 3195139) (lf 3195139))) (node (node (lf 1433759) (lf 1277992) (lf 1433759) (lf 1433759)) (node (lf 131953275027628) (lf 136355548954736) (lf 131953275027628) (lf 131953275027628)) (node (lf 122060489179290) (lf 122055186694156) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522881) (lf 122059347443786) (lf 3522881) (lf 3522881))) (node (node (lf 6715326495144419672198) (lf 16643981352) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 55531042086981) (lf 8265123239698251857992) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 7674566195271317061658) (lf 131407277777095) (lf 131407277777095)) (lf 3482023)) (node (node (lf 6375596055) (lf 1523884) (lf 6375596055) (lf 6375596055)) (node (lf 1044945627757707400) (lf 1035947769519194202) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507192090855) (lf 108862657576996) (lf 132507192090855) (lf 132507192090855)) (lf 13690830859))) (node (node (node (lf 4630683653) (lf 136348502573176) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431523) (lf 125358016593996) (lf 102815948431523) (lf 102815948431523)) (node (lf 132506252353737) (lf 104462731952136) (lf 132506252353737) (lf 132506252353737)) (node (lf 3260685) (lf 891820490707484740) (lf 3260685) (lf 3260685))) (node (node (lf 11879456909) (lf 14362574934) (lf 11879456909) (lf 11879456909)) (node (lf 855785096552431766) (lf 9150503894947532996662) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1008928926708973774) (lf 7305703368091958116372) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3178833)) (node (node (lf 101715631349911) (lf 918844280247222312) (lf 101715631349911) (lf 101715631349911)) (node (lf 1026937276964864197) (lf 8634031101774372962380) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 66527500755017) (lf 6494001599448057430048) (lf 66527500755017) (lf 66527500755017)) (lf 3359103)) (node (node (lf 6509830161) (lf 109963646435400) (lf 6509830161) (lf 6509830161)) (node (lf 1053955576194228418) (lf 1117019159881777254) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 62129454063665) (lf 891813892429758502) (lf 62129454063665) (lf 62129454063665)) (lf 16643981319))) (node (node (node (lf 79791760605864921497911300) (lf 11543969816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96768634470564) (lf 123159664394326) (lf 96768634470564) (lf 96768634470564)) (node (lf 46734814781461) (lf 7305586270103599759372) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227927) (lf 14899675230) (lf 3227927) (lf 3227927))) (node (node (lf 10403094675) (lf 981902376980660310) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 963880283903017032) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 122055723565076) (lf 1892581) (lf 1892581)) (lf 3490139)) (node (node (lf 102815008792731) (lf 1053958868151468072) (lf 102815008792731) (lf 102815008792731)) (node (lf 127007486189767) (lf 8265105231896812109908) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803303) (lf 7453376406470775062560) (lf 136905372803303) (lf 136905372803303)) (lf 10200743947)) (node (node (lf 11476967587) (lf 1053962171115716698) (lf 11476967587) (lf 11476967587)) (node (lf 114912724033677) (lf 7010456377123196321800) (lf 114912724033677) (lf 114912724033677)) (node (lf 1085498367650955440) (lf 114360350015526) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 119859250413579))) (node (node (node (lf 1207006482449645572) (lf 10201579544) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16040468655) (lf 128657893703776) (lf 16040468655) (lf 16040468655)) (node (lf 122609976533143) (lf 882806691430170636) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260711) (lf 108864805060676) (lf 3260711) (lf 3260711))) (node (node (lf 30238650343447) (lf 125355869110312) (lf 30238650343447) (lf 30238650343447)) (node (lf 5033730115) (lf 123157785591904) (lf 5033730115) (lf 5033730115)) (node (lf 15638241477) (lf 936849887629803542) (lf 15638241477) (lf 15638241477)) (lf 3424615)) (node (node (lf 86322065875085) (lf 1035953265466703912) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259970569) (lf 8486529212276024311894) (lf 57729259970569) (lf 57729259970569)) (node (lf 199018785882154) (lf 7674593222366639472676) (lf 199018785882154) (lf 199018785882154)) (lf 117656804573224)) (node (node (lf 56628540153895) (lf 126456051843126) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449862223) (lf 828752500516749320) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161192) (lf 8191291210914331230250) (lf 206716307161192) (lf 206716307161192)) (lf 112158642372619)))) (node (node (node (node (lf 1335443) (lf 1053965465221333003) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 119860189937736) (lf 26940786647049) (lf 26940786647049)) (node (lf 101553901283135817486237712) (lf 7674638242969750470664) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3318163) (lf 122057602613296) (lf 3318163) (lf 3318163))) (node (node (lf 1140957193) (lf 126454307012648) (lf 1140957193) (lf 1140957193)) (node (lf 3691405347) (lf 918836590779400246) (lf 3691405347) (lf 3691405347)) (node (lf 53332690034775) (lf 828744804740546580) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162439) (lf 122059750096976) (lf 3162439) (lf 3162439))) (node (node (lf 7896026205551422750854) (lf 963870381587218472) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125907571876035) (lf 8486511190180933402696) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040911015) (lf 12349292570) (lf 16040911015) (lf 16040911015)) (lf 3391859)) (node (node (lf 12819112095) (lf 14362706006) (lf 12819112095) (lf 12819112095)) (node (lf 58829979623499) (lf 1026943868799320160) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058031) (lf 127554355527716) (lf 132507192058031) (lf 132507192058031)) (lf 14362001419))) (node (node (node (lf 188423) (lf 918820096091717656) (lf 188423) (lf 188423)) (node (lf 129205167055019) (lf 136353133035596) (lf 129205167055019) (lf 129205167055019)) (node (lf 8855378520966094717072) (lf 108860778528776) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3211535) (lf 999906881764573252) (lf 3211535) (lf 3211535))) (node (node (lf 14026940553) (lf 15436316774) (lf 14026940553) (lf 14026940553)) (node (lf 104465886920854) (lf 954863185017077814) (lf 104465886920854) (lf 104465886920854)) (node (lf 1843297) (lf 12349243412) (lf 1843297) (lf 1843297)) (lf 3375445)) (node (node (lf 101715094446217) (lf 1035937872303685672) (lf 101715094446217) (lf 101715094446217)) (node (lf 47834058006599) (lf 8265105227498765598796) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227529) (lf 7674638256163890004000) (lf 62129454227529) (lf 62129454227529)) (lf 3473791)) (node (node (lf 123705863938201) (lf 128655344107626) (lf 123705863938201) (lf 123705863938201)) (node (lf 1679437) (lf 1117024657439916144) (lf 1679437) (lf 1679437)) (node (lf 13577312605488242360368) (lf 1071957877524906022) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 1032203))) (node (node (node (lf 109960827576454) (lf 12483493912) (lf 109960827576454) (lf 109960827576454)) (node (lf 1433647) (lf 131955757547606) (lf 1433647) (lf 1433647)) (node (lf 186922681532436) (lf 828747003226963980) (lf 186922681532436) (lf 186922681532436)) (node (lf 3424537) (lf 7453367415764194721854) (lf 3424537) (lf 3424537))) (node (node (lf 1243006692703223812) (lf 1080987066341130336) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015911309471) (lf 954875283671515212) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925351) (lf 8781695095570539806740) (lf 1925351) (lf 1925351)) (lf 3408225)) (node (node (lf 120409073885339) (lf 1026938369496236072) (lf 120409073885339) (lf 120409073885339)) (node (lf 8486466154191170060422) (lf 1026937271729553492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388489) (lf 8560181050895361425440) (lf 132506789388489) (lf 132506789388489)) (lf 83571944439832)) (node (node (lf 1400995) (lf 1117015864433901664) (lf 1400995) (lf 1400995)) (node (lf 112713499443340) (lf 6125039683181291503624) (lf 112713499443340) (lf 112713499443340)) (node (lf 8523817079) (lf 122056931524646) (lf 8523817079) (lf 8523817079)) (lf 963880280480464968))) (node (node (node (lf 112711552966797) (lf 8265042148516679974936) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 126459138850916) (lf 12819226791) (lf 12819226791)) (node (lf 122060220711062) (lf 1044936278015803404) (lf 122060220711062) (lf 122060220711062)) (node (lf 3195179) (lf 127556503011396) (lf 3195179) (lf 3195179))) (node (node (lf 84023517438318590189256710) (lf 12214255656) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13624713411) (lf 1080990366889279590) (lf 13624713411) (lf 13624713411)) (node (lf 127558718357668) (lf 107762206408726) (lf 127558718357668) (lf 127558718357668)) (lf 3391851)) (node (node (lf 87971467575436) (lf 125352782102568) (lf 87971467575436) (lf 87971467575436)) (node (lf 114912455614661) (lf 9150621006130030886998) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857655943338) (lf 8781397866791225835556) (lf 130857655943338) (lf 130857655943338)) (lf 131950455947304)) (node (node (lf 88859811084653856798556166) (lf 12214845494) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040730831) (lf 8560027915313891016712) (lf 16040730831) (lf 16040730831)) (node (lf 16712007864) (lf 855785096081817648) (lf 16712007864) (lf 16712007864)) (lf 116557293273172))))) (node (node (node (node (node (lf 155653) (lf 1053959967663112203) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 14631256154) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714439) (lf 7231871349203642138632) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884026638398) (lf 1071957878195994672) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1187975) (lf 963853891597418520) (lf 1187975) (lf 1187975)) (node (lf 7583703081) (lf 128658296356966) (lf 7583703081) (lf 7583703081)) (node (lf 1558297154224275530) (lf 7674728317161321299980) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244337) (lf 8560226107782356140102) (lf 3244337) (lf 3244337))) (node (node (lf 118207768879251) (lf 14362001448) (lf 118207768879251) (lf 118207768879251)) (node (lf 1613893) (lf 8265060189303468556360) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 114359276273686) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)) (node (node (lf 2214846487) (lf 1080992560946429992) (lf 2214846487) (lf 2214846487)) (node (lf 128106595147913) (lf 1117010363788755030) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856897103) (lf 8560081973902582349860) (lf 62129856897103) (lf 62129856897103)) (lf 116559775957003))) (node (node (node (lf 1409359877) (lf 125352782102539) (lf 1409359877) (lf 1409359877)) (node (lf 10920940888539839889416) (lf 131954818023496) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 132505178595529) (lf 882806691161735176) (lf 132505178595529) (lf 132505178595529)) (node (lf 3178761) (lf 882809992917844030) (lf 3178761) (lf 3178761))) (node (node (lf 3288473609) (lf 109962706780232) (lf 3288473609) (lf 3288473609)) (node (lf 65424633159703) (lf 1035930181091246134) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825364451415) (lf 7674566191972782178324) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342663) (lf 130856782774366) (lf 3342663) (lf 3342663))) (node (node (lf 18143619751945) (lf 100064014286888) (lf 18143619751945) (lf 18143619751945)) (node (lf 125907840344261) (lf 1035937873914544200) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243941) (lf 8781587012478017601562) (lf 62129454243941) (lf 62129454243941)) (lf 3449251)) (node (node (lf 12819095703) (lf 15704883306) (lf 12819095703) (lf 12819095703)) (node (lf 120410282221763) (lf 9150621013826612281444) (lf 120410282221763) (lf 120410282221763)) (node (lf 1080995317913600174) (lf 7010555472807673069606) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 15436144742))) (node (node (node (lf 1368199) (lf 1080949682677350424) (lf 1368199) (lf 1368199)) (node (lf 1053944578930204834) (lf 125358553464916) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6107603027) (lf 8560226073697495678984) (lf 6107603027) (lf 6107603027)) (node (lf 3178773) (lf 1071965575314260038) (lf 3178773) (lf 3178773))) (node (node (lf 1204243) (lf 102266796474422) (lf 1204243) (lf 1204243)) (node (lf 136351858475160) (lf 8486511180285328752694) (lf 136351858475160) (lf 136351858475160)) (node (lf 1585320401457250336) (lf 108861583835156) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359063)) (node (node (lf 828746454143238280) (lf 1008918473160097832) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 98531217785703672605851654) (lf 9150593979034708475980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 909828290536620064) (lf 66528037642313) (lf 66528037642313)) (lf 131950455947275)) (node (node (lf 1008894837687255184) (lf 112161729790028) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1495239061920104516) (lf 7674512142180183867400) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175194321) (lf 7305793449980110340134) (lf 16175194321) (lf 16175194321)) (lf 1008906381149601846))) (node (node (node (lf 352267) (lf 119856968712216) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 126458467762266) (lf 7449468971) (lf 7449468971)) (node (lf 14295793812) (lf 8560036924712169029644) (lf 14295793812) (lf 14295793812)) (node (lf 3326235) (lf 114361960628286) (lf 3326235) (lf 3326235))) (node (node (lf 117108525703317) (lf 1117019161895043174) (lf 117108525703317) (lf 117108525703317)) (node (lf 860289795624386718) (lf 1008923976758198358) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1053968771944300706) (lf 90170020102166) (lf 1053968771944300706) (lf 1053968771944300706)) (lf 3539297)) (node (node (lf 837756402579759250) (lf 1026940568519524392) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 57729259987013) (lf 8412697199984778100822) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425608) (lf 122056528871456) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 117658214260822)) (node (node (lf 125905692565667) (lf 12483739702) (lf 125905692565667) (lf 125905692565667)) (node (lf 6376005711) (lf 7453205256490795139080) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 8781695105466144456742) (lf 8523800663) (lf 8523800663)) (lf 1080973870792310856)))) (node (node (node (node (lf 286739) (lf 117656200593419) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 15704997994) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843434573) (lf 8191102041038283653128) (lf 62127843434573) (lf 62127843434573)) (node (lf 16644964576) (lf 7674728336952530599984) (lf 16644964576) (lf 16644964576))) (node (node (lf 1302663) (lf 8486529178191163850776) (lf 1302663) (lf 1302663)) (node (lf 132503030849709) (lf 131957099724906) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245001371) (lf 8781541968785162420236) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440961) (lf 8560289158177139441734) (lf 3440961) (lf 3440961))) (node (node (lf 118208171532435) (lf 15435874344) (lf 118208171532435) (lf 118208171532435)) (node (lf 46734412161093) (lf 9150539933640156676168) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400238713586106406) (lf 130851950936086) (lf 13208400238713586106406) (lf 13208400238713586106406)) (lf 3408241)) (node (node (lf 4228112411) (lf 131949851967528) (lf 4228112411) (lf 4228112411)) (node (lf 1044949476249747652) (lf 8486529214475047567450) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 69826438291503) (lf 1044936279626416164) (lf 69826438291503) (lf 69826438291503)) (lf 1523723))) (node (node (node (lf 2483134469) (lf 128651317035019) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 117661435084876) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 132506252353741) (lf 1044936277747367944) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178765) (lf 12752191550) (lf 3178765) (lf 3178765))) (node (node (lf 5436219409) (lf 13423050824) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 7822338321638029361206) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025162959) (lf 7305658332095684329492) (lf 123710025162959) (lf 123710025162959)) (lf 3375437)) (node (node (lf 84122774184073) (lf 125356808634408) (lf 84122774184073) (lf 84122774184073)) (node (lf 1026932878649893058) (lf 8043735291414593568844) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66528037642343) (lf 6493992592248802672672) (lf 66528037642343) (lf 66528037642343)) (lf 3187075)) (node (node (lf 1318945) (lf 102266796605494) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 9150639029324633423974) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856913489) (lf 8560081975002093977638) (lf 62129856913489) (lf 62129856913489)) (lf 15704342539))) (node (node (node (lf 40134926082057) (lf 10200875032) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119232770189) (lf 136353669906516) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 8560289124092278980616) (lf 5839151123) (lf 5839151123)) (node (lf 3293461) (lf 1044946176573243466) (lf 3293461) (lf 3293461))) (node (node (lf 3422740499) (lf 12483526782) (lf 3422740499) (lf 3422740499)) (node (lf 12752216218) (lf 8855473083357955145782) (lf 12752216218) (lf 12752216218)) (node (lf 15101321377) (lf 114359142055956) (lf 15101321377) (lf 15101321377)) (lf 3391835)) (node (node (lf 1270031589404983306) (lf 1117004865827602472) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 118210990497987) (lf 1080976069211586636) (lf 118210990497987) (lf 118210990497987)) (node (lf 108807456308923179341512744) (lf 104464342564896) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 83571943735320)) (node (node (lf 2886000675) (lf 1035945573582946390) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 82472499068936) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145137) (lf 108862791794726) (lf 16175145137) (lf 16175145137)) (lf 100064014286859))) (node (node (node (lf 9887797105876965343236) (lf 128653061865496) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702699) (lf 14630764634) (lf 11879702699) (lf 11879702699)) (node (lf 65426780905495) (lf 828759097855049740) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162407) (lf 8781695118660283990078) (lf 3162407) (lf 3162407))) (node (node (lf 116558702772373) (lf 117659287601192) (lf 116558702772373) (lf 116558702772373)) (node (lf 401441) (lf 1035951072080609376) (lf 401441) (lf 401441)) (node (lf 195720049893412) (lf 7305703369191469744150) (lf 195720049893412) (lf 195720049893412)) (lf 3457381)) (node (node (lf 981886983952621714) (lf 1026943867054456872) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 57729259986953) (lf 8486511197877514797142) (lf 57729259986953) (lf 57729259986953)) (node (lf 199018987479114) (lf 6494001601647080685604) (lf 199018987479114) (lf 199018987479114)) (lf 109960223064104)) (node (node (lf 15302230181) (lf 119858981978166) (lf 15302230181) (lf 15302230181)) (node (lf 7449731147) (lf 8560009900915381501960) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 104465013653546) (lf 7986667575) (lf 7986667575)) (lf 981896874993221643)))) (node (node (node (node (lf 1204359) (lf 119855828156506) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 112163608428616) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192781) (lf 828759097586614280) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227907) (lf 114361021104176) (lf 3227907) (lf 3227907))) (node (node (lf 1695903) (lf 100066027552808) (lf 1695903) (lf 1695903)) (node (lf 1080961229026328720) (lf 16107159664) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698496154) (lf 127552744914956) (lf 14698496154) (lf 14698496154)) (node (lf 3547567) (lf 127556905664586) (lf 3547567) (lf 3547567))) (node (node (lf 7895918115861830975622) (lf 1032232) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97926681079912863791333380) (lf 9150566955237920948296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 7674611231267590848538) (lf 131407277777063) (lf 131407277777063)) (lf 3506545)) (node (node (lf 6375858207) (lf 13423181896) (lf 6375858207) (lf 6375858207)) (node (lf 1044949476249747592) (lf 1117012562812010586) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507192090831) (lf 114360215797796) (lf 132507192090831) (lf 132507192090831)) (lf 14228185172))) (node (node (node (lf 4630814725) (lf 85772107841560) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498147) (lf 126457528238156) (lf 129204227498147) (lf 129204227498147)) (node (lf 132505178546321) (lf 8560145008904202862600) (lf 132505178546321) (lf 132505178546321)) (node (lf 3293453) (lf 909834889216999492) (lf 3293453) (lf 3293453))) (node (node (lf 14026940557) (lf 14631010394) (lf 14026940557) (lf 14026940557)) (node (lf 104465954168998) (lf 8412670160794827784246) (lf 104465954168998) (lf 104465954168998)) (node (lf 1008928926708973726) (lf 96766955749396) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3211601)) (node (node (lf 101715094462601) (lf 954873077803057192) (lf 101715094462601) (lf 101715094462601)) (node (lf 1630279) (lf 8855392030659290234956) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 91270202834976) (lf 66527500754985) (lf 66527500754985)) (lf 3383707)) (node (node (lf 10625756950164884619280) (lf 112162669690956) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1053962173398221003) (lf 9150666053121420951658) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1657386792662138960) (lf 936849888703545382) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 16644104312))) (node (node (node (lf 110511187435657) (lf 102266125352984) (lf 110511187435657) (lf 110511187435657)) (node (lf 96768634470540) (lf 125358687682646) (lf 96768634470540) (lf 96768634470540)) (node (lf 186922681647172) (lf 82472767504396) (lf 186922681647172) (lf 186922681647172)) (node (lf 3277079) (lf 15570763880) (lf 3277079) (lf 3277079))) (node (node (lf 10403111059) (lf 1008923974744932438) (lf 10403111059) (lf 10403111059)) (node (lf 4228309039) (lf 981894682412531784) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 127553281785876) (lf 1925349) (lf 1925349)) (lf 3277151)) (node (node (lf 120407194837147) (lf 116556688949288) (lf 120407194837147) (lf 120407194837147)) (node (lf 127008023060679) (lf 8265123246295321624660) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 7674737335355692335136) (lf 132506789404873) (lf 132506789404873)) (lf 900803497418096664)) (node (node (lf 1351843) (lf 1080983768879988826) (lf 1351843) (lf 1351843)) (node (lf 114362968260804) (lf 84671522357256) (lf 114362968260804) (lf 114362968260804)) (node (lf 974931) (lf 8191291208715307974694) (lf 974931) (lf 974931)) (lf 128655343566859))) (node (node (node (lf 95118293082253) (lf 7527172385566955733016) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 131956428636256) (lf 11745452199) (lf 11745452199)) (node (lf 14899929286) (lf 909828289194442764) (lf 14899929286) (lf 14899929286)) (node (lf 3309863) (lf 8781541999571487998020) (lf 3309863) (lf 3309863))) (node (node (lf 47832447000599) (lf 126455380754472) (lf 47832447000599) (lf 47832447000599)) (node (lf 5033746499) (lf 1035953271103864932) (lf 5033746499) (lf 5033746499)) (node (lf 15638241445) (lf 12349259798) (lf 15638241445) (lf 15638241445)) (lf 3457383)) (node (node (lf 88521223348365) (lf 1053967664244621352) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729796874249) (lf 8634103164865969160278) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630363545428901930) (lf 91270471270436) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 123154362794024)) (node (node (lf 30239724199971) (lf 128655075131446) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027448523) (lf 7674584199774221926408) (lf 14027448523) (lf 14027448523)) (node (lf 25233924214) (lf 127554758180906) (lf 25233924214) (lf 25233924214)) (lf 1035944471588290644)))) (node (node (node (node (lf 1597587) (lf 1080987063388209163) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 123158724870216) (lf 57727649128485) (lf 57727649128485)) (node (lf 101553901350691461298487312) (lf 96766150443016) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3350935) (lf 127555160834096) (lf 3350935) (lf 3350935))) (node (node (lf 2214731789) (lf 136349911810088) (lf 2214731789) (lf 2214731789)) (node (lf 3691405331) (lf 954865387798429750) (lf 3691405331) (lf 3691405331)) (node (lf 69825498701915) (lf 7674521155976508391444) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211591) (lf 127557308317776) (lf 3211591) (lf 3211591))) (node (node (lf 1253401) (lf 981884780365135912) (lf 1253401) (lf 1253401)) (node (lf 117111747289283) (lf 8486529204579442917448) (lf 117111747289283) (lf 117111747289283)) (node (lf 15503777959) (lf 7674701303260138422298) (lf 15503777959) (lf 15503777959)) (lf 3252619)) (node (node (lf 14966595743) (lf 14631141466) (lf 14966595743) (lf 14966595743)) (node (lf 99739700883462732043010058) (lf 1035951068054077536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411994831) (lf 130852890460196) (lf 131407411994831) (lf 131407411994831)) (lf 14630838362))) (node (node (node (lf 319495) (lf 981870490875019288) (lf 319495) (lf 319495)) (node (lf 129205167022243) (lf 13691240524) (lf 129205167022243) (lf 129205167022243)) (node (lf 8855446076609906966672) (lf 8560181037701221892104) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3244303) (lf 1044942878038360132) (lf 3244303) (lf 3244303))) (node (node (lf 11879587985) (lf 15704752234) (lf 11879587985) (lf 11879587985)) (node (lf 136901614297241) (lf 8412697182392592056374) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332689952801) (lf 104463537258516) (lf 53332689952801) (lf 53332689952801)) (lf 3391829)) (node (node (lf 101715631349897) (lf 1117002666804314152) (lf 101715631349897) (lf 101715631349897)) (node (lf 56630151028807) (lf 8412679180088710447180) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227497) (lf 96767761055776) (lf 62129454227497) (lf 62129454227497)) (lf 3506559)) (node (node (lf 725166411895472272) (lf 12483657854) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 44535388921925) (lf 5534653800828964536328) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792259289136) (lf 7305766428382346068006) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 900819990092513334))) (node (node (node (lf 109961364447366) (lf 109961363914776) (lf 109961364447366) (lf 109961364447366)) (node (lf 3288719399) (lf 136353804124246) (lf 3288719399) (lf 3288719399)) (node (lf 1745092) (lf 7453178237092054122508) (lf 1745092) (lf 1745092)) (node (lf 3490073) (lf 107764890763326) (lf 3490073) (lf 3490073))) (node (node (lf 10182981044251920580612) (lf 1117015863360159840) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015844192430) (lf 963882482926272588) (lf 105015844192430) (lf 105015844192430)) (node (lf 1892547) (lf 828750302432985110) (lf 1892547) (lf 1892547)) (lf 3440993)) (node (node (lf 102815008776339) (lf 1035945568885194792) (lf 102815008776339) (lf 102815008776339)) (node (lf 8486466157489772093574) (lf 1035944470984310868) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835899593) (lf 114359947362336) (lf 136904835899593) (lf 136904835899593)) (lf 1277959)) (node (node (lf 1351717) (lf 1080989266438127716) (lf 1351717) (lf 1351717)) (node (lf 114362968211596) (lf 6493974564656153624584) (lf 114362968211596) (lf 114362968211596)) (node (lf 8121147495) (lf 127554489745446) (lf 8121147495) (lf 8121147495)) (lf 981894678989979720))) (node (node (node (lf 94568470151309) (lf 8412616101106624823320) (lf 94568470151309) (lf 94568470151309)) (node (lf 16040452263) (lf 128658162139236) (lf 16040452263) (lf 16040452263)) (node (lf 122060220711062) (lf 7453340366678639755276) (lf 122060220711062) (lf 122060220711062)) (node (lf 3244331) (lf 130855037943876) (lf 3244331) (lf 3244331))) (node (node (lf 84023517546404981246148614) (lf 1523752) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1614019) (lf 1117019163908309094) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 7674737329858134196246) (lf 1892455) (lf 1892455)) (lf 3441003)) (node (node (lf 86321998758028) (lf 1053968763756265512) (lf 86321998758028) (lf 86321998758028)) (node (lf 128106595147973) (lf 1035945570495938646) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 828759099465662500) (lf 1957999) (lf 1957999)) (lf 136348502523944)) (node (node (lf 88859811120685952352403462) (lf 13423296584) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198023) (lf 8781388844198808289288) (lf 13893198023) (lf 13893198023)) (node (lf 69826438225983) (lf 882806693846089776) (lf 69826438225983) (lf 69826438225983)) (lf 116556688949259))))) (node (node (node (node (node (lf 286725) (lf 1080981567373705302) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 15033909344) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 7305658325498614562824) (lf 16040845519) (lf 16040845519)) (node (lf 2040049) (lf 104465416306736) (lf 2040049) (lf 2040049))) (node (node (lf 1302673) (lf 8265123213309972791320) (lf 1302673) (lf 1302673)) (node (lf 62125695639569) (lf 131956831289446) (lf 62125695639569) (lf 62125695639569)) (node (lf 1558297154224275482) (lf 7453376395475658784780) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3359031) (lf 122059079008326) (lf 3359031) (lf 3359031))) (node (node (lf 100615985504407) (lf 14630469672) (lf 100615985504407) (lf 100615985504407)) (node (lf 55530236715075) (lf 9150503904843137646664) (lf 55530236715075) (lf 55530236715075)) (node (lf 65427854647335) (lf 8191291199919214952470) (lf 65427854647335) (lf 65427854647335)) (lf 3309935)) (node (node (lf 4228128799) (lf 1117021358502264872) (lf 4228128799) (lf 4228128799)) (node (lf 114912455598217) (lf 8412724223781565628506) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856897071) (lf 855785095276511268) (lf 62129856897071) (lf 62129856897071)) (lf 117659288002646))) (node (node (node (lf 2483101701) (lf 1080990363466727526) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (node (lf 123709085556937) (lf 891813890416492552) (lf 123709085556937) (lf 123709085556937)) (node (lf 3211529) (lf 891817192172601406) (lf 3211529) (lf 3211529))) (node (node (lf 5435957257) (lf 136350985846904) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 1116994974384062518) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105784551419033653416149022) (lf 87970862596116) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457353) (lf 130857453863016) (lf 3457353) (lf 3457353))) (node (node (lf 1261025489527685140) (lf 112162668904488) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 125908377215173) (lf 9150639012831959007304) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 127553684439066) (lf 66527500755045) (lf 66527500755045)) (lf 3473785)) (node (node (lf 14966579351) (lf 16107536496) (lf 14966579351) (lf 14966579351)) (node (lf 129206375243971) (lf 1035953267077333092) (lf 129206375243971) (lf 129206375243971)) (node (lf 1080995317645164718) (lf 7305703377987562766374) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 15435874315))) (node (node (node (lf 1630343) (lf 1116978479696379928) (lf 1630343) (lf 1630343)) (node (lf 1053944579064422562) (lf 126458065109076) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5704933443) (lf 122054918258696) (lf 5704933443) (lf 5704933443)) (node (lf 3195157) (lf 936859785516154954) (lf 3195157) (lf 3195157))) (node (node (lf 1543675923) (lf 1026920781068402742) (lf 1543675923) (lf 1543675923)) (node (lf 16644513944) (lf 9150593966940080570422) (lf 16644513944) (lf 16644513944)) (node (lf 193520556703776) (lf 8560181044298291658772) (lf 193520556703776) (lf 193520556703776)) (lf 3424599)) (node (node (lf 828750302635278472) (lf 1026932871938015272) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 98531217821735768226848774) (lf 9150611993433217990732) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642281) (lf 936849888300892192) (lf 66528037642281) (lf 66528037642281)) (lf 136348502523915)) (node (node (lf 1335331) (lf 1080980470345105492) (lf 1335331) (lf 1335331)) (node (lf 1495239061920104460) (lf 81372987424776) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175194289) (lf 7674728331454972461094) (lf 16175194289) (lf 16175194289)) (lf 1035927978913873974))) (node (node (node (lf 614411) (lf 123155503644696) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 128657491050586) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 7453250294686092181516) (lf 1761367) (lf 1761367)) (node (lf 3244321) (lf 122058542137406) (lf 3244321) (lf 3244321))) (node (node (lf 85772108734610) (lf 126454307209318) (lf 85772108734610) (lf 85772108734610)) (node (lf 516145) (lf 1026938375267713110) (lf 516145) (lf 516145)) (node (lf 1876069) (lf 7305658333195195957270) (lf 1876069) (lf 1876069)) (lf 3375461)) (node (node (lf 981871590655615122) (lf 1035947767908483112) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 40136939708425) (lf 8486484176279750525014) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465800) (lf 127554087092256) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 1105960)) (node (node (lf 11544076450) (lf 112162400469046) (lf 11544076450) (lf 11544076450)) (node (lf 7449747535) (lf 7674566185375712411656) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 96768432144426) (lf 8523800631) (lf 8523800631)) (lf 1117002667811340360)))) (node (node (node (node (lf 548883) (lf 1008926169741606923) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 16107651184) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192783) (lf 8560036922513145774088) (lf 62128917192783) (lf 62128917192783)) (node (lf 3162371) (lf 107763951239216) (lf 3162371) (lf 3162371))) (node (node (lf 1433735) (lf 8855464059666025971736) (lf 1433735) (lf 1433735)) (node (lf 132503030833297) (lf 136355146301546) (lf 132503030833297) (lf 132503030833297)) (node (lf 14899962058) (lf 8191264172823892541452) (lf 14899962058) (lf 14899962058)) (node (lf 3473729) (lf 8781650087062056714310) (lf 3473729) (lf 3473729))) (node (node (lf 118209782145171) (lf 15704342568) (lf 118209782145171) (lf 118209782145171)) (node (lf 55530505183301) (lf 8043744296414825070664) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638257863) (lf 8781695096670051434518) (lf 15638257863) (lf 15638257863)) (lf 3441009)) (node (node (lf 6375596059) (lf 136347898544168) (lf 6375596059) (lf 6375596059)) (node (lf 936859236700815496) (lf 8634103167064992415834) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 110620845065368920025317422) (lf 104464611000356) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 13422878792))) (node (node (node (lf 4630618117) (lf 131950456062064) (lf 4630618117) (lf 4630618117)) (node (lf 102816082665643) (lf 119860458373196) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085556881) (lf 1071957875511640072) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195149) (lf 1044939579503476798) (lf 3195149) (lf 3195149))) (node (node (lf 9731940489) (lf 13691486284) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 8043699250522946633782) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245099727) (lf 7674593213570546450452) (lf 122610245099727) (lf 122610245099727)) (lf 3391821)) (node (node (lf 101715094462613) (lf 131953878499368) (lf 101715094462613) (lf 101715094462613)) (node (lf 1026937276696404162) (lf 8412670172889455689804) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129454243913) (lf 90170691190816) (lf 62129454243913) (lf 62129454243913)) (lf 3219847)) (node (node (lf 6509830175) (lf 918834391085056054) (lf 6509830175) (lf 6509830175)) (node (lf 129207314768067) (lf 9150666050922397696102) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856913457) (lf 855785095410728998) (lf 62129856913457) (lf 62129856913457)) (lf 16107233392))) (node (node (node (lf 79790579942186610048679940) (lf 1026904284635398168) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318390243469) (lf 14228111444) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586579) (lf 8781695088973470040072) (lf 6107586579) (lf 6107586579)) (node (lf 3162391) (lf 13960151120) (lf 3162391) (lf 3162391))) (node (node (lf 5570224147) (lf 112160656048204) (lf 5570224147) (lf 5570224147)) (node (lf 104466155389082) (lf 1035927978309894198) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101206689) (lf 8191291198819703324692) (lf 15101206689) (lf 15101206689)) (lf 3440987)) (node (node (lf 10404368998033136959498) (lf 1026937269984591912) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 127007083520195) (lf 1117004866230616140) (lf 127007083520195) (lf 127007083520195)) (node (lf 132506789404901) (lf 8560145022098342395936) (lf 132506789404901) (lf 132506789404901)) (lf 10200743943)) (node (node (lf 3422871587) (lf 1080981569856733270) (lf 3422871587) (lf 3422871587)) (node (lf 114912724082829) (lf 5903651732698609958920) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789224625) (lf 8191246172719034187814) (lf 132506789224625) (lf 132506789224625)) (lf 112162668904459))) (node (node (node (lf 9887797105876965343236) (lf 131951596797976) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702695) (lf 125359358771296) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248672326) (lf 7305703363693911605260) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211559) (lf 7453376426261984362564) (lf 3211559) (lf 3211559))) (node (node (lf 1237015) (lf 119858310889512) (lf 1237015) (lf 1237015)) (node (lf 175926021586976) (lf 1053965470590124128) (lf 175926021586976) (lf 175926021586976)) (node (lf 195719848296484) (lf 96767089967126) (lf 195719848296484) (lf 195719848296484)) (lf 3506533)) (node (node (lf 88521223397525) (lf 1035951066443415592) (lf 88521223397525) (lf 88521223397525)) (node (lf 57729796874309) (lf 8634085150467459645526) (lf 57729796874309) (lf 57729796874309)) (node (lf 199018987479082) (lf 828753601907441700) (lf 199018987479082) (lf 199018987479082)) (lf 112159246352424)) (node (node (lf 1368103) (lf 123157516910646) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 6125057697579801018376) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 111062083518506) (lf 2039929) (lf 2039929)) (lf 1053954470104891403)))) (node (node (node (node (lf 1335431) (lf 119855223881739) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 116561655005256) (lf 57727649128487) (lf 57727649128487)) (node (lf 62127843418129) (lf 7010555456314998652936) (lf 62127843418129) (lf 62127843418129)) (node (lf 3260675) (lf 8191291214212866113584) (lf 3260675) (lf 3260675))) (node (node (lf 1695919) (lf 123155772080168) (lf 1695919) (lf 1695919)) (node (lf 131953275027600) (lf 16644030584) (lf 131953275027600) (lf 131953275027600)) (node (lf 122060489179290) (lf 130851279847436) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178821) (lf 130855440597066) (lf 3178821) (lf 3178821))) (node (node (lf 7896026202252887867526) (lf 102266795638824) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 112713432342723) (lf 981894678385999944) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608413863) (lf 7674638252865355120666) (lf 128108608413863) (lf 128108608413863)) (lf 3539313)) (node (node (lf 10805829787) (lf 13691617356) (lf 10805829787) (lf 10805829787)) (node (lf 1044949476249731208) (lf 8486529217773582450784) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507192090799) (lf 8560226089090658467876) (lf 132507192090799) (lf 132507192090799)) (lf 14227767307))) (node (node (node (lf 1105927) (lf 10470227992) (lf 1105927) (lf 1105927)) (node (lf 129205167038635) (lf 128656551526476) (lf 129205167038635) (lf 129205167038635)) (node (lf 8855446076609906966728) (lf 107761266884616) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3326221) (lf 936856486981271620) (lf 3326221) (lf 3326221))) (node (node (lf 10805715081) (lf 15033663584) (lf 10805715081) (lf 10805715081)) (node (lf 104465954168982) (lf 8486457137089800208438) (lf 104465954168982) (lf 104465954168982)) (node (lf 1008928926708908190) (lf 8191147083631627206676) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244369)) (node (node (lf 88520954912905) (lf 1008916274136809512) (lf 88520954912905) (lf 88520954912905)) (node (lf 47833655337027) (lf 9150539935839179931724) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731273269289) (lf 8560036935707285307424) (lf 57731273269289) (lf 57731273269289)) (lf 3408255)) (node (node (lf 88521357631641) (lf 119859251085402) (lf 88521357631641) (lf 88521357631641)) (node (lf 1053962173263995074) (lf 1080992561886003306) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1657386792662138928) (lf 12349390886) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 16643981323))) (node (node (node (lf 83572548509830) (lf 1080958478770372632) (lf 83572548509830) (lf 83572548509830)) (node (lf 95119165653132) (lf 126458199326806) (lf 95119165653132) (lf 95119165653132)) (node (lf 186922681647124) (lf 8559964867118130970636) (lf 186922681647124) (lf 186922681647124)) (node (lf 3293463) (lf 15973417070) (lf 3293463) (lf 3293463))) (node (node (lf 84672462880915) (lf 1026943870812586080) (lf 84672462880915) (lf 84672462880915)) (node (lf 8523341879) (lf 1117002671233892424) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 130851816718356) (lf 1876163) (lf 1876163)) (lf 3318163)) (node (node (lf 102814874558611) (lf 981902372551442472) (lf 102814874558611) (lf 102814874558611)) (node (lf 7896134315035445444742) (lf 8634103163766457532500) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 108862389141536) (lf 136904835915977) (lf 136904835915977)) (lf 963853892201398296)) (node (node (lf 11476983971) (lf 119858311184474) (lf 11476983971) (lf 11476983971)) (node (lf 936861435992506508) (lf 8559982879317617229832) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 679987) (lf 8560226090190170095654) (lf 679987) (lf 679987)) (lf 131953878499339))) (node (node (node (lf 112710479126669) (lf 7822320290746845429784) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 136354475212896) (lf 12819226795) (lf 12819226795)) (node (lf 14899929238) (lf 936849886958714892) (lf 14899929238) (lf 14899929238)) (node (lf 3326247) (lf 114362363281476) (lf 3326247) (lf 3326247))) (node (node (lf 47832446984211) (lf 131952938975272) (lf 47832446984211) (lf 47832446984211)) (node (lf 5570617411) (lf 1080989267377651812) (lf 5570617411) (lf 5570617411)) (node (lf 15369543845) (lf 104463671476246) (lf 15369543845) (lf 15369543845)) (lf 3342697)) (node (node (lf 720662262378037388) (lf 1080989262411497512) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12101532530700077023300) (lf 8855464093750886432854) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407411765419) (lf 8191102056431446442020) (lf 131407411765419) (lf 131407411765419)) (lf 125353386082344)) (node (node (lf 56628540137507) (lf 131953610063926) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027448519) (lf 90169080578056) (lf 14027448519) (lf 14027448519)) (node (lf 25233924200) (lf 130853293113386) (lf 25233924200) (lf 25233924200)) (lf 1117009264881107028)))) (node (node (node (node (lf 1597603) (lf 123154363039840) (lf 1597603) (lf 1597603)) (node (lf 57727112224777) (lf 125357748158536) (lf 57727112224777) (lf 57727112224777)) (node (lf 101553901350691461298454544) (lf 8191147077034557440008) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3482023) (lf 130853695766576) (lf 3482023) (lf 3482023))) (node (node (lf 3288473613) (lf 10470015016) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 963872587053187126) (lf 1499191) (lf 1499191)) (node (lf 69825498701911) (lf 82473304375316) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227975) (lf 130855843250256) (lf 3227975) (lf 3227975))) (node (node (lf 18143619768341) (lf 1008906378532012072) (lf 18143619768341) (lf 18143619768341)) (node (lf 125907840311491) (lf 9150611991234194735176) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 7674755346455666966554) (lf 131407143297191) (lf 131407143297191)) (lf 3375481)) (node (node (lf 10671579287) (lf 15033794656) (lf 10671579287) (lf 10671579287)) (node (lf 113813212455107) (lf 9150639026026098540640) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080995317913796814) (lf 8560289139485441769508) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 14630469643))) (node (node (node (lf 581639) (lf 1026906487148806168) (lf 581639) (lf 581639)) (node (lf 837765199746654370) (lf 117661971955796) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8855446076609906933904) (lf 111059801817096) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3260687) (lf 936857586492899398) (lf 3260687) (lf 3260687))) (node (node (lf 14027071633) (lf 16107405424) (lf 14027071633) (lf 14027071633)) (node (lf 12416630936) (lf 8486484158687564480566) (lf 12416630936) (lf 12416630936)) (node (lf 193520556818512) (lf 7674728321559367811092) (lf 193520556818512) (lf 193520556818512)) (lf 3424597)) (node (node (lf 6789122479188201341064) (lf 109959619084328) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 56630687899719) (lf 8855401037858544992332) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 8560081971703559094304) (lf 66527500738633) (lf 66527500738633)) (lf 83571943604235)) (node (node (lf 1008894837821505688) (lf 918844286689706056) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 44535388921869) (lf 7010393326728413020168) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194345) (lf 104464745218086) (lf 16175194345) (lf 16175194345)) (lf 918834384642424839))) (node (node (node (lf 900803498022609030) (lf 112160387203096) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7449485359) (lf 14362329174) (lf 7449485359) (lf 7449485359)) (node (lf 1745044) (lf 8559982881516640485388) (lf 1745044) (lf 1745044)) (node (lf 3522841) (lf 108864402407486) (lf 3522841) (lf 3522841))) (node (node (lf 86321931657363) (lf 123155772325984) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015844192414) (lf 1008918479200059468) (lf 105015844192414) (lf 105015844192414)) (node (lf 1892515) (lf 7674566193072293806102) (lf 1892515) (lf 1892515)) (lf 3473761)) (node (node (lf 120407194820755) (lf 1117010363385823272) (lf 120407194820755) (lf 120407194820755)) (node (lf 8486466157489704943750) (lf 1053958869493825620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803273) (lf 8191291205416773091360) (lf 136905372803273) (lf 136905372803273)) (lf 1278087)) (node (node (lf 1315073083908046852) (lf 1117019162968784998) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1695823) (lf 828750301493461000) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 130853024677926) (lf 8121147479) (lf 8121147479)) (lf 1008916276754251848))) (node (node (node (lf 112160656195725) (lf 900803496814116888) (lf 112160656195725) (lf 112160656195725)) (node (lf 16040583343) (lf 131956697071716) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 104463000387596) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 111063962566726) (lf 3309867) (lf 3309867))) (node (node (lf 84023517546408279848181766) (lf 13422362664) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 13624729795) (lf 126456320475238) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 108861718052886) (lf 61029942616135) (lf 61029942616135)) (lf 3457387)) (node (node (lf 87971467526284) (lf 1080990361923141672) (lf 87971467526284) (lf 87971467526284)) (node (lf 110514274869385) (lf 9150639020528540401750) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856929895) (lf 7305703376888051138596) (lf 62129856929895) (lf 62129856929895)) (lf 9060728872)) (node (node (lf 100617059360931) (lf 13691732044) (lf 100617059360931) (lf 100617059360931)) (node (lf 14966972619) (lf 6494001586253917896712) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563640414) (lf 936849889374634032) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 981902375571374166))))))
set_option maxRecDepth 524288 in
private def p31425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cd42ec46f78e6a1be2378c7350de11a2634487088daf1a2437b46b98d121ae236ac6d70e0d19ae36b866a8d331c1436a46138e5e184a334c72f0d31185e39786688bb31c642ec40138c2e004a30ac6150025184e30980128c1f183c0094f47807a3d1a7adc0cb00763d6a7ecc0af1ead3e460228f909efb01047be4205808a0812106c045041908260228208840f0114103420b808a082a1acc04706b1044e02181128233010c08c411b8086046a02fc04100bd045e0218116822b010c08a435b808e0d6a1aec04706b90d5e02383568cf704bc33d4edf85fe3b7a76cc0bb1db13ab60228eac8ce709fc7bd412b8332010c09586729faf13840104f71814a3dc27d0c18d007a0a8c7d04fd5823a0afa1afc04706bd3f4e24a84b69393127c4e446ab8d121aaa33ac42907a9186600986190ce93f46063811f01f13f3e00e83309f9b07440f44fcb8206035a7e4c10908f13f1e1aa84789f8b09e42d4405b8082016a31fc52f1e09020e31f80829f870fe404c48c585ae231202bc12d00ad192e382864a9f831a6c3124fb58072019c30d8fb49e8f09847a346a98d3a1cbc3544fbf84da026231cc039010618e4396862500a6001c7a44fbd851e02627b0c0831ec203ea4c6c0b31f7526164bf89850b1226327ddc04504de02627dcc2a300193ede045829680df008c0374fb587c200e417a836b06891ace359841a8c3b187403546438c86020a20fc4bd083d3d9e31c80829e933d240fd471b8e621c6c2ec46358c6a19d27a9c5cf052d1a1601c8211004e013a32bc6290d0918ae09180a3042a0974006c0390c561b5c33a81f9001a001c7a9462b807218ac32b8f669f67194c3304f558026020c7aa86129f63025c21f4faf83d23eb60e982549f57170c767467b81a219ea352c6890d49187630e80829d9b09340e981e68c7718ec041441f8106107c76686389f5302cc1484fa782720b1a7d2c039013601ac0288fa38c5218c27d0c0cb01f13e7e225849b090d3e7624d8b9a9e7f011479f4f9b84e20b827ccc44508a908a603282289f2f19e4393467f8cfe18d636b86349f2b02cc12782909f2702cc127807c8c331b5c30c4f9184de081233cc7130cf13e3e043808d00ad3cd62228f348c4318843614f3f84de3cfa7c6c44109813e2e2ed85f29f131cdc366c7310d993e1e2608f85888217d2391c7250e45190632080829f071b24371873c8d7b1cc435e4f818bca127c3014f7f8a4e3b02399c7350e663cb27bec0b70262015a7bdc3fb01313de620384b68cf7010c0d282ad022508ae11580831eaa19ea338c71d0ce13dde33386298e3a18a27b8c03d042a3dc27bac03b01063d840804f73812a0b927b8c025009d18be397862e8d071a0c1454f6f9d6a1b9a7b5c065007a07347b5822b1edb19bc7aec72f0cf519b6041806d0c3b18e4396862c8c371a94041861d0c85184633686750c22186c31286a31eb918f631e80829ebb3d74029469f8e3a1a7a7b5c1cd03f53da617a846b06913d9e027800501f13d961fa80989ec73d840414f5f9ebe020a329c71d0ca53d86329871d0c793d7e31f8ee301f13d7600483448c9f1cb43274f458076009c0518123009e020c7a286248cc71c143314f4f9e9e19b27adc18b01f13d66396866c9eaf010402b469b8e5a1a6a7aac72f0c7519ce06881128cab195438286729ea703e40278f518c9e3d3e39686248c8f1cbc3234f4d8c3619d27a5c7370df71cc437d4f498cea020c30d86409e8f07340fc468381061a0c7a2c72d0c713d0e043808905c93d06022827b1e7f0744102405d80820172388c73b0b6e187e30f87109e7b3adc2f84f3b803e079a75dc40b07a90b7e2ed8eba85bb0b7c04982dc9e7302541704f378646117279ac4571e671b0c2fa86218c421ca2311c6230e653cc608582b89e5f01dc1ee4f2d8bb6180a311c6230e3e17d2795c1a905c23ca604b84b89e4f176c2fa4f2583aa0082791c4c108861b74790c6bf08ad277614289dc9e3f179c30146878e6a1a1a78ec4bf1e371af439886da9e3303940bc4f1781ca117a78ac44508ad3c4e19f8e8a8d7f1c9435f465d8c421972788c6bb0d971cd43654f0f8d961cd438f4f0d88de1aec362c7350d893c2e00d801d09c917b62f68f0981ea11c2783c27504813c162ff85b51e071ccc39a870a9e0312fc220c7230e4a1b7221bc4370116110277fc5e705ae0a9a77ec44308a93bee00e832a9df3074c1684ef7859a0b440e98ef584ee0902779c0410172015a778c3fd05fe0ee2777c941166e15045974eed98820da461d4eeb81ce3ba600d81e88003001c000825d03f63b9e145866d0e5a1a0a772c087011612da02cc041016e04dc02c46a18d423b8e38286549dc302440104edf808e0ff41ab4edd87fe0ee276dc4070131130e24e84c2838b02dc020813d00ad06fe0e28087037d3b66020838b00b53b5e14b8ed581260702769c0410172016a768c0410712016a767c0bd052d3b3639686b29d9709cc2d34ec987f210fc04384b6896b0fdc023837b05f20d62259c4b5012a12ca763c04101760e1c02d4ec5833a132c1fc84b69d87010405d838700b13b062f984ed1d7f1c84374c7310dd13af61cd848a9d7717cc75cc6011d6f1c7c75ac7350e653ace2ef85f49d63152c2fb4eaf8bc217d2756c1d704ea0832755c49b08961212111c1f30445) (ReplayFast.packedGroup 6 0x451e2c09145a15615b28a1c49d090945062bf856ca27f01ec12a513d8636008289dc1dd09d91c3e375870ea06740cc0294ceb99d6368c1518dfaa273170421f51379d6a180289ac6c308a944ce1cd8eaaa0e741cc26051318a823b02897c5470be544b61cd8484a2570e6c2b951298046013a893c6c30e523aba892c49d090d4076011901ca24709d40eb8206a2430dcc10f84e91271447e13791169283253c4a0830f126944760ed82d0a237126c88cc6cd0db6130288bc1d1040d445625c80870879444e060843ca22300f40e4860ea04f0be4813510f80ce0fac371510d84ce065431e510b8bc61802884c0bd220f066c04c5105817a440e0ce8098a20338e41b88e4e847f09b412481d3047d1cce399871ea1ff14cc7538ddd0a0a3a2287ec445090d3afe75f85f2a1f70d3401050ef808643ba87ad0f5058943e62db90f78c3e1c9a87ac19b21e143ce7c48486a1e318240e150ef808e11ea876c6890d0143ae331863300d943a60c580cb0299439e13882e2a1cb3e8c03550e3827205f2808c09b0046132c8088438a1c30f847b050df84ee02627b0c03b1ec143760c5814d1f6603ea86dc4f903d143661f884ff0689435e045805aa1ab067c06a811aa15b0ff48564f63830a3d8c07f50d3897e1b6c36e86bd0e46116c22b83650baa17c2868c56f05a6433e11382ca85331b4437c85810ad90a4e14c80890525433603d817ea197432c86689130a7a2a02866c5470a72242a865ca931222150453f50c980fe0952172c27105c9431e860849f0d76431675a85fea18707cc6d750c18886115a85cc443217142fe24f8f81217b130485dc6e10e7942e67c084570d7e1ce285bc5410be13cd62ed8f3482cb034c0b250b58b021802859c27705c512ae25583b2a163101c2d350af816a10f2856c2ff06b142ae27586eb0df9421e84383c8a1530f4417d832aa14f1ac41e450a5893a1302851c3a9207d428637484eaa13f0c4c1e4509d88861af422a506780f6419a84dc15b02f94266085847ca12f421c2b85095864e1192849c4990bfd424637c8572a11f1264796508d82160ada845c23705a115c62c08570a1130ea424750878dee1ab2842c6db097d420e182845ca103042c23b507f82b6124283ec4d9004141ee24e8488a0f31ca42fa4f21888a3c84367507784ee0b8283ac7210be941ce36d86dd0d7a1c8c22b85d50be941c60d884c6a0df0564010506d89b2135c010506b881612fa834c45708aa0364182906782fe0f740d6840b098d3ef61468fbca0cb08dc16550638d621b42830c06700c20f1a82fc06700ca15ca82ec7230df90f1e20a83c6a0b73e7c82cc6cf0e4617d282bc4450915415601e86a30d3e3d3431e800b03f5414e03383ed0dc541460588098a01702fc805504f8c5e1a727e0c3451f82014a7e1c19d017e3f0a826c029014a08841b98052a0973844824c3671c1d411e6488505190d4116257848ea08702e476841eb83aa008426b81eaa083064415180f8a07f12a4247503d81a6065c0b78164a07706640e150398336070a7ebc4e31fad40de00e851906bd17262e48296a06b3f640bb50339e9e07ea818c2fd065540be1fb8358a05b3be40f4502b83921a147a781f89ea703047a9502988060d7a813c37d06b1409602181a50131408e1388290a043132c0e1501f80460dc41e1901d80a2406e7d1806ca033034409780e6a02f069c089501581723f8a809c5d1052d3e8633e86531f4140461dd806ca01f182c14b500d812e10e2805c4cb0381402616882e09db706a476d500785e20d0a2cac59501314016068811a8ce706940218672a0070bf41975001880e3f9a76dc27f1db53ffe32380dc9eef3ddc0da4ffd899e10e233fc023013619fa7fdc3c300d93fe636586d9097d3fde09d82be9feb007c0f44ff387ee0d5a771c1d503d1195632a81fc80273b8c00947258b961c927f8c3f708711c9605887249fdf18947b84fed853e0b027f5c2f906553fa600f832c9dcf3b9c0fd46b38dc61aca7f3c27f0b4d3f9677c81e69fc704ec7ab464b8c96004a7f0c2f906bd3f7e31480529fbb0be41ac4fdb85e20d127e8c3f706bd3ed606881129f4b09fc1704f49853e3d227b5c4f9065d3da605a83d301013d9e14f82be8cff01ac33f822c9eb70bf40104f51809e3d447ad4f498bf20b027a2c27f05c53b5e05b81371ead1cd637084be8e630e1402d472f817e10e2396c445061a1152392c4cf087d19b6030866c8e3b00f47a4471987d23ed2308c03f0c211c4e0c28f448e130fac7b4470780c23e92382c0bd1dad1c0e0c28fd08c570614315406f80c201ba37fc2611ed5014e01c8052809f00e40274051807201420a6c063029907e601e81f880e70184039414f80c6053a1a2c03f068901ae030806a868700fc1a14349807e0d221a3c03f068d07f601e81fc83f700f40fd41018076040207dc03b01f503f601d80fc81ff00ec07f40f9807603e21cec067073901b6030806c80e30184038422d80ca08b202bc04300ad1bce39286f28d8f1c94363465b8e4a196a375c7250dd51abe39886ae8c2b1c7430a46498e3a1922371c72d1ecd183e396860e8d2b1cb438146938d2a1a4a32fc6950cbd1b8637186e08da71b8c36946c98dc61b22361c6e30d851be638986fe8deb1c4c37a46b18e261ac2353c7130d4d1bb638986ec8bb3)) (q (ReplayFast.packedGroup 6 0x1c7a078c041178d033e25d8cab008e010461d8cab0ee20d8416a8091010a01140208c41188e302c067843906ca140c1dd8c37079a30fc354882921a6190419487f4819f033c655804117ee024404283610ee2310421f804518160b5400b8c4922ea07a432b854f1959033e655836101220214067843f01e217141b080cf0122021421f85d10a0d1906299853f1045141e02280470a420b5402085070efa20a429b863ba316303a283c045008e148402090ff1892302c109877881e332ac06783611d1d033e3b880411881033612e80370c76190438e86131e9a141c06680cf03f21764078871f0be21d62655ccab0a461dc48d48cae9963414c3124caf995e0d9c655877106c20b540488085008a005c658843f1ba639dc86d8d9504221df2658ccaf06ce32ac3b8836105aa011400b8cc7105232c466490db1985332673b91751cf9331e02280170a9e07a4661c77d19833304108821b1ba6173c6d54cc19aea365410a85cf1b0532c602285050b96374a657ccab0ee20d8416a8091010a011c0228e831b9a10fc2e78caf1c2132ae3b88cab196232cc65fc361012202141b38e7b1d3a3a8c21c83bb079a1aa474a4cb1808a011c290836106da32c2659c04717923a1a658c091010a011c74185c5087d32ae65591a70ee202340428047196232cc65f919b1aad32fe051837306c202440428047008a010c67f8dcd1ce63a0c091821908720eec1e98c890046406c0274cb3808e3a22658c2d506c20db404880850ee23a7421f80451bba32b428285c51d4d32b68d4882899571dc41b082d5012202140228cab195a0d9c1b68cd119623364660843f08720f341dd8ccb0d52171466d85051052434c2fb87f50e420ca437484eb10451aa617a83e90122023427e84b9096e119c23f86a9069132b6655877106c202440428047008a330c6568cc7087e086465985c5199132ce0238cc7008a32b42be85010a421de2655c77106c20b540488085008e32ac661843f008a011c6568cc30b9e32cc657c2150a4646aa655c77106c20d9c7478cbf235a32bc8bc8caa995f148c0228caf04220b548d551ad808a32bc29182d509f232ac10891ab8efa46a678085f6a34f1dc41b08091010a011c8d28e8d1c9d4696720836d1ca938ce719837306ce390a719ce3306da38f28d1ce3f23430d9c71b4f6b80323daa8bfd17d22fd467e27c9178a33b188477e519b8272070a8ccc08d010a070a64fc123193d465e2ed85fe9f83189c30b81e09937326c7aac041008e30ea6f1c07b07b934be25c8c468d531aa41ce4c9b86d61f125e1c6e1098103ce0468085023a070c07940118ede309a003c011000e3f023bbc1ad027d03ce0218041178503c607980f11ea91dbe1b583711c650b5604682d5010a070c3e287771936102c02380410ede34bc1ca918717923592697c751011a02140e1808f002e34d410882151a5e07a42ae8559230e0a5c69e476f811a02140e1804700861d346f18ce11aae46443b747c580822f24623477799361dc65e480470082311c1b58e8685ab1f145e48c9b008e01140218041002e311c6848ddb1d0e0dac3b782110432394c6cc8ea3057a0b540f4476f8816011c02087750ee61db42348395071e157c2ae8523060a1dec3bb84150ede13ac19186ef226a1dc23e2cbc921dd0b562a8855905aa1f1420c87c903e6209a6b8c047008a01046038d710436369a16ac5510aba0b528cac2850f91195e02380411896141461d428b8cae0a2a8c9c08d008e010c6828e83054614147328f451d3d326e5e48c9a9a5f010c0208ce517ee048c6974d35808a010c0208c0b19d2048c69a5191808e010c23c47c58f8a07cc40c4c9b8086342474d8cdd011a021464d81c31aca048c0228ddb011e46443a64c9b808a376c0218d091d36337464d808f011a0af48c8876905460b8c7335191843208548c7cea31ea6386a66ec041188d328e021804708f61e6264dcbc91ca52f7e0488085087e3a6a5e4c091011a011c021847909712f0e5e58bdf1786010c020811f17912f7e0218bcb00822f7a5e5cbcb0246049464d4bcb9946048466e4bc59796047c5e24e8f810a0244746c5cb087d378e0d887749b9f3a346f08dcf09fe378a746d18f1d1a1404747518f8a06141475450c5a18a1b6239ac7350c0546362ff87358e6a1cf28c5c20f184146260ad8178a30f1f7c0d887549a9f0a8c6a74c9d8246049464e4dcb808e01141b682191b952f765ed821717b9172604780850b91461610c82211a65460e1248290a30335cc10c8bf4a2ff01140208c011b46086c6b7517d842a08446be42d58f7a07cc3f042a785aa0a9a8bdc211188945e600b81e8a2ef454484251758122021489c505584ba415238ec25d0e39184630881faa2e70b341234fdf839209a40fd46b79fbe1ada8b8cee106b145be2028358a2db34fc10a8d36a2d7076410241018316032c08051698076064c3205167810a459617d802083fb09840fe5163872a0cb28b0c19102011bfe1d090448d0302bc02d428780ce15ac0e686ff045a1a047ae86890c760a1c2c7515f86060eca8aec6f90da1456e8508720a2b317742f84fd187263f441cb5157862213aa8aac30f0a7e13aa8a9c19b21bd0a6624e82990baa15b47a585fe85330a648a151518a76453e18890a0a29b114c277514b87520f6a8a4c3a307b1) (ReplayFast.packedGroup 6 0x3740238d5681bb011c02187090e2603740c28cfe81bb011c7418f55001a0494051802506c2011c022804306e20dd432b81b50cce18a4324804f0e3a1dcc7b88ce71b8a03746e84773808e010c7058e1319da03767b580c708a20372389c7730cae3d541ba83710e26003409280a3004a03641b0808f010a011c00c8787018e06140da86670522192486680dd08a20cac73946578976195a3c3c047008607e468147738e261c247aa800d01b2010c0238cfd018e0494051802506c2023c0428019052243340fc8e8506e6372c738804f0656189c2288ffe8e273d54006812501b2010c02087128e87110c2ef846f0d9241e2384c709030a010c02381891a023d5400684c90086011c0228ce7024a028c01283610122021421c843f0776172c6818373043233e402783d30c4e314c317861c8e133d540068361012202143848439087e141c3a183bb024a028c0128047006e172c2e885c50ee60dcc10c804f0c4a189c317861d18de3234641825d079a414c6434773824a00946458e130c3a3e8c7b84743812202141b0843f08720f4c1e781250146009402380370b9617442e2874304d21dcc1b982191cde32c4027477384d204940518047006e3a0470990531fdd1d0e73a83731d211c7660780471ae208446bf47099eaa003438486670e3a18a402380451b9a049402080d906c2024404280431ee205043a587430ee3182c21d4743811e021402390cd085a0f4c14a904a8e3b3d54006812501b2010c020817f0e2705043a5470989763d540068125014606d232bc4bd0ee118ae03281cd0c25187604e806c867b19243304339854618aa0fcc5cd0ef103c60e481f8819f170c3bc40cd8b061422007c58305ae442a006c0cf093243bc02280430082005c659800d01e2003c7aa83ef0e9230746208bcd181602b412e836308d630dc3a090db22d22fdc7a681c9041e07e4025c29f0546330c619400f8fea003c02382f70a0e126402180171d06384467f8371014e0f9410a825d032639cc86d8d93004e012c32b8d57097a1d0c389404b811a0214023803709a204e40de81751912018430e400f8fea126487780450086005c1f7874506ce0db41b58e771ba6341470a90db032611ac0528215187e36543a0811d0096072438e83390bf20332006ccb3019e0d840488085008600dc00b800f0ee600341b3836d198a1c246778cfb1a16029410a90db0b96133c672843b19c2009c1dd83d303120cf462a470986c2033c659800f0ee600341b3836d198a126487787091c3a30fc26781231acd1c26067800d06c232cc007836706da33142358361093243bc04880850b9610ec3c387092091331624c90ef01220214022804319d237246ee846b1989003602380451b9a011c0218cff1966011c0068e10998b172c3c3843a801b033c659800f0ee6011c0068123099e355a006c25d001e085405280cf032600347dc829f008e397c661c08f011a0b8a3b9c3611d1e1dca61fc3ef006e064c2358741000b029410a825d0dc63d843128005009d1dce24c90ef008a010c61f836d1c3a37743b98d0a987f0d84048808508720eec0238045008600dc7088cff1b9a32bc052819304ba0f341e98e7f1912443c011862d00d91dce2358709842a1dca007c041185632cc067800f06c202440428439008e01140218041006e307461d8bcd18160fbc0c98e8f18920d942818217186e0f341e98c3f17821c2404f9054801f32cc0678499008e010c0208c1d18762f341f7819308d6330c87780410b96201c2918741008a302c0218bcd008e30ec01b84cf0bf22fa4404880b05120bac00782de9987033c02380411876010c5e6846b008a302c6598c1d093243bc62482170ee51e1e00b90db07a609643c340f1808e03c4662836b19991fd602387f51c820dac7274cb3808e010465987790b9a1d2417b8eed18791d263a287489967023c0429012995f39cc1b98e88995b0d9c1b68e7a8e93011c0208eed18911d161b5836d1d39033e06787490e8932ae108902a981f0a0410a8d708e93182c3a48c0f008e1de47084c0f8c16023c1b5836d17be13243bc8e1497bf463c74d47498c160d840488085008a010c01b8017014a1d241b5836706da2f7c10a8c0f1cf23a6c6848ea321b6133c21d8d991aca0eec1e98027030a0cf46494c0f811e023402184cd09923574682862b053e0a8c1718e6497bf376c2648dd28e93011c72085070f8a182402387491fda18aa3e2c047008633fa3a4ce87099a355a3a2c0cf008e01043e28c3b008e01047768cdd002e3104624836307c630dc86d8bf7008a010460581c900862f34047808d006e182c30484cd0ef22fa460e81850156097410782eb18660b8c14f81f90ce218f43a387490e8a16c416f48238e663e2a3fac04118551f1606784c919b90cf612e81c90cda01b419e86310ce207ea3bec20f0e391de60478085052d19060ad82cc854b3ddc34240cf9966033c1b08091011a1f141b5836d054a1de440c8cbf232212e402280170c822f7a3bcc33f23222002354c5c521fd0a861508d94854b0db41b3836b06c2024404280451cf639dc6e4843f0b9e0a948244657811a02148cd4641a1b633043ba4507808e01146e642f79d060dd474442a5842a1dd2150c2110ee9073e0e785d8801f1414134863d0d3e0d2400782f71eea0a9415085f10bb2))) (q (q (ReplayFast.packedGroup 6 0x2eca17bc2f71dd918ae05c82968c4f0b441248ef68c3b312417bc74505ed184e18983111265013e011804e8b9302bc03f45a185fa167e26f80208b23176c79e85fe8a0f0be47f944cb8a2645ba264c1d71e0d013e04d90e5009d11b61ff848d096d0cee05e900f03850cde0d282e28543167c04b85a0852b08dc12941e184de081a06ecfb3029d033e2ee802ba2b617ca006c091010a01140218361001a03740158295004a0d9c1b5836d19d233ec6828d0b03c20cdc62a8cef01360854067843922ea0eec6868505233e339403686351fbd033e01580dd001a0d84021829506ce33ec020836b1a0a078406c82a10282338409280ce85430a54021836b099e341214ac04300822f320fcc17100fd07d636d84c680e7188c2ff404b83921df2015c00d01ba0114015836706d6048402587491ba639dc0fc8e15014a3dc410a825d0c4a3d648cf8d952056072414f919303f5012e025800d018e00ac09080dd0082036402181f502820a54264836101ba0d9c00680d91cf21c4c0f08072852b126423590ef0ead07d6267804a80e703741b6836b001a009404780451d46376c6498e9317be018417a8f710c4a44448cf8d9880970374025849908d6328a025c0dd009600ac006812106d60094063804500e61d246e981f91c2a3dc40dac62d0c4d01ce16a836106da0dac0488085008a10fc2e58ddd197e171441485051d4d012e1b08091010a012c21f85cb01ba01cc0da802b06c20244042804b087e0db41b58047008a32fc3548818836b126423590ef100101ce1b08091010a012c21c83bb01ba00ac006812106da0dac06c8045006e17dc39486e100e632b46ee871303c23a5464a83e905ea07d42634073812202141b0804b087e16ac006802b024203741b6836b06ce031c02285cf00e641246e48cc91ee209741f885050c4a193c34a85072082208c2c8407381ba00ac1b685f70e521b841b08091010a012c21f800d02420dac06c845f008a010c0208f6b19821d340a081ad098d012e006802b01ba0db41b5836701b20d8402380430e9239dc025847b0932117c8d480451ba63dac150404b81ba00ac1b583671cee01146e9874906da003406c8361009611ac23685f10e52117c3708f6b1b2a084425f877480970034015812101ba0db41b580d90086010440087570bee050439481ad0dc2131a015c00d01ba036402180410c2600ac0a0804b067646443ab404b8c26010400680d9008600ac0a08be9008a302c06e804b00e5033e0bf874a80e71cfc0c28041008a302c0638361011e021401b87030ca201cc7af80ab013a02a46208bc1183a078461b82f100660d943158c491826173c125829480e701140208c0b04ba09a460e8c4b0b92033c3a4402b805606d40468041001a031c30980dd00561d2462083e30c3a30cc047864701ba00ac3a4804118820034063861307c6132c0468085038201cc31880371ebe064c64d4631808a0104605808f04ba09a460e8fab1895132e02084ca8c3b01040468085038201cc0228c0b006e099c15181911ebe132e05681f9183901ce0308063178205c45ea402b86c20244042800d01ba184c265843907760104063861d178200ac31884670cae194431780728caf01040228c0b011e023482080fd1866191e14f82e28c63010406e808d0c26132c048861d178234bc006802b018e037428386510c5b191c06d46298dc21a4230ec04106c202440f08725186e0d9462444cb8082132c8778c4708d61d5c0dd87648c270104006811f17d20474046808503860104006811d023e2fa430981b581ba010462083e3008e3bb43a480451816003406381b503f217e4266860b183a43bc623825d015a064c23588070e82202440585b11eea0a8c16f4613899e46620dac00d008206d430981211855184e0218cf483eb00ac03080c7030a187404e86310c5a194c30a86e303ea03e20dac041036a30aa0f0c091010a0f4c3b88438836b011c8d281b50146029404d80dd06d60d840fc8dff18da199c69c41b581ba0db41b58047008a06d40f091a31b6a3944342919f1b11078600681b501ba0d9c0478047008a07847198db11ee23d4c6fe41e1801a00940da804f03c20cdc8cf917e866f023c7a941e1808e46920dac047234a1fd40da81e1008633d402080dd001a03641b08043028a3a3c26590ef1ca611ac3ab41e18c4a193c313800d004a037406c8361008a010c0208037027e1cfc19b8d4919ea36dc3898703030a031c72483e905ea078219bc041001a0364021813f0e7e1894327862701ba0dac0128045006e351c6798db50e06061406380fb066e0cec0f0c1e10c25141e0c9846b01f507860fa86e2836b03741b38e3881bb011c72080dd1eaa011c3148e110cae03740068f55008e02943e2812103c206d4283821504ba467c6c98f49205506d60238361012202140da8ffd05ed07863e280d906c2011c0f082f719121c4c09080a5012202140238045006e373473f825d1ee21894313862f20221c24743471380320f3422f832a83c31f1409080a5004a0d840238507042a3dc4313862f0c2e467c6c98c890392006403683bb03c2139c19647098326443a333c0910e49195e7aa8047195e03747aa80470cae0d840488085099e3a3232bce7306e23a0a314c1f9008e0d8417b8091010a133c2e8843e836b0bdc1e98cae81bb) (ReplayFast.packedGroup 6 0x1b6c22cc4c108ae06b406c90cc885f08cc117822707321164748879d085e32cc6608a4b149e29342b885db0dfa1c8c2f9852d19cf134c5234cc187323a02659ca6b14d229b42b885db0dfa1c8c2f9852d1937134c532442f80f60e6453387ab14922a345488cff151e111464d8de31e0e0fd42178e708f3b3a441cc84d30c1234e46b88e810c123a4403d83990f3a29a45368a611d1a15c42c08de30df6102c673870d050a16e222cc22f044e0e646598cc11dda3c442b986fb08b21c345228a4b149e293429c8e209e23298c5358a6914da14e42b88e211e1f1bdc3854eed8732182469c8eed1d0315cc22cc44500f60e6437e87010d7e1b4c82b814b02fa036422c83051bc60fd41dc8019003a3a02776ca6314d229b453085710df61c34710853d19cd38862c091470b6a0c142058de29a07179c16b8600998301ec1cc8a7d14ce29245468a911a062a3c2ed85391e0e052c6604d0394ce29242228a91151a0e643048a73093a450c36786d10dd6187c68183030772243c045853d050a0a5c7104e8182fa05ec07480bf1b6b06dc04c4cb3846608bc11383990c0e36d46598a41149e29342b987010df21b4c39d8e810c16290a740c49d20f63cb40a582d322e532ce305860700f60e64776844519663a042b987010da6415c0a58f0782fa036479a4e8194f215cc37e87010d7e3a02659ca97196629da776c6070732298c5358a6d0bb615cc37e8723216e241a6daca671b6a292264dc305064a288c2a28c9b08a93a4603d860b1d220c7c7468eab81220ee2748cde31d1f0fd46654cff94ce33fc5244e8d863e0ee4010808b012a055c0be817b01be070a742c7210e521af4740c6e120d139fe05f817a9ceb11145e586cf0d9a1afc36d90689b6b0e643058cff952229cc67f8bcb1b6a0c1436680d90db6419a738c15301310bde17b88aa9cdf1b0c377457583b6091c04b8cca85ef3234113839905ee15d44584d39948234e45244e338bb6382e82c8bca8aeb22f446188b50aea134c45d4dc58a5a320e6a38c830e71321e29691588aeb178c2c485751b8a1be41698c869b8b15d438086d31b8a415a6ffc19f01aa059a6fec2d713e9334605f843e85ef334417b8227073222f445f88c30ae2160437c86fb0e761c3446085db0c020b9c45c85390b6d34e669c8a4e996732cc5e54dcb8dfa1c8c2fb4dc98e4217da668c2f7191a33426e2c14b05993346304839919a222f26dacf21179536c60a58d9385a60b326c4c6fb0e1a16d26bfc4190b6935c65398a8d152229245338a85093a2f2c7c48d478bc6160c2ff4d3994960a645214d2f8e4a16dc107850a9a07148c681828122760962681c5230b7a16dc20c85831446155c5424d0181820a5a668c8b719a2230a67dc2db056d339e4888299120d334645a8299117d2d4624e849f16a133262c08589150d0bde64682f719a12f2e2229142900b11542378363097d0bde200839f0846025404580910c162f2c778839905ee339a316c44519f6415a17bc1c104960f743038cc9064a016c2e688bd09a6448c117862d05a60b8c67c82f714ee29c487f8a1c85ef201417b88ac9993340416988b7118622d446088b91992224a680c8b1059a052c6634cff94ce29cc5488cfd888a450c67dcf1108a9339e11980208c3b0bdc30e4bcb8c0e08cc1178ef10732174c291860b03822f2c1ee802119ce153c2ad91230d0233ea5b6c4a516d933ee45e862d05a60b8c67c8cf3900a29dc5308a7919e6294a402c8c319f6289c52e8805151133ee2ed85f105be1c842c486cd14ae3aac532462d859a20a406a82bb058218b267cc10f08f933b62c482de99cf148c67382cd05a633b2679c4a5104533b645b88b51182230c674c49d10452bb657688b699cf052c4588cc7918622d446088b91126415c2ed8cc697970f445e58ce583d2096266cc5d107b933466468ccb86060ee2664c49d0a82208a663cf0f216d33168808c2a99871b2c36c462d827e18b441b4cc1a0ae3c3c2f94cbf8d96415a659d0910da13236579849120fe0e940ac807b196609640e98c8c996709b4658c1db048d32be00b808f048d32b604981c29947131c22085f68e671ccc2fa4af395e612422bac5890ae9326e36187291f153236123808f0041322e75a8c6e9913160416f46238bb6188c7c04c878e761802641c7231f1531be2c1910a98db065c04c4c5580763d8a629c5030b2130fe3908f8a982700343c74c0fa0ba45625efc5db1d812bce57988aa97ab09b414b4bcb84b213e42e94bc1a0ea1bec2b947d9801a1f62579c23302c60e943af802095db06c441b493383ae09d4123482981a603aa40cc1d303d1201e576858915e520162c48f1290032a1c2c48a948feb09e42d247c5832e0702067c527019d03362f180cc8f0f46148b6477d807a44323bac5e5218d1dce1fc91148ee3101481b4719814e1c623b2ccad195d0a662c082988e9b02847fd474b84e244223a4c0cb21b91d16050901e8e7f098c114470780461c1a236c1a308d91c9629284ec8e3b0b5c78f471383523d12384c19d20151c0e01d870280df026c03746a98a0a001a34ac15b09251a1620a84be8ccf019c4028eab102118863108eb28caf09bc105464783a20822308c5bd21ee17da003c0070c2118d60d484b683fb07340fe4631862613ba316cbcb185517a62f485df0bca)) (q (ReplayFast.packedGroup 6 0x467e2a38535150d10be7c5842ea33700840ab8ef4a327353473284bd1ccd463e0dc817f015e05028c6c2eb1c350a966a68e671b7e30cc0c482a4a31705e40be80b103853eae7d583daa30b0f6c8bfc0b5087d45d61368240a2e30ca48b6c2fb076545a61cd8298a2af15142fb514d8bca46328a1c58921a2442a89ac5510bf544c626c84d322e144560a58ebca2233bdc27d510f894a465a886d0f91f1544062c1852d0b693ffe20283569ffb06a41664e8f83aa079a245c14b091537e62fe85b88bdb1b3c36385ec99330bec1db4c8d8c16323488683b7003e00641e882f71fda22f2646d10d07a20bdc7478a6714e626946468a91093a22f417b83d1134a3ffc8868607151e006403d913f1bc6095c2e3828f0b9a0c8c7f68ffd00b6071c0e88c991bc237e46268ea904d219fa776c0e508c93a3e8868e8f05ee0ca41e88eed218f378c45e4eed86523a3c1ee90c71dda4402886d07f07a222f2884c1e500410f4630383d09e9b12747a64af385ae3e021e8c60b15e6382c1e88af314d629dc17b80191de20e6454b849d22123234460807b227e095c2e385cd1fda07444b18521151144261e889a8a0d32b0416b8b94a03f127438e4b71894a12745b843d185ee2bcc1e88f63076d0f4657983d10036007c1dc809520d208cc80f807b03aa095a834caf307a2007c1dc842305ee0e64450910913564434182906909be268a886c3dd08c605cc88e5109a2122682834d0690a4e42aa884c01f0772108c1948eed07ba440688082d087a30bdc57980191fda0bdc5799109191a443427383d108b944367dc88b8a2130bdc57980191fda2282880c17308c53bd61688ef5059943fe20884be9ddb0c0c7768c0ea1cb12945b543d185f60f441dc8257012a4376774901ea18f0ca4747830307ba0ee4045807ca0cf150444f500b88ba0bec1964af3a18e419c83f88a105ee41fc2488f3707420e940b0904b15e6304c8055067a18e41fc30588b719f20e6426988bb1186258c24f9066a1b70b6416550d38802174a863d07f118241fc461904b20fe0e6445c875f178222ec2cfc4dd0b3d3d2e24e86cf0e7241ec1e4cdb11e590bde1e482f71491331e2c490691e96442a17bc60705ed303e26c824085ef182c17b4bc1a0d2149c60742f797820f245208a43149e127417b839909a6258c52342f78792290c5e08a41149e127452685db073229144b18a47218e26641e48cc705ee01ec12b890303ba44c2863cbc109ba0eda4b1d0691e9639d2377c31122ae44d437746d5862618b2351c6d50d450f26303860b17820f241cc8a9114ce2a3c7198a728793181c3058bc10792258c26989ab07323a4285bc2d305953a464ce899f1796127471986d315121cf473ac5890bc617fa4b1c3c91782258c705c303076d258e6638bc11d220bdc03d81e504ad1e7618990a087930f245e08399135626744cf8e33135115d62a08962879315d45e083990792331c7058a6b0f3a29da705c5db17820e6466382f700f6095c0ee8e0b1cea29bc89889089c17298c898890687930e647058a8114760f245354e0b9c1629bc51883c914c1382e2ed90b71c1628bc1898c3f0a82241a85bc5db1c16298a1e4c445079115d65e0839911862a0c5368a9714f211141e48a3d00f624542a0857487930c4c22a86c10dda1ac437c8631079215cc0ee8069044e095a829d0530ddd424624f85fe9eff1bc438f48058bba3dfa364c6e10d921b0c2f28443093e201283cc35508e941d629f9156a0d316242b64bc1978241fc45047bd801a1ef25e0c607178133ce293915897832f0483f860b116d2f065e08cf320fe33e446088c30bb617d438f8eb505960b4c7c0906788ea22ca82ac0b500fd414e361845a987f428461f504b82c61242824d14d08a940de1fa83b29e47127c7914bc18c0e2f02815c3131df92f061cc907f044e230445e88c30bb62f026fecdfd15213ff653e8f938a82243a67cc2ff07fa0eca679d07f198f3ff466380951995331e45882f705a240ac66382f71ffe181c7fe8ef10732052c0b3801d0772025c20082e319f222f4679825507ba173418283251da618743168a1a99e7182c1cc83d119e617347c984fa99e70b4c2e985230a9e156c679502b85ee0b2a80fc16705a1406e0cb819b059d404e16d82ca998f0bdc66382d0a02307a41294cc78c0e3ff40a588b10732331a807c00d0fbd402e7de802103ca094a7ffc3cf0ba209527fec2f7074a0e84248816102c61d7c7de802103aa094a7fdcde31fdf0fd421f4f758a9614cc4b94c8d991a00641198f751fdb117422f82fb01c600827bacf751f730ca422e4fab87720fd41ee4f75846632341138f7511793dde0708fca9eeb006477883991e6e117422f8305079a0bec1dc80210116038402f88b90ae61bf437584eb0a4618744564f71812a0b8a220c4c1088217c27b5c45f01a600847b1c2fb08b93d5600e83b89e9b127c5b24f498c3a27f279ec419098d3cd600687e88fcf00343f34f21801a1f8a789c5ef0c193c4613682469e0f006c00e82471ddb025c1dc4eab84ee3a360d082e09d0b02ec02d4e81803a03a2738c609151d38862228d7180f615d674285f685ef323417b85749a7316245c6442fa2b22a2a17bc2f7191a10ba67fc4f904b133061928de2996710ac04c401980323aaa3cec445093a450c36786cd0d7e) (ReplayFast.packedGroup 6 0x45f460a4ac181c6117a553c2d7154d2ae6594841116992aae5608ab315722aac8f08ac6a46f022c04a81c2a46b016c0dc805ca467067425c4db5837236d2912d2251b46086460a5231833a05e2917cc130041325630e8c490e0e3252916ce43185a394463d836b0e0d48ae142876ca45317745be522784e60a5a912c21704423002911ca3908222892910ca93050a244a90fc2eb1a9148562c08f04991300643058c88a1a3434485a4c89934a485464489a6a02f14e416b82de9deb11e480b84748f0700343c14ebd844e487a255c01902b63bd400f84aa800f0dac0034b05960a3af2255d07f0956125290fc3990ae5487616382b2a437022404382e2a4330b1c15c521785f20d6a5a0c39b16813c262528f0881eb03d467a52118c160062644c5391356322417391c49e13112c7844dbf8626484265ec4a920fd00167038cf7186636fc65e803b032604840025215a42626a2317c5e51f0617fa038c62f00e1484e3048018a1e71794252844b21e617fa908c311160d407e75a901e8ceb0c8c33a520f894a0f2200cc019133d25c62a08970a23b0c742314f839f0611c282cc44507931c8438f86cd1d6a0f242434019a23a006482c8f1710a606c44d585db093a3e1a82cd11d003226ac2ed849d13321ccc16982cd02964162399c5db0e6548360a5905aa3ff056c8ff51eb87363d2a7c4c49d0eaa3e2478f4019803226a2318c3130c6239bc7cc5059a0b243f248cc5411231478e855856e9ff3149c2a0896e9d77126c7fc8ebb0d7d44de21a85d2960b47ac277469986260c4458244a7a26e1c2a041c0830d32129a85ec5e5089612948798602803300644cf4d7fa17a180a00cd1e3003235fc88e4e918baa121a6bfce911349006600c89a123c626944d5911d093a16046bf91d1241a1b3437d87550ade052c842520d8e1a1cdc2db82e70c0935fe2c089991e6e35fc4ca511da23a2672905c2852415474629e88e89aff474429d8d7ea41714f42db52098bca1604862d0c50981272624e89c8a40f17942f389ea9103127424f8880a40b066c1665203999215fc545520182b641fc24a8ffd230d44760ad911ca3ff41fc25890b2a3fb0c447cc465f8cbe1b928bbc41922ed1a3e2db868f05dd47ee2f5857f23f307cc28551f7825e04cc0bc51f5803603a2659c401199510862108cb2a3e7415c8f8d15d0ad91afe35f90fca3df056c24a51ed82b6469a2f6c44b093617b47cf51eb8d961b9a8f4c30106bd479e23b8479080612da853d0a70da1479607481788483022c25c40198482006275cceb90be91a3e30f868ea0b7177c82d4ebb860a3aea308c547050a18428d4d1dd097d466e05f81c32223025421e4019934a00644ce46c18c0e29a20f5c5b70e1a1b043854019933e00648f2832503d6157488891a9233646b416a51e583d63a448f1c607134d0ed61ff83b4803300640f551c58b0244328d8c399060a0f52360c6fb1d6a450a00cc99f23622664360860700320c144ce844508aa1aec36589ab238a1d52360c9972362267c4ce89990d8226528f0c30d08221b3e78e8f988d7f1b3c35f8f98a3bf127c6a351dd8dc21c52477c28511dd476e2c08d02803300648cd51d9857a17ea8ebc2ab059547561cd9140a1670b4485982cc8de31bc438551d3850a23c28e8c70d0e161bec75a90d10c0909060ad8240a36f0ffc1d9467d893241fa0f5c1eb1339192e14e829b0c96036a0f5c9a5236207ac33e89989d2326ac8b489968cfb26ac4cb839b09a63a4230ac3550729072e0e586150cfa08a234bc60f0d2e0c52842c22705a11b06222830d08221b047cc839b0d7a46dc84251cf888a473a360c30d08221b028e7c30d08220e6c360c455078a1ac43604f338bc23ccc7cc4f019e0217d28e6c39b1795472e2698a8aa39305e40be80b10101471e08582baa38b052c12051c3888a3af28e0c415237b16042da5125803e0caa49ac39b1c651d562229124827f46f42998535126903ce02180f3001a04fc3aa519b89b2135c8cd51bd9616152c4a851a982ae054c0ad84d909ae3b848d4919a83d707ac120c4d91de907ae120860d03d60c7c0ab815b02a646f4877907ca37f177454551bd896e024483e51bb944e2a2429b8912981f14d44d141eb83d644442e583d50606303c16841eba362056c0a981eb096e11b41fc83d483d7055c17b83d50b9613ec87781ea8483090483f815b1ffa12e41d08494a30f0ffc25c500f8082010c0a3424184820c94609831f237500660428018848346c425982410c1a0bdc33a4ef78bb617842ee8ace848312cc120860c8033024400c843f07a9303e607808f0472466a120d1b105ee0f6c1ea85cb09f6136426b8ef7233605cc0b880410086023c807814104820b2c00682d3230e1f6c85f87e8a37713648cd51b188ba46c483f815b092a0ffc8b851b9882a106450a51b79522127453351b188ba0c848d884d91dea466c0a98091235146c622e83270652267c8d8814b223b447477a51b1a35a265c4ca8411236e294452c839b236146de4ce8ff99f3e126c7fc51b58afe15ba8d9c5e10bbe27aa8d8c4bf198612228d6d1ad14da46be24d8a5ea35b127c24e8a50a35702348d4c4b721dd33b621787210df6268c4d289ab0b1243444d189a519da26aa8d3d18b059a46960cd8178a347468c2a2854711fd468e488854b1449)))) (q (q (q (ReplayFast.packedGroup 6 0x41a416b8ac7093a2aaa003c719000e270c15280f30e32270c15285bf0b9a172c0b881750a46182c26986810b5621d46158e4f198a380472b8d1b0072029c1f3825f00c621dc6c5821b059a24fc341893d126e0b4c251882290ef05c412682d090eb135434082c7058247dc08e829f05a2093411989bb09ae035c0108f351e42003456942a589aa01d403d860b09a613ec26b84d9049a093c168815724bd03ce2e580070e32270c26a84d313b6135c26c868101e61f9c010815705a2092c89182a5198a2ca449e42a5858e037c15240f380f6182c34085ab1a5238e46158d491c9e331401c80a301e605cc1688d1b0b9a16fc89180630306380472b8b2904be0f9c34140f39a9230ac0a480f31976008409291cf10fe21d443d887710f20ef47194d298d020b1c1608d2901be48ba694d259028232ce021802093b7001c38c89db13852b4e2c487e093b709343408ad313b630ac6a48cc5029232ec092885c95a709340b982d093c330ac70082151b6d276e16382c102820ab416549c38c163da2003c60b000d220e0858f31100f0adc122c27b040d02068c38494800f001c12280808f0709fc2d440818e32134c00384d50f06020426b84fb09b2270c03b8d29215a0e8401085cd02b212444038f2b0972024c0ce81a7040e220c44449c3a2fa126429189c29373100c1ac488385760b02403c159092212c423c810f020a0b7416081c3111117060a881790332035a040c081000e091626c81e68103020438c84d509f6170400384d909ae134c2e58244854b496c163424587aa332c04b80951dc2081c170900d1371020638c84fb0b9a1c64269800709ae135427d84d91966148c2df85cb048a277c0404245848a05d40b891c8848b278410382a513b60912152c08b01010916122868106b2201c4448f49054a17f41328dec900f26a440382df08ea220c5698d5105d6383a659c007135517062e08cb307a92a8616b85fd154243f454e5171874a0f527a4cd65231a399a694c5cb07a9001e30584d509b2135c03d8007239e48ba003c4d509b2135c03a807b0e32134c34083b7000e148c27d824f009634a48b8925124be3d2421c85c5012e025410382e1201a0b0492e4f498a463d2292fcee1004210e4047924ea4a31b0c514837323570d9461d400780f6135426b83b709b201d438c84d30d02001c27a824f009634a48b88c491d461d9491e4d2980960edc8b7847524a234a42e9516f9dc246ac010404ba05e45bc2e9400789ae135426c871909a613ec00385cd04a5001e03d83b700ea1a041259123048e32bc049809704b609e413b8021096e10e41ac900d000e0b0491f804aa4bb38b472985fd1cad490e01091cf82b245f48db8494a2fb123c24883b302b23b82854c4b115bf05542484add94522e5451e8b611742473c5dc4ad395a60c3456e849f15bd1c6638c832109b22baa38cc7190c16490c7b4c4d500313d460a982db036e041c0d5471989a61c6248bc2d7122d2ca65948bf322fa35ba4f0c089010125ae7cc896a93bf022404382e08e331c647b489e101660204148831f012e3d441ac868113bd309e1b48375184d403615a82bb058e03548fb4f518b9a278638c84f31ed227842e94d29a152101c0d18159096d2bf624f807293c33da434084d722de277e30e899493730b044d589b91cad26ee6ce8e1f189634a46868027014a086c7a849b9937216244dd49db8932270e4d589c3100e27842c489de938716444e18afd201a276a92dc2c124b3040c0a052578112022c2d4523f832a38b2152c2c70582047414f923f0bfa363c6198e0723260294152523f9b3a387c6258ddf1d3e02b46554b29a47e2ca238cc4f70e3149567538e690bfa3a8a928c3f90871493e2d485d2986b382461a82151b814916006876ca48309f41034eb98bb63ae291ed1ad143945c6259849502aa12e420383f90ba50a1e1348286a153101c7e980930b512bf62ff85e315f901ce2ed8072a01b1cf437092448e3301ec26a871921520bec8b883b707fe494424847198c1640342e8900d051a490c1909241247a1a04927835b08be05cc16384d91582081c04682e10e31494e24a925182e6117a927d243064213648c88ac0a46348c48c5500d89aa01ec91e807504a613cc0ed900d0ba5012e7008e4f1c9236dc6c58e411cae394c1f280ad00ce012a926c411098d2d4624f8b6891072d44441524b9b6e362c1088c2a8e33393c7248db71c5a39046158e571a3609a4282818d0e3140368068246a49314d43f0524782b21252922c4bf082227f2920cf172485201e7c585910e521b8440392410981490e03d8aef89ae0caa403c80715dd4906174882296032c042c48afc800f3a946cc8e1b1d263a1c6ed8c471d360fb4282820f014a001a025c505009548fe10d820f180148f626a881f0b8e094a40fc2791961205640f88150936202a91dc5031bb548e61608e549d6330b470182151b712bc60a880df036e05da48fc91d093a247a575cc1315832b040104ad78c3a2b5a361c6c3131e2cac29b8bb28d8704fc3618f9912d614d45c946c38d861ca45148eb112291afe5788aeb093a1afa90fc1b70355478603d83d8982b30ac0278c7895a72b542528ad2953f0b5c54f48899c5a487c7004887850a2422441cb53094a2d52440c881110e129444148859112126c4424b299b46) (ReplayFast.packedGroup 6 0x3c7a3ecc093012a16923b2c765186e46ac624478f821e1d3623c89b908ed1afe08782b88c6f479c0a880d68c5b040c15c42f78cc2194c080423fa392008209fc1970385013e0d482e08097363c5bf8d9c800f001c26c84d715d500e6164817a800f134c69480070072012c02790fd0e8a182c0f292370c5a0794146833b0ba21354046819d23c2378c8b2831f13760ee2027cd29000e182c11f804f0e8a0bdc12a813f0862070c0a9920485ef0a34124901b0675013e26a860b04b218dc2e8831f23c20bdc1ff8edd08da2f244ed874b0599012e01c82c71a52001c02790fd03ca1d143059237009618b612a84d5048e0ed60448cac813f065c0b6404b9a5201740038249223e171c26a8ac70095013e01c82c71a52001c30584d5013e079402e862d04aa448c11787450d7e013c0ad817d01d200748e7404f876a013a3a2c17f02f61b0e06980e88d7f48dc397924e809f13e4027462d80ba092488f85c700960bdc1ff8ac6813f182c12b82590c6e08bc77d80e9234e05fc0a9833a809f0b1c7248c7913c238e41e08900809737ac7248db718f230ac72b8261039a15ac33f40398c16001c694804b0fce00e43a690fd09aa07940278255048e025c04f83db09ae332c010815901be05f204fcd29000e012c3f380390e9a43f40f28305063e008406f817d0296056458186bf1499013e003803919b200e40038d290e9a1734769804b063e013c1ad85d115ad013e2e891e1215a027a01cc0071a52013c01c825904aa074c891804b09aa091c044827900b62c0c08e8b01192d013e694800700720954891804b023a182c26a925b0fb6056c1648add0966107470d8ddb19263d240279235188d10765b88b51171500e602587e71a52001c14690310c6e0794769911f09aa18b430585cd09ae174401c835b15ad00e63f3811d083a3cc4921803915b918b60f2862c8c6f173427d462d89ae48a204fc11d0e8a46ec916403985820b7401c9186809704746948007013e1d3487e81e500960954891862d07b60f741fa87db09ae13546658caf20dd18b6694809f000e1d3427b90fc827f47842e98bc70aee3f12025c09f000e33646948007013e1d3487e81e50096047418284f9063e0d6c76985d1248a478464a861d16820e6409f814b0c5a2b540ac878f0041012e04f874d1a52001c3ec81e509aa1f7c12a8caf048e025c02583db09ae18dc665404b813e1d343ec8d2903ca135400387df04aa091c044805b04ee32bc891811d060a13e418f804b0042037c082817d0e8a0acc0a58159230e1b0c6dc8c7b1c06013c61647df800e34a404f874d0fb2447c146811d083a4912361cef70bea1c8436686c3154224da3eec42322911f66694800721f91d3608e8d29000e182c26a874d1966079440f825522461f6c26b87d88fb705f40bd8b4100b2278460a47d98296056c0ab84b3004232343ec800d0fb61f7c75d87dc903f182c2e89245103e4782659c0071a521354305825704b2448c14785d100b647848be881f85ee11b45a0474d800e34a426a860b0e9a0f6c1ee82f70ba2135c76e846d04aa47fc5a091231e611d3669480070c1613dc12b82332246135c8e4907d22de44c402191ff0e8a0ae211fc5cb0b9a33fc6f1409f823a34a4003809f21fa0794305874d09aa08fc12a828d223e49141608b411d1a135c8068cb305751d360038d29013e13d487e4745858210e60858478847f08fc123881f0112025c21c85d28c6f00840ac918c883b0b048848b40813f0474694800709aa49448698c79248a095470091231b6e00f412e809f1caa085c60a805b24ae02ec2e9409f813e16ac2e584f90b7e393c71c8e5707ce00bc1e187450e9a19b46158637246a1ae46a481af083949162e68ed3223e39546158c15043236da869cd29000e496c92881e509aa04741608b4102ae491412a91230592135c15d804321a5325e70f8c4b1bbe325c027c215009d49162e685d11da6135c914835b001a49149248c94a4b734a426a800724b60794930925f04aa448c79891ff1a52496c0f2860b09ae47248b7525fa23e3cc48ff925ea4c334a40f284d5000e0b045a0815b24be095489182c9238d497e305862702ae135c8b7525b9a52001c928c2590b9a2bbe57784faa30f461c717522f85ae2792914c02102ae189a1dac3b505ed47de0108157059947260ab918d81be041406b5043a08645f28c3cc711b5e308c10c804ea2fb30ac6c58c15042236da884ce8d238d43f612b8259051a136426a8246a1a7442412b8233004241a60ab8f8581be3f2a2f4c5e924513da612b8259051a091a790c19b216538ce02d81409a53182c6944ded86421182694c4d5155133160cd89df03852aae5558e5c993f495c2e94bcd896e11b47fe4bc78846434a4d6c2d713592dfe2fe8d9896d30fe425c4b4182f63e9c0be4ad382760b1a563c4d707652aae73c85fd1cf92aa600c899293b741f40ac817a938717441ec49bb82b21242148c097052124fe0cf8114926f3c9c09f87210e3e1af475a8f991a062aa42a5891c90ff277c811429181160a4243dcc2b1b6e380410a89148227067c06a811290f3006c0f3487796d22d045bf48758d9641ea38cc5db1f091a0e26b83b6894705d46538c9f178d0a9606380fa82eb05d45e6812519c105d608f812117d103ce13b8246800f1c6422e80068073)) (q (ReplayFast.packedGroup 6 0x3fa1a3c46b068d3e8e27e91229e9f10141af43ed83223e8a1f0c5b307c10a1e1f6828680a73d3c029441f87ca107a7d9c3850a2e435c1ac4fa380ca098c31e4f83834e0452758c0a700a518e6132822d21da163a005c48d1de1000e28086390006002c819410182023ecc87444cb86fa132a581c45f1e2e0592552caa5186e0dac73b4aa586c60d9c6204aa385ae2a8a4dec2d7154926b64d689bc954f2a9c5814db99d5e2b2a6b7c44b1f451ade05386b707c135b617890d88a3f10144ed851f003e0d7a600c0651f052dee04d901c87c30ef41f0463984d2086431c495d96f615044ae4bf397e636346dc821118592fce600821904262fca600cd6f043e30026a7c4db0cad338e16881a105952f769128eb08f0f1e1c5ee8bec97fb084c10c8bfc906b225c41a4bff97de2f66695821917b12fc66718d4f1a6d2fbe10f821317b5225e0d888968c7718ec5ff8d6d17de18ec5ff8d6d17e142be10382ba95330b5c54c4bff8c76087410f821317fd2fbe10b8beea0eb0dbc741506f803e0cba820d0bb098540c620a84c6a01b10f41cb4ffd864e11727f3c2c7056d3e8e1cd91f109093e0e131881e9eef10cc1ca4d6d8432088410f8d6c99ff14fc67f4f5f849609c416881a101313c361ee83d9060a0e648a34f0581ca433277dcebf1d9708cc1654ebf8042058c1664ebb846e0a54748c257016601fa3a3c53b0e8d376e18984ea9b5b10047f3406f9f4601ba6d1cda3149907d68a881f49b470c4c51d4d9d86a211e26ccc0c701f9363e7fa832e83f709740fd4d8980f209626c2c393072a2214445c3d300fd0a960c882a4910b02d4057839491032204442888a8bd717ac8fc4d7980ea096232ac2810ca92fee11982d08fcf101c3f349c783463ff231dc9c70c762fea4e3c9c7042a08446c249c79af2086c6d648eb91d60a144e34d7d82c63dda697c49d232d34a62f28f830c05342622185e51f02127c7c14cff9d7e41d266ecefd08863c3264ac44b225919be2038c948c2f19bc0efc61703bd1aa629285830bc63c12321ce270a0636ba13cc3f10d51061e0c380ab0c85091e13c824699b30fdc1ae4cd399663634701820f1b7132ce659821d0426368a659cd7d042e35ba657c49d1d6a1b2c74885fe99570c3c2754c978b4a136c2d34ba9992e2ea44bc898b0a4a2602580cb010b79325e64b8cab12ee14b44b94cab8a4e14e44bf4c978a6a15042a38ba29753325c5d485311749325e295853d175d325613f85a4992730ac0918cf498f730740918cee98af07641034c518036039a07dc0cb01f52f26065814e977b11fc0b3434586f6141a17ac2f507d20d1246cc01d0659210646c81b110812b5e4338863093e21ca49fc0b72075237e05d838b087e1a0421b83f507b521260eb8275040920ce05c826f052d20568c586d7833205e233bc0d5127d0ff605b81c285ff0ff417f835e8a9b14047ef86770dae1532405c58318de14c414287109013237c0d888488fff09cc7db8eca8d471a8c2c747fb87e60f9c25f42a9807600f415447f78752125208bc0d1022d1fa60d281188f87029414580528eb7126c26047598c423bf21f0c3e108351d5e2488495060646da3a3c413061e1c3e2da870f09d51d062b683bd0b691c9637a873a8e0f0ebc24746ed98de3dbc39246558dda1be456b45779b1215b21e7c3cf215d128602182cd01aa0082234c5050a02390a11dc23b045e006219cc197017e3d92151c17302cd099e0ec8208839f15dc3fa40a398ae2ef410c8c50806f36dc1518e2c802706c426040058122023425c87a1014600140218041028a1f7c5a88e52800b028c048808d09721e84023804500860ce400285db1e4e1c7c75a8799093e3e0466e8e871bb634246698bc904ce11a45b880c70322048407c81cf0ca9001619c80a30122023425c87a100860104009880905aa128400287572332128a002c6070e82023c0468085008a010c02082bd052e0b8c3e1800480271e8402380450086010401b849f05aa33747438ddb1a12334c3a380250242031c3ac8141035a004c22f87f6802711a42f2849f09821b6c36c86bd1d6a073c77e8f8105e2004c82043398146023c0428047008601044058339028206b4383883305aa181c14b877f105e0a14677846b1c211c1e00687e910161e8402380411d661c8439486bd0dc2117c40a87fa86730234042804300821d6c0e184a281471ee406c8091011a12e43d080450086005400b87ff01d204743cc849f19ba0b546ed8d091ca604e40068d65014631ec5e48267067232ac70d8d9903ce093c3838c9298f7127c39990b90fed1ffe3cc8c7b0ffe024404684b919ba179416a87a100861ed4684875f01ca1d440918f8698f7024404684b9092231ec66e875f0086342478b816f0ea2048c6b24b8b97160aea63dc7a1093e1e62629c3e703661aca40acefd102a131a226c0c7089a11c260ac7330f711f0e16b87c2979301140218ddb054634225c5c2d30e652dfe221846e96e314146294815860a102c1c747ff8f42205424f849d0ffd2d463ad849f0ead2d0624e9058960343dc2f94aeb808a010c15c4add8dd21bec56bc4ed0ade0774113825295ab46747934ac78e6e1ce439d86e90de6187c6974aa18b8e09624edc51f248124de03d83da903f00ec7af47e784e644123efccbb1856048467a47db893a) (ReplayFast.packedGroup 6 0x453c6e4460f893a16e653388bd20fe283209fc3c914e604fc4368baf057a2a444fa8dfd0bce269445e85b914b2127c85f90b90e6a06b406c8415219a28da2dcc13f10da2ebc487828515220af44fa85e71bfa16ac1e48a7306aa134c53e853d0b7215f432286f28b7316e486284bd0d1d04fe09f8a590c1e1a6a09fc3c914e6193c09f869b89a629f209fc3c914e6047400986db0d7a43048158efd01b228dc18289a5117a378c03d90cd085604fc0be464f893e2a42307c3c914e60d540d8860f0c8b126423a460f8aae16ac3d5890f050a14f434e8e1d1ace3a8c3f386a8854f102c182868883ef292452c84430bbe0f2453987a90f5a17d47c387210e3e1ca40d881b3035e1af434386c50dc2430477e847108de113425f803305e2036c1f186450d36193c30786e31fb61c0c0fb829b054d320e02a807501851fee24c8a910bb6061a0efc3971fc20e520c3c3c9030e119c25983c908ce077c45e46899bc626922c7c6a51fb5077e9008a0c830f077c3038a8f190621b40ef85ab030e2962135c2d32119061e1e48a7315221ea43d68f2700e61ccc394826b05a637f43708a0d098212fc3fd8187238e1a241658fa30b1d320e0ef8607079229cc0d88f87151d1fd689182ca83bf077c53e87f5151e2a3454884d3150a43b464147f5951a2a443fa8df90bf60af44878dfd1016134c5424df9879229cc291855d0aa2243c5118a85050a10646a385831e0616ea3faca8d1522134c5428d470e7a1b8443683c9002629ca0efca8d03be19be29e890e83bf296454681df150a243c33787f5149120ce78b88bc8feb1eac45e845f0fb3038c2cf466f89ce0f243d586f30fb219bc20384891ef21fd413989a504a628340f4801f1df51bce1e48a73151a2a448bb8a230d3a105451b840b0d522a3c7c589a50e42428418290c68d53102c1aa85571d4e14841ca85b11066387234ec3c914e612fc36f861f050a16f20efc3c914e62a442928d470b062b1c35491870e6e1ce420786e90de613b4275850b006a401c0e481df0d392b1e2c18ac71a8d2eee802845e87930f24738468d9bfe0b321e4c3c91521134687c85f28793182c5468ead0791122620385a487932834244849910460b4c7c588bd091212643d582cd0596056c0ab8a67079211145dd44898c162a3461d84891522182454785db0c161344177868d0e4646742f944d1835a1824547860b151a134420591aa891322f45488a0d05a60b340a582cb0c162a342448a370c122a3c3d5815b02ae299c79387210e4e1af4366861f230229242228f9920ae0f241de8df88913182c546890f050a18245488a8f0bb644bc50685470e4e187c2de840b0e421b3488691f105a617f4166814b134a22f48f0815b0732122453351f18c162a3448782850c122a3c2a38a910bb644bc393861f0b7a102c395869305de06b426845b98c023c0c2dc51c99d5a2a3a8ddc61f187616f28d5c611121d46765468ead8a8e243a151c3fb054530ee142890e977746045244bb598763a0a5d7c5570bf508361068ead05952eb65d68baf0b122ed25d6c5810b062eb25dccbb3177615fc5dc5199874a0c7c1ed4617841e07240168616a31b04f402f518b8b12142a8c3cd470e4a0332387c5810e1d129e25385b4a307160c87b422b80ca08aa8c0c45d03b63d6a8bec87901d545ee05e81c29deb11e40688ef4a2df14c48fd5151856e0ae48a4c27b18ad44c616e8e2c841b09ec1064c8b99161b9a896c1dd1009446622e910985fa0cb287dc1a7097143ae7d781eca18b1c443024fa1864a13ea4a0c47708ea043c87d46138c2625044a34ef186020d5a6f2c01b003e41f41974de1943e368650a8313142d25064a08613061a24e2309c6131281367e2c0856e8e7f07347d0873e895b12b426883f708f535ee7e28783059535de26a84d71f5534e6069816686b70c041ad4cc3901206fc6a44c4f893a4312626c4c119861212243c49d2232121a2f6c87313f629e452f85ed14d92e8620e8ba098233044292852f1271304649d853b12e5186e29c82de829f35b41f8861a805f00bc04e90eb029d3036239848e9787136c77847758bca424431787750e7a047c5e14bfd846e095a5fcc4150b692e3e5c88d39171d2fbe5f78de51b4208446274bef97fa304410f8d7a97b331345f78bd917f212f48c04bf99aee08645fc4bef97de087c1098c0d097a3022626cc4d1a62367c25e8d96989b442462682111a6e12f46f04c4d97da12f46265109a2f6375a67dc10719f5165e2a3912f1f2e08922cac5970b2917562ed8a6c88af175422b510787ba0f6417d83b8a207007407350fd87fe440a5c4cb67093e2e22625cc47189617f46194c3b954a0dc461d50f78a4a1c3a876ca850a5a2a3286cc04521b1324e6498d48a1d3112c907497189aa1d5a355c15705a209340bb4665860a0e6449b4663800e1832278c53f09e118ce4b88b9a873b06a425c42a384fe441a036c0d3054500261f280a1077e120c0a786650cc61aac319839d001201b286cc1d11eb51ade17c83568c7315ac31c402980520dc435b50d7879a10ea869c26d230540ce4248f3f04ad170e2e192269f8308440e480271f823ac27edc3e306c63f6a265c2f909953d4e1398f529ef703047bd501d89220ee220fc189083d3dee1398f7aa00f0d8c8034003843209a400140ff8d42))) (q (q (ReplayFast.packedGroup 6 0x300236ac39b0da92966733846b1cbd26260e88f7913123e340e880410c8e040c83681e8931301247ba81d103c23de43238245056e07146778fb314b1165e5d685e9209a165c54a85891519165e2cb85830afe2622826cafb0b2e2432810c1d103c249042e9414f8152053a809c86d08c1338668284bd19c11ad672b85b11c0101c603886b4a00f0c9c0f44fab81123eaa802c1d11fb709143fa4fb385d633da6f7c06500ce37ba6fac5b30b5a387a600c19118010fb601d8e1d1bea39a405683ec9f573dd488b4fa385d639a27c9c1d109ee07a27bcc1d11eae02247bc4f8d89a607a27bcc1e909a6445a096c12d01a23e3c08a4f7589a63f325dccd01012e2ee222bc6bd08ad3c267ba88a1115608dc26d82cb19c63c2417188bf04fe3de27bac8a1115608dc3af90131f0e0a545fe80b309b63c2445f85951eea15ea7c3c4e309aa07a27bcc6071176230478488bf114222ac11b875f0af6135445c8ce3225a3dd614a8fbd07463aea79ec28d05c53c2645588a1046e22ec78482cb05a6224c1428f3d0b6e1c2c75a910b11853cf62c188c29e1314c44494f0399c63d1275bcb9916ee127c5d5422d839a09841164eb1846e0952756c55d0bf53aa60b180d68f870e147d98517003e016c044820687c302b41b783e08003097405280010f850a2e052822105164132466c087012a10fa462c8c5119939c653c84a514a52e6e8728b9a9cdf1384271886c9bff3abc75b8d02990f321c82e91b49bfb323424748e591ca2274293889a91cb14ac2a088e49bf3066c0e04d6d9d3e16bc70a4d63a1660b726a0c4d3040d2ee6060843e975b2eb45dc4d3b8626414c6ed4ca380f63eaa61dc5e3093a180a5e6c133037d2e5622e8439172a42025dac4150b7929ce0858a7300363f1c4414b9585f226e256cc45f087221b417c845c95332a6456c48df9d8e237a58bc0b700b52c4e2718020961f177429a85f2954b362c700820f1b6d238e83388e295470b040a14a8f840e448c1378250950b240c525880b148d29f6118857a94cf043c06b4015802a01045334a73821603ac0a14a6781d6051252ccbe9026a338204dc09b2251292606b859e946f3ad48854a23944634ec2d78d62944716cc2d68d40941b041423c493f896a11e2487caa315f1112e22584a508dd222e20e8b9490db038401042a3817e0a8a419c5e32315207e2929186868f0fbc1a347fb8bca42423f3c19d20411eb600d91ce8c7b0dd431e4131826224fa1e7c3f5079d073e20081ce8bd317bc2f447ab816a222a3d4c0411e491c661ff8bcc8d3f17947844287807a0a1a2f4c5db0bd10f462b483d08d1314fc7ba466f961e2c5c24f8b128a0f3b7c28383d883f302c40fc40fb831603ea327c209040e0a7c12d881e8c930fd486b463d804e087c758460f8342437a2ddc48d1db916e61b28d6c8b0f2a945da8e728023004471f4585864a0f52207c38b0712378a1e4c27b04150de6189802a83ef43fc36d86e922a906be4a9854116ad04fe09f8a8f079229cc54887fb0c1e2a440d783c914e6130409f8719151d06be0fb8a7d027e2a3c7c9840f14460de452481f714fa22f40d78a8d027e2a3c0d98305062628dc21486888a1343ac12c440f86f229240fb8a7d027e1a3c5474379879229cc0d887aa83ef0f2453988bd036221b40d78a8d027e07dc524834381ca425400341f7868629641e48a73027e2a3c228864f03ed0d0e2698a8506861c7c75a83c914e606c4436813f151e2a443fd908113ea37f43ed85b8868704fc54782a78bba17d20fac2ed194506be09f8a8f23560f2453988bd035e2a143f3813f151e105451b84d314fa0a9c0d9d15b0bed06be1e48a7306860de40d7840f036607d2207c13f151e1f9c8ac87270c3e161a1bcc3c914e604fc54787e722b21ca437087270dea17742078585097e0fbc2844343827e2a3c3f383c914e6456439486e10e42131c8188419146e288c4198305064a428453e41f58f521eb431e86490d3e0d0c182813f151e1f9c1e48a7322b21c9c30f8833117a0de451b89a505da07d46f14379a2b21c9c30f84150b750d0e09f8a8f0fce0f24539866f1492456439386f50e421af422d8efd08aa112422383790686033454843798e521b8439386a708320de426380250362036a419c3c914e604fc54787e722b21ca43709031146e131c20590c71349161e14185870b6d1f9e09f91c88cdf04fc5478ead0cde1eae419886c8cdf04fc54783c914e606c42fb87290dc240c451b8f371e7a288a2ddc2ed0b7909ae14081f5881616f20c3d02b0a4a39bc6ed413f827e2a1450688bd079229cc54885e30c0e2a3415085830f56061c752413f827e181c546413f941a22f454885bb149204fc511866f14ce056c3ab83c914e6106445e89a500f609ac0bd8a7d035a07d2337c3c914e612748bb826b14f916ee1e48a730b76105420c8a371e6e288a2ddca910fce19bc1e48a730b7612fa3f3ca0d117a0f2453987ab8932127483f8a668cdf134c3378a7c8b7746ec36f426b9522181c54683c914e610642698a85054214bc2c185e30b7609ac52c849f030e37e475445bb8bf23a9a135c607151a2a442c1826b187616ea135ca91079229cc38587151d6a1b8488584c71bfa06c4135886c8de7127c39a46e389321102354cf8d1d651a762f3869b893a1cd2347c53f0c8b) (ReplayFast.packedGroup 6 0x3d7a3d7c0051df51e960028ebe8f4300148364339800a0ce23ccc00524851e5600291f6847f001411f478b800a36d23c4c00522c91e1e0028ac088430014210477f800a41f23bdc0051ed51de60028fec8b4300142d0476d800a44f23b4c00522a51d9e0028fbe8ebf00148824751800a437a3a5c0050e951cc60028fbc8e0f001482846f1800a3f0a35cc0051db5026600280988043001401046a58cee0ada334c49b0d511886310902a8cb306c443e4655844e0a0489f45978a720a0a245c07b126e05f41cc848a8aa701ec12b44518c3e19542db433b8a82149c49d42d587364512141c79d1b9106f600287f702c63f5a04fcb0d1b7e2c7a048c0050e0e0082047c0051fad02368ee8bf8810b065c0b781bc808f0c7422e4045800a3ac411b857b19c63dea021c00500f6095c1f9828d051e43340be8c6d084647841d183ff0742010c6468f688087006c119809e808302f45ea401781823eea006ce411b6e141472b4005800a1d9c020800d17ee154c0238c1c801b00343b38215008e010a006c2d50ece1144047808d008a34d46ba833b0aa636aa002c017182607a40068451000a157416340478506182c3bc40438ece01146c182111b5500360068282806f2ffc6988bed042234da006c60b0ece023c042804500820a5c31d9179000a003402187e5008202142288091008e0b1c1c983950c1200da021c04500821d9c0478085052e0b54228800500860a14163859718f61e1a2cbc451011a021487842d58b2e001422882c70f420b5424c90ef16a1165e30485968c9f0b4c32044d18a5a1342314c1b10989165e22882c70009157e7368dc30a06398a228c76708a20a0a2a9c0450082086c1078c0a88a3182c00b800508a2157c0f48553057a023c042804500820a5c2b0863a89a31774268458f8afe04fa2afc76708a2157c00282bd0f69157e2a987a5161e1c8438f86fb1d6a1e2c26a813f22861ee22a9c4d3000a114415e87b5008a010404780851826157c14b801703d21d9c31d85230f5e154c8c887990bbe17cc38f8eb509b604fc85a87b88abf011c02085551eee0a0a2a9c04508a2010c16982ba89a315fc2684529860a102c8c14451800a0b04304828287e701ec12c434785ae42fa144c46b19dd09e631482ee806f0c9421e4015a24e116a002c0370ea2005413c80050f2909e60468085008601041a3814701ca070200ac0410086051c0dd875e800b09e43da80370ea200143d084510029001601b8289006e1d4425d8005008e010c23d8347093203648394289835a403c3a840158086010400a8146806f09e43da80430082324c047808d008a010c144829f05c600dc67a42898f120234042811d037a010c02087df02de011415982d3008e010c7208cf51a3604042358c14802b06ec00a427995d6023c04685fb04f20b8c14483f30aa614a416b8f348a53003402287e121861db21f9c28904f217ec29183f3001a1f942948d030e76187c91585b68a53160c2c087e109b61f8a1f9c2791e690a2613c87bc850746440024279811e17ec2af8085052e155c046804500860b8c14482830bf6155c2af808f011a0b8c14480910b4e021414b82790f8e1da42c191951c0909e62fd85570abe023c04682e3051202442d38085052e0d8416b8278851301143e4882f104e1dec16b90c285071f2c3bf828519d509e60238045008237ec7188e27184636bc1428283051209e21f8ce8b08d634321f6ca5919ed0f8629284ea86cb0d941f08ba50a862c8a1f0c5370a562c7a1b2c93d12f214a44c043478082010c0a2433da2de1bc42db42f18afe1d020a6c33d02990a968d68e7114c10896269832e83df0d9483a41919cf63a241b18e9c829f1c0c2c78658807700ec7d5805a81ff064c23580ff068d03f6030806718b900ee01d8f790276262407781d11eea201c323403b931203bc01d84790076053c7ba864703a2081c0448f5703d2119c89184d5023a096c14f824503c2262407780410e620e0c80291d9056e41b481081c514ce11dc0628bad001603f46f7865303de064470a8d3d07ce02ac62a41ef9d3a0f9c1f641918b5e261429a8afa829f3dd432381d1040e02247ab81e908ce490489184d5023a0a7c12281e113123e4c0208e1f1cd639f466b82a50cb21ae40a7873107060d348368ea71d3e2a3453383e10b763a5a0a7c98901de11e201dc1d11eea4904323820701123d5c0f484d5023a025c14f824503c226240778f9303ba01240208225200a476415b81c509ae41b48f480c50076387c73582eb1ad100ee1c6820704b6025c0498245224600ec1b081ef0b2e10a42199037097237bc17883f11d0e386c7338e791aca06440a743f183260fcc32780f90cb21a941f880a91c2216e470743f19aae16e46a842f19c3a3a8c6b38e8908d60fcc0548c54844b07447ba8647040e02247ab81e909aa139c08e829f03c226247c9836103ba07bc024852307161f0c2ae855b07e22eb417885e9044a3e5c2f843f1a48209148918e9f1c3e39ac66b8df71d160f8c0568191018e019432742f1848a448c6008e0707e206441788ccd1c2a37c406380650512193a178c3f1224616c46f38cb51c1e0194063803305e2193c07c8417062b194433483149c0f39942d88e0698033a0c2d88e10844b08944c24a8d9d3e387c7358cd71bee3a9405680c707ca)) (q (ReplayFast.packedGroup 6 0x80c3c580770132041c0d5820300ee06bc04c407780ee3cbc1ec831707710a1e0b38b0d0096055422682871155113670586a0850f2c3402581a702aa182c143851b04061e2c2268107035606be0a8859e82cf2c340b384db1bf9059e0aa8b0d0096069c575816709b6177c30585f50e421af464682cd035e0f5418288d512af2d6c55548d5829623441ea830515aa22c2468c7210d9a23542dc875511a116e62dc8b6482cf05541668b0d0096136c0d3851b0406272c64686a10c16148c04c805511a6059c7e7851d0721234e22680188d4316641a98408889b1e2c04c8731190506be64691e100310556586804b034e2bac2198429084a146c10184350132041c14f811d081611340d788ab02aa487a0d7c4db0302284c07cc5df0bde17d438f86c50e421b3435e8c130d420a9478080f9035e3bbc64a8b548d432b9460a8f011e9a16e62a08956889b2c3402584250a36080c21a8099030210a4219840b034e2bac08e829f1ea211340b082cc889b136c166814b1186177c60988d3054a17d438f86c50e421af445880f9a182110c77e844d08de11c407c86a10b71234e4d28c1511a526965b18b3b16d62dbc36a8b528a372c34291860b134a2fe428d82d318aa300450c4c558096069c57586a2943328642e94c0184e23002351c2d30d45312e15a81350575304e152807297f32c3430589a518262fe2600c4db1801304e02581a70a462c345ff82f500aa0b4c57585df182614841c8857d060a17d475c872115561af45adcefd12ab25542a08b5a982714642918b0d09b6012c5ff82db0ba61cc466b88a097f32c34291804b034e2ffc4d282b5057604d408383950a32148c26d85d309be0b2c3989174934b2c34025852317fe10d428d82d305ea269450cc57d17ed2696586852309b6012c5ff84350a360bd41698429034e182c575852119f2123c351ca13054a1cca339c63b11d1146e50c81a6850f26ac4d28997133e267449a8998834f012c58685230ce61a8c0258b0d034e148c28d41a798aa17bc5fc86a304060a1c0258b0d086a0e7404c81a71fcd2fe63518b0d17f2148c28d804a97f3012c3518203050e2c342f78435013204440d48fe68d470a1c62a85ef0d460e7425c81a724392e2e87d82ba8d4717bc35192188d4b3f6403c916307211a8e087859e850f012c5868523050e19ce212851b17fd0a1e26d8287009619cc2918b0d0a37147428d83951de6174a339cc550bde2e2c1638e5309ba0ae433b901d092e0a9217ac2d918250a1e26d8b0d171617bc1638e53009610d421483610b561a9427e84dd206e39241f582871266147428d8deb1c82395c132856b0d460bd2143c4fd056a0ae46db8677034a19cc68d8f9b20ee395c0c78e01050e37aa352cbf904061a94609c2db01312fe615a82b905b240925fbceb914252e2e83c804a8bbf176c2ef4ae79256150457345df8bbe2aae5bc854112c1012e555804a9633117c22e831d0fc12aae32c8cea8993137c264466f896612e40d184948cb31f6422f44c989ba03fe3f0845e80972c64586804b0afa2fdc0398c5501fe164c24c8dfd182503fe5fb866f0a9614fc7a6896c80972c640258c550966304c9008cea80972c6462a8659023a13f414f852317ee012c169873309920ac41558cf50a3a39042358bf901fd13262908edf091e0a92025cb0d17ee196450c84db17161324211804a899313248018de319d5132626482cb1325012e5868b1918aa2fdc26d8b8b0cb228641008203086202642e8804b202224cc16689cb82ba167a025cbf724ba07b44cf900300962aac62584e9027a3d2424f89ca97170ccc6368aaa94330aec081859e8cb32c6458685ef058e182c32c8bf714321264259873305a619046094a198a462c3458c85ef058e31cc305865917162fdc92e82b119ea28641808c76943317bc1638e531c8211ac50c4c779dbe3fcc80183d49717148476f83011de23fcc15a808b0ba647848114b1998ee126458c857d00e62fda58ccb8b02162c64619c51d08f12e2e58c820109ba31dc24c85ef058e2fdc39982d318660ada58ccc770a4614845c58bf68cb306fc6a488350a82152c32c8b1899d722b42a5889299af0b6c398801898ef137423b810f09be008263ac7311141312e5558c4b2242012a639c3330bde0b1c71c8c6d8c2631762a0854b143d31563058b0c9867043c0104c158bb612747804b8b893211cc5c54c1393fa14fc5044c01891e12446468e8c97ff16641a98520943328645fcc53f14a92fde514853f15052f560d48098974b043c23c4b51895211d2591c31707a91a3634682ba963f3a3417081a909212c7618c87e08d4b1a941664b1382b2035a588c0e300412c362f790ca95d70d5421c4ad98d6a393a337c66f093a12945884ac180f605ea546c58108a1296667b8c3302463532524c1a30599262629a8b1c930b022476a43c1878226064c083bf077a31ca4c0ce35078631d21e0cc771c8e0f0471b4941a01647ba49ec3a923dd09ae1358de29277094c12b887d81660a5a40ac113102921b60d091a4800b0014524482f800a404a413c0051cdd201e0028ad88fcb001458947e3800a3c923f0c00510d91f6600287d885470014151460f800a183a3e5c00521f91f260028de48b3f00142cf47c7800a25022cac0050b291ef60028f648f7300147ad47b5800a) (q (ReplayFast.packedGroup 6 0x42c26a831a8c1f303c474431b8f4200743d680df0c6d05460b488d30bde012c2998ad50a4613ec26a831b0c1e1eb443f84b302a20b1c0f0c2a51ca505462f7804b0a66234c0b4887f0a4613ec2f484d50c1e136408180df01ae05440ab898903c2025c10382e10575078629189cb0ba61cc40f049cba4823e9415d49898bea1ca4370815708160e1c57281ad02e2131c7b4899e90ff148c27d831b15aa135430787ad021e235416390811b3a037c25b81a314cd05a60b488d30bde2622307c52309f613643b641698a66012c0b483271395078643f81e1057505a6025860f09ee234c025853302d2183c58b8ae7012e445c56a80950a46135426b8af50f42040c06b82bb02960b4c1708ea90bd217d438f8eb50e421bec36688c3117a22bc8a187331712470c4584b1d89b2081c15a4b1782163672307c169012a025c025853311a6148c27d84d9060a1e84103810305760b846ce85e90bea1c8435e8b17116105a6025860f09ee148c025853315aa234c45087a10c1e2cec1828103003a13541d98b5505761e0c0b482f5086a0a3c2e941698f422c740b480d696ab315c8918b5384de094a59dc10309b2420423c837b09aa13dc58f8f6904b2095c4e3828f0ecd2c7e03f80b3193d2b9e02588d315cd2c7606c85e90bea1c8435e845b1161183e299804b11421e84081801d0a46234c56a84d509f623541d98b1d0c1e2bd406b8b1f05761e0c0d081690e6244dc17a4b1f98ae2c7c044807e82d306840b48f2b091d2c7e891911f04a92bd609d8fd08c1f148c02587a10206235427d90810932183c09d80d3072e10d457a82f505992c762ed91be95eb04ec1cb840b1e02281a307d0810206148c06b8af5034601542e4803b18961cc43078254962f3e6422d8efd01b23aa45284af5821642041cb870902812b9e46a81030f412b9606f925895ab2b542918325085201ce039839695ab148c19284d508523e842698397071a00ec6258e8f07ba093c2e984050f0528668db8c8c8a67234c2f785330095272e26b84d9105d26966158cbb024a35224c4c2c712bb06fc6a488bb0a6a20d24abc145162e050a46ac2b911aa0ada44dc4d70e9914ce00385328a9709bc62b4533915a152c299889a91cb10c4211809891ab136412248d389a6012a468c08b012a0702428c45f163a11723bbc443093e34a485c8d7f01b203bc3bb465d8932127483f8a628a3f0c643c3404b961a182c02588d311a20a1c428851f04063c9c0d887290e5619743708693214a235429a8b8d11c219048f682d301b20bbc110812891ab012c428820311a6147c0d882871e4e1ca437090a511a2259446a889890a3012c14388d311a217bc29385411ff221440d88f270e521b84852896711ca235632082d30cfa1cca469c8d100960a1c469820311aa14d44ab895d16e6188c75982d30c8243a45c6495d91a2012c143810b0d461ccc16987f58fea471a4abc04b11a6235429a88e091ab242c469c04b0d11234602587438d1224b429a8af48d47126423b46a18a6a2e32344c5270bbf150448645b98b72080c24f84dc8b733fe424f82408aeb15d47808ff88aeb3c041014291a246445c1294287850e0a42101c20312d9147e42785351119146e29385411ff20a1c60a896689bb256c29a8b72873f14cc5d3433b97362e1a148c97b0a6a2e9a143c5270a82260a120c5ef0a4e2572101c535172d06ae344833b0d12262449c41a79d0a051a0b5c0870481059e69785b8829f25642a08b6a820f15d45c3404b834e132402540779f1e0e42039cfd907b9012e586804b020e080c03b8073034e06a4575804f02ce0ffc30584b3092a058c2cf407380ee1264586804b034e2bac27e829f035615f42cc81671492182c2ef85f515ce01cc0b587210e3e1ca44aa86330d7a1b1437084c10886430477e8471029e12fa100c5df081610cc0398f010c6506ae586804b034e2bac083820100ee148c143842507fe182c26d85d309660a4426e81ab0f4a22aa0d5d1e103550a1e02581a700ee2c345758167033a068c1438077149222aa143c179035f037c2cf410780ee041c0d48523161a012c5ff81a715d6059a0d5c4dd0f5a167a083c523161a012c03b81a715d6041a0b5c07315ce1d0c4aa41678c1612e2083cbff0c162e2a07cc425086a026203bc4db161a012c07c8107115632343508b0d034e03e4083851b00ee0aac67d88c305a6148c75c857d18ea174a083c4db01f201dc28d8203161a012c08380950d423234170410781f22c3402581a715d6182c28d80770556080c0838e8d09221a8a07cc1a7161a012c305851b00ee080c575829f0852109421a82f50132060426d8a130816047458f80f882ab427439b410799f6234a03bc167115601dc4dd859e80ef136c0b381550a3608040d3804b161a148c1438077020e02542cc83530d4205a42e9839f05223b840f4810301ae3da415b813b1b09041e586804b034e2bac0aa816700ee146c1018287035e026408382b70c16148c0b581ab027a113628e839482d7177c2fa87210d7a052c0b5801d07720f5418289570bbe17d439086bd11a23bf445841af8bbe182c2fa87210d7a148c02a81af0afa147c5738c13072225541828efc835f174c059910680ef0a1c0b3851b12660554586852300ee16642e982910aa63ba42cf4077850e146c02581a702aa) (ReplayFast.packedGroup 6 0x15d424e8499083e07740f4801f0766123c28d8b8f0801107e00485ef0582094c4248cb304be41fc3a1425f8a362592100c5d10c1e25f421284350156097c2be859b0132107c8548adf0932080223ec2472021118e4638bf6883f17bc00482c10c1e25f412f841f16d500060008c22883f25f421a84250b3602642be843300120a2c152820085170d54487847c84bf16ac00485ef0582097c5b5852307ae109421a85ab21d607a4126801f0662338c04c8e01185638e412d828a84bf00242918253109214841aa825e8803002477b85f50e3e3ad420f8dff0801107e0048ac5158634bc55f8527157910065368a4f147a18c454143d7870600ec29040ab8c1e148c4be80ab086a0a3c04580890ba616a426980ab0c1e25f421a8523051e174c2be849711c5041e1ca8397069e0cc2055c009020e025c20f820b0c1e148c4be8401012a109417185ab06c2118c7d083250c1623441eb82cb09423e5405544a1884a2f1c2c243d7a1a609345e383d688c7107c00488e0883f00240838095012e148c4be82e317fe212416588aa8803182c2f780090c1e148c4be81070582118c200807f02c22574004860f12fa10942f788d10582025c105809505c616ac1b084a104920b2c055c8c30bde0024160844b1d721ccc6a18c711b5e38ac0558061007a09a420f44a18f42007426c8f690f5e0b342508d390285118e4be860f08021e8403f801d0a4613640048107012e058404a842505c6182c2e982550afa101c2028cb12096128423d846300123bdc2fa871f1d6a2c5a200c60f0a4625f4083800902c223820b3c523084a002477b82870bea1c7c75a87210d9a182c2e982030afa100457e8dff04822464822891e82c310942cc8bff0ba601fc819415f82c21252083c4dd0c1e00242f7810702ce1e841628f5701da057c0ae82d30fd23aa43058cc30fbe2204399415f82ce1374269815e82cf041c3058166892f3ae416b889482cf00242f782c5037e2d946a4414f8e6209246714107801213748d9860f020e1e840a7860b02be0574169839d118600242fa871f1d6a17bc16087a1003a0d7c26c82091d72180c8258acb0a0213fc6d9415d85960b34117815d0131057e46180092366148c4be860f0c1617d438f8eb50bde0b0416e87a1003a0d7c26c820908963ae430186430afa1264565815f0ba610a481b848e82bf1e84291801d051a1cc40b3815f0766125a225c009137a14d448b416788523e841928b62829f134c083c00909ba46cc2ef860b12fa183c29188ab020e1cc404c859b045e174c12a842900fd041e26e88e312fa22ac00491b30bde17d438f8eb50582112c319857d232e12640b38c8d029e443c5c581068c6716ac2918b730ba6097e1a283831cae380471c8c2b04be0a2a0b3d19709322e340b3444b89ba22ac00491b30bde17d438f86c50582047429185c716e60cd45cd8633029e2e5c225839d03422e240834b9b801217bc16088c3172e0b4c0d081a50c46346c3a48cf4972f0b340d1925c971b32345c5c161092d2e26646849296db271c85944dd89ba182c5b680090bde0b0c269895c96db13743d08105001217bc5b68b89038242cc0698aa2971304144e3847696db002430785ef05822db439881c100120b744444b6d801217bc16084dd09b2134c10480930b522bfe16e8db71c5a395c28089bd937a2bfa5b1cf9507b91376307897d00122d8c470800906aa13743058b6d08fb271c23e81a5170f044c1664b738a422dbe4248ce296db06fc00485ef0586231c16e8d4316cb20d42a088b896c7183c4be800916ca238677b85df850e00242fa871f1d6a177c29a852716c624822efc5df11c12dae00488c722612d961aa890f09bb148c39880990b36148426f88492021090612084dc959f0c9c0a8c1510f412b2e5c4849d16d92b0e0048ac2958b00245658527159d2b0e562852715852d8e68189258b1204fa307c9250c1d080e7fc820296b73c5c5aac3551dea117a56fcadf01f12496269892496a706a40d2847a82cf127c0b34af98ba63cfc290492591d215044d0490f86aa3f22463c8c70012245c2a0890e918f24c42a08af8912b002444a8541118d247e004891f0a822b2c55e8ac3232e2f2c2418754923f249448f9196956b0bf419849198012246455a4b3b89b22c7626b8786914b00644524b17854a465a57ac2cb1e7a0952573c7ab08b92b966138c2906da38fa56ac5db0c0125f64be91a293973e64534497d92fa17bc0038cea9313245c300497d92fa260e29f854111fd25f662e890a92df03447c145e9a24617a24a4d19f1291234e06f8b12801300244b788d3233d25be00488d312932434296891091cf454406881150126069458e48d5930625f44a4896712de24d44a8489f803a1e822f4cb53040d14ce04480970879118e44f853511cd002630580088637034c16641698f1e039a0a8c0e308c5012e49f85d28013012c26a88d3063605440b485ef009614cc56a88d5058e17a43d084d9003a03143d681570f2a286425982d11a3609dc16d8e491ca63b340c780f918f2002472745e98f4200743d685e891ab17bc02588d3063621fe163863791aa043c3d0431b8096135418d815102d2234c025853315aa1e8400e87ad01be17a40ab82d11d9a05f22f4ca130bd217d438f8eb5027e0a9473a8a0a863705a4025853315aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45c36b412599aa31240928d668c1f321c32a84d08bbf06c446d45b9955222821ebc38b07ad16a6269889a86cb0b6c52441ab83560d922a6c5e30a99169605f87e68b3700743d640fd80c603f22a6c53d158d146e27584ed22aa33fc18281dd095228aa274c4bd134113764fe8c89143d12f664489928953154c75e8936860f0c1c27544a1907e06c446b4497917e097c461448b950627c412f8a7e88fb28e44f3825f1479118e73b8e0f0b6239f2123c2470a4111867c58a8d0e4d112e16b8e2e869f3e8c6b342038376080a000c34f0002134c4a444359bea35b220fcf991dfa294220dc76705950f9e497854115ed0f7e182848a878746240d6867d09810efe519913314c50ede2f08a451e663c0433e8a62869f0004586433b80322822145c5810ff5097e2c08dfe848304fc8ed8a8a84072a8c86a8178840316246ff41c7a0be20aa050c801027d01de254907880e30e6c520406d829203440a3400387f61692000c97d00e2000c56780010c1e1d0c56782870012182c03b845d08be0c643c3823323fe338c168806d15e9000e038897d1e6e01c44be8ffd1156000430785ef00120b04038897d0c16000c147807f12ba028412480ab99c62bd2050c07f04ae08cc4284077840609042dc862305d21aa2001c0010c1e01c4291800312fa0cec58f8258800722ac2e8860f12fa10a421a8071219208cc7fe81e90ba225f421a8429062e183a000c60f0002134c27e80090bde0b04001859b00ee231c16e80a080ef000c30784d300ee00242e381e901563be40c0c1a11e8902ae875824d0595000e03b80ab0c1e00042f78009058225f42698181118e0b74001407780e202ac30780010bde0024160897d09a613f403b88c705ba071c2cd80a18b8e02820e3c0090c1e148c000897d00e202ac03b82dd0bde0b0426988c71b0e38ac27e85ab06c238c40e385211b5e084c2a68fdf09d23d64712862506fe18f461141c78012183c29180010ba60a3426f820480ef148c0c085990b36171c550825300ea08cc04c8787069e0c6478b80768303148c2e9828d03022ffc26e873083032dbc42482e30595028671585ab1bf6177c23e80ad1b5e071c12e83b6800738ac29185ab06c2174c57c8e31051a0a3c7ca82491e7e0d4c1f3809918e237a46d7818100c20284132803d00061acc61183bb07860efc1bf8cf91cb5058619183dc815722ac12f85c700e225f479b80010a46183c004807104be0a34147860b0bde0b044be84d302c2125c39885210516338c4e38cf9046637f4100815d10a21d2c81280ab1eae324a12fc60f00e225f4269825f1e6e0cee7748009040243ac119807f24360b2a12fc60f0002148c2e9859b0b3201c44be84d304b2094c119833b0cea01e412f80988677148c03f8201003a146442886a4800301c432c85d112fa134c2148435067600021dbc2171dcd0cee03f90ea8003002419d860f05ba25f426988c70bde0b046fd8429086a13f42d583611b0e08746fd90c904b221242e480011b5d0cee03886590c1e25f42e884350852134c864823303d210d4214831780fe096212fc9c71919080642880e700420c6423040ab9102392c41d883d0736210a038c07112fa02ac30784291bc60c5c66091e10012080400485ef05822daa100cc8d0b762db20b3cf4d067501c605585ab12fa0d8400485ef04020b0423181670f42136400e87ad076e097c04b809507be0b8c3ca841f08963e542508e2b1c5231c41df80a100e2106a225c009012e0254171852309f60c140048ef70bea1c8435e8e2d089626f4571853512d5107e291820108c6059c05587a1003a002412f8097012a0b8c26c87951dee08242f7841e84bf002430780ab0402118c0b387a104be136410485ef058212f42e38afe897b183c29185ef00123bdc05587a104be1364104841f8582174c2be841f00120b7429a89bd1b5e085c6fd425f8c16055c16682d10476148c2d490b32436174c0cd87b502f5059e23185ef0012183c10082c102ce0a04146825f012a0b8c77b82870c16002410185f50e561a4c25e82d711f615044f844bd897a38aa12fc4630e86118c055860f0402059c30582030e62054c0048657051e0a042918ef7050e097c2fa872b0d26146c16782d3097b0bbc25e87328a370a042f782c121a6092c0bd817d035a3b5c1778bf308030b5c47d41678a4625f42e9857d02ce1002231c4d308c6171c28d44638a36166c2cc857d0c1e02ac4be86330c62118a319c09900ea1422318c0090516054c8d985f50e421af416682d310da3ae406c895521822aaa2efc849040a15d60e882528a37183c2f780090a46080416080ab12fa174c146851b22d62ffa28dc5230c1e174c3988b6b09bb338c0a9824b059a1d2c0bd44978a46174c3078731051a13f42d580091092081400f81c719c60ecc46382dd1c5638a47188de907ce18e2100c5c50401107e2fa871f1d6a262450942018ba2183c10084d9001225f405587a1084a17bc16084d3041210d420f8497001217bc1608afe8943112c509449782ba055c6b182d1033609340bd441f8a4613640048209015625f43d0801d0f5a10cc27d8cb3096a235472084ff1cad08062e8820084bf080c0048ef7050e15d424e85b92152146c350825e88033f143c182cb08c508064be84330402080c00484250816183c0558ef7050e) (ReplayFast.packedGroup 6 0x1c405080db1e2e07d42f080010be61c7c75a8203197a063c2f080010be61c7c75a87210d9a1af413291db019229a2132c0c914d9080e50991db141d07d62f080010be61c7c75a81cb9496476c527418f947a476c51c40db8c1602862dc80a10bc2036c00085ef116e22bc1df88bf04060b04456841103ea395472785cf1c01036e050800101b50536182802b1171036e2f088b90cfa072a064c4451e2a3e648e1839b090a00cc064818f029a036a050c2651d5e1c9c37a82ed014228e426982f081430bb413582651d5e1c7c75a87270dea1c8435e85e10002134c1a1830b1f320a74050430b94ca241c8b78a6885db099400085ef0406001a135c26504823c5c6738f170402293a132c2411e2e178400082650e86107c23e8379077e29ba132c2411e2e00042f782c105da099432e826b09ba28ca135c5e106f228241358a6e84cb00041328a35040228f2176c5ef05823c5c75787270dea1c8437d86e90bc218c472a85550616291c4198a4e84d7287c1868411076d09962f0837914f60804541425f8e6235e404c41cb91620de44574119a0be15b42b98265039501c603881190c16125a101c2c10dad0466120811900e217bc10181e381be1e82038c119000201c40f185e10be61c9c37a88bf09a622ec8b7889283c7078c038825f02321784120811d000216e4111c2230be61c9c30f85ef0582395413584f91bc6102c3088859121109ae72a807b07e609ac8199042844729d452d8a4b088635c20f1c0710bc20004245807104be04640008241023a17bc16084d30bc2107c2f987210d7a114c86080d91dfa1ca437087270cf2078c0ee847114ea283c54389110786088c53482ed0eb511c62f085f30e4e1bd414e82f1946a45bc480429d8be61c9c30f87210df60bc41df8a7083c7178420f85f30e421af42298efd218200cc22184e70e360a7414d864d0cd6078c6c5429d8d7a178422190c10e360a7406d445394a628b41df8a5a883f290c51583bf14950c2e48181f3148d01c603881190bc200042f987270dea17bc20f82c11caa153c18588ac883f04642ad800103cf17bc91c4071823217bc03880ef800e10a440084d90fd2079a038c1190bde001c08c825f0686178400085f30e3e1b1439086bd0bde0b040388a31145628b451789ff2182107c22987a10936055c06c847101de035a038c55b0bc200042f987210d7a13a40ee850d060a3264038450d8ab6178400085f30e4e19e42698e3d1c1639341de839b14c2299448381f5044513a627d8683060a01c6726841f00e10d0e2cd87a084bf0464120825f107a125c305825f8232090412f8fb90bc200041a1848b917e22dc45783bf882a21621a1c0e51bda13643c3430b916622ec286889284bf00044218119048217bc1a141198d420004120811911720474185411982320efc305848a82330efc12086a10bc200042f987210bde046410180d90c16178431e825f0be61c8435e90c1149d13762f080010be61c8437d86e909d2322426e8cff140113a601586250a3637821dfc6a10002090408e83bf11720c2e2f085f30e421bec0158ec120be00d42f085f30e421af438f88b10eba0c2c45943bf89d21a8452a8a4514de178400085f30e421af486080d908861ca437086cd067628241e18d71077d0c2e221830b2182192c2ec44e98d42178400085f30e42090408e81191d8207740158035060a1bec82f871f1d6a1af427484a90d4a2bcc527844306f20c2c86085d90f22192a350c6a10d5209042f788b901ca080a41fc0e5107e1f8242cc1f516011aa60008241108617842f9871f1d6a21643548a5490b3178401583051dd9210e2f085f30e3e3ad445b88b315e6230a41fc23305a2338c69c483d8376039484a817921aa463c719483b89523222400c55b1f4117c618982d4848304fc12085f110b11fa666080068fcf001c2148cc08be309042f886e391f600044fb8285238a27ea2f8c001048217dc39486e10c1600044f789fb0362176c85289e513da1b8c6fe44bd80f61d12220c3f30082154a120c0010bc217c425e87e708821c9c37a916f0e3e3ad42698240888312f422080010bc217c438f8eb509a6028225ec4bd0882125a25ec441091600042f085f10e42110437d86a10c7a097c25e8625000217842208a4f06f211f231ec5f10e421bec4d3863d14951f9e220891104be24523efc2571e2209623d6c41514791d0e00085e10be21c8437d8a4b14fe18f61bc862514711106220863c8e573b74646450d83e60cfc2864441888217bc00082c5000e1b5e2ad8e548d67378c3c491e08cbb155472a4441888222e422080010bc217c438f8eb50c162a0c537871d0cba2822354ca8315e629ba220c63d09d21a842f782c50c1600042f085f10e421bec31286b30d52110435246b390c20de442f46a594860de45184441800217842f887210dd21bec31284eb0e521b840d88441098e126435246a994020de44ff46a5a0fe32343528a2f214a28f2352c305077a26042b98d4500ea089c80d81c28d4300042f0867d8be219d639086558dd2190e84184ea8c7b17bc162860b037e2bb46a44119823228fa135c26b07e518e620983ca814302846818a948c670a8472b4631948a146c50b46259d8200ac311c1dd060a12a208cc6fb00023b04015879d03ba0c1451684a91912280a08bc11921aa)) (q (ReplayFast.packedGroup 6 0x78427084e3047d078643f8071127a17bc16084b303c1260627181e892fb2ca4474496b80e217bc27382c1129239542b0c4db0ac125760ab82d092ab023c4a9c1590fed08c603d84410aa60fcc866817b046208d468080d3052e0f648b383dc88b70c4c824845a812326ec04849498bde139c865493382ae24be06f8178923f3d540b6491991ba1e52468c8d11691239e73085051b81186e45588c3114222fc473861b121f0b4c83248e78b06136c45d46ff87521bfc24a90890346239c1ec80790132165453e48e78b8a29f447248e3846e188a46ec23d0595235e24c908891a30a0c5ae48c78626254a457c4ed146e1b9a43fcf0900e120062a3892c8fd31fa401c88b88fd31fa4457457385a6433c2b947f5894a35ba3f4c8010012230c2ed802b060a0c4c22e88b08f1f367c78791c0892f293c1418a3c873f17bc24b853f073d1dde00e878e8de717943bb41838bca1bca017c183005d1ed605987b48f23152c15d476f938e12e23a0c5810e81198e76385c1827611921d6c3ad1919107e78b88a08073134c01c4103821e479a01cc5ef007218343f4841f09aa17043d084d90ab6026c33c85ef0cc617a408188da8cc719e42f787a10ab6055c7c288da8b8300e426a85b88acf043c8a8441f8bde00e433187e8807300e47fe87e90c1600e478b85ef0cf2237201cc60b09aa1fa404d85ef0072107c26c84ad0ace0b1c468456789b21e84081c0df0206170446344ad8ede17a220fc9930073159c1b084d50fd2026c33c84e70bde00e467684ad09b20b1c2f488d7083e19dc471817d099e3f643c844ada0d21e8201cc7e90136135433c85ef19da21fc0dd810b095a1fd417a80750072095a2b3c60b0bde159c57748e382f223860ab87a091bb159c46dc2c71ca9235e1639150918f231c15d48d59046230a468c5e922a20ad40d288c781e6226e7cd82528fd31fa433c85f70e421c7c37d8eb5117a230c45591431175225604b8f38829303ac0a4488b86421e3c3d0416988be440c0b448818216050a42cc23d0f0d210e4e58a4a907b362c615821b1c01026e26a807080df01bc04d4833898a2a6419f89bc900301c43f4c8a11d7622aa3c8cd8b1b6e393c7e08c2a8edf448c0ff893a8ebb35ec39885d28eb709c414b4743a246475a371c55b09f51b5e10c8daa8d53021c88846a580ea39fa350c5331a0117267a3822d9eda08b20fcc5c903f20502341c1d509c919f62aa85d28cf31354000408d811a40c2335c8e50ba50c361ce8888813f0c3404f465f993a2f1232ec313160919362bd84e10761192e01080d108ed16d62da840b01dd18f60d888dc8c6739d42c48add0e6d058621481608c632c9c583839b1629189608990b3034a0b32123c933048d188e1658ce305c518464688cd08c1f3fbc1ed43af82b60ebc24a45eb83360ff22ecc0971ee1173e28084ff1b7915b6044808b0b4d131654f8ae8892f2c945958527164107be2628496832306440f78e7706d239ca28dce9104a50c3628d8b59061a0c445a3451b861e0c4459b450d954e38b2281cf9d1721137625984dc89d30c641a683928103020424844dd883a394a262cacb1726126c5be449795962e7220ec41d1742222c24d8b84891738646eb820f1b2d1216180847888fb1064262445393720d64229847688e318747f5836e88a702547da4435803a0cba20fc4d311cd0dbe20f843506de0dc4624443598820dcc74e41239ace31240918d0a883f39ec73b8375186d0f7e1998010876f000472a424188320902185cae5076d0046008830b234230a21e1c329086d0efe21a8ea71c3a16c474e43b7985a39441b58e4283c7078c71c430b8ede0d8c61242f1812e3dca120d1a90b79088e05f843c840709cc2d142019c8a36ec2818e5883eb2eb431941e398560d9c72041cb848a0ae2094c4c70cbe04a20c7c5251a7505367bf85f281df1ba437d84eb236215b2064c159004101c603889f500e21b8c30580ef029a03240388241023a00042dc89ef031e22a44f289e923fe38844f6418fa36617bc45487e7044505361208071019203bc1948eed115103be0648071000217dc39086fb0dd227c42dc84eb09da0c140ee84a91151032603889ef1152000403885f70e521b8439086cd0d7a03bc0a68241023a078c4f289e713d20f0c06489ec81df01c407788a8829b01c44548071000203bc4f889e90506279a077cf17048102860ad875680e304fc03880ef0bc200040fa4071831e02841208071029a3ee407781cb23fe283c30784d31415072e2f080010be61c8438f8eb50d7a08040dd90cd01b2072c10191db1e2a29b2101cf1514d108062f085f30e421b3435e820104062984176c4451e2a3e64132c0d907bd080e2f085f30e4e1bd471084d306150806525860f19cd05360a6818f81de00042f085f30e3e3ad40c7414d814203bc00085e10be6080c38f8eb514fe476c54140ef8bde02840a680ef09a622ec10088c2829b0994000824100e20284176814d11620bb42f085ef117233fc45688c3040222ec160865c829b17840a6845c85db17841018a090c163c5c8ff8a4514de388453142038be6080c390429d9ff624da135c02b0c4613b2132c60b0b71080e37d862483eb17cc38f8eb51356476c4d340db8b1217aa050c5e1000217cc38f8eb501b602840c7c8bf23b6230a050c241023a) (ReplayFast.packedGroup 6 0x124c1be85fb08e60dec1bf861505f2100c19891f500420afc7858955020618d404990ae89270df4239837b06fe185417c845f2462068c23691e723de177c26c833123c20f6424984a310a924b6203878281e70b24079484f880a174a422c45d01d915de03d8f0d081615da3f3c55b000d1ee603d914b12a6138c3dc477f82b6422a2efd24700410c7e004882284db24f400c420389da13ac0ee826c81230244129414597de080c31d40c98bbe2112021c043219a2b0406987a08087135403d884f036e05146f183d9063e1dfc0be804303ca2b8c0ab815901923c1c04b913f123e3b3a021c04308811dfe42781451bc60c7c06f877e828b135c3bf884f09ae051403d80df02fa03540ac8ca3064a181c4968956828b135c427807b0fce24b40a2813702fa01ec2208ec715c605646bb492d909e06ec03d813902fa1104571815902ae328c1928cd11772025c658913e828b135c427807b0efe037c0be80d50289213e42784cf1bc613dc48f8440909f247c91b884f09ae24b2427d1e1017e213a496c91f127248dc49683b892732b8c220492d937616940ce8de322f613dc1f9491f8c0e1f9a064c91f23320322427d1e1126e0c9421f46c9888a1bba35dc22f04a9108621086b28d0b10848f0462982c6023a23ecacf000d0e8e1d1845e88b322644bb896d12b6116436c8eb50d9111664bb896d12b6116423e828b23be25d426d897288fb25e44ad87390e463aca22cc97712da256c24f84590d0a251a22cc96d12b625ec24f845912721aec4a7860712ee1064364873d0dc218a423e884f035a3c12364c28b1f0224b44ba46bb88b224e44bd86bb0d9225d439e828b12c9116679b894f0d7611644b2c60712ed1aee4bd849f12ca1aec75a8f81125b0b4c832892c92cb01ec22190c11dfa036418290cd229624dc0d689650732313222cc97b093e25d479b828b129e1cdc39e84430d7a1b8422c4649879a19247f488d922cd2c1e05b918c960b374c70a8215188109962228eb30e421af436690c104ca3bf2580c49f22992bfe1fc8bd494b321a4439918310dd13a6274845f03b22c424d6c2dd135a296257ec86b036229c257cc47f09652bde0d4875088a7117422f832108a63bd2101cabf04052bd60008bde95e300048e2475ba4361d6a577c46b1a152ba63c588a095cb18240df4ae383ca008256fcadf15c630f410b8c0695c7088410a8dd095bf384c60c82191b4d2b2e1819036958f30d44c5c98b044208646d2498b982e085c60140f184ba083c0784617842e262a0fdc1c90c2e083c0fd497f8b5e140410b897e958b06c44cf47038a06136c00045038fb217dc39086e909d60c1423242438032090a0b3c50302ce2de228fc36f205e1d921a7c34f1a7e0ba4704446f8a3e351a1a0c3130a7a1c3a18ac4430bc6127c3fd81550c5e1cdc39c873d0d7a1b1c37090c108de1304019870306820c523bac49f08861dd2249c0b1037e070c0b890a9033a0bfc249450382ce140a561d2370ada32b42d34931812624c242bc28510ad24c60438296922f245c49849cf939e23b255fc0971f6d2af691b872e931f05fc4c7817c955745ec0498ece9553085c60e4aa79e420b32551d23719a1273e14289ce954332945f3812119bd2a7e35b8e408c4f189c7cd4a9982fe29f60be819707f9288e1fd85a68457002416f403d807a08aa4eed0771f3609522d8c9dd11e509865118d611ad616c469f422b839a0984115404184ae010412c456789ae159c0104a49893a3c7478a442983aa10a24c3c9872149263e0cb917a930f3c6c78a49699d1237744618b711175257e4af898f129a25a43fa8986946f0bfc66c921707a9285e47283d893eb178c6bf45cd8b9a2e524f7c49f097e272e85d8d468c7f160c31f4989836221a24b5c8e507b9238e1508bad1c451d7e4c7852b17651a260ad82d11d7a1252332d11b1f3d121e22284868c1f378c8f08305073233f22bbc70f0cca15da136c55307e60c141368d011bc5173626f88068b8f183c21b42b398ae0aca2e2d103223916d61888a2a8b27322c1f04565808e1e1a0aac1550ff5141e76f850707b5147e7b783e08a0b13843a6442d969e0c4c5b0442983b6146a1d3cad710ce1a1442f43a381c61f92185ccc9027d024611a809083df16042da41ab8a3e11720b0c07110fe25ac0d5807b02c23ac414688e282c321fc0d5896b09ce05842e881e682c321fc038896b0356139c2f781e70b9a0a3c8f083a707520e8c160816113fa016c1858bc306b105862f782c1035625ac43f807109ce079c2e384e30b9a47841d18731051a353c14782dd00f6058435981e915e23d5c25e8bf30ebe497449841e780f6078687583f2835725ac03885ef09ce078421481e709b606aa0f3c87f00e225ac0f0842d0bde10a42188993127a102c2c985d10b8a079c162805f185a380c2f782c509ce07b46c6899f0436245460a890683cf1384216893d084610a426d81e704ce0d642b287191d4e3a247518ddd0a0a07ba2c9c96b0b9607822b2c93d0e3211d20f3c57b04761e2c499808e83c3078403884db0d1107864b5860b0bde01c427381e103ce136c2b241e183c221fc038896b1326272c48c921b204626242c9867c931321fc03889891231272e1d38b229313139c0f685ef0582486c1e48f57204625f211fc4e1123107864c9887f00e2))) (q (q (ReplayFast.packedGroup 6 0x271c16887510e6208bc03c843104b225ac3058d630ace0e740878a6701862b4c01d82b88acf182c4e3801b0f4a358c0df92331afa13dc3418aeb2005078628683a1091a010c03d8ac1033a1cc40f0450d837a37f2285c15f07b2270c35d88e489f7056c8428d9e899b16042bb4427893e4822132c9f703e62442077c0ef099a03bc54a856900023e2c38f8eb50e421bec1324151952a283c0a8800101de17dc38f8eb50e421bec09f8265a286134c543415189aa03be45f826514fe03bc52d809b14963acc39086bd205628e40b0800902a224f4507426594fe03bc52d809b14963acc39086bd205628e453489a704ca22fa077ca7f161a142c51284fb150e33cc53f84e914ea2c342858a250136292c27d8a870e421ba46ed8a39152a109c36686bd0a1a29a4421830501de0f541cc90570296283c84589a681df026c5258a7f09d229d4586850b144a13ec3748ddb14722a54213813f061603ba286d03f21460e645e0813e8a17026c3228a4a89f72c342748a7514fe026c52585ef06aa068c14185f714721c8435e86cd16a229a417688be89d312ec78941518136292c53f85f70e421bec3748283147204fc27684eb03ba0c1445f84a9134d00ae000802a81370544534809b05a6283c32088be899b135409f409b81362a54266822b09d2135418544e989a6133204dc09b099b054453484cd13ee21fc757871f1d6a2a5438e849920fe283a266ca7f152a00248418c3e82a3054423f8a95099a29fc79384e9001219d2274ca9513ee01c44d38a0f1bfe08dc2be864d0bb24192266c151007222fc4d381e5163905460a888bf0747117418e83a282a322fc0a88a94847f0b4c11f415180023e2c39086fb0dd2176c09f815114fe09ac4d3415186520542258c0d302e6039a251c60710e1124e43882df08d30b4c832885a8857136c00085ef11b50ece56a856f05a6433c42d434d90b624f441b433d850a21320a6c5dd029a142a192cc2f042a3812161c57f050a0cf2100c37d242d068e4d381a303eb0a1447441a39352432c4d389ab221a47142c1813f02ef136c4d1415d89b604fa06ac04b03aa134c2b3404b89a6068c31b81a302ba035426c84d30dc6002c0bb863b24820abc025417781aa134c2a581a3005e3e8401c8a8902ee002c26a86e30c1605743d0810f127e0aec0fa87830e962fbc2c48b9f040206a45ec420184e20b843989211114d07d60d1810f1b39068e005815d09b2134c104834d17e505de7d08039005e2a5a0aecfa1007200bc48940d5805e3e8401c89a9005e3e8400584d909a617a401c84d512262eb40a2400b81aa002c1bf815d026a11e20aec0d500160dfc01782c3174a1e82005c00b09f5035600580d509f60dfc50687a081ab035426984d90ace082206acfd901aa002c7d0803909aa00bc2698f571512022404580bb0172168c66980c5129a0dfc67c83c081ab002c7d08039005e1b8c1bf84791efa1e8408280d101aa3f640bb88c0828710141fd838c80171e8427b800a818b36dc23482008017007400d803b09a600bc26a80c50d7e068c417810500aa01c4544847908ee3674005814301be45f401d86bf1b6e39542808e570e260574286400b8706007400d8ed7033a035c266800b0f8a16143cc84b6838b01c40fa41a38076031435f84d5003a134c0178fd91eae022c05d83dd07663f640388a891b6e0f044a681f3156503160e284d5018a007400d803b09a600bc23381a306a20e0c1a6810f0f8e0aec24c82d3035224b4163811d00aa04ec7e5809905ea16ec12d82710ba60c9418f8a12869b00bc160432585422eb419283bf1bbe185c70f4325975a0a844718e991a1e35ac75080a900ce061487041a3871a02ec5068f56805f17ec01787a108f2043c0d141f9827603a2051cc0b15523122017c02f08ee028c2fd87a10347041415f40a3805e13643e3402f869a0d44304847303f20754249802f096e18d40d183250fc60b3406f88aa805f17ec24982bd03f211cc1a6802f1fee128c3d4402f89620d542fd8493057a099c0fc847306a23ff43038609005e01be27b8396805f11fc08e8361096a13543d080c511a61c240a088291ac642cc3ab8495077610ac1e7802f122e31fc03787df186100be27487670bbe1f940518b7b17da2f5c0178c388147028c6358c810e7e317a3f2c83918c9177e2ef88c50fc920e65bd8bdb17a200bc60247e598062dec63045df8432177c6188bbf0fbf2f840178bd28bbf26f429881f313ed13a64628ac68927181c2fd81f909ee13541a88ffd0c12124c274884501d2010c2cd8ee51fc64032274c1f9069a07542398609064a479c3d084a396263aa445544939d1e07e2192c1a301ae00820fcc47306aa0d341a88ffd0c1213ec26c84d51f420dfc19281f9037e124c77284b70c6a01fc04989c70fbe081c15d89ad1071124e4b8802102c622aa0fcc4d50c12124c4b88021105207e40b187df1145124e77284b70c6a01fc04981a3138e45cc12b88a2864b0d341a88799020612dc0d1819d125e0082081c37d0bf611cc1bd837f0c2a0be42018493064a13642518021057e040c31a82bb0126315a251c4d909aa1e62249c49306fa17ec303847306f60dfc30a82f908060cd424c8ee30946038c79b84e9057e1f9415d8cf9035218d48f7925313ba3e6c31d88f911ea23dc40f88f28947) (ReplayFast.packedGroup 6 0x18fe2698776844b043c00e801b0fc211e44418355044918de02188aa8c5f3b2c00c461d8c3a14ac298888e8c3b223429e88908c2f310c6ea82151c2d177e424865704a517760768fd91dae1d122e2c0891f6109961328a8680fb094c03e436f8c3a485c1b745bb8eca172c2c345a39dd203a22a3c54711b1116622c897a8b2314e4544448b9b0236a4109848a8b1f244441a82608aef0a144ec45678ace15dc699821d1a6d15de109820f1a7d159e6968d2b042e34c22adc15b05a1153600084ec8a8f006c58c84348a6b0ab487a452d850a2ed2161c5310585143642284648a0b0a1423844a3875219bc8444493992600ca229cffd08ba0b542294041808205fa0afc23302be0a5c129407380e62862238c56915e111a615e888088a3136c28243ad87fe0eb21d9c89f1fe9062e0c58bc885bf054454942d5864e222a145c36108e100ae48482df14de0ecc09f802b14ea0a2c29e82d4885f00ac306428b8516242220dd1db02b90bb635e86cd05d90a2e20d802b14ea0a2c538853d09a629ba215c7111a05106e53c802b14ea267c1d9813f116e010c2668a6e80570a2c53884db027e0b7c537899f051629c453c860714ee176c0008f8b15ea00ac39081dd060a1ba437d841b146212a445b441b8776376c3f4870314850b7e14584d314e10a2e14582df14ee2424298860714e90b7e29a8908851713f41458a77085e1c8437d8a7905be04fc1d9ca07133e422c45b834d82ae023a16fc5890ade0b7c11390b7140d0a2e53c84fd0c0e29d41a68c6f140e0ecc09f91430df61c34173828a869b1cec30f860714ea13f41a6813f110e0a2a1a6ca79069a0ece4cf82d320ca281a1d3c0090bed0d36405890885ab28c41a682d5116d0d362c08a7885ab0b5448482850b6e195438642d59486376c18986e705aa1bdc5308a0709f629e219ec28d0d750c7e42b884a862b0bd420d42f3957e24c40608d010ece436a14dc5830a5a4432145d2030b6d072e16381ca848303e433e40f794d603dc52e41558b1e2a4a07bc577147501ce03c872a806703dc437803300e621c418f886902aa0cf2039c42b00e600cc07b886f10e6090442f8415076621a47fe885d09a621ac2f1863f0932127423a847710ca42b46064241806601cc07b886f10e63cdc7dc885d10d210641d94073909a00cc07b886f10e60904205828b10d218244338ad7083210542a6885d10be21ac2ab832300e50a2e120803301ee21bc7fe885d083210aa120c87310c603dc437824110d21824269886713de21aa120c03301ee21bc439824110d6420c8c1424181ee21bc426853d10e6218c2f2860915ae48540ae4033806621a418f88710c1200cc434886102aa217c18980f710de21cc43384152306168c43540338066217414d884d051621cc43380f710de216c142883709460902145c609051500ce019828a85370a2c07b886f05362174019c873005e00ca14dc54910990a2e07b886f10e20a2c2a3884c8517214c439887101ee21bc426828b027e0a148e2428b81ee21bc43985670925055607b886f0a1a21a40aa8873109a14f4145860910ce0d34432849d0a9a136c435428b90e603dc437813f10a6133441b402f8aba00ba0aac871063e143443440338c1200ca07bc873051603dc3038871063e21a430584d315ae0552145c46910d220dc303800681ef181c438831f10d2156c26a8871063e21a403882c701a900ce56b80330c0e21c418f886901ee0556435867909aa24942c840f790e20c7c2698868806700cc434886f0a1a0e9a019c86f15ae2184433917710ba21bc1d3886110c62b5c4338033109a1534435815d0a7a1604145885308a21cea019c3bb06c2110c2f287530e9e21a4269886b09aa160c8ef813f02aa0c54317873712c603dc35e871b05e6430414d80330d2d0e9e430886310ce217c1d384150db62c0435e8581205604fc26a88688947126424e907f10c911a618f84a28857182443343b389ce16ac22e830514b221ac1d9885d0a761c3c0ae43b388ba0c1452c886b06aa2d545d2859e863f17bc18f83b310e50c7e43985ef10a60c7c42d43b390e211a4435813f0002176c7c5802b0e421c7c37d8eb507661604437842b0aaa217418888610e0620da234c13f10e233cc390871f0df63ad4439858907650c7e4388469063e217c26d886b10e2033c182831308ba218218fc161037a002418f88651f16127438f84db10ce3ad4435860b18de21ba2d1c5bb0b4621ba2ddc84d10d214f414284db027e16042db870d0dd2376c275908310c1168e2d1885d094621a418785db09b600aa2d1c5550856128a19ec33d1ffa21722b3c56710e515de64a813e8acf160c269886a867b455c393861f10be104c2a2833d0b79143641b804310a512364248f4104a509b62ac87e684730bd403840db8b12036c3928d0283c304fc2c48a9682bf08e486d40798c1601e413688a081870ad48e382c680f301e40af849502c6030c0f0873104a6123426b8ae28a172c642e2448d818601e40af81e10e6210c6771825283c301e4285850d012e030c03d86070c460b2c169849903c2002446041e191aa2302061c079092a058c0af8233045e008447282fd22e101e61d0850d00f2271c398407980f20e94286848d01863be401040c384a608cc010407983c20ea428683a507421234303801b0f4a)) (q (ReplayFast.packedGroup 6 0x1e9a0c0c0f5022f1f5c3ea809d0f7503d603387f10fe61fbc14c87ed02b61f3a067ccf9079e0bec1c6409d80ce01840329097078d01ae28a9240805b08dc832908b030215ea00ac015005a0584273807108ba2364047402d82c200b452180150d3201c406780f509b62c6a016c015005a01ac4c1828280d700b400a816100e201ac58489bf09b60632035c68f005900c64ff89970efe28ba016c161145600c429f802c80630054038803109b62c2a016c1f7061e10442fb80cf03921c84393872908ce1ba435786a70dc20c1c27883c507960ddc92683eb013a00b4035904f069103d629f81b2802b005408b89eb022e21fc038826101ea09c4015887f1e2e27b433481b10065045e015887f00e2098407a8271002a045c15b8f17046e0b440a58eb30e3e3ad457985ec856f045c759871f1d6a2bcc43f807104c203d413882b50296416c4eb42b585a208f40d5411781ea098400a811710fe1c0c4e689d12402149c16b89c91045045e43f80f5002a01c43bf85e10bea1c7c528901f14bd03d600a8a0313ca21fc13080150bde3c5c162885b022e03d2130c01502c209842a082b5128621fc0b0899700e20adc11b877f05a228bc906802a85cb136c59842b782c2150449342b58a82149c15a82b70c4224a215bc92b056b0adc18982e500e221fc3bf862106260ad448d8f3316cd0b963ac88ec856f0ad44a84261802a07260b0807110fe00ac13081c913fe28b43bf8a2f0553416c143c14b211507268d985f30e3e3ad41418a3f13d22bcc5274015856e0b94038803109b60052018c0cf0626293c5218cf30e3e3ad4038887f13d20b5c3ed899914821dfc500401585ca0adc00a8313148d00560b084e7002a0a1c4684015802a2adc1418541124500563d38ef7148e0a0c00a85411e4e37fc390871f0dd21af4343845b08aa00c42eb8449088e3bfc1548fdf03921862172c87f03aa11745ad8305019e268a15bc16110fe0adc0ea8996856f00ac1b08161056a28f443f8161056e01c40c68b31155a149c16b8823093a2cb43bf8ada831b0584038887f1e4e1c8438f87290d9a3ad437082e515621efc3e082f1155e12746978755182a429461d8dc50b1a063462942f18efe2a6a172cf270e3e3ad443f816100e20b5c3ed8a2f0efe27fa15bc9c5135e0b5c3998499093a270483f89b4856b136c0384271875e056c42c82d084c326641418996844b0be419641d588ba3c5c22f801d1dea0be4071807d00421f8c0ed85532212134c22941cb80e228420e2c0c10b8d050632f8aa080fb007403e8b55028105567d6825882830554305814100fa007416281c50396117c071808e839700740af415588ba05540a0807d003a0c640e581d508be06ac0718a110466030c31184b1067907560a088c1039700740b4c87f00e2138c0d541558282117418c8327060a3cdc00e815f08be038c010802b02aa05a4540415585be05a45448a3b082a43dc271815482d3138c038415f90fe23020a0c45d00fa007422f8ef502070df415f85fa81ff0b5c8c9407d88ba117c413807d01fe3b2c78b88aa81ff0c6407f40c397f6008203ecf171e6e007403e8b530282040c17880c28207050422f83191e2e3cdc08187e082830c9c771407d80fa0754428407d803a3cdc78b835100fa030c4288f371e2e040e119851a81873d0c172807f0ea2094203ecf3706fe33e418c801d033606a40d2848f028220fc16e401d803a07540af81e8803b040c03e8f1702d201f40858f3708ba007422f407d80fa072c22e831908be038c01081d90206486403e81cb08ba0c6422f80e30042040c08881db0186226c168817304ad072e22f80e708b901f622f81cb044a098403e815f03b230cc27242618396040c90c42258396121200ec47908ee0be44dc859f0fb200720e5c15f021e117417e832d0042076c2a980e682d31fa446041038206057e22e84d305a9040e081810b057a0ae40ec88068207181c0b4845f1dc6117407382fd0f0e076c2a9832d03b2182412982570bf202cc80a86a115560e540af810300562f6447e416988ba0bf422f80e701c600840ea81db03b20ad41298257057209c425881112011039e00e80e680fb117c04780e308ba007600e810f02d218247e3807d021e006c0e58fe682d3007400d807d02d2401c0764169844a00740878479066a3f1c23b849900fa03b419183270fd212840b486070192202440f8840844b0074087847906fa0dfc1bd847700fa034c0768327021e006c6ce8fc7037e3c2c11281a9048a072c01b8607200224447e982610af20b447cd4225837e043c7e3801b08f20aec15b8791058e276c891860704c2094c4d341698c7a211a00ec16900fa03b4112801d0eee134c196422580360ca40f4416980fa007431f832f00ba043c23c8169044a143c28e863515ca3e9a31ac2c70c12181c31a8645824600ca31ac635122223fc29d88988c6b00dc250853d0191089628e86be80fb007400d87e10c8a01f427b801b03d201f6087847906fa47641bd847700363f1c112801d0fc2034c0258fcf00fa012c06186351752366a112c01b003a1f84069810f03ba089415e84790c9619147e3837b06fa012c7e78655018618d40d18f0b211622aa31ac10f08f2100c30586350fee3c2a32ac1dd003601f610389db2246022413785d300fa09640d14645886a) (ReplayFast.packedGroup 6 0x50c0ce81c90c1612bc0e387310382174c269925682870674305816b0966071c0e0406d8a42101c3b7404b8072182c02584b300f201b41d6810f892a058c3d0406d8c16457c33740618c16100c3b7404b80720724303806100161a04769804b00da0954160840308e6134c7e281a70ba501b60e484d30072181c005804b00e20b0402d8a8924ae0312030c6070072012c160806d0f41012e1b291c709a624b416c810b039216a46ce804b01f2053c2e940398072018426b814315c6043c23b4193832606320a1c03900c2072402584d30eee1e82030c4d900c2134c104406189a6181c0fe404f80ba06fc249403989ae00e402784d3059608bc62b80610c0e2302030c0710f5e1a32027c03911c20b3201cc0610bb23234303848f009e00e400388c10012072430582a51d4500e620283fb091e176426981c90c16161401c8a89083a394c7438ea3055648ea01cc03909ee050a027cc8d091e181c03085d9012a134c0e4804f06b60fdc2c287a10ba607843138157118207dc1d341e189a600e45448a6b152e04fc51d81e10fea2972027c48f0c0e022c20485d1084a108c00383170392182c27b805b009d01862698c8d039213643058d7b23d2181c247820d0e62174c03082d905ea19ac07c80b50176096427b804f8eca013a030c07100c108366bd808705b608e4030c20d00c107f616080711b6e07ac54441c989ea07220f5c9f903e6244a0e7c0790e3232320e4c54f0ab2072402181eb09aa01c426c85e9058236dc0e7889c83ef1c7c75a87210df622ec4619143117907ae27981eb0392135426b807303ee01e42a784d90bd2010c34682f508460f520fbc28f1b1107ae31b81c8839f2a240f988c88393156401c826d1181071e48f8342838b08b40fe41b38e76187c905414d8b9e239a066c5f91891028e2c18525053e0e9c0a68dc505362014115872701e21bd430f8671019a44041f180ad0365027604e80a28347182c0d141b78c6e264a041c9070a0a04fc8328a04808b011404141b3808a1df20c6c0451ec106064f1828511f105f663d8d3c82b346e491141178c8e177a07ecda101eb0c3c2da40f38c5e1e52067c5fb0c0e158a04ec09d042a08846ee409d8dae3872029c36100a50266314908a81230c4c85391c28103010c4c0855280cf457489540658a6207aa031c2ed0c1e1b6c8354061883a373c544404fa47a12cc7518e93000218c2022c045009e1c841d380610ed6013c3908eaf008901860278721008a3abc027872100c61f32027c04f00ce011426d82a70f4d013e3c0878d009e1c7c75a8067008a0184015876103aa1dfc3cd82a90f3d018603380450bde182c16f87bb121e0192027c0610d9a1e4c0278067037a1e32030c06100ce13543d140618d5e018436687d1009e019c3c2877f0ec5019e09f80450002372c82f4063808a176c02285f3161e0634000406180ce018484f404f80c6019c027406598de0632027c79720ae1e7a022c7610f6e18243c0878d0102013c04880990c0e0114031806100ca021c04a815318b22b040be8237036e0ee474082fb1e6e0a7204cc04f01020244303804500c60184032809918b22b040be823700c6018462d8ccb027248da04cc04f00c2019404c82c918d1026676580910086026411d81e90aa502660ab804f0102024435981570842181c02283cd07ea07147588cca808b010c033806100ca24dc1ec8c6701fa0c140228233045e054c07980030d0a31f46488ec9191e17f4418882d0fd6209482f853b21550246048804f01fa181c033806100ca319c1648157045e08cc11b879500c2019c2cf83010f4e0a84823820718c50246040804f1c163e1c5fe4081809e1e340ad877f0102056c07e806300ca018462c8233045e026484d815b01fa05ec031806500c23164119822f0b36027474091b7012102763c583ab1dc102660ad817b2136010c1d083a50f1602040489233033a1bc404c8f2f22ce0cbc78580d11f8d024684d89bb01d102060ea817b09220674040404f8c0e03d403d804f0122033c04e8a0700ce01840d986ad03ed033e03180671042205c3f981c920c207543568cbf0ff9027607a804f012201ec015908b00ce02743f682990fdd02460318067103a20c440987d720f61b4437c908b038d013e07a807b030209840ac87f101222894208804f05a60b343eb409181ea060413081590fae03d40c0807b04c2056441880670efe41fc2cd882b0932030c4b187a7092a155c067404f84c201d4031806700ca347c68a8d1d049a092c13b804f20fe0ffc5ea404f822e013c048415980f6056403d81cf082a1f3a0e7c06300ce019468f8d150496073c68b8d250b5e34642fc8d2284c30f3c24a418181ea01ec50381598efe1d5a07ac60701ea056c5038159011e056c03d818081eb181c03d806700c203d450381b30d5a1f5c0fbc3c70f9d06ce3e986cb00c6019c83d87ba81eb055c04780f4813b018c0338061078e02743568875102103d6303806300ce019407a881b103a208440785710b021c0487986d31006415c0ea8a4281eb01ec031806700c203d40d981d503ee20c440b87fd078e418c82b41f783ee204404e881283ef018c033907b0da21ac437c9061038d06ce0e481b30f610726031806700c220c440b880d078e418c7cf41b380ce01841e3809d0d5a1b2c333418d89b6)))) (q (q (q (ReplayFast.packedGroup 6 0x80e18e878683df08dc130416182c2080c16281a303de00ac46182a505a6419445542c58c16080c30d81ee840705841d387210dd200240d182c50c16080a162c1a303de01ec0b083a70e4217bc01582c5054a183416987dd20ca0e8c50082ed00021bfc25142c5834607bc0b083a70e421ee400082ed0746293a0f7c161074e1c84374854d03ba1bec09f81a3001213ac18284a903de054423088c283df07bc0b083a70e421ba42a681dd0df604fc0d1800909d60c1425482c500f222aa162c02b074e000445581cf11862d0445883db15ce0f520f7c161074e1c84374854d03ba1bec09f81a3001213ac18284a90e4e17bc0f7860b05bd07be30f81ef11850a961d3871f1d6a00247968ce905490ade2478000856b1244000423f8aee23c20d1c23f09ce17bc0d1423f847e26ac4508999132600544cf85b900120e9c1418b410553000449e8996847f139c11f88a113263224154893d128108fe45089931e6e08fc00084ab02b60ad2154c001047f26ac11f82a91f1608fc33a82a98a72182c4d3423f9142264c00a899f0032002411f8ce8854f0adc15382a8856f0f9c29c880085530a7c2f782c105ba112c50942a7853e17bc2b08070854b235c000429da0fe000214dd18900010a660e7826c84c3436c49d422f8c0e10da0ddc13b00b9059e2c3838f01f9057e113855a81eb1bec374874109d5026e28383f722fd00c604d80fd0bde059c0188161066603d4188815e81eb059c4f485ef01fa026c01881bb02ce058419982c5002a0b5c07a8a2b1c4a0b742ec921b0c1603bc21d84131c6d00c60b38071013621fc07e803101be023a0ddc09b02c2059c07e81bb0d1e2aea0ddc0fd0a7e178451e8379149d00c600a887f037614fc0388261219a05fc03482990bc217cc39086bd053608bc8fe803085370054305853f0bc217cc39086af01ea28ac31c8a4a85331a3c4f44261932217840b08997133208be29f837882cf21fc78b809b02c208bc4cb822f01fa026c29f81671f161c7c362816110fe01c40ea89e7006628b434f8030845f03f404d853f02ce3e2c39086e91955059e04d816102ce01c450982711355059e04d887f02c22504509415f858a38e204dc9a1117227c40af807101fa08bc2a28a090efe026c26d839e81370b5c0ea873302ce182c04d422f82be07548d98071045e0b5c541422f8be61c7c75a8a0914aa1dfc5418001094a3c7a0afc0fd0bde01c4522815f134228243bf822f00021c8417686bd0e5a28ca117cf271b71020e46e87a48023004407e40018002181c1178a63193629a4041890714da0a142bf8065140908be00086c1120e29b445a853d04c2482c386870b0dd23ad4502829900561fec528822f033a2672117ca6d116a04fc00c84cd09d607541178a2e85331824000426194da160409f858304c109c611b82cb0c46176413f864c84d7160409f422f862629020d9c1b31a05036e29580da829b14bc07e400194da0004535822f04e201c2000ca6b045e0534000422f940a000411780830ad2001c135426d80f60cf44e18a17227e05540a982db22e509ae53583a70e3e3ad439086fb0106450c5328a63010629ac1d387210df61ba400485db116a1c0c1358a411bb628ba117c0830ad2000445a9211136d020e4ce8a05027e067445a400f89aa001a000c00f027e29b45348a6b001e01c41d3871f1d6a176c85a82d314d6020c536800f13aa29ac4e98001045e4712007c4d514d2298c14c8a6b04da14e42ea85f314da1c7c75a8285123a003c26d8966853329ac536829b04c109b6136827189aa298a136ca6914da29ac051826189b62992126c41301f908e61ca839703be0d2c198422f91de2752116c4cd191108a609d80ec841b02ec1fd91388327031c0c941f78a4a16420f0c0bd0381019e033875481fb03f43048a1d03c228a2031c49d00c507860fb84db115a03f4303813f041a286c4ca8229143e28948b48a1503c21332106c20d0453134c0fb420d943e23fc07e8a29005622b43038a250a7a27f40ad82d1044e26543bf813f099a1e3c50a41fd883614f439d8a8d02b907de5108a2911fe07f451281f7132907f630380fc83ef160c405828505a627f48328065027d078629e88fe83973d7411440fd932a22b407e819d13f9069e00484ec833b0d3484540fd945222b4513819d00e20e9c39086fb0dd2000409f84eb09da0c140ee89fd1076289c4fe819d00e20e9c38f8eb50e421bec09f914314421ba400084eb0a0603f20cec13f115a27f45148a27033a069c50f8007144a010c0008f8b0e4e187c8de815982b200aa0d3c8a513650676513813f0c16289447f85051451053e2c0814e810308dc040414f8dfa1ce4868404b89aa012a0a6c60b0029050e504800914020a0c4ff410f9d2a3a8c2418d2681ab410461d406d87da295c030c14d0abd012e00381ca807322ac003c039138e182c00383f9096e01e4565810e8017269401940078392136401c804b09a63f6c4e3800b0eba100c2038607058e018406280071512035403840618072101c20181c909b2134c7ed800b09320b1c0628a89000225a2025c00b0c16072401c814300c201b43b784070c0e0b1c06283b71511002e01c800b0096050e26c84d31fb5002e0058ec5038e1c22005c1c90286181c0ce860b029e3b9425b81c10806001c0058394829f) (ReplayFast.packedGroup 6 0x8dc09f8007001208cc1648277044e182c16981e904b201d403c80b105b60bd407c85d30afa1ae42cc856f09220c2437e86f9085e0004375873b18760bb417884ea816312341608cd3029d012e11b8007046607a40a8855522460c2411b82c904ee182c02582db058207ac6db404b8a46001c004813f01f2097c2df824109321244646840906a20a9a007c19b001e439c305819b001e0a3414781c7050206b416981e1033a0584015813f00f20bbc0f181a30d1609b436686fb04d61a248e68000801f071c02582c70096003c12a82c921c60542007c0b105b2182c02582ad02a2003c004819b00ea1c1c0ce817100f6070c09f8079027a031406b8d9d013e148c2df82410932124415340d7801203f4199828b02ce148c201849103461b2400040c581f20fdc07e83330b7502c6160804a801f003c30581c90096066c05880bf0386070409c813313ba1e840b880d68097012c0e340b19f4a174a025c04b02a1027e08382388097027c13b82d9067a094c0258202813f0314305819b013e070c0588eb1001e01e40e7826b026e02847724137991a2ad41e0409f833a182c062819b0372003c3c585d9039e04dc169813f00f2078c15186950002027c17082a71c960e6c152827104561bcc0b442e186a2426204fc00901fa027c1998e371c6a309471d837509020e6c37782708547002424c86b90806174c291824107be03f2120c241061218cc0b041e38f960f4209bc0c50c1604dc0e7c081039e478209bc19b0c1602dc1fe878b0bb2003c09b80c508be078c15182e10aaa0c242df850902e24024891800c85c30a8c1c685d3066215f435c85950b323fd462b909920fe334c18342a3870a213a0f1c09f066638e2062c60b033602fc0e080c503c604c415180f911ca2bfc3de8ff10d2a11ec18042a3801e0a8a0f1c19b0c1602fc0e080c5001e078c151c277067a094c101c1712059078e0cd860b017e0704062800f054603e447287bd03c601e411b857a83c702fc7f880fd0666078a062c0c503360b8413d85cb17ba053a062c19b0c1602fc0e082a305c241dc44a827b227e094c3978ed907ae0e0c062830883ab01e40a840f7803e142a03cc1d501ee01ec0e380790966323449b89c302aa080a07bc1c70622075490082a7000204fc07b816104d61b4436985e507361be439e85730c050c460ea82828013002454041eb801207aa07bc00901ed0c260048a88860f00244af430180121372178c0090ebd0bb6004842c85cb002446542c58012368a04fc009013d0a9e004841c854b002443b429980124882143c0090f650a0e0048a5c84e3002459b426b801228ea115c0091689071e0048a10834f00244fc41a3801229320b4c009169d05860048a9682bf00244d44151801223020a7c009122500e60048a9704d60b7a00ac2c91d55002600a84d50012282400a84d5007103d642483c9059500e600a8039033a03d2051c49d148501c63408ed31f5d00e600488b909aa0052018c2851361005603885ef002a00c401c85b9000e010c50989ff005604fc23e8a01126a071c000403980e2005401880390b7101c67898015829e005405180310086230a00ac03109a6005403880a30c160e9c39086fb15222a5454591b51186057c509401580e200c400080a30c1600542f783a70e421bec269815105be04fc8ea8a8a82a32d2c5a68b49050a13420a7c0a31355046628f80fc8147182c08c8014806300c405141438c9e0002018c00915060054018811982a2141409f40318c1600c207ac009134100c60388119006203d40a183a70e3e3ad40b0814f000219040ad82d3211e2e220b0c0091505053e3918009093a43a47a59059029e075459e839b16e9053e5ab839b165d050e14c80708233002419d40f5801229ba051c009117100c60048a08802b23a401888fd002a001c27480a281df422400040a38012242c484860b1222135405183a70e3e3ad448a813f0bb642d41738470814701c4018c4d5002b242c004c01509ce00240b4803080130e9c39086e90012190c00a403589be06aa00ac035002a182c4a480a302c228f4077803500e221fc0d18f8b0e421b3407a877f005a00041cc828720ad03d6051803502c22a6c01a80150c16139c15340ef814600d400a80710c1605845568b351672405c2c182e4814700d443f81a300e20584051877f04e1028e01a80150c16139c05182a71539028e01a80150c16165c5074035801200d414180a3006a03bc07a816113fd03d60d183a70e421b34374800902c2419411b908b05a6052c115857d0af60e6482b80010efe44ec3f440ef8146068c0b08ae121160d3446740a382c2050c1d3803501461c8c4ff813f01de28f42ed814e81df03bc4ff40a3874e1c8437480091bb500d601a816102862cd456d8b3901462cc42ed83a70e46053c26d8b32806b050c52588b114020a9401a8001027e0e9c39086fb09f6293a01ac8b114020a941d387210df61b343748009034e03d43fc8b5f09d60e6c89580350612089c08c82d1089e445207ac3a70e4e187c390800901ea04fa0d3c3a70e421ba40d342a5833a068a0a1c009074e1c84374913b0285098680a8fd904b1050e30581a302c21fa41d3872309ce050c0ce8261005604fc15282c523d60002162c3a70e421bec34442a58e421bec5158b410d120002130c009092d)) (q (ReplayFast.packedGroup 6 0x3b465341bd854213847a741b9893635920d4c0071ffa08ba0d3c13b04c1068e0dd804a832b00047dc864908b906460b287ca82c330ac71c81611c8105960498f288207028c181800081ff06a404140ef89321274077404f863a155c30485f908be03fc0108b190f0e034402740ff8036168207bc5752021026e04d843681cf06fc2c740cf8142024422c40a38146000200ec01d000d01f601580ff1151007622f801d019e3bd4303807d01ce0afc2fd850f0ac5033e06780e10b3d033e78b807d01ce040c07b874d2032033a081c07d01ce446203ec07d083e007477a810308b9039e26984531e2e3ee422e845f0642038420f80e38852008200ec01d02c6117c003845d02ca039c071808f0b71059621c91d906fa17320b1c609000d028e8db82b480e70e6c03980a312c5057e0af8d551ac204dc5f3415f82be056c0b18bec82bf2f8c0a78d5a80cf001c30480670c0e069a033c0670cb2057a033c06702be001c1bd85230bf6181c3048f370a661eac22f84c902ca022c1fd852109be167c7e6820505560c6c14b8259132505960af800700ce181c3048f3708be444c3d584db1dd609642dc406783220fe4003815f0c12181c466864901063f4c22f806702c906460af819105f20d1422f84df0c95064600386090322181c3084191832a06440af85470b410646003860902da06420cac00708ea3b1c30381950c920ad40d181b9026e354c2418d1083732f3c2418be4832b001c304816d119a06545de80d308bd068e5f581371ab10656003860902da23343248b69056d019e03385a08323128404880c882db181c0034169893600aa030c06102d2069c5d4415f80c2001e003815e80c3181c0c88169034e01840a6891101ae2e8a030c169034e05b414f8191096a148c1c38f370d5214cc51182e3032a2e8c5d582d7041601820cac29f0d5214cc171829f12223404105852b13160b5c5d8416d82d2068c303819502da069e19383c2832b12d40c8852323b23b0c0ca8607034605a40a689111e6e0c9c295861d0d52466c5cc81b116d23adc6b241a38322068c3038acc8347148c0c891d91d8617ec303891115f61d0c179809c832b148c2fd801d08f2181c14982af12220b54771863a832306440d183270329068e2d58169014210dc1948c10830f036422f416982d20c9c0c38191032b29ec298890a832314f4292890c830f10cc53f89110a562a1a0b6c16d0a6214ac564416d9222149449041698c1205a20a6c14d01f224420b4c309029a03e4305891080a30d8402840fd86c603f20b1c36901f905861b380fc82b70dac07e415186e203f20a7c37501f904de1b680fc809b013407e40f98a6e03f206bc54301f903161b980fc8163106407e40ab867e03f2050c54901f9024629d80fc810711fc25b407788fe05b2000c4950001019e0b18000808b056c000403987160832004c1330a69001e00482df038e001c05081c68013071c033826b008a00042d580ab0012020c05081a3027e00e486585f080cf05842d580ab0012071c0508067027d0116022826b00ee06f40e34077838e04fc048804504d605842d580ab00120544116853b01fa01dc14185e5018901de03b860c8123011413581610156002418481f7012204fc266815081230ea40de82e5126e14a48f0404588fe0eec0228091038d01160e381610612160c055800903ee09ac14380830142068c162813f030e460c237859323c610542068417032a098c022408384d605842d580ab0012028409f80390e8e03f403e82830fea000404880830611024613580d72106058405580090b5602c43a380fd00fa0a0c2f280a1027e432c04840d782c202ac004826b0346028409f85ab01621d1c07e80d700ee00ac20a8341029d035e14185e502a2031627d86f90e76193c85a40b189b600e2055c0b105be134c05540b1838e135400340ab8612071c0b084d5027e053c2c185ab05320192039c39b23e636c4663406782a2432c116400782a2001c165800700e647bc000860b03aa068c317802b02c2089c11d8067034e0b5c7c4814b22e5019e003807323de000430581d5034600ac09f8161059a09b40a5806704d501ce1818072814306740a840998932127414e409189d6451c37383991d6a424c247408381220b4c292845d060a0c64275846f0dce126437b848f07324504041813e8123420c2c9408192c20b5c48d407987e201e427f8aee80f337342808e8880d30e340c880fc80970dbc07e400f9fa20462003c007001e182c0ea400f8132003c0258069033a3aec26a82db21b901a6003804b0bb2486c034807f0efe00b47b183b080d3003c055404b81020542003c151001e001c4ae808e800f003c03c825304ae01a4146804b027e001c00480a10002188c16d90090296068c135839b012102862ad815080f3012c30582d300f213540b084db061200240ee82c5005613bc0a886e70efe3ad461d800080f3001c0a8807902b640b203cc04b03ba04fc0038009000201e40a581a304d6111432e4079801e0b42025c00f0c16054489f85d1039d003e025824b0592003c062404b82a2012c00080790141012e11b8079000e012c07e8233001204fc11381e904b201a4058826a80f30b240078078814308dc05040c582f60542058c39b22560c3c843404b8592003c025807995820542025c1510096) (ReplayFast.packedGroup 6 0x2b042368476813f168c30e82131b2d00d655f81df006a001c55f81df0c12027c0d78aab0979009e01380fb0106333407080070c12393c15e8049072a181c4988abf05262aac09380e301d2034406982bb02f61ed47cd40e3803a1f648f440e19c9e0afc0038027010601246668397072a0be4303829300a63cdc07280e101c5009e0138e1481f7009c70a8083009211342a540f19f26134c0808390804f009c07d821500a7002448a402781f6333408980ff1c9e04746ca8f67042a0294013805301e1044e7fe8ee281ff085401980e5112503ee07f8ffd01f6048407f82810106044a093c0071c9e0af441a81bf1ab9044e003801d009233347278397072a0c6408982bd0c0e182448881270a321f6407341279e9e0efa089cccd0632393c79b82bf01c2039407188e881ff0a0407f81130242374c0eb825311d1044e07f81130243086c6ca4113800e33340898e4f024e155c0908dd2824f044c6e98007199a393c0938121848a082415e82fd024203b2093c049089904863ca88fc82270124041839682030d7c04b820681ff03fc0038ccd0202393c14080491f2608ac6eb83b30226181c01789110b5e3764090876d0ee20e52090c1e511d1044e0f481ed1dd20cc40e9913f01d504060038e4f044203fc7c985f91bad03fe0248397000e157407dcfcd1ba5037627c8d8e8153001c17c8ed10116409c35b8551003a0cba004c0091cca001c112807d0c0e001c72782bd006612ec0d88d5d15560b9c70a407d80fa02a406e80fb0dbe187c00382d7080203fc30389f7050a02842de40ff800e181c0178fc713ee27c44f98583241503ee06e822500fa1a8c25f40dda40e0894054820d05ae27ac24f8443097e1b6c36e86bd0d8e11545bf8335000e0c1472785f900d1035648c862e815300247324083800e17e4727407d8012393c03e8133170e08b203ec07d0012032c1128e4f1cca08347ea84bb01063994917829b1c9e00cc09a8e9b0d9e2be4239830502cd020e24c849d053648bc8c9407d8012089403e88a90bce0b5c39a407d893212ec7278bcd00f9002672780a9055a069419b90e704f600240418113026a2c1444940839c9e0ab490d82dd0bb206943a882d08013393c05482ad2436002419b827b0bb2069487382dd05a6032c1128625026a03540bc84bb0296011424e8f890106185c47d40d59c9e02a415682dd034a189409a833704f6439c58289028153032c11280dd0152040406a80451401035600382250976032c06e80a902020b4c72780ff057a00cc0c18a3f036203ec06a808b246e291c0a08fc700bd03fe0a582d309760b742ec804501fe42f423b8a3e8203001c0d0801502960b4c25d8e4f0306040408e82bd05ba1764171804504b609ec24e80ff1f12333c6838dd51be636640e681cb0ca1040625d8033020248dc66280fb008904060198d5d044e3412054c0dd05a6032c11284bb030602a40df8aed1ab902a600381a10976393c08e82bd24360b8c8738df904b609fc4598e151a0a35746668e9f020202a40c280c708a206342c5813e8203001c0d08e4f057a439c00a802f0862228206ec2d3044a03740808183000e12ec72782bd243637e416e85d9023a34843a48ce11a0e2bdc168410181ba0b4c11284bb037e060c12084bb053e2bb4689810119bd0376065822509760374019812101f648c415a40fb8976127407f80fa824348dc81a814081f7333c683811f0242357c2f58c4281bb032c7278007057a0b7443690b28197001c0938e4f025200cc15e82dd027219ec16980d9044a060c11c8d051aba06140658d2101a6011407540cb81f6032c06e4129844a049c16984bb030603640948a3f1492092c0fb4129844a03640c581c7120606c40268128838f089409382d301b2292412582b5093212fc0e387348317001c7278127023a0afc14f822505a6060c33d80d90c0e3f1c6828a851492092c69082f7031508be00386071496240c0178285148a14f44cc8a0120ca0b342de813f029601143858581195d049e117811d01b2089425d8127149206c450082cd02de3572093c22f048e092c08e829f01b2089425d8e651a4209340d69237098e1b7432d81270196062c330865322c2119c24f92331d3509360d88d5c849704743614247845e0474120c2bf1c9d08e652489e9041a1a72117c00701b208947278033057a04e41178e65041a29246ae84bb05ae0bac70a88a9008a0b3c0bd823b04963ea2079c91901e508ce7c48044845f001c72782bd045b48bc732422b8bf2001a10fc0bd2075084e727820f1bae087c10e8c0904234054245420f9c9e084c108820f188a405470c4227823e3332112c1630055083616b89e8840712b408b41f7856a00041ff839c80e301c40f641e194f210dc00e81f715f207820fbc1eb003a3a6c8d781e083d702c455c40f9814203e45d841e183c2230a0f1c01d20520bfc15b41e188be26ac00381e3167611740b186071e2e00740ed856503561de40f4805d044a10dc00081e10096011426d824683b7007477181da83c7001c22e81630c0e3c5c00e81e3163a13e40edc1db03c1078e003845d02c6181c78b801d1dc607840ed8565035644220f0c93b04ae059425882b4829b053454380a1121907568c28436839f02c412689448393011416641c788ae1b6a0e1c28515a105be0b781be8383))) (q (q (ReplayFast.packedGroup 6 0xe4724857b0ad62eda01ec01f1ca605ac0b2829701f6395c0188ad9122200e401e830a810338048918db7005a2a944bf81d31caa03840f4403d89aa15ec8918819154900e60b583ff03220c32018c16b02ca0a5c57f86f11111007e00f8a570056127c545402d80b6278200fc01f005a06f4720402d822a395400f806b1b6e0a842b487ff1c020fbc06a802d13c22a940f980390062393c26a81e9015a08d46f580bb247e00f2016c0d5022a395400f87ff1c0201ac6db82a1011e244408d8119015602040168dad1c59046624f802a81ab045472a801f0ffe38040358db7011e035448881190237273c24f91d282330a7c6db82a10ad217246f5823711f90356150806b0ffe3e1c552408f854201ac2b687ff122a27840f98f57038618b404740ab85ba1314716406b83b201aa00fc499003e390400680ab22924972055ce57022a395401484d501c202ac06a8b828053448c4d58203223e03da00fce57022a395424c82ff040204641ae835f0052038400f8ff5048a080c92e89aa823338e47248abf07ee2b6472783d5077a2d0c59f849f169900a61008e3905fe39241ae835f01c20e041c28ff51c9e30ac92580290b06245208ac52300dd03f61fb90ad03a903ee0b290b081f338e40a88c2a81cb056c61540d58afe2e02067cc2b02a2056c71c8fdd1c810316095881480db0b7403640bb9e060b72057d22f1425027e02d816680f305b402780b900f2027c05d80af02aa007c045805d018a1f0c7988356818b058c05c808b010e10e425c8e010302273c729849f047d02ee078805c80f301e400f809f0116143c1ac4079818a013c05d80792436033a03cc01b003e01e43d0832e818b0314169816301a23b2c45040d1803e0352067ce5f1cca03f472e40c5809e02bc05c80c4813f006c2cf804f003e01e405d808b06b21f240344079809e117c03c8c510276027c037407988be039402e804e80db01b44de84c500f2373a04fc09f0181013e0b6809f009e030626c8562809f006c3d0804e80a70274449404f813e007c08c804f00a6022c043801b20de3fa400e804b02c6030405a8067079a12e415b8155019e03ec08a8644819f021c044801b2166188c5de823d0485013e0b6809f009e022c04485a7019e012c06089df003e0d64043801b01a203ec08d820b02c612e4036891710662b7a068c09f009e033c025801f0232014c043801b022a136483780610246216a067c01f009e027c08c801d019e41ba027c08b003e027c1ac80d102da158c02780cf02cd03460b180d1013e05b47dc856281a305b400f808b013e0d6400d843702ce1e847f440cf836e4492027c04f02c605b40db84368197051c24940c582aa264a05ec1eb14f102de4888613039e32147068dc703f63642029c01f0116014c1ac809f8036167a029c053017e02dc00d809f003a167c025409f8f92059a029c0bf016e02f4045808909be014c0b685a702ce41bc0b684f90456393c41e86b51221014e0278fb902c605b400e80bf016e059c045923303c2020c02982b709aa45b2041ce9b188e056c743405382d21274529404f89be05b42b14027836206e200ac163002a3334727822b004e013c09780530b52134c0d14053804e00540b68e4f04563a7406b80a114fd013e727822b02da06ec027801d03463a7405080d709a6014c447404f9c9e08ac0b681bb00a63a7405080d7009e134c4474053809a3102027c0cb01f1009e727822b199a00540dd8027009e3a046208e9d026e03147418e7701d20cbc19580d109a616a451b404f9c9e08ac00e81a31d3a00740b689110122134c06782930b623852013c16d12220054727822b199a014c00e80e50346009c04884d31131009e727822b1d3900560138c41002a333404f8e4e802b020c666804f1dae058c00a8e4f027600cc7f1801d08ba0dfc0b58d5d1d063a6c23580eb83622562041cccd009e00740968d04802b009c00a8c408093100c01ac01d1fc2117200acccd004e0124727813b202a3f6487581291c9e333409d82bf006a007409682bb1fc63f6476b8163202a020c00a89de8107058c2868aed0712159a00ac1ab02f6138c00a8251003100d66668e4f013e04a401380351c9e08ac0414035825233340138e4f04563024024820f17ea3ba42d181ed01d6047401a41299c9e33340278fe30112009c024812918ad05065628852825333340b18e4f1f9a069c26d85b8809f009c6204007809e001a093d213000d03360668006805f00bc003412188d2001a089d135000d0406756800681ff2ebc00340fba3b2001a078c2bd000d038e2ab800681c31574003406f8bf6001a024c0070aba3ff4017804900de074401d83b301e101be003860700de31145fa821d183609bc149887d09b2134c547406f9c9e3f8c044813b23ea3502024c0070aba393c02482131ae6365c5fa8217042101260038ffd0aba181c7278049052621e40fc80828093001c0248e4f1ffa15740378083013f04ec2ee4083988a302410b8c1a80df393c80a80e08093001c7278ffd0aba08a40374027999a012404180fb004e027c0378ee281c3093c071811d1dc6001c3038ffd01c1038e127816d006a3ff40f280e101be1db41cb40e1800e18245558744813f084c6b982191b2d00d6003816d1c9e0e5c1ca82f90c1200d400e83550662478404f812f0272) (ReplayFast.packedGroup 6 0x5b48b58002809f00f40b1816d009e33442e283fb07ee45ac290404f82da001c1498b0700aa013c0b189a70162474a027c29300aa3a74620822111d100f6003816302da03c414981bf0016013c5518055063e00f44744055983a38540a78e1c809f001c0b180f1037e002c02784df072a0e4c05f82fd20721e544c9404f800e058c07881bf000e058c078800b02da0a4c26981ed0a3a19ca01fc16d134d00f600380f102c605b4555804d1892307406b84d30b6100ee19989110c26118a01cc41513fd00c600380f1028100b615f80068053001c1bf85c080473cdc03c8b18803f01140514011859a07240a58664801b212407b826f1e7e24ea001c521192e1674001400b9fb2177454c4007800e05b40058011001a212400f8117022603dc55f898d2065007e0b682931c02005e0fa89a6801b002c006801701fe315a00bc017001a002c037816d0182081a00bc00b0a2201ba006c00d174a002c037826f04ea008c00f825301ee436400b402382c6003423c810b001609f4137801100de05b400e88df15b200c200fc00b04ea436c4c9400d801601bc006806b003e0ac4239925c803f01bc005851722a1005e070803a8023002c03780930022005c00f85170f8600e4159401f802211e200bc0870126002c037816302da007410582050226038c28b906f119a027a008c0870126002c037816302da0074084811104ce081408980e30a2e41bc466805f0021002e037816d02c6002c0498095126200a400b88df003e03fc2d38ad8803f002c043806f002e3b440b6816311be00a4011801f0d020f7200bc02902da002c498806f02c600b407188cd1c9e005c07c402d807a00b46db403d801602540b680930b4e00e401e803f0566032c0cb82cd122e38c201fc163003a04240cc819f021a00cc8f288971a9500f6014800d0b06243201cc19b034a032a016c00b012a05b404985a7005224c4006802316520c940808581130204fa014c16d001624c448889e1001605b4488802301fe36dc037838504ca2d4c08882ba804705b40058931010e00b2005c16d02c6008c07f8029001636dc01c81310572099201cc029004600740b68163001600c46db80ff007229cc1324039803a05b40b18029001600c46db806f00460e1407f8039007a0484132403d804600a400e816d02c6002c018805500ae05cc15c90b3141d00e602a817f00ae11e2018c3fd1fb21d1445f400b8062002c552816300de008c014838b1c9e00ac20a890111d2103c44940318052008c0808ee91fea1ea2014c00b13c2008c07f890d02da244401880230202002c037852302c600342c1890b005200e40ee82e7115d00e61298583003a00a447e8893046e0fcc01c86e915ba0f84463894a80731cdc1738c6e8063008c080800b007d008e005816d02c600c401c80f91c9e00f4011803f83da25f201ec0f91c9e058c0b6803b02c20fdc21f80b5009e339201dc16302da03e472780238226008c0b040398062002c03786810072096427a807080733a3c00e816d02c601bc46f868107ba00e426a856309fa2a9405b403982c616e2018c16d02c601bc01886810152237c02d805d1c9e01e423c81050f120f640ac403180de058c00e800b01ba2ca40b68911002e007c72783d304b223a200bc06f01ca390426586b48017058c0b6801d157e005c5dc8e4f1da603e40678113086a41bc199800b02da0a4c359816302da00743828148801705b40b180171772393c76980f9003a2afc0678113086a2aac074800a802f05b407f8db7002e0994507801702da2afc0b1801d1e620c5455588bf01661d1200bc01702da03fc3ff800d0b06395a014c5830b6e1c2c75a88fd1126242404c8d46802f05b407f8a871b6e05b407f8a0b0ffe0a4c0068e570b020c2c832823721ce37ac14f81c4801b00c401c816d12622afc0148e4f002e03fc3ff806f070200345454029807205b401880ff0ffe395c1498915007616b472a80e1005236dc1348a8b0afe00340f88385249630ac124824f1bd619fc63c403b82da2a5201cc03102da058c5dc8a791c9e02c454a4031922a00c40b6811300de038c0b18a79007202c472788df007d00e6018806f01c6044c0b68915007200fa018c06f122a00ec01880e11dc62a92018c03b006202240168914807705b470080310076191c8918253030100ee89180970112058c0ff803d087e38047278181019e00ec2f4403d81c203dc4d5403180620a440b681811c0100c6037887b02da00c41c589ab1c9e058c53c8a95082a28f420788c280631a040188259135500c6340816d0ac63b6427c8e4f02c60f7405e400782c6001a011c4b501f9007e0e784371c9d001e00f816d022601bc07180230062380401e8e4f119a10dc46f809b16d2058472983d3007e244448a811b04b2001c6c7403f93c23f3441e403d80de038c089816d0d6a244401c80e513c2145c72040398d0201c412c89a68063007c03780e302da2afc5dc8e4f1da6039454f80f88047007c03780e30a2639040118f530b86393c05c80e48047007c03785131c8200fc28a8db701c6044c0b684fd1c0209740188c2b02c203940528e4f07f6233421b8cd10c922da41dd83d31a9239247298c7903120fa4011866c80631a040388c7903f6362a00fc16d003e394c0b5816501f60a5c72b803115b224440408deb007a)) (q (ReplayFast.packedGroup 6 0x14f401484d3148a2a0c00788b8805300040118003001a058c01581b1050a001c29e811d005a011c0148035082a03b400a82f31941011e00084d3148900d60d880292062105436d80890d7a0b4c78a81c88053134c5194007800204740168013001a008c6548d3f01da2afc49882f3062a005425e8075082a001c51589871479003608e800d02c600ac0d88023002600a401d8035142500ee0008a00806b3c8c018ca0311fa00bc29e8a088053000466a8d6701da000c555903d246e2b0c01e83bf0d4a10f2012c00100163122006c11d0046009447e804d014200340b1805d15562fb2011ca0f000204745258a950026008c0b1802b0362009e4c3801d038100960d88224804700040098a4b152a06b445f81630056261c00e4013934e000401189a1133247440b1802b135622844c985b9004a1b6c04c8012804b264c45086bd0f3a3c541544023934e008c149800d11d1008e0b1802f1356000401581b113323c8c4cd401d808a003c845801b808a040a007c001023a018c03d8045000e00f48d3400d823a0a1402e804d1839001e022817a800300940138025005a001c006800100b61192006c00702da21447fe8025001a003c79b804102c6007400d80230eb624c48898ecb177612e41ca862b04e614840364023800e21440078f37008205544428f1700fd006e003816d10a23cdc012808b012a176455f8ecb02aa2c0c78c807e801f001c79b802502da0074011804905fe00d415b808b012a176455f803100762144014801b02aa3b2c007807f00ee000478c403b804a00b2018c025004f107c0164023804a1324016400f800e3cdc020816302da3bb41cb86a120aa0552003c025005a1324007801d0082001c22f400f82da0074012802d083e01040b18079177210dc04d8fb91632011c011800d02aa10fc1e983fb0a42003a012c04102c605b400e805f004a3cdc02e802700062a8c025402780be009479b805d1f7205b400e80270062218c02680810142035c5bb40318082058c0b6803312b603ac48880911acd009e22e845f02da058c0128f37008e017c02e80411f72007477180310b3e1f6426d80d300a6009c0b28af902d6122414b819501ce01540af82850191009e01d802680a701040b1816d0d6e3ffc04d851d157e18ec073403b80be009479b805d00823ee40b680530c92015a018c041004a3ee479b845f1dc6058c0b6801d000e2ee403083d31ace0964018402782da009479b845d00be01740208fb9003a0ad415b80d30c921684025402582c605b400e806f004a00ec4988abf0972009c00e816302da00ec4988abf09720a4c047805f08be0ad415b81db0ef500ee0b6803b152a01bc012809d02c600ac0d88d3d05ce42fa037c03b02da007452d4027813a058c013802a8077017c020816302da007404b809d004a00ec0b2816b0146117c037829712de05f42d981228077025c047809f0126017c0b1816d003a127c252845f056a0adc22e867701a60bec3bd85a103b6078c14991d30075024e04b8025013a024c02081631d46359429e81b11211009602f8163246e0092051c16302da00743b981870029027e04989150a7a01040b1816d050a28f401584151d3a1a8470e409d80be00ca04bc05f003a297c019801d0126058c0158905145a06c429e8285082a14b438b87151166280c34986e105de130c0a14093811e007452a8a830bca017c0b1802b1312127c2138d7f141204fc16990651341023e02f804102c600747fe805d0352134c02540258082058c0b6801d000648cc11181bf006a0094002839500a502260d8827920e102162718237010a4192043c499093e296c92a805908ed00fe2c48583027e00fc0b68f09033a283a042c75b2021020e08e802c8003117c18c801d0006016c000835f02c648da000ced70001001e0d180068103033400340798cc6001a038c743000d01be7f1800680d704d400340698276001a033c13d000d017e078800680b704e40034059855a001a000c0011e6e0c647fe804122c6001c09c8f3702da058c8cd405780ce043a020c22b000d0006003801d00060164000804080a7058c0b480828003001c0298139017e0f3403385a5010a0004115810e80a7001c09c8053099e2af2029c007003a016400180418456012a001c0070456000a01dce110512386a002cfd91dae29f2001c4d3000e058c02b803b000605b400680050e0a04f40294005800e000c0b68057027204cc26f84d3000a05c40f4804080af001c01d82be807b010c2d184408077001c001816302da03c455581bf009e001c01d816301e206fc01e800b02da466c26981068077134c003800301e2058c0b68aab037e2a8c027803d00160ccc034851d0a32027401d404f8086079a01ec00702c603c401e400382c6000c20f803d8cb206fa012c45f02de0ad2001c04f000600f402b8fc7004a06b44d58991068e266a02bc163018a06fa028c14b090e0112012c163133d000e0b1899f000605b402b800702da058c09e804f000618541ca8335072e0c140288353246604e4099811d004a096c57440518302273c2f2849f19ba23aa012c16d052626ac012849f1c35009601283e5183a33bc65a80a70325009660f8cf1196e029c01280c7036a014202bc0090526060470a400382c6000c4c2899309b60062001c04f007a000c1a98ae88007) (q (ReplayFast.packedGroup 6 0x17c00488fd015e202c50584d3000a017c00480af05ba23f40078a090a7a39a2004c007001e001402f80130802003400a814b008a1d5424e86d10da6187c39e8d470012002c2ff85e709a6482c4f840159b26004e0008007001e000c002805f002a23ec4f4880b13e6002c00b801309a63fd200bc14b008a1d5424e86d30e7a181200ac001001e000c0038005002a004c0ab801115c6291448181fd1509004e77c8012802b0ecc001401380be00843ca80df0d56257490d85d90ed1003e0008003000e001402f89a7001e139c7748ff513ee292c16b88bf141e058c01580c30023052c119400f917e29fc002800300be283c3d080df0d56055c5534003801e269c45f80030022010c53f40118002000c00788bf134e283c00a800714fe04fc51c84d302c62a1c18584d700e6007a001c00f117e269c5078015000a2444003805f13ee04fc06d8003150d003e0008007000a017c0078013027e1604008853d241606cc4c8870d115227a437484cd1bb6279a008c013027e003c003800500be005c0088a09015e134c4058a0a802f22e445484d3058622ea008c011000e004c09f8581001e0a14002805f002e134c021816301ea0514015806700d2019414d91691469005e002800700be27c416b80030039004e26a801300220054504401380023c240078285000e001402f853d002608c40b1802b002a0b744ff80af082a3824350807c802b001402f82950eb64192009c007000a017c4c882d7101605da008c9a11326228426a8126801f001c44988e911fa003c48584d50086058c09f8901005645a400d400f89ce0014003805f080223ec00981630056003c0084013807e002c48640118bce23a444984a70856105414081e71201003e00288fd112614944868003800624cc2cf400b8b020572004c2d713e5001e003800b152a001448a8a830a7a26ac02f816300560a14461800924361d6c2ec83f3147a10f420a8e188013230c0038a95000a24540058a830a7a002409f805f13f60b0c54581631426000c317834f1f2239a4174803700d62fc2003c915152a058c509800b150614f44d5802b03ba13b437488c30e1a001c2968a3c8017001448a8a95001204fc02f89fb0586472a004c4d5142600144d5805f0109001e0028ff500be01ec0f480f30eb60552002c033023a00b40b1802b036200040078163001200ac00282d3000e292c5278a0101a20b2c166823b02ae054c005822f082a28ac21089988017000400389030012058c08e800a800f003c00388fd141e004400980150006359c23380310141005609f858105423a9c2988a0a8027001c47e8a0f000e058c015801109b6282c298803f011a004c07789fe8027272c26040119426001e0b1802b0012001416982cb059a014400382371355001e004800505a607240b1802b059a014448a8a95050a052c00380d9023a04fc0088a8b00e20a8429882bb0afe388c10f8d6a8023058c00c813f0006134c8668a830daa28f2004c163000a0b4c08e88c3117e2bb40df8893114222ac832813f050a160403288bb09a60022007c00505a604740b1802b001e230c45f8aed114222ac83288b3084e04fa007c00502c600ac169800f002600ec0d88010802700140b1802b001e0b4c0d880111426058c01581b10eea00fc5078a0b084e0572007c00105a6297c51f81b1140601441664005823a058c0158005117e24440d8800f001701340008025001605340018be8801f0004002800702c600ac0d8811d117e020c005800f0006353402c8174801f0004002800702c600ac54a8a4b0026296c041802f14fe047445f800b0362244406c8a870a5627d40438ac302490016000800702c600ac08e8005118622c457681bf1126004c4598285011202c40178009917214f46b34005800a23a40078163000a26ac004802a8027342408f90be8013005c0d8880b05de42fc34886e1098212644cd90791345001600381630056036408e8005122a0a140448415147a01ec4c7804e800b000400381630056036408e800500261a6c39a800909320ad415b83cf02fe0ed419c40138002058c00a802b023a102c058802f001618541cb801d060a164c0098499093a0a745054015800200ac08e8023002a12f4555804e8047060c04482851209005620a8a2d036242fa002c5e30026178c0b1802b023a126424e82b7053a00540018aab076a33140028c57158e243200ac001000e058c01580d9219a05fc1e780390011004e0b1802b036200ac26086d90dca3ad434986050b0204fc177828509b62432007c293023a0134050805d002e3082006c001041a293a003c1630002003408e802d000e003c01180130056005483284d5211607bc16981dd003a2a143768afd00a222ea00ec90b101629ea00ac00100560034003800f00260c2c00a8903121a06c42f18893189e007200ac001001e001c015800d023a004c00a8a4715fa261c00e88ba802b008c09f800f000e0c2c006828500c9001e000800f00260034011811d122a001c0168a8b150614c414284d5027e0a842bf8cdb1c4603b41798163008600543d6802a800f000411284bb122a008c29e800f002604745458a4f03620a140c78007147a2aac0df803d1971003e0008013001a058c001811d005606c40078915004e240a007c0010026008c0068163005606c40018285000e) (ReplayFast.packedGroup 2 0xb68041044a003c00181dd000e001402f8001112622a42f38009101622ec00586010e6e1ba426988b90a7a13b2004c00500be000445482d7000d000600084bb0006001c002805f0012266479d899313223f9407982d3002100260078007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31425 : (runProg 6 (evenMask 217) (s31425,get4 s31425 0) p31425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h64 h66 h69 h84 h90 h96 h108 h113 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u49 := (R u113 Z2507 113)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u113 Z2951 113) 121)
  have u123 := (R u121 (R u113 Z2955 113) 121)
  have u125 := (R u121 (R u113 Z2958 113) 121)
  have u105 := (R u121 (R u113 Z2961 113) 121)
  have u89 := (R u121 (R u113 Z2962 113) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s31425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4594,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z958,(R (R (R Z5330 u26 26) u29 29) u90 90),Z958,Z958⟩,⟨(R u71 Z2019 71),(R Z6808 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7693 u28 28) u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z4868,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1182,(R (R Z5406 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2306,Z7007,Z2306,Z2306⟩,⟨Z3525,Z7821,Z3525,Z3525⟩⟩,⟨⟨Z519,(R (R (R Z5077 u26 26) u84 84) u90 90),Z519,Z519⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5582 u29 29),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2620,Z7275,Z2620,Z2620⟩,Z3808⟩,⟨⟨Z705,(R Z5185 u84 84),Z705,Z705⟩,⟨Z1850,(R Z5813 u127 127),Z1850,Z1850⟩,⟨Z2827,Z7517,Z2827,Z2827⟩,(R (R (R Z4191 u22 22) u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4671 u127 127),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z989,(R (R Z5358 u26 26) u90 90),Z989,Z989⟩,⟨Z2057,Z6837,Z2057,Z2057⟩,⟨Z3337,Z7730,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z4921 u14 14) u22 22) u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1355,(R Z5423 u29 29),Z1355,Z1355⟩,⟨Z2409,Z7071,Z2409,Z2409⟩,⟨Z3647,Z7848,Z3647,Z3647⟩⟩,⟨⟨Z548,(R Z5096 u84 84),Z548,Z548⟩,⟨Z1746,(R Z5697 u127 127),Z1746,Z1746⟩,⟨(R Z2664 u123 123),(R (R Z7388 u44 44) u108 108),(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3859⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5202 u22 22) u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1899,(R Z5852 u127 127),Z1899,Z1899⟩,⟨(R Z2873 u127 127),Z7566,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R Z4286 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4746 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u69 69),(R (R Z5374 u26 26) u90 90),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2082,(R (R Z6874 u44 44) u108 108),Z2082,Z2082⟩,⟨Z3388,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4950 u14 14) u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5486,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7150,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3712⟩,⟨⟨(R Z594 u108 108),(R Z5138 u84 84),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1779,Z5723,Z1779,Z1779⟩,⟨Z2681,Z7443,Z2681,Z2681⟩,Z3939⟩,⟨⟨(R Z808 u96 96),(R Z5260 u22 22),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1931,(R (R Z6727 u44 44) u108 108),Z1931,Z1931⟩,⟨Z2910,Z7603,Z2910,Z2910⟩,Z4327⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4789 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5390 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),Z6962,(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,⟨Z3445,Z7780,Z3445,Z3445⟩⟩,⟨⟨Z470,(R Z5042 u14 14),Z470,Z470⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5541 u29 29) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 (R u113 Z2550 113) 121),(R (R Z7198 u44 44) u108 108),(R u121 (R u113 Z2550 113) 121),(R u121 (R u113 Z2550 113) 121)⟩,Z3762⟩,⟨⟨Z641,(R (R Z5164 u84 84) u127 127),Z641,Z641⟩,⟨Z1818,(R Z5788 u127 127),Z1818,Z1818⟩,⟨(R Z2714 u84 84),Z7481,(R Z2714 u84 84),(R Z2714 u84 84)⟩,(R (R (R Z4059 u14 14) u26 26) u90 90)⟩,⟨⟨(R Z887 u22 22),(R Z5308 u22 22),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u7 Z1981 7),Z6784,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z7630,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4614,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5334 u26 26) u29 29) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2024,Z6813,Z2024,Z2024⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7703,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4882 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u32 Z1202 32),(R (R Z5410 u26 26) u90 90),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7018 u44 44) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3613,(R (R Z7828 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z526,(R (R (R Z5081 u26 26) u84 84) u90 90),Z526,Z526⟩,⟨Z1718,(R Z5662 u127 127),Z1718,Z1718⟩,⟨(R Z2634 u49 49),(R (R Z7287 u44 44) u108 108),(R Z2634 u49 49),(R Z2634 u49 49)⟩,Z3825⟩,⟨⟨(R u7 Z714 7),(R (R Z5189 u84 84) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1860,Z5818,Z1860,Z1860⟩,⟨Z2836,(R Z7526 u28 28),Z2836,Z2836⟩,(R (R Z4254 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4702,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z5362 u26 26) u90 90) u127 127),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2068,(R Z6843 u28 28),Z2068,Z2068⟩,⟨Z3353,(R Z7735 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4937 u14 14) u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),Z5446,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2428,Z7080,Z2428,Z2428⟩,⟨Z3663,Z7852,Z3663,Z3663⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5105 u29 29) u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1755,(R Z5706 u127 127),Z1755,Z1755⟩,⟨Z2669,(R (R Z7394 u44 44) u108 108),Z2669,Z2669⟩,Z3863⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5206 u22 22) u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1905,Z5860,Z1905,Z1905⟩,⟨(R Z2877 u127 127),Z7583,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R Z4297 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z4750 u14 14) u127 127),Z141,Z141⟩,⟨Z1103,(R (R Z5378 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u57 Z2093 57),(R (R Z6879 u44 44) u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3415,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z392 1),(R Z4964 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1487,Z5496,Z1487,Z1487⟩,⟨(R u128 Z2488 128),Z7157,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3722⟩,⟨⟨(R Z598 u108 108),(R Z5143 u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1791,(R Z5746 u127 127),Z1791,Z1791⟩,⟨Z2685,(R (R (R Z7449 u28 28) u44 44) u108 108),Z2685,Z2685⟩,(R Z3971 u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z5277 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6754 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2914,(R (R Z7608 u44 44) u108 108),Z2914,Z2914⟩,Z4358⟩⟩,⟨⟨⟨Z247,(R (R Z4793 u26 26) u90 90),Z247,Z247⟩,⟨(R u7 Z1148 7),(R (R Z5394 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2204,(R (R Z6978 u44 44) u108 108),Z2204,Z2204⟩,⟨Z3489,(R (R Z7792 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R (R Z5558 u29 29) u127 127),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2576,(R (R Z7223 u44 44) u108 108),Z2576,Z2576⟩,Z3776⟩,⟨⟨(R Z649 u69 69),(R Z5170 u84 84),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1824,Z5794,Z1824,Z1824⟩,⟨Z2719,(R (R Z7485 u44 44) u108 108),Z2719,Z2719⟩,(R Z4130 u84 84)⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z5317 u26 26) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R (R Z6789 u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z7643 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4635,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,(R (R (R Z5338 u26 26) u29 29) u90 90),Z973,Z973⟩,⟨Z2041,Z6817,Z2041,Z2041⟩,⟨Z3318,(R (R Z7714 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z329 71),Z4895,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5414 u26 26) u90 90) u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z7026,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨Z3618,Z7832,Z3618,Z3618⟩⟩,⟨⟨Z538,(R (R (R Z5085 u26 26) u84 84) u90 90),Z538,Z538⟩,⟨Z1726,Z5673,Z1726,Z1726⟩,⟨(R u113 Z2643 113),Z7300,(R u113 Z2643 113),(R u113 Z2643 113)⟩,Z3829⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5193 u22 22) u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1867,(R Z5827 u127 127),Z1867,Z1867⟩,⟨Z2850,Z7541,Z2850,Z2850⟩,(R (R Z4269 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4727 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1053,(R (R Z5366 u26 26) u90 90),Z1053,Z1053⟩,⟨Z2072,Z6848,Z2072,Z2072⟩,⟨Z3375,(R Z7740 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4942 u14 14) u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1384,Z5459,Z1384,Z1384⟩,⟨Z2440,Z7105,Z2440,Z2440⟩,Z3675⟩,⟨⟨Z577,(R (R (R Z5114 u29 29) u84 84) u127 127),Z577,Z577⟩,⟨(R Z1763 u66 66),Z5712,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2673,Z7409,Z2673,Z2673⟩,Z3875⟩,⟨⟨(R u32 Z777 32),(R Z5219 u22 22),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1919 u69 69),(R Z5867 u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2888,(R Z7589 u28 28),Z2888,Z2888⟩,(R (R Z4303 u26 26) u90 90)⟩⟩,⟨⟨⟨Z163,(R Z4763 u84 84),Z163,Z163⟩,⟨(R Z1123 u94 94),(R (R Z5382 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,Z6904,Z2136,Z2136⟩,⟨Z3424,(R Z7761 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z415 65),(R Z5012 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z5507 u127 127),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R (R Z2502 u108 108) u110 110),Z7165,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3738⟩,⟨⟨Z626,(R Z5152 u84 84),Z626,Z626⟩,⟨Z1796,Z5753,Z1796,Z1796⟩,⟨Z2694,(R (R Z7464 u44 44) u108 108),Z2694,Z2694⟩,(R (R Z3986 u26 26) u90 90)⟩,⟨⟨(R u65 Z840 65),(R (R Z5284 u22 22) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,Z6766,Z1957,Z1957⟩,⟨(R u128 Z2924 128),Z7616,(R u128 Z2924 128),(R u128 Z2924 128)⟩,(R Z4383 u29 29)⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4797 u26 26) u90 90),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u71 Z1163 71),(R (R Z5398 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2212 u44 44),(R Z6992 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3501,Z7798,Z3501,Z3501⟩⟩,⟨⟨Z496,(R (R Z5066 u22 22) u84 84),Z496,Z496⟩,⟨(R u1 Z1663 1),(R Z5570 u29 29),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7245,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3784⟩,⟨⟨Z680,(R (R Z5177 u84 84) u127 127),Z680,Z680⟩,⟨Z1831,Z5800,Z1831,Z1831⟩,⟨(R (R Z2743 u54 54) u61 61),Z7494,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4150 u84 84)⟩,⟨⟨Z921,(R (R Z5321 u26 26) u90 90),Z921,Z921⟩,⟨(R u7 Z1996 7),Z6795,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z7678 u44 44) u108 108),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,Z4543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4654,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,(R (R Z5354 u26 26) u90 90),Z980,Z980⟩,⟨Z2047,Z6832,Z2047,Z2047⟩,⟨Z3325,Z7725,Z3325,Z3325⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4915 u14 14) u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5419 u29 29),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2401,Z7034,Z2401,Z2401⟩,⟨Z3633,Z7842,Z3633,Z3633⟩⟩,⟨⟨Z544,(R Z5092 u84 84),Z544,Z544⟩,⟨Z1740,Z5687,Z1740,Z1740⟩,⟨(R u113 Z2651 113),(R Z7357 u28 28),(R u113 Z2651 113),(R u113 Z2651 113)⟩,Z3833⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5198 u22 22) u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1871,Z5840,Z1871,Z1871⟩,⟨Z2857,(R (R Z7561 u44 44) u108 108),Z2857,Z2857⟩,(R (R Z4278 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4737 u14 14) u29 29),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1060,(R (R Z5370 u26 26) u90 90),Z1060,Z1060⟩,⟨Z2078,Z6861,Z2078,Z2078⟩,⟨Z3382,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4946 u14 14) u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1391 u89 89) u123 123),Z5471,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨(R Z2452 u127 127),Z7126,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3696⟩,⟨⟨Z584,(R Z5132 u84 84),Z584,Z584⟩,⟨Z1768,(R Z5716 u127 127),Z1768,Z1768⟩,⟨Z2677,(R Z7434 u28 28),Z2677,Z2677⟩,Z3883⟩,⟨⟨Z795,(R (R Z5230 u22 22) u29 29),Z795,Z795⟩,⟨(R Z1923 u69 69),(R Z5871 u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7595 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R (R Z4310 u26 26) u90 90) u127 127)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4784 u26 26) u90 90),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5386 u26 26) u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6920,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3430,(R Z7768 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z440,(R Z5037 u14 14),Z440,Z440⟩,⟨Z1590,(R (R Z5531 u29 29) u127 127),Z1590,Z1590⟩,⟨(R u121 (R u113 Z2542 113) 121),Z7170,(R u121 (R u113 Z2542 113) 121),(R u121 (R u113 Z2542 113) 121)⟩,Z3758⟩,⟨⟨Z632,(R Z5158 u84 84),Z632,Z632⟩,⟨Z1814,Z5777,Z1814,Z1814⟩,⟨Z2703,Z7471,Z2703,Z2703⟩,Z4042⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5295 u22 22),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6779,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R u57 (R Z2948 u49 49) 57) u58 58) u61 61),Z7626,(R (R (R u57 (R Z2948 u49 49) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u49 49) 57) u58 58) u61 61)⟩,Z4474⟩⟩,⟨⟨⟨Z289,Z4841,Z289,Z289⟩,⟨(R u71 Z1171 71),(R (R (R Z5402 u26 26) u90 90) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2239 u105 105) u108 108) u123 123),(R (R (R Z6997 u28 28) u44 44) u108 108),(R (R (R Z2239 u105 105) u108 108) u123 123),(R (R (R Z2239 u105 105) u108 108) u123 123)⟩,⟨Z3512,(R (R Z7812 u44 44) u108 108),Z3512,Z3512⟩⟩,⟨⟨Z514,(R (R (R Z5072 u22 22) u84 84) u127 127),Z514,Z514⟩,⟨(R u65 Z1689 65),(R (R Z5576 u29 29) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z7265,Z2602,Z2602⟩,Z3801⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5181 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1844 u44 44),(R Z5806 u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2764 113),Z7499,(R u113 Z2764 113),(R u113 Z2764 113)⟩,(R Z4170 u84 84)⟩,⟨⟨Z938,(R (R Z5325 u26 26) u90 90),Z938,Z938⟩,⟨(R u71 Z2012 71),Z6803,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u128 Z3115 128),Z7685,(R u128 Z3115 128),(R u128 Z3115 128)⟩,(R Z4585 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4595,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,(R (R (R Z5331 u26 26) u29 29) u90 90),Z961,Z961⟩,⟨(R u71 Z2021 71),Z6809,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7695 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4869,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u32 Z1191 32),(R (R (R Z5407 u26 26) u90 90) u127 127),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2310,Z7009,Z2310,Z2310⟩,⟨Z3545,(R (R Z7823 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z522,(R (R (R Z5078 u26 26) u84 84) u90 90),Z522,Z522⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5586 u29 29) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2623,Z7276,Z2623,Z2623⟩,Z3818⟩,⟨⟨(R u7 Z707 7),(R (R Z5186 u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1851,(R Z5815 u127 127),Z1851,Z1851⟩,⟨Z2830,(R (R Z7518 u44 44) u108 108),Z2830,Z2830⟩,(R Z4206 u22 22)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4674,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z992 u28 28),(R (R Z5359 u26 26) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2059,(R Z6839 u28 28),Z2059,Z2059⟩,⟨Z3341,Z7732,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,(R Z5425 u29 29),Z1358,Z1358⟩,⟨Z2411,(R Z7072 u28 28),Z2411,Z2411⟩,⟨Z3649,(R (R Z7849 u44 44) u108 108),Z3649,Z3649⟩⟩,⟨⟨Z551,(R Z5097 u84 84),Z551,Z551⟩,⟨Z1749,Z5700,Z1749,Z1749⟩,⟨Z2666,Z7390,Z2666,Z2666⟩,Z3860⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5203 u22 22) u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1900,Z5854,Z1900,Z1900⟩,⟨Z2874,(R Z7578 u28 28),Z2874,Z2874⟩,(R (R Z4291 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4747 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u69 69),(R (R Z5375 u26 26) u90 90),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u57 Z2086 57),Z6875,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3390,(R Z7752 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z386,(R (R (R (R Z4951 u14 14) u26 26) u90 90) u127 127),Z386,Z386⟩,⟨(R (R Z1444 u84 84) u90 90),Z5488,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7153,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3713⟩,⟨⟨(R Z595 u108 108),(R Z5139 u84 84),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1787,Z5735,Z1787,Z1787⟩,⟨Z2682,(R Z7444 u28 28),Z2682,Z2682⟩,Z3947⟩,⟨⟨(R Z809 u96 96),(R Z5266 u22 22),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1937,(R Z6738 u28 28),Z1937,Z1937⟩,⟨Z2911,Z7604,Z2911,Z2911⟩,Z4334⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4790 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5391 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),Z6965,(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,⟨Z3446,Z7781,Z3446,Z3446⟩⟩,⟨⟨Z473,(R (R Z5046 u14 14) u127 127),Z473,Z473⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5550 u29 29) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 (R u113 Z2551 113) 121),Z7200,(R u121 (R u113 Z2551 113) 121),(R u121 (R u113 Z2551 113) 121)⟩,Z3763⟩,⟨⟨Z644,(R Z5165 u84 84),Z644,Z644⟩,⟨Z1819,Z5789,Z1819,Z1819⟩,⟨(R Z2715 u84 84),Z7482,(R Z2715 u84 84),(R Z2715 u84 84)⟩,(R Z4083 u14 14)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5311 u22 22) u127 127),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u7 Z1984 7),Z6786,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),Z7631,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4618 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5335 u26 26) u29 29) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2030,(R (R Z6814 u44 44) u108 108),Z2030,Z2030⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7705,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4888 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1205 u22 22),(R (R (R Z5411 u26 26) u90 90) u127 127),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7020,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3615,(R (R Z7829 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z529,(R (R (R Z5082 u26 26) u84 84) u90 90),Z529,Z529⟩,⟨Z1720,Z5667,Z1720,Z1720⟩,⟨(R Z2635 u49 49),(R (R Z7288 u44 44) u108 108),(R Z2635 u49 49),(R Z2635 u49 49)⟩,Z3826⟩,⟨⟨(R u7 Z716 7),(R Z5190 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1863,Z5821,Z1863,Z1863⟩,⟨Z2839,(R (R (R Z7527 u28 28) u44 44) u108 108),Z2839,Z2839⟩,(R (R (R Z4258 u26 26) u29 29) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4711,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1046 u22 22),(R (R Z5363 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2069,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2069,Z2069⟩,⟨Z3357,(R Z7736 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z4938 u14 14) u26 26) u29 29) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,Z5452,Z1372,Z1372⟩,⟨Z2429,Z7090,Z2429,Z2429⟩,Z3670⟩,⟨⟨Z573,(R (R Z5106 u29 29) u84 84),Z573,Z573⟩,⟨(R Z1760 u66 66),(R Z5707 u127 127),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2670,Z7398,Z2670,Z2670⟩,Z3864⟩,⟨⟨Z754,(R (R (R (R Z5207 u22 22) u26 26) u90 90) u127 127),Z754,Z754⟩,⟨Z1908,(R Z5861 u127 127),Z1908,Z1908⟩,⟨Z2878,(R (R Z7584 u44 44) u108 108),Z2878,Z2878⟩,(R (R Z4298 u26 26) u90 90)⟩⟩,⟨⟨⟨Z156,(R (R Z4751 u22 22) u84 84),Z156,Z156⟩,⟨Z1105,(R (R Z5379 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R (R Z6880 u44 44) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3417,(R Z7756 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4977 u14 14) u29 29),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z5498 u127 127),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2489,Z7161,Z2489,Z2489⟩,Z3733⟩,⟨⟨Z599,(R Z5144 u84 84),Z599,Z599⟩,⟨Z1792,(R Z5749 u127 127),Z1792,Z1792⟩,⟨Z2686,(R Z7452 u28 28),Z2686,Z2686⟩,(R Z3974 u14 14)⟩,⟨⟨(R u1 Z817 1),(R Z5279 u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6759,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u128 Z2921 128),Z7613,(R u128 Z2921 128),(R u128 Z2921 128)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4794 u26 26) u90 90),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u7 Z1149 7),(R (R Z5395 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,Z6980,Z2207,Z2207⟩,⟨Z3495,(R (R Z7793 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R (R Z5063 u22 22) u84 84),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R u32 Z1614 32),(R Z5564 u29 29),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z7238 u28 28),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,Z3778⟩,⟨⟨(R Z650 u69 69),(R (R Z5171 u84 84) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1825,Z5796,Z1825,Z1825⟩,⟨Z2735,Z7488,Z2735,Z2735⟩,(R Z4131 u84 84)⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R (R Z5318 u26 26) u90 90),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u7 Z1992 7),Z6790,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4511 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4639,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z974,(R (R (R (R Z5339 u26 26) u29 29) u90 90) u127 127),Z974,Z974⟩,⟨Z2042,(R (R Z6825 u44 44) u108 108),Z2042,Z2042⟩,⟨Z3319,Z7716,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z4905 u14 14) u26 26) u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5415 u26 26) u90 90),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7031 u44 44) u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3619,(R (R Z7837 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z540,(R (R (R Z5086 u26 26) u84 84) u90 90),Z540,Z540⟩,⟨Z1729,Z5680,Z1729,Z1729⟩,⟨Z2645,Z7302,Z2645,Z2645⟩,Z3830⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5194 u22 22) u26 26) u29 29) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1868 u108 108),(R Z5831 u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2852,(R (R Z7548 u44 44) u108 108),Z2852,Z2852⟩,(R (R Z4271 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4730 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1054,(R (R Z5367 u26 26) u90 90),Z1054,Z1054⟩,⟨Z2073,(R (R Z6852 u44 44) u108 108),Z2073,Z2073⟩,⟨Z3376,(R Z7741 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4943 u14 14) u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1388 u89 89),Z5462,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R Z2448 u127 127),Z7121,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3689⟩,⟨⟨Z578,(R Z5127 u84 84),Z578,Z578⟩,⟨(R Z1764 u66 66),Z5713,(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨Z2674,Z7412,Z2674,Z2674⟩,Z3880⟩,⟨⟨(R u32 Z778 32),(R (R Z5223 u22 22) u29 29),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1920 u69 69),(R Z5868 u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2897,(R Z7590 u28 28),Z2897,Z2897⟩,(R (R Z4305 u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4768 u22 22) u26 26) u90 90),Z164,Z164⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5383 u26 26) u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2145,Z6910,Z2145,Z2145⟩,⟨Z3425,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z418 65),(R Z5021 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,(R Z5523 u29 29),Z1553,Z1553⟩,⟨(R u121 (R u113 Z2535 113) 121),(R (R Z7167 u44 44) u108 108),(R u121 (R u113 Z2535 113) 121),(R u121 (R u113 Z2535 113) 121)⟩,Z3739⟩,⟨⟨Z628,(R Z5153 u84 84),Z628,Z628⟩,⟨Z1797,Z5754,Z1797,Z1797⟩,⟨Z2697,Z7468,Z2697,Z2697⟩,(R (R Z3987 u26 26) u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z5288 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1963,Z6770,Z1963,Z1963⟩,⟨(R Z2927 u118 118),(R (R Z7623 u44 44) u108 108),(R Z2927 u118 118),(R Z2927 u118 118)⟩,(R Z4391 u29 29)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R (R (R Z4798 u26 26) u90 90) u127 127),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u71 Z1165 71),(R (R Z5399 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2233,(R Z6993 u28 28),Z2233,Z2233⟩,⟨Z3503,(R (R Z7799 u44 44) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z499,(R (R Z5067 u22 22) u84 84),Z499,Z499⟩,⟨(R u1 Z1666 1),(R (R Z5571 u29 29) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u113 Z2589 113),(R Z7252 u28 28),(R u113 Z2589 113),(R u113 Z2589 113)⟩,Z3787⟩,⟨⟨Z683,(R Z5178 u84 84),Z683,Z683⟩,⟨Z1834,Z5802,Z1834,Z1834⟩,⟨(R (R (R Z2744 u49 49) u54 54) u61 61),Z7496,(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R (R Z2744 u49 49) u54 54) u61 61)⟩,(R Z4154 u84 84)⟩,⟨⟨Z926,(R (R Z5322 u26 26) u90 90),Z926,Z926⟩,⟨(R u7 Z1997 7),(R Z6796 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7679,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4551 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4659,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,(R (R Z5355 u26 26) u90 90),Z982,Z982⟩,⟨Z2053,Z6834,Z2053,Z2053⟩,⟨Z3326,(R (R Z7727 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4916 u14 14) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1250 57),(R Z5420 u29 29),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2402,(R Z7043 u28 28),Z2402,Z2402⟩,⟨Z3642,(R (R Z7843 u44 44) u108 108),Z3642,Z3642⟩⟩,⟨⟨Z545,(R Z5093 u84 84),Z545,Z545⟩,⟨Z1741,Z5688,Z1741,Z1741⟩,⟨(R u113 Z2652 113),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u113 Z2652 113),(R u113 Z2652 113)⟩,Z3835⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5199 u22 22) u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1879,(R Z5842 u127 127),Z1879,Z1879⟩,⟨Z2858,(R (R Z7562 u44 44) u108 108),Z2858,Z2858⟩,(R (R Z4279 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4740 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1064,(R (R Z5371 u26 26) u90 90),Z1064,Z1064⟩,⟨Z2079,(R (R Z6865 u44 44) u108 108),Z2079,Z2079⟩,⟨Z3384,(R Z7745 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4947 u14 14) u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z5472 u127 127),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2454,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2454,Z2454⟩,Z3707⟩,⟨⟨Z586,(R Z5133 u84 84),Z586,Z586⟩,⟨Z1770,Z5718,Z1770,Z1770⟩,⟨Z2678,Z7439,Z2678,Z2678⟩,Z3884⟩,⟨⟨Z797,(R (R Z5231 u22 22) u29 29),Z797,Z797⟩,⟨Z1924,(R Z5872 u127 127),Z1924,Z1924⟩,⟨(R Z2903 u64 64),(R Z7596 u28 28),(R Z2903 u64 64),(R Z2903 u64 64)⟩,(R (R (R Z4311 u26 26) u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R (R Z4785 u26 26) u29 29) u90 90),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1129,(R (R Z5387 u26 26) u90 90),Z1129,Z1129⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6922 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3434,Z7770,Z3434,Z3434⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z5039 u14 14),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1591,(R Z5532 u29 29),Z1591,Z1591⟩,⟨(R u121 (R u113 Z2544 113) 121),Z7172,(R u121 (R u113 Z2544 113) 121),(R u121 (R u113 Z2544 113) 121)⟩,Z3759⟩,⟨⟨Z635,(R Z5159 u84 84),Z635,Z635⟩,⟨Z1815,(R Z5778 u127 127),Z1815,Z1815⟩,⟨Z2704,Z7472,Z2704,Z2704⟩,(R Z4046 u127 127)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5296 u22 22),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6780,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3019 57),(R (R Z7627 u44 44) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4478⟩⟩,⟨⟨⟨Z293,Z4842,Z293,Z293⟩,⟨(R u71 Z1172 71),(R (R Z5403 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2240 u108 108) u123 123),(R Z6999 u28 28),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3519,(R (R Z7813 u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z515,(R (R (R Z5073 u26 26) u84 84) u90 90),Z515,Z515⟩,⟨(R u65 Z1692 65),(R Z5578 u29 29),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z7268 u44 44) u108 108),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3803⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5182 u84 84) u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1845,Z5809,Z1845,Z1845⟩,⟨(R (R Z2769 u118 118) u125 125),Z7500,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4178 u84 84)⟩,⟨⟨Z940,(R (R (R Z5326 u26 26) u90 90) u127 127),Z940,Z940⟩,⟨(R u71 Z2013 71),Z6804,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),(R Z7688 u28 28),(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩,(R Z4586 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4607,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5332 u26 26) u29 29) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2022 71),Z6810,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7696 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4875 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u32 Z1200 32),(R (R Z5408 u26 26) u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7011,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3547,Z7825,Z3547,Z3547⟩⟩,⟨⟨Z523,(R (R (R Z5079 u26 26) u84 84) u90 90),Z523,Z523⟩,⟨Z1712,Z5656,Z1712,Z1712⟩,⟨Z2632,(R (R Z7283 u44 44) u108 108),Z2632,Z2632⟩,Z3823⟩,⟨⟨(R u7 Z710 7),(R Z5187 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1854,(R Z5816 u127 127),Z1854,Z1854⟩,⟨Z2831,Z7520,Z2831,Z2831⟩,(R Z4215 u22 22)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4691 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z994 u28 28),(R (R Z5360 u26 26) u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2062,(R Z6840 u28 28),Z2062,Z2062⟩,⟨Z3351,(R Z7733 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4925 u14 14) u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1361,(R Z5426 u29 29),Z1361,Z1361⟩,⟨Z2413,Z7077,Z2413,Z2413⟩,⟨Z3651,(R (R Z7850 u44 44) u108 108),Z3651,Z3651⟩⟩,⟨⟨Z557,(R (R Z5101 u84 84) u127 127),Z557,Z557⟩,⟨Z1750,(R Z5701 u127 127),Z1750,Z1750⟩,⟨Z2667,Z7391,Z2667,Z2667⟩,Z3861⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5204 u22 22) u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1902,Z5855,Z1902,Z1902⟩,⟨(R Z2875 u127 127),Z7579,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R (R Z4294 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4748 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u69 69),(R (R Z5376 u26 26) u90 90),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2089 57),Z6876,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3412,(R Z7753 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z387,(R (R Z4952 u14 14) u29 29),Z387,Z387⟩,⟨(R (R Z1445 u84 84) u96 96),Z5489,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7154 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3716⟩,⟨⟨(R Z596 u108 108),(R Z5141 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1788,Z5736,Z1788,Z1788⟩,⟨Z2683,(R Z7447 u28 28),Z2683,Z2683⟩,Z3963⟩,⟨⟨(R Z810 u96 96),(R (R Z5267 u22 22) u127 127),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6743,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u128 Z2912 128),Z7605,(R u128 Z2912 128),(R u128 Z2912 128)⟩,Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4791 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5392 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6969,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3449,(R (R Z7787 u44 44) u108 108),Z3449,Z3449⟩⟩,⟨⟨Z479,(R Z5049 u14 14),Z479,Z479⟩,⟨(R Z1605 u127 127),(R Z5552 u29 29),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u113 Z2556 113),(R (R Z7211 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3764⟩,⟨⟨(R Z646 u69 69),(R Z5166 u84 84),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1821,Z5790,Z1821,Z1821⟩,⟨(R Z2716 u84 84),(R (R Z7483 u44 44) u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z4086 u14 14)⟩,⟨⟨Z897,(R (R (R Z5313 u26 26) u29 29) u90 90),Z897,Z897⟩,⟨(R u7 Z1986 7),Z6787,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),Z7632,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4619 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,(R (R (R Z5336 u26 26) u29 29) u90 90),Z969,Z969⟩,⟨Z2033,Z6815,Z2033,Z2033⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),Z7707,(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4889,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1212,(R (R Z5412 u26 26) u90 90),Z1212,Z1212⟩,⟨Z2336,Z7021,Z2336,Z2336⟩,⟨Z3616,Z7830,Z3616,Z3616⟩⟩,⟨⟨Z532,(R (R (R Z5083 u26 26) u84 84) u90 90),Z532,Z532⟩,⟨Z1723,Z5670,Z1723,Z1723⟩,⟨(R Z2637 u49 49),(R (R Z7289 u44 44) u108 108),(R Z2637 u49 49),(R Z2637 u49 49)⟩,Z3827⟩,⟨⟨(R u7 Z719 7),(R (R Z5191 u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1865 u108 108),Z5823,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2843,(R Z7529 u28 28),Z2843,Z2843⟩,(R (R (R Z4259 u26 26) u29 29) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4719 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1049 u29 29),(R (R Z5364 u26 26) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2070,(R Z6846 u28 28),Z2070,Z2070⟩,⟨Z3372,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4940 u14 14) u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,Z5454,Z1373,Z1373⟩,⟨Z2432,Z7100,Z2432,Z2432⟩,Z3671⟩,⟨⟨Z574,(R (R Z5109 u29 29) u84 84),Z574,Z574⟩,⟨(R Z1761 u66 66),Z5709,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2671,Z7400,Z2671,Z2671⟩,Z3866⟩,⟨⟨Z758,(R (R Z5208 u22 22) u29 29),Z758,Z758⟩,⟨Z1911,Z5864,Z1911,Z1911⟩,⟨Z2884,Z7586,Z2884,Z2884⟩,(R (R Z4299 u26 26) u90 90)⟩⟩,⟨⟨⟨Z161,(R (R (R Z4752 u26 26) u84 84) u90 90),Z161,Z161⟩,⟨Z1108,(R (R Z5380 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u57 Z2099 57),Z6881,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3418,(R Z7757 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4978 u14 14) u29 29) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5500,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u128 Z2490 128),(R (R Z7163 u44 44) u108 108),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3735⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5146 u84 84),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1793,(R Z5751 u127 127),Z1793,Z1793⟩,⟨Z2689,(R (R Z7457 u44 44) u108 108),Z2689,Z2689⟩,(R Z3978 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5280 u22 22),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,(R (R Z6760 u44 44) u108 108),Z1951,Z1951⟩,⟨(R u128 Z2922 128),(R (R Z7614 u44 44) u108 108),(R u128 Z2922 128),(R u128 Z2922 128)⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4795 u26 26) u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1158 71),(R (R (R Z5396 u26 26) u90 90) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2209,(R Z6982 u28 28),Z2209,Z2209⟩,⟨Z3498,Z7796,Z3498,Z3498⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R (R Z5064 u22 22) u84 84),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5567 u29 29),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),Z7241,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,Z3780⟩,⟨⟨(R Z651 u69 69),(R Z5172 u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1828,Z5797,Z1828,Z1828⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),Z7490,(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩,(R Z4142 u84 84)⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z5319 u26 26) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z6791,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),(R (R Z7656 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4523⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4646 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,(R (R Z5352 u26 26) u90 90),Z976,Z976⟩,⟨Z2044,(R Z6829 u28 28),Z2044,Z2044⟩,⟨Z3321,(R (R Z7723 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4906 u14 14) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1231 u84 84),(R (R (R Z5416 u26 26) u90 90) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R Z7032 u44 44) u108 108),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨Z3620,(R (R Z7838 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z541,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),Z541,Z541⟩,⟨Z1735,Z5685,Z1735,Z1735⟩,⟨Z2646,Z7338,Z2646,Z2646⟩,Z3831⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5196 u22 22) u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1869 u108 108),(R Z5837 u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2854,(R (R Z7557 u44 44) u108 108),Z2854,Z2854⟩,(R (R Z4274 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4733 u14 14) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1056,(R (R Z5368 u26 26) u90 90),Z1056,Z1056⟩,⟨Z2075,Z6854,Z2075,Z2075⟩,⟨Z3378,(R Z7742 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4944 u14 14) u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1389 u89 89) u123 123),Z5467,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨(R Z2450 u127 127),(R (R Z7124 u44 44) u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3690⟩,⟨⟨Z580,(R Z5128 u84 84),Z580,Z580⟩,⟨Z1765,Z5714,Z1765,Z1765⟩,⟨Z2675,(R (R Z7419 u44 44) u108 108),Z2675,Z2675⟩,Z3881⟩,⟨⟨(R Z780 u14 14),(R (R Z5224 u22 22) u29 29),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1921 u69 69),Z5869,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7592 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4306 u26 26) u90 90)⟩⟩,⟨⟨⟨Z185,(R (R Z4770 u22 22) u29 29),Z185,Z185⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5384 u26 26) u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z6913 u44 44) u108 108),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3427,(R (R (R Z7764 u28 28) u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z424 65),(R Z5022 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1558 32),(R Z5524 u29 29),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 (R u113 Z2538 113) 121),(R (R Z7168 u44 44) u108 108),(R u121 (R u113 Z2538 113) 121),(R u121 (R u113 Z2538 113) 121)⟩,Z3754⟩,⟨⟨Z629,(R (R Z5156 u84 84) u127 127),Z629,Z629⟩,⟨Z1799,Z5761,Z1799,Z1799⟩,⟨Z2698,Z7469,Z2698,Z2698⟩,Z4002⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5289 u22 22),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z6775 u44 44) u108 108),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2940 57),Z7624,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4407 u29 29)⟩⟩,⟨⟨⟨Z287,Z4838,Z287,Z287⟩,⟨(R u71 Z1167 71),(R (R Z5400 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2236 u105 105) u108 108) u123 123),(R Z6995 u28 28),(R (R (R Z2236 u105 105) u108 108) u123 123),(R (R (R Z2236 u105 105) u108 108) u123 123)⟩,⟨Z3505,Z7802,Z3505,Z3505⟩⟩,⟨⟨Z503,(R (R Z5068 u22 22) u84 84),Z503,Z503⟩,⟨(R u1 Z1672 1),(R Z5572 u29 29),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u113 Z2590 113),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u113 Z2590 113),(R u113 Z2590 113)⟩,Z3789⟩,⟨⟨Z689,(R Z5179 u84 84),Z689,Z689⟩,⟨Z1837,Z5803,Z1837,Z1837⟩,⟨(R (R Z2745 u49 49) u61 61),(R (R Z7497 u44 44) u108 108),(R (R Z2745 u49 49) u61 61),(R (R Z2745 u49 49) u61 61)⟩,(R Z4162 u84 84)⟩,⟨⟨Z928,(R (R Z5323 u26 26) u90 90),Z928,Z928⟩,⟨(R u71 Z2007 71),Z6801,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7683 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z983,(R (R Z5356 u26 26) u90 90),Z983,Z983⟩,⟨Z2054,(R (R Z6835 u44 44) u108 108),Z2054,Z2054⟩,⟨Z3328,(R (R Z7728 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4919 u14 14) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1251 57),(R Z5421 u29 29),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2404,Z7048,Z2404,Z2404⟩,⟨Z3644,(R (R Z7844 u44 44) u108 108),Z3644,Z3644⟩⟩,⟨⟨Z546,(R Z5094 u84 84),Z546,Z546⟩,⟨Z1743,Z5693,Z1743,Z1743⟩,⟨(R u113 Z2655 113),Z7365,(R u113 Z2655 113),(R u113 Z2655 113)⟩,Z3854⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5200 u22 22) u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1893,(R Z5846 u127 127),Z1893,Z1893⟩,⟨Z2863,(R (R Z7563 u44 44) u108 108),Z2863,Z2863⟩,(R (R Z4282 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4743 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1067,(R (R (R Z5372 u26 26) u90 90) u127 127),Z1067,Z1067⟩,⟨Z2080,Z6867,Z2080,Z2080⟩,⟨Z3385,(R Z7746 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4948 u14 14) u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1430,Z5482,Z1430,Z1430⟩,⟨Z2463,(R (R Z7141 u44 44) u108 108),Z2463,Z2463⟩,Z3708⟩,⟨⟨Z589,(R Z5136 u84 84),Z589,Z589⟩,⟨Z1771,Z5719,Z1771,Z1771⟩,⟨Z2679,(R (R Z7440 u44 44) u108 108),Z2679,Z2679⟩,Z3885⟩,⟨⟨(R Z805 u96 96),(R (R (R Z5234 u22 22) u29 29) u127 127),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1925,Z6714,Z1925,Z1925⟩,⟨(R (R Z2904 u54 54) u64 64),Z7598,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4322⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z4787 u26 26) u90 90),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5388 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),Z6926,(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122)⟩,⟨Z3437,(R (R Z7772 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R Z462 u14 14),(R Z5040 u14 14),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5533 u29 29),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 (R u113 Z2547 113) 121),(R Z7192 u28 28),(R u121 (R u113 Z2547 113) 121),(R u121 (R u113 Z2547 113) 121)⟩,Z3760⟩,⟨⟨Z637,(R Z5160 u84 84),Z637,Z637⟩,⟨Z1816,(R Z5782 u127 127),Z1816,Z1816⟩,⟨Z2706,(R (R Z7479 u44 44) u108 108),Z2706,Z2706⟩,(R (R (R Z4057 u14 14) u26 26) u90 90)⟩,⟨⟨Z864,(R Z5300 u22 22),Z864,Z864⟩,⟨(R (R Z1976 u110 110) u118 118),Z6782,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z3020 57),(R (R Z7628 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4482⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4843,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u71 Z1174 71),(R (R Z5404 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2241 u105 105) u123 123),Z7003,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨Z3521,(R (R Z7814 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z517,(R (R (R (R Z5074 u26 26) u29 29) u84 84) u90 90),Z517,Z517⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5579 u29 29),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2613,Z7273,Z2613,Z2613⟩,Z3805⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5183 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1847,(R Z5810 u127 127),Z1847,Z1847⟩,⟨Z2825,(R Z7512 u28 28),Z2825,Z2825⟩,(R Z4182 u84 84)⟩,⟨⟨Z943,(R (R (R Z5328 u26 26) u29 29) u90 90),Z943,Z943⟩,⟨(R u71 Z2016 71),Z6805,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3231,(R Z7689 u28 28),Z3231,Z3231⟩,(R Z4587 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4610,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5333 u26 26) u29 29) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2023 71),Z6811,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R (R Z7701 u44 44) u108 108),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4876,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1201,(R (R Z5409 u26 26) u90 90),Z1201,Z1201⟩,⟨(R (R Z2318 u46 46) u61 61),Z7016,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3572,(R (R Z7827 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨Z525,(R (R (R Z5080 u26 26) u84 84) u90 90),Z525,Z525⟩,⟨Z1715,Z5661,Z1715,Z1715⟩,⟨Z2633,Z7284,Z2633,Z2633⟩,Z3824⟩,⟨⟨(R u7 Z713 7),(R Z5188 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1857,Z5817,Z1857,Z1857⟩,⟨Z2832,(R Z7522 u28 28),Z2832,Z2832⟩,(R Z4218 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4698,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R (R Z5361 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2067,(R Z6841 u28 28),Z2067,Z2067⟩,⟨Z3352,(R Z7734 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4935 u14 14) u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),(R Z5429 u29 29),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2423,(R (R Z7078 u44 44) u108 108),Z2423,Z2423⟩,⟨Z3656,(R (R Z7851 u44 44) u108 108),Z3656,Z3656⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5104 u29 29) u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1752,Z5703,Z1752,Z1752⟩,⟨Z2668,(R (R Z7393 u44 44) u108 108),Z2668,Z2668⟩,Z3862⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5205 u22 22) u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1903,(R Z5856 u127 127),Z1903,Z1903⟩,⟨(R Z2876 u127 127),Z7581,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4295 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4749 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1075 u69 69),(R (R Z5377 u26 26) u90 90),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u57 Z2091 57),(R (R Z6878 u44 44) u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3413,(R Z7754 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z389 1),(R Z4960 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5492,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7156,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3719⟩,⟨⟨(R Z597 u108 108),(R Z5142 u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1790,Z5741,Z1790,Z1790⟩,⟨Z2684,(R Z7448 u28 28),Z2684,Z2684⟩,Z3967⟩,⟨⟨Z811,(R Z5274 u22 22),Z811,Z811⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z6744 u44 44) u108 108),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u128 Z2913 128),Z7607,(R u128 Z2913 128),(R u128 Z2913 128)⟩,Z4350⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4792 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5393 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z6976,Z2189,Z2189⟩,⟨Z3471,(R (R Z7791 u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R (R Z5050 u14 14) u127 127),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5553 u29 29),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2560,Z7220,Z2560,Z2560⟩,Z3775⟩,⟨⟨(R Z647 u69 69),(R Z5167 u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1822,Z5791,Z1822,Z1822⟩,⟨(R Z2717 u84 84),(R (R Z7484 u44 44) u108 108),(R Z2717 u84 84),(R Z2717 u84 84)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R Z5316 u26 26) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z6788,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),(R (R Z7639 u44 44) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4623,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,(R (R (R Z5337 u26 26) u29 29) u90 90),Z971,Z971⟩,⟨Z2038,Z6816,Z2038,Z2038⟩,⟨Z3317,(R (R Z7708 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z328 71),Z4891,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1224,(R (R Z5413 u26 26) u90 90),Z1224,Z1224⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z7024,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨Z3617,Z7831,Z3617,Z3617⟩⟩,⟨⟨Z535,(R (R (R Z5084 u26 26) u84 84) u90 90),Z535,Z535⟩,⟨Z1724,Z5672,Z1724,Z1724⟩,⟨(R u113 Z2642 113),Z7292,(R u113 Z2642 113),(R u113 Z2642 113)⟩,Z3828⟩,⟨⟨(R u7 Z720 7),(R (R Z5192 u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1866 u108 108),Z5824,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2848,(R (R Z7535 u44 44) u108 108),Z2848,Z2848⟩,(R (R Z4266 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4726 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1051,(R (R Z5365 u26 26) u90 90),Z1051,Z1051⟩,⟨Z2071,(R Z6847 u28 28),Z2071,Z2071⟩,⟨Z3373,(R Z7739 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4941 u14 14) u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1375,Z5456,Z1375,Z1375⟩,⟨Z2438,Z7102,Z2438,Z2438⟩,Z3672⟩,⟨⟨Z575,(R (R Z5112 u29 29) u84 84),Z575,Z575⟩,⟨(R Z1762 u66 66),Z5711,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2672,(R (R Z7407 u44 44) u108 108),Z2672,Z2672⟩,Z3868⟩,⟨⟨(R u32 Z768 32),(R Z5211 u22 22),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1914,Z5866,Z1914,Z1914⟩,⟨Z2885,(R Z7588 u28 28),Z2885,Z2885⟩,(R (R Z4302 u26 26) u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4762 u84 84),Z162,Z162⟩,⟨Z1114,(R (R (R Z5381 u26 26) u90 90) u127 127),Z1114,Z1114⟩,⟨(R u57 Z2102 57),Z6883,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3422,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z5011 u14 14) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5502 u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u128 Z2500 128),Z7164,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3737⟩,⟨⟨(R Z625 u29 29),(R Z5151 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1794,(R Z5752 u127 127),Z1794,Z1794⟩,⟨Z2693,Z7459,Z2693,Z2693⟩,(R (R Z3985 u26 26) u90 90)⟩,⟨⟨(R u1 Z825 1),(R Z5282 u22 22),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1954,Z6764,Z1954,Z1954⟩,⟨Z2923,Z7615,Z2923,Z2923⟩,(R Z4379 u29 29)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z4796 u26 26) u90 90),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u71 Z1161 71),(R (R Z5397 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2210 u44 44),Z6985,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3500,Z7797,Z3500,Z3500⟩⟩,⟨⟨Z493,(R (R Z5065 u22 22) u84 84),Z493,Z493⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5568 u29 29),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R Z7244 u44 44) u108 108),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,Z3782⟩,⟨⟨Z679,(R Z5173 u84 84),Z679,Z679⟩,⟨Z1830,Z5798,Z1830,Z1830⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),(R Z7491 u28 28),(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩,(R Z4146 u84 84)⟩,⟨⟨Z917,(R (R Z5320 u26 26) u90 90),Z917,Z917⟩,⟨(R u7 Z1995 7),Z6793,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,(R (R Z7674 u44 44) u108 108),Z3071,Z3071⟩,Z4539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4647 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,(R (R Z5353 u26 26) u90 90),Z977,Z977⟩,⟨Z2046,Z6830,Z2046,Z2046⟩,⟨Z3323,Z7724,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4914 u14 14) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5417 u26 26) u90 90) u127 127),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2347 u105 105) u125 125),(R (R Z7033 u44 44) u108 108),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3632,(R (R Z7839 u44 44) u108 108),Z3632,Z3632⟩⟩,⟨⟨Z543,(R (R Z5088 u29 29) u84 84),Z543,Z543⟩,⟨Z1739,(R Z5686 u127 127),Z1739,Z1739⟩,⟨Z2649,Z7348,Z2649,Z2649⟩,Z3832⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5197 u22 22) u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1870 u108 108),Z5838,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2855,Z7559,Z2855,Z2855⟩,(R (R Z4275 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4735 u14 14) u26 26) u90 90),Z88,Z88⟩,⟨Z1058,(R (R Z5369 u26 26) u90 90),Z1058,Z1058⟩,⟨Z2077,(R (R Z6859 u44 44) u108 108),Z2077,Z2077⟩,⟨Z3380,(R Z7743 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4945 u14 14) u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1390 u89 89) u123 123),Z5468,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨(R Z2451 u127 127),Z7125,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3691⟩,⟨⟨Z583,(R Z5131 u84 84),Z583,Z583⟩,⟨Z1767,Z5715,Z1767,Z1767⟩,⟨Z2676,Z7421,Z2676,Z2676⟩,Z3882⟩,⟨⟨Z785,(R (R Z5227 u22 22) u29 29),Z785,Z785⟩,⟨(R Z1922 u69 69),(R Z5870 u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R (R Z7593 u28 28) u44 44) u108 108),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4781 u22 22),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5385 u26 26) u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6915,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3428,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z5036 u14 14),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u32 Z1560 32),(R Z5530 u29 29),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u113 Z2541 113) 121),(R (R Z7169 u44 44) u108 108),(R u121 (R u113 Z2541 113) 121),(R u121 (R u113 Z2541 113) 121)⟩,Z3756⟩,⟨⟨Z631,(R Z5157 u84 84),Z631,Z631⟩,⟨Z1813,Z5775,Z1813,Z1813⟩,⟨Z2700,(R (R Z7470 u44 44) u108 108),Z2700,Z2700⟩,Z4014⟩,⟨⟨(R u65 Z849 65),(R (R Z5291 u22 22) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1973 u118 118),Z6777,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2947 57),Z7625,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4411 u29 29)⟩⟩,⟨⟨⟨Z288,Z4839,Z288,Z288⟩,⟨(R u71 Z1169 71),(R (R Z5401 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2238 u105 105) u108 108) u123 123),(R Z6996 u28 28),(R (R (R Z2238 u105 105) u108 108) u123 123),(R (R (R Z2238 u105 105) u108 108) u123 123)⟩,⟨Z3506,(R (R Z7808 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z509,(R (R Z5070 u22 22) u84 84),Z509,Z509⟩,⟨(R u1 Z1674 1),(R Z5574 u29 29),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u113 Z2596 113),(R (R Z7261 u44 44) u108 108),(R u113 Z2596 113),(R u113 Z2596 113)⟩,Z3800⟩,⟨⟨(R Z699 u94 94),(R Z5180 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1839 u44 44),Z5804,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2761,Z7498,Z2761,Z2761⟩,(R Z4166 u84 84)⟩,⟨⟨Z932,(R (R Z5324 u26 26) u90 90),Z932,Z932⟩,⟨(R u71 Z2010 71),(R (R Z6802 u44 44) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7684 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4670 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,(R (R Z5357 u26 26) u90 90),Z986,Z986⟩,⟨Z2055,Z6836,Z2055,Z2055⟩,⟨Z3335,(R (R Z7729 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4920 u14 14) u84 84) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R Z5422 u29 29),Z1341,Z1341⟩,⟨Z2407,(R (R Z7049 u44 44) u108 108),Z2407,Z2407⟩,⟨Z3645,(R (R Z7845 u44 44) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z547,(R Z5095 u84 84),Z547,Z547⟩,⟨Z1744,Z5696,Z1744,Z1744⟩,⟨Z2658,Z7383,Z2658,Z2658⟩,Z3858⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5201 u22 22) u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1898,Z5848,Z1898,Z1898⟩,⟨(R Z2872 u127 127),Z7564,(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R (R Z4283 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4745 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u69 69),(R (R Z5373 u26 26) u90 90),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2081,(R (R Z6870 u44 44) u108 108),Z2081,Z2081⟩,⟨Z3386,(R Z7749 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4949 u14 14) u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5483,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7147,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3710⟩,⟨⟨Z593,(R (R Z5137 u84 84) u127 127),Z593,Z593⟩,⟨Z1773,Z5722,Z1773,Z1773⟩,⟨Z2680,Z7442,Z2680,Z2680⟩,Z3895⟩,⟨⟨(R Z807 u96 96),(R Z5247 u22 22),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1928,Z6722,Z1928,Z1928⟩,⟨(R u128 Z2909 128),(R (R Z7601 u44 44) u108 108),(R u128 Z2909 128),(R u128 Z2909 128)⟩,Z4325⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4788 u26 26) u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1139 7),(R (R (R Z5389 u26 26) u90 90) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),Z6930,(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122)⟩,⟨Z3439,(R (R Z7778 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨Z467,(R (R Z5041 u14 14) u127 127),Z467,Z467⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5535 u29 29),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 (R u113 Z2548 113) 121),Z7197,(R u121 (R u113 Z2548 113) 121),(R u121 (R u113 Z2548 113) 121)⟩,Z3761⟩,⟨⟨Z638,(R Z5163 u84 84),Z638,Z638⟩,⟨Z1817,(R Z5785 u127 127),Z1817,Z1817⟩,⟨Z2709,Z7480,Z2709,Z2709⟩,(R (R (R Z4058 u14 14) u26 26) u90 90)⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5305 u22 22),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1977,(R Z6783 u28 28),Z1977,Z1977⟩,⟨(R u57 Z3021 57),(R (R Z7629 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4486⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4848 u127 127),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u71 Z1175 71),(R (R Z5405 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,(R (R Z7005 u44 44) u108 108),Z2295,Z2295⟩,⟨Z3524,(R (R Z7819 u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z518,(R (R (R Z5076 u26 26) u84 84) u90 90),Z518,Z518⟩,⟨(R u65 Z1698 65),(R (R Z5580 u29 29) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,(R (R Z7274 u44 44) u108 108),Z2619,Z2619⟩,Z3806⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5184 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1848,Z5812,Z1848,Z1848⟩,⟨Z2826,Z7515,Z2826,Z2826⟩,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨Z954,(R (R (R Z5329 u26 26) u29 29) u90 90),Z954,Z954⟩,⟨(R u71 Z2018 71),Z6807,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7692 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4590⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31425 ok31425)
