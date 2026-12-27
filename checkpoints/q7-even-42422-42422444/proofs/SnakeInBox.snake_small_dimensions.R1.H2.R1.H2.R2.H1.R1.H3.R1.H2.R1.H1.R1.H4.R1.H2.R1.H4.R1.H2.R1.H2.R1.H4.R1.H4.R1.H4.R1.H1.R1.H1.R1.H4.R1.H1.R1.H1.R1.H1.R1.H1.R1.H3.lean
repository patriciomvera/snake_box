import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s16158 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116560447045686) (lf 155653) (lf 155653)) (lf 12416491657) (lf 66526426882073) (lf 3424633)) (node (node (lf 112711552966797) (lf 123159530176596) (lf 112711552966797) (lf 112711552966797)) (lf 3959857203) (lf 1035953273856082082) (lf 131950724382778)) (node (node (lf 117110136348821) (lf 6493947543058389352456) (lf 117110136348821) (lf 117110136348821)) (lf 1564735) (lf 974931) (lf 9150620972045170425880)) (node (node (lf 990878240020267148) (lf 7969669061156398088212) (lf 990878240020267148) (lf 990878240020267148)) (lf 130306155323589) (lf 3277083) (lf 94563771826220))) (node (node (node (lf 1597603) (lf 1026926274868150330) (lf 1597603) (lf 1597603)) (lf 95668988559498) (lf 122610245066907) (lf 954846693215076376)) (node (node (lf 7600842271574581133446) (lf 125359358771296) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1098977826827436180) (lf 61029942616135) (lf 15436177510)) (node (node (lf 819742003801809030) (lf 7305649318299359805448) (lf 819742003801809030) (lf 819742003801809030)) (lf 12953567416) (lf 2007221) (lf 8043591149838238384156)) (node (node (lf 87045020344130017658339344) (lf 101165136347158) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 14966972615) (lf 3227975) (lf 11543593004))) (node (node (node (lf 73735) (lf 1117019159478976570) (lf 73735) (lf 73735)) (lf 1062946280693858444) (lf 53332690034775) (lf 94567328825388)) (node (node (lf 14027202705) (lf 1080980466318360660) (lf 14027202705) (lf 14027202705)) (lf 9076653868811560468630) (lf 1630363545429098538) (lf 774702702684110872)) (node (node (lf 101715094462601) (lf 7453277314084833198088) (lf 101715094462601) (lf 101715094462601)) (lf 117111747289221) (lf 206716307161176) (lf 85767678803996)) (node (node (lf 15369281699) (lf 7969759141945038684196) (lf 15369281699) (lf 15369281699)) (lf 1080987069898670224) (lf 3490139) (lf 864790091615698996))) (node (node (node (lf 221195) (lf 1026926274868330560) (lf 221195) (lf 221195)) (lf 1450033) (lf 1585320401054597152) (lf 1080962875944468532)) (node (node (lf 46732801155093) (lf 6272559592575707807752) (lf 46732801155093) (lf 46732801155093)) (lf 16711622809) (lf 16175194319) (lf 112160387203096)) (node (node (lf 120407060603027) (lf 7305604284502109274124) (lf 120407060603027) (lf 120407060603027)) (lf 58829979623499) (lf 3318163) (lf 10469851164)) (node (node (lf 56628540203047) (lf 7969876242132420296752) (lf 56628540203047) (lf 56628540203047)) (lf 119311307530389) (lf 3441003) (lf 8855392017465150701620)))) (node (node (node (node (lf 1106053) (lf 12214681654) (lf 1106053) (lf 1106053)) (lf 96768164659336) (lf 136904298930389) (lf 3539321)) (node (node (lf 1187979) (lf 131955623329876) (lf 1187979) (lf 1187979)) (lf 12148170899) (lf 1603338648727339044) (lf 12885426187)) (node (node (lf 7822230220957885309074) (lf 7674539163777948139528) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 106115691372719) (lf 2007251) (lf 7084324429206577840156)) (node (node (lf 2080595991) (lf 7305604288900155785236) (lf 2080595991) (lf 2080595991)) (lf 8707854109071898132620) (lf 3309861) (lf 105564659515436))) (node (node (node (lf 2483101701) (lf 704570) (lf 2483101701) (lf 2483101701)) (lf 26941055131661) (lf 990912328639266970) (lf 864776899690758172)) (node (node (lf 3288473613) (lf 126459138850916) (lf 3288473613) (lf 3288473613)) (lf 11437512784544503578646) (lf 131407143526567) (lf 16644137080)) (node (node (lf 13745439023113) (lf 7453232278088559411208) (lf 13745439023113) (lf 13745439023113)) (lf 13356277955) (lf 8121147447) (lf 8855247889082935050268)) (node (node (lf 11476967587) (lf 82470351667222) (lf 11476967587) (lf 11476967587)) (lf 62128917192781) (lf 3178833) (lf 8265096202707324796972))) (node (node (node (lf 1122439) (lf 12885606464) (lf 1122439) (lf 1122439)) (lf 4228243499) (lf 15101321435) (lf 1035922481624170540)) (node (node (lf 10403094675) (lf 9150666044325327929434) (lf 10403094675) (lf 10403094675)) (lf 12953526455) (lf 16175177901) (lf 774702704563159064)) (node (node (lf 119309428007049) (lf 7453340364479616499720) (lf 119309428007049) (lf 119309428007049)) (lf 954875284410613892) (lf 1121531563521802424) (lf 864776896133988380)) (node (node (lf 11611185285) (lf 7453250308979743342630) (lf 11611185285) (lf 11611185285)) (lf 6107603027) (lf 3408225) (lf 12080300084))) (node (node (node (lf 1269899) (lf 9150620994035402981440) (lf 1269899) (lf 1269899)) (lf 12953460911) (lf 123709958095056) (lf 12214951990)) (node (node (lf 117108257235091) (lf 666607518621007880) (lf 117108257235091) (lf 117108257235091)) (lf 3959775259) (lf 1974385) (lf 126454038577176)) (node (node (lf 1286173) (lf 909804095509102604) (lf 1286173) (lf 1286173)) (lf 981897982156300426) (lf 3227913) (lf 9150666010240467468316)) (node (node (lf 15503515811) (lf 972891881070067792) (lf 15503515811) (lf 15503515811)) (lf 9003002018649834406036) (lf 3408241) (lf 8855446060660679245876)))) (node (node (node (node (lf 1597573) (lf 8412670160794827784246) (lf 1597573) (lf 1597573)) (lf 1400875) (lf 123159866671256) (lf 3383707)) (node (node (lf 1695889) (lf 15435874390) (lf 1695889) (lf 1695889)) (lf 1482805) (lf 130307497435301) (lf 13691314252)) (node (node (lf 47832447000599) (lf 891787497707929608) (lf 47832447000599) (lf 47832447000599)) (lf 12953575583) (lf 2023603) (lf 8412490002516081475612)) (node (node (lf 12819095707) (lf 891794094777696276) (lf 12819095707) (lf 12819095707)) (lf 7449747535) (lf 3244331) (lf 864785693569187884))) (node (node (node (lf 10000343173) (lf 15435874362) (lf 10000343173) (lf 10000343173)) (lf 26941055082509) (lf 14832853149) (lf 1116978478555529244)) (node (node (lf 5435957257) (lf 15435907174) (lf 5435957257) (lf 5435957257)) (lf 105015642841239) (lf 1108016365720617126) (lf 136348770959466)) (node (node (lf 48929945346057) (lf 828755799051681800) (lf 48929945346057) (lf 48929945346057)) (lf 15235375299) (lf 16712130791) (lf 7527091322972686172188)) (node (node (lf 12013854883) (lf 972859989864153110) (lf 12013854883) (lf 12013854883)) (lf 132506252353743) (lf 3473749) (lf 864790088797077556))) (node (node (node (lf 1122313) (lf 126456722931776) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 14967070927) (lf 98965375107124)) (node (node (lf 12013723795) (lf 6051162634893771505672) (lf 12013723795) (lf 12013723795)) (lf 16711622839) (lf 1080994217999302828) (lf 8486313005409049673752)) (node (node (lf 7969822186296669536392) (lf 7969885227341442498568) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12027664488512300269574) (lf 16577847487) (lf 8855301932278463594524)) (node (node (lf 15369281669) (lf 828759099868315690) (lf 15369281669) (lf 15369281669)) (lf 14295916691) (lf 3375461) (lf 126455917625396))) (node (node (node (lf 42333143932933) (lf 119860458373196) (lf 42333143932933) (lf 42333143932933)) (lf 16174686381) (lf 6913040483) (lf 105562444922938)) (node (node (lf 86321931657349) (lf 6493929528659879837704) (lf 86321931657349) (lf 86321931657349)) (lf 483373) (lf 1657386792259289136) (lf 9150503878454858579992)) (node (node (lf 15944730714125) (lf 7969759128750899150860) (lf 15944730714125) (lf 15944730714125)) (lf 44535388921925) (lf 3162383) (lf 819749694074175532)) (node (node (lf 11879637157) (lf 936856481612562500) (lf 11879637157) (lf 11879637157)) (lf 52232641372183) (lf 3359091) (lf 1026920777309962294)))) (node (node (node (node (lf 1335435) (lf 12885426234) (lf 1335435) (lf 1335435)) (lf 90067113590792198824411146) (lf 52232909840411) (lf 810731505138958360)) (node (node (lf 1695879) (lf 125358956118106) (lf 1695879) (lf 1695879)) (lf 101716973625493) (lf 9003074083391570215076) (lf 14630871130)) (node (node (lf 100615985504407) (lf 6125057697579801018376) (lf 100615985504407) (lf 100615985504407)) (lf 1581121) (lf 1108019663920054450) (lf 7084360458003596869660)) (node (node (lf 14966841503) (lf 972878684514615316) (lf 14966841503) (lf 14966841503)) (lf 14966989007) (lf 3350935) (lf 119858310889516))) (node (node (node (lf 11074117765) (lf 1008918473160097850) (lf 11074117765) (lf 11074117765)) (lf 792728653582860428) (lf 14832804045) (lf 864785695783780396)) (node (node (lf 11879456909) (lf 136355548954736) (lf 11879456909) (lf 11879456909)) (lf 9076653869361651925158) (lf 66528037642343) (lf 7084252369413516525592)) (node (node (lf 10330573015638421454868) (lf 7674611221371986198536) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 117111747289283) (lf 16577781943) (lf 8412535038512355262492)) (node (node (lf 8338730055520019054755) (lf 882790196339834906) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 132506252353681) (lf 3359067) (lf 105565196386356))) (node (node (node (lf 10268844169) (lf 954868679890862144) (lf 10268844169) (lf 10268844169)) (lf 16040452267) (lf 53332690018385) (lf 981883683873701940)) (node (node (lf 7748434236364146507923) (lf 7010393326728413020168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416622745) (lf 61030076833871) (lf 105563317338136)) (node (node (lf 50031738724379) (lf 7305577262904345001996) (lf 50031738724379) (lf 50031738724379)) (lf 126457193447558) (lf 16510730430) (lf 119857237147676)) (node (node (lf 125906229436549) (lf 7969876238833885413418) (lf 125906229436549) (lf 125906229436549)) (lf 1531272257522515988) (lf 3506533) (lf 7822338320538517733428))) (node (node (node (lf 95118293082253) (lf 131955086458956) (lf 95118293082253) (lf 95118293082253)) (lf 16174686353) (lf 15369789635) (lf 123154631229498)) (node (node (lf 117108257235077) (lf 7969669054559328321544) (lf 117108257235077) (lf 117108257235077)) (lf 532509) (lf 132507124990128) (lf 9150539907251877609496)) (node (node (lf 121506572181645) (lf 7969876222341210996748) (lf 121506572181645) (lf 121506572181645)) (lf 1495237412451287052) (lf 3293455) (lf 864785690750566444)) (node (node (lf 11879637129) (lf 972891875701358672) (lf 11879637129) (lf 11879637129)) (lf 66526426882133) (lf 3506547) (lf 864791189785149494))))) (node (node (node (node (node (lf 286725) (lf 12214517814) (lf 286725) (lf 286725)) (lf 12416589961) (lf 66526963769429) (lf 3449251)) (node (node (lf 7526974222789667537028) (lf 125358553464916) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 3959873587) (lf 1876069) (lf 136348770959418)) (node (node (lf 117110136283269) (lf 7010456377123196321800) (lf 117110136283269) (lf 117110136283269)) (lf 35738356244535) (lf 811091) (lf 9150666008041444212760)) (node (node (lf 120956816359564) (lf 675621314945531924) (lf 120956816359564) (lf 120956816359564)) (lf 114912724033677) (lf 3293467) (lf 981879282807029804))) (node (node (node (lf 7158066364012550996100) (lf 105560230330426) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1417261) (lf 999920078253867210) (lf 774704907143184412)) (node (node (lf 1187857) (lf 126458870415456) (lf 1187857) (lf 1187857)) (lf 1098979476296204436) (lf 57731273252903) (lf 1138794)) (node (node (lf 819742003734659206) (lf 6272640657369000624136) (lf 819742003734659206) (lf 819742003734659206)) (lf 12953567408) (lf 2023543) (lf 8264952078723155656732)) (node (node (lf 2617548835) (lf 909809593067241494) (lf 2617548835) (lf 2617548835)) (lf 16040714439) (lf 3293511) (lf 131952938975276))) (node (node (node (lf 188423) (lf 1117024657037197370) (lf 188423) (lf 188423)) (lf 3288719403) (lf 12913153249393488019486) (lf 981879286095626284)) (node (node (lf 1543675923) (lf 1117009263874195540) (lf 1543675923) (lf 1543675923)) (lf 106115288719541) (lf 1630361895557480490) (lf 7084324427007554584600)) (node (node (lf 119307280507017) (lf 891813890416492552) (lf 119307280507017) (lf 119307280507017)) (lf 125907840311429) (lf 206716307046488) (lf 1026906483658801180)) (node (node (lf 125905692565667) (lf 7969786163542802956324) (lf 125905692565667) (lf 125905692565667)) (lf 1080987069898653840) (lf 3244383) (lf 8855301945472603127860))) (node (node (node (lf 352267) (lf 105560230510656) (lf 352267) (lf 352267)) (lf 62126769446957) (lf 123710025179345) (lf 1116991672695062580)) (node (node (lf 46732801187861) (lf 7010429355525432049672) (lf 46732801187861) (lf 46732801187861)) (lf 9150449853405433594008) (lf 16175194287) (lf 116558433779736)) (node (node (lf 711654513434574986) (lf 7969687071156861091852) (lf 711654513434574986) (lf 711654513434574986)) (lf 99739700883462732043010058) (lf 3482023) (lf 131951865233436)) (node (node (lf 10847144907794593103878) (lf 891817192172601406) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 119311307415701) (lf 3457387) (lf 1008905279020646452)))) (node (node (node (node (lf 1138821) (lf 131953610063926) (lf 1138821) (lf 1138821)) (lf 101166211170440) (lf 123709622493337) (lf 3187075)) (node (node (lf 1187975) (lf 136353669906516) (lf 1187975) (lf 1187975)) (lf 12282388643) (lf 1603338648727093284) (lf 12886040640)) (node (node (lf 7822230218758660702340) (lf 765686706262507528) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106115691372703) (lf 2007219) (lf 94568469331996)) (node (node (lf 4228112411) (lf 7969687075554907602964) (lf 4228112411) (lf 4228112411)) (lf 8707854107422429315212) (lf 3211559) (lf 7822284272944942678060))) (node (node (node (lf 4630585349) (lf 14630469690) (lf 4630585349) (lf 4630585349)) (lf 3020251173) (lf 15101305051) (lf 10470088732)) (node (node (lf 5435957261) (lf 15301689444) (lf 5435957261) (lf 5435957261)) (lf 105015777091751) (lf 1108016365720846502) (lf 126452897726550)) (node (node (lf 48929945346069) (lf 8191102041038283653128) (lf 48929945346069) (lf 48929945346069)) (lf 13624713411) (lf 7986798647) (lf 819740897981153308)) (node (node (lf 12013838499) (lf 972878684648833046) (lf 12013838499) (lf 12013838499)) (lf 12396716465226540220432) (lf 3375445) (lf 7084369478396991160372))) (node (node (node (lf 1237127) (lf 119859653066816) (lf 1237127) (lf 1237127)) (lf 7449468971) (lf 123710025195679) (lf 1116987274648551468)) (node (node (lf 12013707411) (lf 9150666047623862812768) (lf 12013707411) (lf 12013707411)) (lf 106115288719513) (lf 15906676941) (lf 810731499703140376)) (node (node (lf 828746454143238280) (lf 7674701293364533772296) (lf 828746454143238280) (lf 828746454143238280)) (lf 1026932878448541828) (lf 1941725) (lf 8412580074508629049372)) (node (node (lf 15369347237) (lf 8781415882289246978086) (lf 15369347237) (lf 15369347237)) (lf 6107619411) (lf 3440993) (lf 119858847760436))) (node (node (node (lf 1400971) (lf 9150666030031676768320) (lf 1400971) (lf 1400971)) (lf 16174686383) (lf 123709958062288) (lf 100064618528822)) (node (node (lf 99516339626131) (lf 5682272789415183171592) (lf 99516339626131) (lf 99516339626131)) (lf 34638576050203) (lf 62129454063665) (lf 131951596797976)) (node (node (lf 18143888236565) (lf 972854491231813644) (lf 18143888236565) (lf 18143888236565)) (lf 981896882577490058) (lf 3195149) (lf 6715425585324827770924)) (node (node (lf 12282355879) (lf 118759604682840) (lf 12282355879) (lf 12282355879)) (lf 9003002017000365523092) (lf 3441009) (lf 864791188308705334)))) (node (node (node (node (lf 1204359) (lf 1026920777310191670) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 1117015867454554264) (lf 136348770959367)) (node (node (lf 1302667) (lf 868438) (lf 1302667) (lf 1302667)) (lf 3557187621) (lf 1099008066820260036) (lf 13691347020)) (node (node (lf 84023517438318590189256710) (lf 936823494652723208) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819292335) (lf 1859795) (lf 9150359765465805717532)) (node (node (lf 14966579355) (lf 909808493555613716) (lf 14966579355) (lf 14966579355)) (lf 5302214727) (lf 3309867) (lf 112161729380396))) (node (node (node (lf 11074084997) (lf 868410) (lf 11074084997) (lf 11074084997)) (lf 130303739125901) (lf 15101305045) (lf 810742500255236140)) (node (node (lf 3288604689) (lf 131956831289446) (lf 3288604689) (lf 3288604689)) (lf 100617327796375) (lf 9076870067985174806694) (lf 1117024658312331376)) (node (node (lf 18143619751945) (lf 7010528434717234380808) (lf 18143619751945) (lf 18143619751945)) (lf 8338874188302428700867) (lf 16712130743) (lf 7822239228152575868956)) (node (node (lf 15235080355) (lf 101165404782618) (lf 15235080355) (lf 15235080355)) (lf 132506252353741) (lf 3490133) (lf 12080070708))) (node (node (node (lf 9739988966106397196292) (lf 12885770304) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040468655) (lf 14967070879) (lf 12080701492)) (node (node (lf 14161207443) (lf 6124949611188743929864) (lf 14161207443) (lf 14161207443)) (lf 12953526453) (lf 1957999) (lf 864774695634288664)) (node (node (lf 972878684850667656) (lf 972852293282758664) (lf 972878684850667656) (lf 972878684850667656)) (lf 12027736546106338197510) (lf 16577716415) (lf 112160655638556)) (node (node (lf 99517413499013) (lf 7969786166841337839658) (lf 99517413499013) (lf 99517413499013)) (lf 14698569923) (lf 3391845) (lf 12080463924))) (node (node (node (lf 80999653353768227677749252) (lf 125358016593996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 132504104607917) (lf 7181475939) (lf 1105978)) (node (node (lf 99516339658901) (lf 828744803935240200) (lf 99516339658901) (lf 99516339658901)) (lf 483357) (lf 132507191877809) (lf 8412670144302153367576)) (node (node (lf 1946378261) (lf 7969786150348663422988) (lf 1946378261) (lf 1946378261)) (lf 44535388921869) (lf 3211535) (lf 7084369473998944649260)) (node (node (lf 12416508069) (lf 972885278631592004) (lf 12416508069) (lf 12416508069)) (lf 103367511432038939215151126) (lf 3391859) (lf 105565330604086)))) (node (node (node (node (lf 1597579) (lf 954868679756480570) (lf 1597579) (lf 1597579)) (lf 90068884478223274941366282) (lf 1558297154224275530) (lf 83572212318232)) (node (node (lf 1433759) (lf 126458467762266) (lf 1433759) (lf 1433759)) (lf 1098979476296319140) (lf 1099008066820014244) (lf 15033491552)) (node (node (lf 6715326495144419672198) (lf 6272631650169745866760) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4362477601) (lf 2040053) (lf 98966515908636)) (node (node (lf 35736342749209) (lf 972858890352525332) (lf 35736342749209) (lf 35736342749209)) (lf 16040730831) (lf 3547567) (lf 123156845821996))) (node (node (node (lf 13221601413) (lf 1080976068271767610) (lf 13221601413) (lf 13221601413)) (lf 1062946280693907620) (lf 14832803997) (lf 11543830572)) (node (node (lf 14026940557) (lf 954875276960628812) (lf 14026940557) (lf 14026940557)) (lf 9076653869361651925142) (lf 66528037642341) (lf 85772107743256)) (node (node (lf 10330573015638421454856) (lf 8191120055436793167880) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 125907840311491) (lf 2039929) (lf 864776894657544220)) (node (node (lf 1351717) (lf 118759604551712) (lf 1351717) (lf 1351717)) (lf 1080987069898670284) (lf 3391835) (lf 7822284277342989189172))) (node (node (node (lf 684626317392527492) (lf 8265096213702441074752) (lf 684626317392527492) (lf 684626317392527492)) (lf 12819226791) (lf 53332689952801) (lf 1026919680415924276)) (node (node (lf 1220629) (lf 7305541231908302716936) (lf 1220629) (lf 1220629)) (lf 16711622837) (lf 61030076833839) (lf 7822284261949826400280)) (node (node (lf 85231410240267290920763402) (lf 7453151215494289850380) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 126457663250566) (lf 16510599358) (lf 123155772080156)) (node (node (lf 8412526040113556504708) (lf 7453376411968333201450) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1531270608053633044) (lf 3539301) (lf 918833285802065972))) (node (node (node (lf 112710479126669) (lf 136353133035596) (lf 112710479126669) (lf 112710479126669)) (lf 8855301943827497320592) (lf 15369789603) (lf 125353654517818)) (node (node (lf 117110136316053) (lf 675614717875765256) (lf 117110136316053) (lf 117110136316053)) (lf 434221) (lf 132507124760752) (lf 1116976278525362200)) (node (node (lf 86321998758028) (lf 972854492306014220) (lf 86321998758028) (lf 86321998758028)) (lf 130306155323595) (lf 3326223) (lf 11543199788)) (node (node (lf 12416508041) (lf 999917871512141912) (lf 12416508041) (lf 12416508041)) (lf 48934106603545) (lf 3252619) (lf 8265006136212335362102))))) (node (node (node (node (node (lf 286739) (lf 125356540198966) (lf 286739) (lf 286739)) (lf 828759099600830600) (lf 66526426865689) (lf 3473785)) (node (node (lf 7527046280383705464964) (lf 126458065109076) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12282405043) (lf 57731139018789) (lf 12885426183)) (node (node (lf 6641530511650192507012) (lf 7305604282303086018568) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35738356244527) (lf 1666396739890462770) (lf 6641602571436743295004)) (node (node (lf 2214846487) (lf 693635708623208468) (lf 2214846487) (lf 2214846487)) (lf 130306155323533) (lf 3178785) (lf 1026915279751823404))) (node (node (node (lf 872488965) (lf 13690830906) (lf 872488965) (lf 872488965)) (lf 26941055131685) (lf 999920078253867162) (lf 810733704162213916)) (node (node (lf 1140957193) (lf 15033253984) (lf 1140957193) (lf 1140957193)) (lf 1499191) (lf 108203214782563847118798918) (lf 16107266160)) (node (node (lf 1253401) (lf 828753600028393480) (lf 1253401) (lf 1253401)) (lf 12953518256) (lf 8121147495) (lf 8486313007608072929308)) (node (node (lf 2885984291) (lf 972859988789952534) (lf 2885984291) (lf 2885984291)) (lf 16040845519) (lf 3342667) (lf 136350985551916))) (node (node (node (lf 319495) (lf 112163071557696) (lf 319495) (lf 319495)) (lf 4228259887) (lf 12913148743045081579550) (lf 1008900883859898412)) (node (node (lf 1812127763) (lf 9150593983432754987092) (lf 1812127763) (lf 1812127763)) (lf 12416639157) (lf 16175177957) (lf 94568200896536)) (node (node (lf 119307280490633) (lf 972878683709308936) (lf 119307280490633) (lf 119307280490633)) (lf 125908377182341) (lf 136905708437720) (lf 105563585773596)) (node (node (lf 125906229436579) (lf 972867686445547556) (lf 125906229436579) (lf 125906229436579)) (lf 1728595) (lf 3318163) (lf 112162266251316))) (node (node (node (lf 614411) (lf 8412724209487914467392) (lf 614411) (lf 614411)) (lf 62126769446929) (lf 123709890961617) (lf 1116991672963498036)) (node (node (lf 86321931657363) (lf 7305577260705321746440) (lf 86321931657363) (lf 86321931657363)) (lf 4228341787) (lf 16040911055) (lf 10201251864)) (node (node (lf 981871590655615114) (lf 101164465258508) (lf 981871590655615114) (lf 981871590655615114)) (lf 120410416455883) (lf 3514795) (lf 136349911810076)) (node (node (lf 10847144912193109417990) (lf 909834889216999492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 121510330671253) (lf 3244399) (lf 1080962874132316212)))) (node (node (node (node (lf 1204357) (lf 136351656640566) (lf 1204357) (lf 1204357)) (lf 101166882275464) (lf 136903762026649) (lf 3219847)) (node (node (lf 1302673) (lf 14630469718) (lf 1302673) (lf 1302673)) (lf 12282388627) (lf 130307497681093) (lf 1035933476740448320)) (node (node (lf 7822230220957683957892) (lf 792708304429383688) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953575607) (lf 2023651) (lf 7822194192156302082076)) (node (node (lf 6375596055) (lf 747678904554356756) (lf 6375596055) (lf 6375596055)) (lf 8707854109071898083468) (lf 3309863) (lf 864785692227010604))) (node (node (node (lf 2483134469) (lf 15033172026) (lf 2483134469) (lf 2483134469)) (lf 24741897609229) (lf 14832853205) (lf 954848892238331932)) (node (node (lf 2214731785) (lf 131956697071716) (lf 2214731785) (lf 2214731785)) (lf 105015777091735) (lf 1071983720075411622) (lf 126453166194790)) (node (node (lf 18143619768329) (lf 8781397851398063046664) (lf 18143619768329) (lf 18143619768329)) (lf 14161584323) (lf 7986667575) (lf 7084369465202851627036)) (node (node (lf 15235063971) (lf 882787997316579350) (lf 15235063971) (lf 15235063971)) (lf 123709085573325) (lf 3391829) (lf 100067638165556))) (node (node (node (lf 1368199) (lf 123158187999296) (lf 1368199) (lf 1368199)) (lf 4228243495) (lf 15101321423) (lf 1116987274916986924)) (node (node (lf 14161191059) (lf 1103500669115629636) (lf 14161191059) (lf 14161191059)) (lf 136902151184567) (lf 15906676909) (lf 7084360455804573614104)) (node (node (lf 972861642219094152) (lf 7305793433487435923464) (lf 972861642219094152) (lf 972861642219094152)) (lf 1026937276964839556) (lf 16376496348) (lf 8486367050803601473564)) (node (node (lf 12148056197) (lf 855785095410728998) (lf 12148056197) (lf 12148056197)) (lf 14698586323) (lf 3490145) (lf 123157382692916))) (node (node (node (lf 1663115) (lf 116561923440716) (lf 1663115) (lf 1663115)) (lf 12953460909) (lf 123709823844560) (lf 1035927979182309430)) (node (node (lf 117108525670547) (lf 6124994647185017716744) (lf 117108525670547) (lf 117108525670547)) (lf 532539) (lf 1657386792662138960) (lf 136349643374616)) (node (node (lf 18143888236557) (lf 7969732107153134878732) (lf 18143888236557) (lf 18143888236557)) (lf 981897982089117834) (lf 3260685) (lf 7084360466799689891884)) (node (node (lf 15503646887) (lf 882809987549134910) (lf 15503646887) (lf 15503646887)) (lf 9003002018649834291348) (lf 3457393) (lf 12214288438)))) (node (node (node (node (lf 1335431) (lf 1035927976699150390) (lf 1335431) (lf 1335431)) (lf 58827831894059) (lf 136354006204568) (lf 702645114081869848)) (node (node (lf 1433739) (lf 16107044950) (lf 1433739) (lf 1433739)) (lf 1387137825643986964) (lf 1099008066820260004) (lf 14228185172)) (node (node (lf 84023517546408279781031942) (lf 972852292208558088) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819292319) (lf 1859763) (lf 6715425576528734748700)) (node (node (lf 12819095703) (lf 972858889278324756) (lf 12819095703) (lf 12819095703)) (lf 7449862223) (lf 3522869) (lf 116559775957036))) (node (node (node (lf 13221568645) (lf 16107044922) (lf 13221568645) (lf 13221568645)) (lf 130304007577741) (lf 15101305037) (lf 819749699509993516)) (node (node (lf 5436088337) (lf 136354877866086) (lf 5436088337) (lf 5436088337)) (lf 105015642742935) (lf 62129454243941) (lf 6346382606463792283672)) (node (node (lf 48929945329673) (lf 7305676339897124077576) (lf 48929945329673) (lf 48929945329673)) (lf 1613893) (lf 2023655) (lf 819740899860201500)) (node (node (lf 12013887651) (lf 891797393312579610) (lf 12013887651) (lf 12013887651)) (lf 123709085556881) (lf 3408215) (lf 1008905279020417076))) (node (node (node (lf 1188959098322862084) (lf 131954281152576) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11745452199) (lf 1008928926708908190) (lf 12080734260)) (node (node (lf 12013756563) (lf 6272523563778688778248) (lf 12013756563) (lf 12013756563)) (lf 106115288703129) (lf 62129856929895) (lf 10201022488)) (node (node (lf 972878684850651272) (lf 666609712812425228) (lf 972878684850651272) (lf 972878684850651272)) (lf 98531217821735768159698950) (lf 16040845503) (lf 116558702215196)) (node (node (lf 125906229502117) (lf 891813892698193962) (lf 125906229502117) (lf 125906229502117)) (lf 14698569875) (lf 3424613) (lf 131953475846196))) (node (node (node (lf 81000834017446539126980612) (lf 126457528238156) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12953460881) (lf 7181492323) (lf 1138746)) (node (node (lf 117108525703317) (lf 7010438362724686807048) (lf 117108525703317) (lf 117108525703317)) (lf 532533) (lf 132507057660081) (lf 8486457120597125791768)) (node (node (lf 18143888187405) (lf 882806691430170636) (lf 18143888187405) (lf 18143888187405)) (lf 42336231399437) (lf 3244303) (lf 100067101294636)) (node (node (lf 11208532105) (lf 972886378143219782) (lf 11208532105) (lf 11208532105)) (lf 1777753) (lf 3424627) (lf 7527136373262611120182)))) (node (node (node (node (lf 1335443) (lf 105558888153146) (lf 1335443) (lf 1335443)) (lf 783720904639398026) (lf 1558297154224275482) (lf 10201653272)) (node (node (lf 1695903) (lf 14630600794) (lf 1695903) (lf 1695903)) (lf 1098979476296319124) (lf 1892455) (lf 15301959780)) (node (node (lf 711652314142883974) (lf 6493992579054663139336) (lf 711652314142883974) (lf 711652314142883974)) (lf 106115624272048) (lf 2007269) (lf 7527082315773431414812)) (node (node (lf 35736342732825) (lf 693636808134836246) (lf 35736342732825) (lf 35736342732825)) (lf 14966972619) (lf 3162439) (lf 125355869110316))) (node (node (node (lf 13221666949) (lf 7114244154) (lf 13221666949) (lf 13221666949)) (lf 1062946280693907596) (lf 14832738461) (lf 11543863340)) (node (node (lf 11879456905) (lf 1026937269984608340) (lf 11879456905) (lf 11879456905)) (lf 9076626847213796245654) (lf 61030076604459) (lf 8486204919017992585240)) (node (node (lf 84122774184073) (lf 8781415865796572561416) (lf 84122774184073) (lf 84122774184073)) (lf 125908377182403) (lf 1693419988264484952) (lf 10469457948)) (node (node (lf 10773132750418740527108) (lf 118754235842592) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1008921229322190992) (lf 3440987) (lf 864790090273521716))) (node (node (node (lf 1138699) (lf 8412670166292385923136) (lf 1138699) (lf 1138699)) (lf 16040452263) (lf 1585320401457315920) (lf 1035926879670681652)) (node (node (lf 29139004497941) (lf 7674476113383164837896) (lf 29139004497941) (lf 29139004497941)) (lf 12953526425) (lf 13503516619794991923246) (lf 864774697110732824)) (node (node (lf 85232590831888008332066826) (lf 7969660049559096819724) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1663051) (lf 15973728446) (lf 125354795368476)) (node (node (lf 1368103) (lf 8781541985277836836906) (lf 1368103) (lf 1368103)) (lf 1531272257522401300) (lf 3457383) (lf 8265096207105371308084))) (node (node (node (lf 95118293049477) (lf 14227783764) (lf 95118293049477) (lf 95118293049477)) (lf 1466419) (lf 15504007363) (lf 126453166161978)) (node (node (lf 99516339626117) (lf 6125012661583527231496) (lf 99516339626117) (lf 99516339626117)) (lf 434205) (lf 132506990543024) (lf 9150593950447406153752)) (node (node (lf 120956816408724) (lf 5682272796012252938260) (lf 120956816408724) (lf 120956816408724)) (lf 130305886871749) (lf 3326231) (lf 918828887084318764)) (node (node (lf 12416589989) (lf 1071975465952804952) (lf 12416589989) (lf 12416589989)) (lf 66526963769431) (lf 3375481) (lf 8412580088802280210486))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 126456051843126) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 101166882275492) (lf 66526963769369) (lf 3506553)) (node (node (lf 81605370723245044590002182) (lf 14227947604) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12148170915) (lf 1603338648727339076) (lf 12886007872)) (node (node (lf 7822122132367603810436) (lf 7453178234893030866952) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35738356244511) (lf 2023669) (lf 6715389547731715719196)) (node (node (lf 6375612447) (lf 828747003763834900) (lf 6375612447) (lf 6375612447)) (lf 130305886822541) (lf 3244321) (lf 94565114003500))) (node (node (node (lf 1409359877) (lf 14227767354) (lf 1409359877) (lf 1409359877)) (lf 3288703019) (lf 999920078253801626) (lf 85771235573788)) (node (node (lf 2214731789) (lf 136354475212896) (lf 2214731789) (lf 2214731789)) (lf 34638307581975) (lf 108203214782563847118798886) (lf 16644104312)) (node (node (lf 18143619768341) (lf 7010510420318724866056) (lf 18143619768341) (lf 18143619768341)) (lf 5033746499) (lf 8121147479) (lf 810733701947621404)) (node (node (lf 2886000675) (lf 999881586956828694) (lf 2886000675) (lf 2886000675)) (lf 1712209) (lf 3391821) (lf 954857684774584364))) (node (node (node (lf 581639) (lf 116561118134336) (lf 581639) (lf 581639)) (lf 3154468903) (lf 123710025195727) (lf 1026915282100977708)) (node (node (lf 10134659219) (lf 1117024657037197398) (lf 10134659219) (lf 10134659219)) (lf 101717107974297) (lf 16175177933) (lf 7822194189957278826520)) (node (node (lf 119309428007061) (lf 7305766411889671651336) (lf 119309428007061) (lf 119309428007061)) (lf 1026937276964839618) (lf 136905708437688) (lf 7822284264148849655836)) (node (node (lf 12148121765) (lf 828755801064947750) (lf 12148121765) (lf 12148121765)) (lf 5839167571) (lf 3342687) (lf 116560312827956))) (node (node (node (lf 1155211) (lf 9150611986836148224064) (lf 1155211) (lf 1155211)) (lf 11879702701) (lf 123709958095064) (lf 100064886734902)) (node (node (lf 99516071190675) (lf 7969660047360073564168) (lf 99516071190675) (lf 99516071190675)) (lf 3959840795) (lf 1080995317645164718) (lf 123155503644696)) (node (node (lf 981871590588432522) (lf 891789696731185164) (lf 981871590588432522) (lf 981871590588432522)) (lf 927853687049044106) (lf 3178761) (lf 8486457122796149047324)) (node (node (lf 12282290339) (lf 936859785516154954) (lf 12282290339) (lf 12282290339)) (lf 9003002018649834406084) (lf 3285391) (lf 8486511179185817124916)))) (node (node (node (node (lf 1335429) (lf 954863182332723254) (lf 1335429) (lf 1335429)) (lf 101166882259080) (lf 136354476007636) (lf 3416479)) (node (node (lf 1433745) (lf 15033172054) (lf 1433745) (lf 1433745)) (lf 819754100241744018) (lf 125909316706469) (lf 1116998270033264704)) (node (node (lf 7822230220957885309060) (lf 101164196823048) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12953575599) (lf 2023635) (lf 774704903586414620)) (node (node (lf 10671579287) (lf 101165002129428) (lf 10671579287) (lf 10671579287)) (lf 6376005711) (lf 3195179) (lf 8412580083304722071596))) (node (node (node (lf 9463472261) (lf 15301640250) (lf 9463472261) (lf 9463472261)) (lf 3288703013) (lf 14832853197) (lf 1080949681536499740)) (node (node (lf 3288473609) (lf 136354743648356) (lf 3288473609) (lf 3288473609)) (lf 105015642841255) (lf 1108012517094375590) (lf 1117019160754192486)) (node (node (lf 48930482233367) (lf 6494019600652427411464) (lf 48930482233367) (lf 48930482233367)) (lf 15235326147) (lf 2040055) (lf 100066027552796)) (node (node (lf 11476983971) (lf 7969930271034297679894) (lf 11476983971) (lf 11476983971)) (lf 132505178595533) (lf 3424597) (lf 8412535051706494795828))) (node (node (node (lf 1630343) (lf 125357211287616) (lf 1630343) (lf 1630343)) (lf 11879702699) (lf 15101321375) (lf 819754097556504628)) (node (node (lf 10403111059) (lf 630578716770140168) (lf 10403111059) (lf 10403111059)) (lf 12416639129) (lf 15906480301) (lf 98966247473176)) (node (node (lf 972878684850667668) (lf 7453376393276635529224) (lf 972878684850667668) (lf 972878684850667668)) (lf 56630687948871) (lf 16577847519) (lf 864776897476165660)) (node (node (lf 15369412773) (lf 972868785957175334) (lf 15369412773) (lf 15369412773)) (lf 14295916739) (lf 3514795) (lf 125356405981236))) (node (node (node (lf 1155085) (lf 13690912844) (lf 1155085) (lf 1155085)) (lf 11879686289) (lf 1859683) (lf 1116992772475125814)) (node (node (lf 117110136283283) (lf 6272568599774962565128) (lf 117110136283283) (lf 117110136283283)) (lf 483381) (lf 1657386792662138928) (lf 7822338305145354944536)) (node (node (lf 2214830107) (lf 828755799320117260) (lf 2214830107) (lf 2214830107)) (lf 1679437) (lf 3293453) (lf 98967589650476)) (node (node (lf 8486322024707295297670) (lf 7969930296323065118788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 52232775720983) (lf 3482023) (lf 100061329965110)))) (node (node (node (node (lf 1204363) (lf 9150666024534118629430) (lf 1204363) (lf 1204363)) (lf 58827831861283) (lf 136354476007576) (lf 774702708119928856)) (node (node (lf 1695883) (lf 16643981398) (lf 1695883) (lf 1695883)) (lf 101716973740181) (lf 1099004218327990436) (lf 1106006)) (node (node (lf 100615582834835) (lf 74773770272776) (lf 100615582834835) (lf 100615582834835)) (lf 864796144030826654) (lf 1728691) (lf 810733698726395932)) (node (node (lf 14966579351) (lf 81370840039444) (lf 14966579351) (lf 14966579351)) (lf 14027448523) (lf 3359031) (lf 11543429164))) (node (node (node (lf 10000375941) (lf 16643981370) (lf 10000375941) (lf 10000375941)) (lf 130303739076749) (lf 15101304989) (lf 94567328596012)) (node (node (lf 9731940489) (lf 16643981418) (lf 9731940489) (lf 9731940489)) (lf 7010591510958326464662) (lf 66527500755045) (lf 702645108646051864)) (node (node (lf 48930482233353) (lf 7453250292487068925960) (lf 48930482233353) (lf 48930482233353)) (lf 55531042086981) (lf 2023607) (lf 8264961085922410414108)) (node (node (lf 15235113123) (lf 972862187813208090) (lf 15235113123) (lf 15235113123)) (lf 132505178579089) (lf 3424599) (lf 98963160514612))) (node (node (node (lf 10268778629) (lf 136352327729216) (lf 10268778629) (lf 10268778629)) (lf 12819226795) (lf 1843297) (lf 954862086377865268)) (node (node (lf 14161240211) (lf 6493884492663606050824) (lf 14161240211) (lf 14161240211)) (lf 136902151184565) (lf 62129856929839) (lf 83569997725720)) (node (node (lf 1269787) (lf 828743704692031500) (lf 1269787) (lf 1269787)) (lf 113263053914246) (lf 16510730462) (lf 10469687324)) (node (node (lf 125905692565637) (lf 7453367404769078444074) (lf 125905692565637) (lf 125905692565637)) (lf 1531272257522516036) (lf 3457381) (lf 136351522422836))) (node (node (node (lf 81000834017453136398098442) (lf 13691076684) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 16174817457) (lf 15504023779) (lf 119855827861562)) (node (node (lf 99516071190661) (lf 7305586267904576503816) (lf 99516071190661) (lf 99516071190661)) (lf 532525) (lf 132507124990160) (lf 8855392002071987912728)) (node (node (lf 2214830101) (lf 909828289194442764) (lf 2214830101) (lf 2214830101)) (lf 44535388872717) (lf 3260687) (lf 819749695953223724)) (node (node (lf 12416589991) (lf 972888577166475338) (lf 12416589991) (lf 12416589991)) (lf 53332287348821) (lf 3473779) (lf 7822284278442500816950)))) (node (node (node (node (lf 1597587) (lf 1008911876090232890) (lf 1597587) (lf 1597587)) (lf 95669055742090) (lf 1558295504352788506) (lf 10201686040)) (node (node (lf 1695919) (lf 136354072559706) (lf 1695919) (lf 1695919)) (lf 9002839869819446395028) (lf 65428391796839) (lf 15436144742)) (node (node (lf 819738705199775878) (lf 7010501413119470108680) (lf 819738705199775878) (lf 819738705199775878)) (lf 106115624272048) (lf 2007253) (lf 810733700605444124)) (node (node (lf 53328528777241) (lf 828747003898052630) (lf 53328528777241) (lf 53328528777241)) (lf 16040714443) (lf 3211591) (lf 126455380754476))) (node (node (node (lf 13221798021) (lf 1117018059967332410) (lf 13221798021) (lf 13221798021)) (lf 1062944631225090188) (lf 1826911) (lf 954857688331354156)) (node (node (lf 14026940553) (lf 1035944469373567060) (lf 14026940553) (lf 14026940553)) (lf 9076653869361651826838) (lf 1630363545429098570) (lf 6641602569237720039448)) (node (node (lf 101715094462613) (lf 7010555456314998652936) (lf 101715094462613) (lf 101715094462613)) (lf 125908377247941) (lf 206716307161192) (lf 954848888547131420)) (node (node (lf 12148056227) (lf 828755800930730020) (lf 12148056227) (lf 12148056227)) (lf 1080978823360118928) (lf 3473755) (lf 8486367063997741006900))) (node (node (node (lf 106507) (lf 1008911876090413120) (lf 106507) (lf 106507)) (lf 16040583343) (lf 1585320401457315872) (lf 98965375500340)) (node (node (lf 46731190542357) (lf 5682263782215928414216) (lf 46731190542357) (lf 46731190542357)) (lf 16711688377) (lf 16175194343) (lf 864774698452910104)) (node (node (lf 120407194837147) (lf 828747003226963980) (lf 120407194837147) (lf 120407194837147)) (lf 50033081294923) (lf 3195139) (lf 126454307012636)) (node (node (lf 56628540137507) (lf 972870984980430890) (lf 56628540137507) (lf 56628540137507)) (lf 119311307530437) (lf 3391851) (lf 8486457135990288580660))) (node (node (node (lf 112711552835717) (lf 119860995244116) (lf 112711552835717) (lf 112711552835717)) (lf 3691421747) (lf 15504007331) (lf 9329000506)) (node (node (lf 117108525670533) (lf 6272586614173472079880) (lf 117108525670533) (lf 117108525670533)) (lf 368669) (lf 974947) (lf 9150611964845915668504)) (node (node (lf 120956816408716) (lf 828744804740546580) (lf 120956816408716) (lf 120956816408716)) (lf 112713566560397) (lf 3490073) (lf 954857684640153644)) (node (lf 11879620745) (lf 53332287348761) (lf 3408249) (lf 112162400469046))))))
set_option maxRecDepth 524288 in
private def p16158 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x193e177864e957f019c034843702fd2af6176868e95770bbc3324ab9802e024c0914ab785fa19424b5c17112d5233e01d8084836b06d40db85188af3018c1218578816702a405988ce837b068c0de40f785aa03dc151445988b2110a55ac4bb11652ace25c84b711592ac61e4841c955f215c17b87a4955b12ec2458aab941e14fa554c1a104112a9e52c84c0954b13bc551c5630c092a862ff85ad07b1293e1148073149e29420d2c247097a069206ac0d514812a7e01f8022953b063c0678122817308d405c808494fb10f453e4a9b86420c942f8846c95331cfc17c881a8b970fdc2e54a9788e2122254ac43708cd2a4e1368324952303cc14e4a8f838e0a6a546c0f305b20a72545c0fb05aa0a72087c4330a990426087800d02112a2624385a78b4e17821a6c4c509f90d1e1a3801106992a1e28a8498950b10b41e683e8950716b42e984870a060f5a540c3cd07d529fe0ea82a094fb02040c14a7b85aa0a8a53cc1cf054529de19f849894eb14842a64a3b87f228ea539c47b004529c613b832494df17fc2a04a6d88f611e40114a6b88060f6406d818294d30f342114a67876611a2532c4e309c202841dc846894c7138c0504a6182020a8252fc0f507d129760e7829a828f051c0be4a5b85a60a8a52cc5fb0bc1295e136831e94ab11cc261441f8792107a041c03b0105159e19383530ace0102521c4370305289e017808289e7094c279839b09cd2866267838a940703540b142bf80760afa308c19502391196232854c8c1f10ec2a6460d865a0d22301c5cf0b7a106a2fcc4e10aad17de142829a8beb131c2a645f184a206642ce45ef817a016a083c107021e032c14d45e3818e048a1adc3a106b5069611681a48bbb00841a545d58a361532021c3f100850d561aa83168b1b065409041ab8356076a2b0c03300b50d5612f8556865f16e420d421b81760e0c04241a5805a06940398a4f04350cb6197832d0a3100e601c8237057f0e1c04242b78216086621d817e82b70adc28882be822b04542c6835280eb01142b0405580c60862020c04100a90186030815a80bf017c03a421b80c6086a0aec06102b90d4e023835280e7017c0394351808e0d420f2c04706a9045602281e48087010c08a41138086044a1b1c06506c501de02f80768b9f180c2fa45b78c0616da2d3c6030ba9166e30785a68b2b166c2ca45cd8b9e17322e0c5cf0b8116ce2e785b28baf17bc2f145c78bde17722e2c5ef0bad02b630880ac8b3316642e345898b8a1622003c60d000d14162fc85048abf17dc28240ad8be21412003c55f000d014e056804100a5264e0358a26810b019c04244958a3a125214fc521053d0a8629082a086cf01b41b3436b80da0daa0f7c04d03dd08860358220843b01ac10e421f80d6087a1f4c51f07d1046e025811a8247012c091408380ce020a08ec04b0239124e28e84928937147424d44978a3a125a24cc51d09310fb628f83ec87cf147c1f343eb8a3e0faa14ec52105390a8e29082a28537148414d45498a3615220b1c06902c50d66027835886b7013c1ad41a1809a280a09fc13f12d1014e0d0805292d3031c08fc04b023d0486025812092b7133c11d460b8c1605b40b5895a8c1725a40b889928b5300bc0248a428b4b16642d24577806a28620f1c04503c5016e024805a810f15dc043459d81820e661cc80a08ae309ac05045678b3a159a1b4c06d06d10db6036836c8757021c2b8860b0b520eaa2bdc57b010d15862b081e28be7183c2f98504948b001c0438a450abd164e2e285928b0f012c0cb811c8ae715cc043425580d609520d0c58703410866175821894a70f2c220841c94a3018c10c47b785ea0bb43db4a4f8b2617142b74255835e09541104a4d89a612ca2b2c5650b6518061dd845e8b77183c2dd45fb8c0618022bcc579010d16b630785ac83e307c415c45878b0e15a62fd85688ad718342b54a4b8a0a292c2e8458f8c1a163a2bac575010d168e04383530aea16862fd85a08b1b16342e285a28bcf028400b811c8b03179c2c0459d8c161672522c60d0ae5161605981a1010e29142c2416580d20592525c6110be129261648324948f01ac52345df8c1e177a2b0c58d010e15842bc4a4784ae087a0b3c069019e059a522c60b0ae117b61f1810a8ac7158c2f64a43816e016a510c1cf1441290603481668367137c2ac41b1836206cc28c4a3f8a5e151e28d82df0a8d28f6179871094770f6451cc5b30a8215962b28606946b148451a4a378a66146c1668546946b0a1414e478f8f1e0bb43c24a338a36151a2a2c51b0a8928c60d580228b97117c1e385cb0b5e0f622cbc6110b2d0aa608882a8945f146c16f85488beb17d428245af8c0616ba516c52f0ab115fe2b2857e945716ac2dcc6110b71120628c801d003e1202514c52d07fe04441f94a2784aa08721e1c45d0777180430185ca81230eec04883c2944b0f1c1eb4a23801a007c1a44a218a420b4c14d4357809e0d5a0d6c0970132008a0d5c1ab035a146250fc4cf0a99287628d852f0a91286e29081cf0935286602480bf00b5285e0ec81c50045285629484070a81284e21e854c942314fc2448a0f8bfe174e30785d2941b0d8420f4a0b8a4e10042a04a098a521502503c3cf07a2008a502c26309e1280e0d7825503dd280622083cb083527fe42483fd1099) (q (ReplayFast.packedGroup 6 0x283c29e4aab88f6070424a476d95562b12384cac50c87190c2ec47058e0a0bd417e87088e0b1db43824b4d85ea21125a5c33715052d261d384fa94e7126c24a834314e52cfe23b8539167d2d1e07086ba968b0bdc3b7457184f215c238cc52f0aad1c2617d87088e0b1c1417b871896870fe4387476d85f20bfc3b64b41896e2b3259fc1ed095d2cf651382408e9b0bd43a64b3b866e289259cc1cb04752cde179871a966701b450383e707d20cac0768022872f12ec3ea438d89761d8a1b6c36d072e0e32573cb3315cd2cd6164815a96670bd417788188023007c008810a96630204597c40314d6150a596c1ed05712cae201853d0bfe29ac2e98503091206ec51d4b2984e20902535c43d0bfe16b45354b27874e13b257bc4750a4a2bda592c5b30bb112ce29a84b2836f06dc0d48494936f14944db86508f7f1c9417c87be96470cd424c4b1d897613ba394cb1d0e512c862ff853e961b17fc2a14727961a1c9a58fc5df0bd213b258ec2fd05ea1d4258dc3fd10f92c6617e872c8f870f1c3e14a3994720f722f1c5e302a50eee23083bb0a8528ee13682408f87038c2938a3a8e531ca417c87c283af0d0c0eb8498962f173c2f045a78b4e122258ac403115d2bd62ff853c8f831cec57a47278e4e0be43e04b138a5e156a588c40307ee225a587c2e108211cee17a82fd05de1cea586c2f505fa1d3a585c2fd0c552bd657a871785f20bb438b4af58e320bcc3d84ae78f720bb43d94adf886e2b9a000c2450001116625b8ade871f0e3c22c4063808a018a0dec02903792ad625b8ab4816710f457a40af815e02ca53cc2d314f1000e0c9800296130c041914ad5875211722b2cad50aca282a56ac0e115a92c1e278826106492a66293853c8a6314c42a34a59861a00124dbca590a81178e09085e302a925ae17782ed0d991d1e54c82ed05e61d1a3a4c2ed05e61d224b1c96312d626da582c43307d12c0e37684b90dd12ace25a84bb1169035e4578ab31151000e06b8002944f02dc513499388fe008a0d7c1af13252c0621b8676918b0fec1ff840111892b7e292847115be14fa57bcaf70a7d2bfe21c83ea8b27132c28e858b886a15321ebc3c907ad078e2c581e28af329442c9857892c705d40b5896280c7018c0d380068beb10d42fa410d8a260faa009c01300120434205810495fb131423b849295f716642be4af98a4e150233bc4c90a99196632c82ef0ced2bde05685fc936b159429e496788ee1252258c521142512b6258850d095925864b089b502e2259a4b0c17502d6258257ac4cf01020e32027c535009d2bce216854c8a670b442994af1898a124a577c471090d2bb62178a7495d70bbc33945458a5e1512479c945025e23ca4bfcaeb025a04cc4bf4aeb931e04a44d045338a6628ca527c009002a132c26781da809f013c02684df0961160e218854c8adb13340ea8a870535108629782e1146501ce23b84ae80c30134025830d02b5015628985170371001629b855880071084520400185d608a400180610002001452740038b0616042c9856d00aa000c0394a4f8486293a574c3b508d12b9e0bf8a4301922902572c39f06620d9a571c5d70b7d2b8618682c90641179e02585e695bf17fc2e9848695b7137c56bc5350aad2b36292853c95930f3c1a545498a660b442a44ac588e6121a544c43708d11a0629b830d0ab519fe2398a89097d19ee14480ef0541194626a8475097d189e26780810479176e06d82a28b2b098427742958c2e0a5456286790d020a640e5867b097612d4341865b0cf90a56333861700ce01ac0348ac5037609b40e381cb047a194433d854b04fe19fc23984890bb6165414a82fd01b606043134ac58c2e019c0358ac89577267c30b4a0180ce01ac26681d5047d267e033806b04da261e0e382388cc3071c15146178cea185c3308ad2836714d40d9496f846225ba4abc0db07b1198614c865f8a5e28ca32dc5311465185e17886168c9f134c2ae46458a0a190e2d983d68c7f13142a6462386c2280230bc6350c2e18fc311864e8c83263c4c3816d12ad18ce2158ad68c4714a455f8645080615042ff85ad0cb5185e31a82991572197c330862d0c8601a430b86330c4605644cf81110c8118ce03380690302040431946618cbe019c03482f30c4603d40c0465f8876193e179862285330b7c55d8adb0532193c169863385de18ca32dc06700d205fc0bd843101b6195c321464f84da19e4033806b047a08e4266864f05a60bbc330464f83760b4c3278acd0bfe174c177865f158a196a327c5290c9d2b3629f8ab789761a72304c1cb04710a6656d863705be2aec33382990c12189a33cc06700d609cc563460985a62ada14ccabf159a19e40dd8adf01b60a64328827f052a16543048a1505ba186a56fc06700d205ea56ec54b04792b6e17882d305f6194256cc47309112b5e03680690892109a567c5150541195e1e483d88c5b01b4034842d159d188631686570c32038c310465781be037432b462d8c2a1894070862c855314b41544ad5878e0fec1ec4abb95761a0a569c2f10c992b46239821306c2130a15bc067002e002c03482b702f52aee1698aba959f0f342144acd80ce01ac034823f1597152c0bf4ac984da08e2563c4c90479159e1c98566958b11cc25d84889587071c11f4ac183fe0c921c4c3c10711) (ReplayFast.packedGroup 6 0x71c5da45d589921752086c439067e043453b4b4f969e2b12223c365088e108a5e8c1c704752ece0fc814a96e70cdc5624a4b9496121a1c1c38301052cb627184f8954f11d426a84b9154d2bce03c82409547147c30749e384ea0c924e6c30d14ad26ce1428b2c93572a0c57a45dd801e1772197c1cb099a09020bac1cb099a1252042c51f15e500be017808482e30f242398337090e0d84197416b82ea05c40b5499588760faa4c8c2c50bed05d60ba816a9317278c25189cc9313143c5d941158946093408a496589ce0e942ad425984b208824afcba90ab5256621c83ec91e723cc4ac495d92ba262c0b6899491e726440b6898882d725940b5895e82e305c44d94589954613c22b7c5890add04de4798137025a26aa087c51f021d2dc60c2812d00a5260e096898287630ec41dc8bd0963f14a4293880292fb023404e83be8243065c09045a592fa04b446f458f803e0d2a010c021003e0a3c19643958062042a1c8c121023e0234006805a83c70e541c8845c80c7018c0f1457b8b5208122b9c4c9047510962158449084915ae07d82a288530b6c0e78b730535039e5de802301ce0a721ccc2c7061a0c821b1c513084a10a41988b7085970b0c2fb4077963e12fa032c3270726011c03281890af615cc2d2858f0ad60d8c528815900ed030e0c683ef0185066605f804903320e62021c18d00850186165806097b7012c0248bda934f04a409989a683c307842534a5f8876297a575caeb0ca52f6e07a814a97b30b740a945958ac61652551caa30a7d245e0948127122d2f5e13e80ac95432a8429e4bd5899209cc27c4bd3836a08825d5c0811755075e26781d694ef132c53b4a3185ea1c5a0e1c4cd038500ce0198a3088d310ac234460d807a1832256c4ad095611f41ab4bd197520c8a5e7c527080214f25e6c03d06912f2e144829c979306ec2454bc7898a12525e2c40b1609298e2708a6297770c845d4c311061e02825b2c30f0ab2094c1914469889211a21c5c06700da0e2a5aec2bb03e60b021a1c117057902de262834316c9021605b808496af11e419e849293c3126c24a84790691276617a868e93a713141a28b6493a3145428682ba938710ec5ab49c180b208324dfc345177526961e683d11481070e23d81c3092906de0db8220930307645ae4979908e0fe44244973867a0f3c1f5497192e227624b7c9d112de26fa4b8c9e1045225e24b6c96d13a625cc11689c292db25b4112823112e125b64b6822913812456127821e819f063c067811a91f3064452048e7905a100c413411386ce2654473812d1301030e061811286cf0d9c47c813313490d9e0938129122906b621883d502c206b45b88428835b10c45d4842506ce05840d6415f82be1092447c3f1111d0e6e27e839b09f12d7650b8bbd01d60a725adcb5d16b5034e15e80d30a312f0e24a851505352f0624a851508f211ec1508bbf81d6008a5dec2870512008a5ddc33d17750a2e1458bbc843700ec10d439b87360ef25dec28d00452eee0808bb98cf60a841438022976f10ec503802301da0fa25dac0f305452ece28b82b89763211c201884c975f00f41a4810b050a0cb2066c555032e056a065c0cb019a14625d6c19302fd2eae21e8a18975310c42114ba780f205fa5d2c0a100f22b7a42cc1cb047d1b7621b854c8db71b6c1fc86db080a1b721e9c3d306cd15261fa85488db7216420086da9747222c37683fb112d2e8617d87d48d932e841fc84050d912e863d384010d8d2e7e44383f911252e7654e814c973708441ae84c297330ca41ac4b9788e612fa5cac20d0ac2081a538c2d314e1255e08889aa8b4f2e2414d43f3866e21ea0abc3c70a5a04442d383f302ae16d40be85ad12ad2e4e19b887094cb10dc5328556844f12d426a8226876b0ed41d680a0972310ec1f4499388fa264a5b7c5ab07b111fe23f8b6e971f0ce41f54b8d85960c825c5c4d30aad2e260df81cd00452e1e16e8a708f5f0bd43d74a0f89be2b6c27c85f109ed08ae2dc8ab0844f089c2f485d30bbe2b6411584c08af3283c2a14243848615e25c2c53d141f283c56c422f8ba616b456c822f07b1169e29685a68b6f13442a645a7822216dc20e432f865e1742277c3f7167508be06d81bb0541089e23984ef044e08bc2d384c188e61302529c1110a5a0f2c2208a530b6f16dc1f94b83883e2b8e57184be97032d145a887b8968b0bd45a24b7f81b60f725bec32d06952dee16d865e8e130cdc384471989a610fc38c4a91813e096422a855c873b0b545484369873a0da25bcc1cf092d2dde07e81d905412dd61d4885496e71444519426384c613ba5b8c39d06cd2dbe0f484ae96db11dc24b4b6b898a126a2a0c2dd02a90f0e1e1854096d3003c010834896cf00d41044b6583a2126a58dc33b09312c4620184050dcd2a9e553853e8713019c0368089012e0e22462cb6516222c6c445445b93f226f422d89fa91872d945888b5d0df223144614b659102229c1fc888e96c711ec0e0849887fb0ff43e4439f86d20e741cf871896c311d426a84c08ed70bdc3b54b5f864207f41914b5d880e0ff43724b5b8dce1004447418180d2019c0c04b598a52149c3fc4b5388762d4c1f3436d86da0e2a31fc51d0c7d2d5e07a818296ab12bc25583a387460d5a2dbc5b70b792d4e1f580f5082d2d4617d8788969f))) (q (q (ReplayFast.packedGroup 6 0x2b8c20d40018002025c00d83568017133c5094001800214cc0054001800200945bd8682804b000455d82ed16f61a3a00cc2db0cb5002e00086830016267c55e400b95a61a0a000c001001619941778682802f09c4033806b158d002e00c85330cbe0b8415b8093002e046c0058069020a187c0288025025204cc4ce40258b4a261200cc421056e025c04a80930112006431085e70c5a0094021861f00da04a409989a71346106434c402580a2187c09a83668033002c00b810500da019c034805d0152182c00c82fd0c310066023868b012a019c00c819d12aa263c052802505a2159c24e84a303de263202ec00b002e041430a8625008e0bd431440478126005c51b82df023625fa021c097012618b42048454800f132c1c44001808e14cc0008043014e01c4023806b0d621abc32680070d06084c0b6805d098a13f404382cf040215dc24d40078002010c053864d0d621a0c109806300ca07cc003406380ce01ac0fd807480bb01c435786b1012e025403584e70d66135402e89dc808701c40238097012a01ac0218a3704ee09b435886af0d06139c359864d0426135449e89dd03f2017625189ca808701c4023800100d614cc30986b10d5e1a3c05784e904e21934341821300c6010c0fc8203010d010e033805d00d601a40b688ff11aa24d42508393127a13cc49c804301560dcc18383050755018e036806b126e07e403140af812a0224033806b015e09ea043c9c709462752038c047167e0002023c001008e01c423b808702ea185a043c477012a024c18b8175012a02240d9827a80e3011c000809500ce01ac00c81ef00e2042c0978127029207f40ae808702da062411686350c6e045431c41899242128c48c416d926a128c491415d824e01ac33e866d0d1a1ab43248213060624ca0a4c001008e01c404a801903de197c35789250946250a097c61702170004062c4cd00ce01ac42c407180ce01ac03880af899a2162038c1ff04060254044861704f6131424a850d146602540498317003207bc337868f0d061abc181898a808f0004038804681532584479408791b6128c469407180ce0cbc093406580ce01ac118806511a2089446b4065845208b448e4047800201b4033805d00d601a405780470216184c33786b10d1e2ae4341812f0606240c49988d9129224fc47a82150426085c0548393064e06240628065010e29141b0858100e2057208ac12f0606128c493410b8002011c08a80af021619c208ac001008e005c00c81490a5e151432f8a2d02da11dc25781f308520a3c08a416d945a025c04a84e7098a019c03582f7047a18da0a4c001008e042a097c06b00d224d40978904821728b4589865f0a8a14bc04b80950112005c00c842908420a3c08a81f300e6139c26284fd08c6052424783bd002e002c0358069071610e421e810b0c42238446f82eb11c50526262851d0a32124c1ef8410822b147404a801b0016006410481ef0952259c5b6851909960f7c1a44047822a011a057c06700d6182430b4047808e02ba053c06700d61822023c047014d00060a48000824f025404981268293045435441278c2e0c5a057c0af0d1d0456044800b0a8a197c0a4805a815f0bb4341407583ea25ba031c06d00d6276c25189c88003000429986a880870a94036806b126e24cc49e8393056a1554477893b018a06241f88419088a2bec02140018002049c04a801903de01b40358075015e248c4948063125a0e4c19384a1049613741a985e4815f128c350407580ea128c35784a30cbe0b7c16d868d05ea197203ac0170126025400c81ef00ea048c4764075812a00640f7807512561554035892300d223f449382eb0ce901d603488fd031201b4494832707260fc420c84450b8616841a84063924612f4496400780d624c2000c1270a6a0b34003800100c601d44ec80a794ae185a03ac1ed095e145415c406393b2011e16482988003197c0578b130cbe15140d98093002e0b44170811b093a01b402e806b00d200040fb81fd0cea011c47f893712661214491891b03160e4c0d1824d00e9011e036806700d2011c46c8949120623d4493891f064e031412381a7005a018a023c06d00d20bac47e890711d60e4c19382a702290006049801702361274023806d00ba01a40538245000224fc4a0890111e209240c582eb07260c9c2ba861b0cce168408881e48003127405382450d4a19d4334868b09d60c0c00084631295000604b808900ce01a41e0894b11ba2424489818b02da0002122c04700da0174035806911fe24dc499892f07260c9c0c582450b450d4e2d08352800f06cc29a80070cbe0b6c32a40078d621994003899f05a626cc30b4007893a1a3c00382c506e9001e0348683008e01b4033805d00d619bc55c830311b2252448188f512660e4c19380c50426085c1a9864d0b3e071c003802d123d0dd61428095011207b4547827b04190b36166865f0d510b363548375015f0b3414c40a780ce029c05788d6814f02a4053890c890b019c03588d5014e242a1bac09501260b4418b423191aa246c118892e825f0bac4a341278126005c354865f06ea0b8416d82d1023623dc30f8911002e002c093812f11ca17b44a8437580ce236c036894f001601ac00c894d06ea1a4c34e848512420b6c0fe81db15ba2862539c4cb14e52f76265849294ef) (ReplayFast.packedGroup 6 0x4e206801305aa12ac2e1406185aa0c82009c3f50132179407c85a300262a242f285a301b610342b98061089213f434a8a6f0b5a195c32c40f98bca03e420740998bb6103404c808b009a012400480150bca179c13b826d04160efc0ed8a4f0a3a11922f3c40d0bb6026413b80c085532c2415445e585ba10322edcaeb081a013402482d30419172617f86308b8718ac17986728b4b0b4c5754565881a1a5416e82d30c3a194c2b286968b47012c024814a8b4310fc5c5459f878e08f22c0c10114c2145c4ca45778202298428b83e8805300a45b845338a660a820abc43f02ad12ae0258049095512f6206804d009209b425e45758376176a2b9c40b0acf012c02481528a67145c582442d885a2a02285c4d504c513be2738556858f12e416344eb899a2a8a274c10109010b1e29284d5058d06260408188897b071c10244af839e082a255c0f30295122e08089950a2e0a72206c68705da19ca204c4c914e90a5626a84ec848b11c425a848681f32f6c585865280670b7428f8a8b14f60a5425584bd146a198428b85110a2a0a240dd83f5081610341228b89006603e45ed869b08120134257848b09de09dc106448b89fa14f402684e909d6293424544fd8a4e14a4335448b8bfe18142e98563091607ec19a8aff0d2113be179862e89d713a42758acd0a7a149c35544eb8bfe174c54b869e89d30bc432344af841a12bc13b80d689bb149c294877705fe1cd2122c2dd0cc22a2c28b8383048a091c14a44bd81f60b5451a8aba895703ec16a84ab14f5091e178824689570c940ff815489530bc43ce44a384ae0e2a204c2f308110a5607d82d50cc22a2c28b8295132a128639e849d85fe1dea24cc825075220d214ac2d501f6198414a44858f0a0bfc3a1429581f629ec01f82d5146a0a545458289090a12643398022893303ec545851707061dec122849385fe1cf2122c0fb05aa28d421d817d03062a741224485850e2a2a240c43b07d910a626a842909d9118e16a831c88c311d426a801a88bf1494553444b85ea1f5201cc0390305111e0d78a47057111161ea80d88243064450140d38b0e034c090442986e212fa210c4b70a4a2d3a118c23108061e6a20cc2f305fe1dfa204c2f10e25030606083c087f72d6c45383ff0dd908c611887a885870c34161832087ef145c1e783d1171229821f8cb5b112d0db604084cf06d90f960e583df84e20d9e5b5834d06ce09021ecca2704710e5e1cb87d6877b265c48b89a88777280c240816287572b94211439390420be43a1438b8a22142c28b8bd282470bcc3ae40d181a2048a1acc5150a22145c0da825504b212aa07cc35707420d641d18ad681d303a407c8022835b00740d6404f809e06ca1a9c09b06a50e262678aec870710e45c7437f8856111a1bac2d914ed09ce16489cc825709cc2b940c38256030a1b5c43515d1063e2168a6882cf063c0b3436781760e0a0abc3fb02ad0d565118bae8067012401940d3851a034a0d6c00d0359013e0278a0e86a70c3c548435188762cca135c26b17450cae01d832b06fe0d2a14cc471096e0fe414c4331866e100c4d5431b86360eea197c3c714d5069e23884ef096a2c940d3432789922a8a181c30305c10c7e21e863e8273044409c4307822226ba182c60115f10bae22885f885330a6451242e185060aa2168c43715350b362058a5e858f2a9429f42bb886e11b2153c33516fd0a960f68b34853f10044ab4299964a121a147c43514cd09e6266826d167109ae1358401080a21f2135c6e307f21b9212dc2cf058a0422126c2ef0edd092e18680aa8493096c0f7424785e61c2a122c02f029505de2dd85c902ee117a0c0c30d030108c61188794847b0a0c2f9423187ee1e5a116c535089a13942ab40dd8f9e1f1419b87c68127024c06e80df01c61b4206ec6f501ba1f7a114c5350ab508961aa855a806f05fc01b817c802f0b6421980fb07d2145c1e783d1002d086616d8a8e842f1324042421594da07540b5420183aa2ee20b6c1d50a9605b454382a0815f112c05741fd85b22ed20fdc3a909d907ce198836a839313240e48b2883e309ac59641e5977a0a820e9cacf092d069e19b848683470d0457f41398a8604e42bf8606833b036c53f418b838e26420c4c4cf0481060614282cb058607c418f413785da212a070c13701c105b619e834507ca2ee20b5c4cd0931057e1a5803b030505761fc8b3a829314442878101132a0a8419a8bc8826b074c08182a08263145428682b8825f13340e58966825306440bd40d781ae2ad455988b8824706540914127809202f405040b1865a2a7a020c0b10081046608c82ba80f301e40c1411b84f213f405f820e822b0bbc40d410b899209c45e8410582d61902070c9bb121e04c44d040c585da1dfa057c43102bd02ae17a8b50815325ac36982f50d95029e22685f8812b065c0c980d881271af43b380e10e49021e17c82ed0e7901d617a87d080e30bdc17c870a802f2e2414f4001802e18f417d807100021a2c538865480e3005c17682f70c6d01b6080806c802f005c000c001018a18f4178867480db10ec0c0406b858e0a1452e400180022adc352406987521182032c3c707f20f62021c4cb0085018e1628a3480bb019c0358ac280a3258c4ae404780ce01a410c404388720cfc1c540258d920bdc36d401b86c2)) (q (ReplayFast.packedGroup 6 0x4ac26f8bd5095504ae0b883c910e621ec43a8471096e149443b812b09a6296417387fe82e30a0c14087ff05861f12095c5cf015a17842e884c115b2084410981bb02561e4a061c2ed1049006e01b834701860e7c1f7801b09be2b6c1b4817117aa11920b8cadb087e137c52c8171110e222c400836108e60a0c29482e50c0505c656d843f09be0f240b888b706c2106c2df8bd50bae10720b8c3c9066e06cc1878adb087e137c52c8bd5043e05c41b084730836275c2de82130eea0a0c29485ce82e32f5417887a080370fbc2f683ef02e2221c4458885096e149400d8a5910020a0c172847306c2173c2af85e10b8a130c5688a9704221e540dd812a8037221c239836109a62e5c2f082e504fa006a0b8c3c9053222dc45a847302e20f5c269849f14b22f5440687a505062c5c56843d788e60d8400d8b97087e1784340880d050614ac2e7417188e60f2419b8ac502e217442918537015a0a0c4064299853212dc45883d709a62f542e143d786c20cdc5cb85e10b5e2e1c1eb84050dd10a661e482990e1205c41fc8537083e224214cc33711620a64449441f866e11c4292829914960a0c40143ef9132220c45583ef1152137c5ea84a887df0d841e488af08ea14941f784d314b22014141855f0bae130c1098bd50f390fbe1b0801b097e10fc2f086810b9e0a0c402439f818604dc0618037073e0fcc1e483ef15b610fc17688530d160d8420d85bf009e175c2648ad10f11107656887a487df0cdc176885710a621444bc8420873f0fc40614219801214dc00285f10aad030e01b882f104e20ac41b8337079220cc1b084fd10622b6c024843f07ae28ac20d4037818600dc438882510ee0bb4422886d079221cc23982f105de152419087930f8a287418683f50ffe0a0c29888750a56198405680db16dd030e01b821901860bb4177884b071e1f2a13ec5cf087e0a0c3408800818700dc061839f07b6086413e865e87b70d8419b83c90a8a0fd41eb85b10b56175c2dc8b970e32106a1cfc03704320bb417788530fa60e3e16b865e818700dc10c839f110622ac004889906c222b434e82f105da0bbc179879d109e1f3c3ae82d705860c844028311061e030c454838f045a2e921c7c8ad012222841d489e6818711d429580c28433086432f853105b62b9a01bc03710e221ec412887910ee21b443983c905d311cc25d82ed05de21143e282c30ffe14a411e8b2085cf0a0c57b40c389aa0f243288b830bc20b9c2e74037806e209c43f88871106222c176884705de1f1c1618801050614a406182e5879621f2061c47306c2157c28285d70b8229541748a0c806f030c01b82ed00ee21520b8c361066e05c203bc2f105de1e8c12287d4806f030c1728337006e227c44e84bb158a17642d9815d111900de1a3807701860b94176838f05e20bbc179803709760e5c12287a4806f0cdc29a803706c205c60b885a10cfd00de00485350d4622dc3d087d30ec2148416188090a520cc4452822d006e2d945d2808d0326257a1c7c33710a6215c1b084bb0cfe05c41afc4d3087e2b5a172c2ed109e0bc4177879d0f9e091613682d3064900de004822d086e15345d3803715962ea405c832282cf2b5c2698b271511030e419882f105620d441b83c909760124384407781ae0e3c03b8337018622e445982991129030e19b80c3113e116444d40c3866e0d7c1e480c3116222d40b88709080610fc1fa82f311462a543af40c387920cdc12282e51372030c0b389ac86bf1804176884b05da214c1b0835e80ef035c44c88ab115e22b445483c906c213544db847508c201dc1fa8b15087e0e9c23588a0871f20cc417882b106a20c41b0833706bf135433f418d96f62b9a061c5d90b6617442dc83c9083e0f5c20e83db06be0fbc0c680c30afa1664221838f08ae02444f84219905e0864413457396962c3227ec33709f9152617682ef108a0b5c3e2427d85da0bbc42382d70f8d086619b882b106a20c42a4824504fa17642d983d707ea169c2b9821915cd0b962388aef05ca1742300c2ed10a10b9617382e5015a27b4292852b061a20322a4c3c9105e20d44188337096a11c41228a4b0bb214ac2d987ed0a920f5a2fcc82f106e1fb44168529066117b643f889f11362e4c14c888c8bcf0bbc53a87c68bcb0bbc3e745db906a172617887a28b870bc43cf45a78a5e28ba2d2c5730b470bc417687888ae71dec17b88188acf00244f18bba8acb20c427ec29910510fee1fd8824897b0fcc41344af87e220ba255c2f10f2511961788798881b209c178879487f70bb442243f385da211a1f8c2ed109d0c76179882a85bb1514587865e83b7222c1f988ae827311242ab40f98012169a070c3fb07e1022e16e831c809b1124233404b885611241fa8466809320a41fc88268073002c3bd4015801203f45df4009881a002457582d7097a0052004c5c30116002428f843b0a9a01245758101091600e415140498b4a103200ac63b05e219ca004c0090c3a1a9c2b280090096012420a80e08027100409c40098026176c206826d0c960b740268049041600240e782fb0cc5002600985db081a09b432582dd009a01241058009002a076c25585c88027103400980f905aa159a07cc0f90bb6103402680490012005413682dd03b6082a07ccaeb081a013402482d5095d02660ea84cd1785) (ReplayFast.packedGroup 6 0x2ee4be8a8880ef0634024c03700ee0f5c03b80370036012417882ef0f460e243ea40b384220984313404980ee012401b801b025602ec060843f118a0bc41778171026e02cc1868a5909a6055c29382c30f91055e25d853d0c0a158c1918261163902ce58f82f305e212ec29e85ff0c0e2a0c2e6833508ba0e9c0ab83ef01660602060c8c50d020bc41778171018214a43ba83890f59030617882ef026e0bcc25d853d0bfe055c1f78181099e03020abc52107120e7c3d08473047a0f1c3cb41378f360e243e640c1810210bc2ff8a6b0ba62a0c1e28503066a108c24480b306ca06ec06082408257002402484bb003601dc21784490c6602ec1b58469075a04ac4af8ba90bd217ac28785230aba177c2fd842309a614f41ae8b97173d04ae004836b074e0eb42768ba90c9d02ee00d8077006e168c1c48ae680ef012401b80bb00ee2224436888b0256220446284bb05de1f1c16188010a52221c29e8473169e17fc30286070bbe158c2e6842903f62b541af8884825701dc4458889009221b405d803700361124026868107ea200429484bb0a7a18142b185ff0bbe0bcc3aa888702ce11cc5a78429110901de1a38137012201dc43d88b903b6229c1d4840f118a27ba03bc1370176012401b8077118a04ac43b82e9078e21ba09bc0bb006e04dc03b404d8856013209bc01b0176012401b82f105de0bcc09b87a5048a1f5a09bc449026e0fd41fc8a950ead04de25d84490d0204ac3ff87530a522a2454a853d074e18142b18b07082a0b543e2412b897615ca05dc03707e6012401b82ed108a215c095833710a62b142ec85b3009f0574424404b81e629f2024c0370bca00dc176884f048a12a201bc037147e063401bc01b009600dc2638aed0f660bec3bd800b05fa1cf201bc009003620bc0258037106e209c33a8347104a0cdc024882d11ce030c25b88310a6a137c0d9827705d62f5418784fb1752103c3bd821f017625c2024c827066e20dc2248adb0ac900de41b8049006e2092024c827066e012429b82eb009e20b447380c3096e20c426f81ed0959030e19b833109fe14043218486809f1124215804d15b60fd441884211065012641383370fda14a422c88310a6a137c56d81b3009204e421f8453062e20b41e182511691012e41b882f003620d4172804f0096030c3f6830d0d02296422484d311ce20a4293853d0c0a165419140c3885e209c33a852901861ecc17d877b099e0bf42a6873d010204dc595882c826f0024283850908920dfc1b5895e8187209c14c83c71051012e0278837106a0b94413882f00360d1c412833700961a042248091105a239c20783a913dd012e41b882f0bf21fb4294804b16962bd2027cae71032006c0278389026d013e4138825009e0bdc0c5877a809f20bc19b883705ca1fb4294876d1065006e00d852f0a8e030a01cc1770e79006e027801b0072055c123801b0072013c0ab84c7096206020abc77b0926131c258839c809f006c140801b0072030c0ab800b02de013c179875882af055c462404f809e08ae179876483530bbc3eb404f82460fbc1e486790446148416184c705e60e7c3b0852908e608f42ff8b41009e1d7a0b7c01b007220ac41b816f02ae239a0b7c1a9105a002c0b7873c8353002c39e84c7086a29d40bb400b8016141c13881890c4e06a4113c22104b2095c2ac417385ea1f3a0abc43507660fd4236403980360a0413e801b007220d42e4851b00160bcc3b1403982e609f401c822702ae0606178824c82af006c13e803902e6089c16b83210622055c123843d0455055e16b852f0302185c190830f0622287417882470f321dd43628411001210f41da81570f2d089e113882e873b0bec3d9422b873a03cc06ac0d502f9089e113883282af055c54442278ef6089c298883082e700e413e851b0036002c0b9822b07df0bbc59b422b84fa00e416b8a9282e7146c005873d02e605de17e87b282e7146c267858b105a20ac005873d05ae28741fa816f905211040b986570b9616ac0b7822a82e705cc0bb8ab0871b0bbc3ea403984fa146c00d803905da168c179800b0e8900e628d8819010e0bdc01c427d803609f4140c82702e30bc417782f30f2a1f1c0b8875484fb006c140827d05cf0f5c41b427d85ca09f417882ef05e612ec3d1839702e20e32172c82f097620d2140c0c300360a0417382e507af0bc417782f30f4a1f5c0b8876485cb006c061828105ce0bc417782f305ca1e643e581710eb10b9617982ef05e2006c1e483d70caa1dbc38d80810016141c1728b2f0f990b9600482e487af0b0c29083c905e60bc41cf82830a520f5c3d0824708e608f405685ff0ba214f456c86c907b706ec0fe43d78a520bcc267800b0b161d843ad8473080608f457a439f8eea002c39742e7906e002441583c90cea0a643d982fb05fa1dec39e808100162cbc283882d05cb2b7c046809d089e257a14cc2c30fda14a4419804905a62e142ba8aa08503006c417827d85e20bbc179879d0f9e1d740b8c5210015030e00d80c302e1084e2678081047d030e2d184cf018505c600d8037903200dc267813785ee1dea095c8550976215a061c2ed05e62b9c2588744806f206457384b1010d006e00d8a3f07f612f400d84af006e04dc1ed82ed10a500de41583db1065006e01b801b10e2209443680c3108a)))) (q (q (q (ReplayFast.packedGroup 6 0x4a42ad402b8016018c010800301ea03b402680ff0876147c2a6806700f60e1c1c285a901aa143c28983cf07c2037c07081570056156419183a304a611fc4b2402b80c60c640b4830d0b1a0a042aa83a102ce035c4de89f312a626c409681850056014a0abc0e10d02155c145896909ca035c4de845b12a626c409686e681ab10ec28f854d070e2d4a026c43b0a3e1534026817f02ae23e452080d5089e08a20abc44908d20dec0c740d591f2290404d809d089e139c2ae408d91f2290402ac44f0ab5013655f807b070a2a24226844f01420a041348322800710ec28f854d009a10ec28783cd07a2000c0be404d887626541c381828043002c010843b0a3e16da014c43b07d20fb41e7815e804301340488063001610ec28f854d063205a401080f501fe015428785370a6a25a420b80e116a6035c4fc89b10bba055c4fb802912f60dcc370886f02221ffa014c5a9046e26f44a98029138901560058055079a008407a808d009a018c20b8273057d0156005802101da03d4026843b01aa038402a816f82fe000e47c80030ab5059e0f484b280ab002c1f080ff01ea018c21d851f0a9a0c640b480670b5208dc11a823301be0c8c02a830d0b1a07a406b8953138a26c401489bc81ab002c01080f5011a013403180d50876105c15f868114b20e945d6845481ab002c02680d516a50086031800b0876147c2a680210a1e26540be818300fa08d4195834b0646007c2a98129831e23e2010c08d00c6002c21d851f0a9a04a41e68995030601f411a834b06460c34010412980c6002c21d851f0a9a04a40be8183046a0c8c18888f9134a007c0d44129809a002c0948417090104a6005843b0306035604680630016147c03e834b15c20082046c00b020210ec0c1800b00c6040421d851f0a9a08dc52d404d801610ec28f854d009a134203cca43132a086c4678469011a0352026c00b00c601e40268129071a20d2026cabf05d2013454a8323089a113c187816e8253002c031807906620c0409481670f8904a61fa806300160cc41778837025220a436a8833179e15e42fe82930b2e2b8413682a90fd9059e55f82e50f921f5c1cb87d30a4e097c5a784730bfe18142ef856308521f4429a822d02ce2d94224844f02dd0c06005806300f20b9e2f2882e80f32afc21d851f0a9a0404521817d00f208dc11a867b0b020c8c195828111f211340c742e58fae1b3c20087c885c310ec080857709022c1401f8ac8857f10ec28f83e907ce03fc010834a80c72b9c5bd800b008e018c5734263873a1dea031c063001610ec080800907d216941ba841684bf1f5c54c87c8844b0ff43e641a981ea10ec1f58a7d138600ec1a541498416081c01a85ee819f033c0be412985ca20da031c06315cd035621d851f0a9a03544d2817c817706a441b4063895e002c21d851f020201b42a6806301761124227800901ab10ec1f58a4302fa0e1c01d858f148102ee00582290ab6157406b85110a46134c0a48a610b8a174c30285e9038e14fc42b88b904c61e92031c00b02020cc418080d5017620d445c86eb112a282c2fe859705c2018c40540d58202112422780630876147c2a6806d02020c5c04780d5001210ec1f582bf14850356080843b038e035415040bb80160404031800b0876147c2a6806d020212bc004812901762b5c12f84d08253040421d83eb066a147c2a6806d07060e1c1a08129031a08940dd8523155a0b9a05dc5510176089212fc1c7054214442ab822504be0274273433188760b3407a840b08ce000c0be40ad815a2d1a182c7cf05fa1d72175c76507f21d5a174c437152a0ba4236844d011e0efa174ca950576113c09b400980120fda074c00901d10b4600482d085bb00242b840178012005a100c009040105b6004816c83cb00240f242158012085214cc009132502c600480b0851f0024536428b8012257a140c0091751039e00480e684fb0024531425780122f02126c0091301087e0048bb683b700245de41b3801226fa0c6c009177105c6004828a82df00245d2415d801229ca0abc00906a104de004859c81c7002450b40a180120282011c0090045037e0048a0681bb0be43ad40c185f21d52056c0e301be1b3a03bc4410609012617c8760806f01c43a282ff0f11006e42b82f90ec9002e00d803708560b740054037806e012400d800b05ba14bc175851b0892156c56d80ad051e01da056c19102c60f541dd4077889210941e98426806f002c51f80490016006c21880370baa168a005c01b009201dc21784c714ea00dc1f7801b00ee10bc02484c7001629d40c0803680ef012401b801b00ee030421882f10bce13243ca407781ba01dc01b812305e60fbc3b287530eae1d8416183c702ba149c239872f0b560a0c05640dd8036012403b80af006e231409b80dd05e206043d287930f421e5c161833708e60f1c29387750506191206ec01b009201dc01b80af118a103c2188347099210242a688cd05de037209bc4a9086210242f240af801210c42248633151202bc2a684f5076101de01b80770255013e027884482570bb4179874480ef01dc2d1803680ef006c01b804902560fc421884c9081215341a388c5081e01dc466412b809200dc00d80af1602168a057c0090c6611242848507015e299203bc337169a0372024c077147e0122060c2f30ea9) (ReplayFast.packedGroup 6 0x7dc11c896d02261b12010c5370ab60864000811b13a2065c13e40058a6e156c00184c5043213845e385150a262aac00280b7033e008404a800105ba0612010c00300160c7c084400b8006008402c8593014e072c07282290156288c12580e50006029c02a82cf0a6e156c03380b1089207ac045802f1482056c09e814302f60144082800a80a305ec17a805104561d42055c0e50042000c05380590b2608a40e881cb049602aa050c263014102ae16785370002156c03380b108920d6c1b481eb028204c44c4833302e1029e02a85370002001405382370141016600181190042039429b8059045211e402b81eb00ce0ad4055848d0a3a162c0c940ab80060464072853700b2015c0f58067061a126c26680aa816314dc033855903d6094c1064021800600840e580ff0b4902b619d8bdc80430394001853b081e231405882cf0a6e016423c80ad0122015c0f580c903e6032c266848d00ce06bc15a8153005e07e44b68793004227a2065c2cf0006126c4f08bcd006a055202bc2cf000204a41058057051d032602c82cf0a6e00040f580cb0a96019c1b18315056a0334064814e819b0a3c0b1805701e20542065c1eb00b211e41678537093627845e6803502a20ad403340ad8006039429d840f0162016411482cf0a6e132c0568117025227440f5830d036e08ca02cc2cf0a6e14740ba8495092e132c57080cb0416081c02c827b04a60c4c2ac40cb8a6e07ac03382b5055e0cb40c940b1859e14dc000811903a2063c08c84c504322aac16785370a3a000457880cb016207d41408315019a156a065c28d01950a06270800104fa0b744e041f583ea0acc0a94119898a08642708005059e14dc0008bc70236145405083150231039600181b501c909d60978b8080e707b40398b6c84c71134233407388ee01cc1948b548433000427b821909f106160c2834c84bf083c1558208849f125c28a8537058207ac033424595c202aa0a4c2ad056a052211bc2dd07720d32119c0a304261cea0c9c2cf06922f3401a814a815b132c0c940938522024c25c80ad111108ae25c8850800b0c4c271800484531f5425c87d083a7073c0e9421d87a2008a10dc2cd16a5048e00084970936144c23c847b0a9603a41f540e5800604bc05740e181ca048a051c0e10972028a011c1d10382008a0e9c001092e074c23c847b0255085e28a850d051e031c1604201825608020f4c0e91789002e29d800a836b073c4c840cb822e0af40fa80cb02a106c610e824f011e0e6a0d5c001093612541a2828e83531aec36786e50f861b8a0cfc001033d06964a28999026626ea0cfc023051e0cec57841938002126c19d815c831f0a3c094811703ea054a0c2c3b7075e028202ac537062a01520c0c2f510a105fe17c82f70e2105de179874a82df0bc44104167848e20bc25b875f05e620c20afc2f90e81050615c8141058104ae081812a807f00fc5b3415985de2072069c2c903da14e41868681054a04c4069415785ea2152096c681074a2962095c0ef0045022e1848269011504a6146834282470584222411d8616047207fc30d171903b617a87ac816b02d43f940e197421e8a06ac75f05fa1f4205ac2f90e5d0236036800880f7131c258407980120fa2014cabf05a22a52005c2eb0ea9000e001852f0a8e02d2001c029106e035401488370006002c193822a80ef08ac41b402980ee00a403c82f3093901e6001800b042e0c72014c00300ee002c01480af042e0c9c3ac402980ee01e405a8003001600cc014873d0eb2085c1234077816a01dc03d82730586060203dc07700f602340c040a38fa20bec3cf408d80f6000c03b800b064e0fba03dc07900ee03841798003016a002c03c8033005201dc046875b014601ec3ab40e18006002c05a803300520bcc397407780f2038439e817700f220b4070873d016a002c01986d5080e067c03b882881c302d4001800b064e1dec17d87b3006600a203cc07901c2002c28f8003086619dc12340e180f2002c28f8003086619dc25040798016147c00180b5086619dc03c80af8302098a046c82f0bca20bc05a8003001600cc0468029024502364178003001610cc20484a880f310cc204851f0bea02bc080807902fa143c1e8808c81ab0bc43d240b58016000c2d283270099028e001800b00521aea00bc40b002d00a628f843b020215342638417005101ee2968441079628a42da823d08e61d82031c15914a500e61f780388007000c17982fd00c61eca033c9650ab1018e00182f305fe018c3bd40038006019c1f7873c80cf000c39e824700c70914031403381f600ca031c0030099014e2d48238809b021c09588188057023c12e805b0411000e001865f00c60b7c001402180420dcc1b88974804327941bb89768007002c21d8021000603b4015804d0a1e0f340b7404d8056002c0318021000603d4076804d0876147c2a68a1f02d2014c29b853512d2105c0708b5301ae2e644de89f507020df44fc89b1016a01ec2a9854f06420c8c48a8b5f03ee019a03dc45b111e27ea029c00b0a3e018c010800301fe040421d8a1f035600ac0bf80f5056e03b4026854d02d2105c0708b5306720df401181b1036a014c0c98a4108a20d5c03d85590646094c13a80a080f70a042aa80a300ce0a64259406781ae27dc4e789fd12f627140d289de80a7)) (q (ReplayFast.packedGroup 6 0x17f42cb85ff002200dc5a78b8508e60cd40dd858101fe0414178881b01f22072082c0d30f1a167c3bc40ff806e03c45a78335170a06ec2c084730a7a17f42cb85ff00220bdc17680d30f0203e61e38bd7045d03de07b879105e2208a07bc2f705da1e1a078c5270a522d6417687ee8093012441182f30e9d01fe26781c70cc22a3c14380e9020e01fc073c24101ce08fa074c2130312039e133822080a3145c028842481cb148409a8b7c81c3083c1ac8a27130d036620a89ea802b00241c1801481af073401e82a280b301b402c40d5850e04ac0d181da81a71e2c3bf87a706061b1a00ec2d903b60072066c2d30a2e0f441e780f8819712141788a3c819303241c940b1899e02c2064c2ed02ed0076073801d01f1015e0808581132a076402b40bf886e0b4c192826d09a229d205bc2d3015502c61698521038e09b45478359047502ae1168566814f0b6403085e3032a2f6204cc1cd01ed02565138aa881171efc17e874c810701f40e4407984e2132408581a1038e022a035c525012901660808078802b00840e681bf0029015617b823080430a6c15180fd03b5005600a81db0539004600882f705da1dc2008c7eb05e21dca002c78b05e2206a000c53b00020084041800501ae0164294806b099a070c04c817514360b6428a8479066a004453f80db025601542028a3880d70084002806b0972176a035c79f05e201aa002c005010600040538002800b020c0558021000a073c5e38515144200da055c083004200140b340a7898a073c12b8bc70a2a2dda002c0050147132408581c704e206841208209040e0b642d440958a4e14a440a409385a600da041c095000602bc27580210126020c17e8228813f10ec31f4095804202bc04980030452072c17e8083012a09b404f84b902ad027e0108180812b133404a4093815e024c04f8437014318fc001409f800618fc21e84c9013d024e05784c90042035425b827101260c1204ac189012a090204fc27103962bcc1cd409b89920f92049c1cb06cd020e3af84b90ec501ae41a84b91061016600288070972202a02ac88509722222010c021007704bc00140218042000c01d80af039e015201dc03b006d015e0e280de80ab00040d98b6c80770084001803b015d014e21d810112e615dc1f483d101c5014622481210ab500fe0e781fc807700040e98a7914420cf4143812a806b073c2b5402b85c616a41074021800604bc20685a5015e000c0e78023015e000c29d8b6d066a008400282d3176a0a8c58880db07ba16cc303802b05e228243ba402b905a1fb450a86d48047091c250402185a62ed420a8028801b1e3c17b816e80171ebc3fe40058016001429b800300020084266812f039605d424d81ab0a26145419f8023006a10cc02a800d005613ac0b28313029206dc06c809307c609bc0504035800600140da80210396133424d834516ae070c139800b0a76000420b821f0f81008e0e584cd064e0f7a010c035000600840da8022806b000c005851d01a606d45c04023848a08a2010c003000a06d4005853b000213144e980a716ae2aac20b8ae1043e1c12005c00300d6001429d80010042072c0e881c101be002c19e821b15c21c12005c1d10382037c29b851d004605c407481e90015008616780050a6e000c28e800102460d1419e817100421334246851901be079c22381b880430004002800302460cf41a28171067e0b3c29b8aab092a06ac07480df00ae045c0f589d101b20c540db8021006a13ac0b24035859e045c0708bb3012500860018495059e00140d5811700a22742005c1170a322d7406c848f062a10b45a98164800b000c0da80030042072c02880050a6e002c0728003014e00840e5855900ce094c04781eb172a0b242d2402b8a2611241d581388043000c00280a70016039429d841504520084164800d0e760c4c02a8001086e0aec2338199026e097a006c5370ab61564033825303d600ac006803f0b0e093a010c53b001610541358003000a029c072851d006a133436e8109004100d62d28001025a159a008cb030dd500160018ae1000a072c2d24005800600441898005006a13340db84cd0936278401d823e800b004400282ad0626002c00184cb036e00d4109825b00b2080c0294005800a000c2668034800b00441898003036e00140418035047e025603e89e081070014001849b00220c4c0db830d006e024c137808281270f6412f4051861a1692002c00300220c4c0db853b000a002c461841301ca024c02880208127000c0088313036e002c07280050212014610980a280230014072853700060044028854b09961334033855915c207ac1298209005e060c01b408b967a0822041c083047d016629d88c30826044c0d44051800a000c24d800b01ca14dc0338559011e07ac1298209007e016a010c22901262662008c0050016039429b80030212004401084cb00ce156c2ac809b013e07ac1298455041206b41ca402180060394002802100022b8424a849b007a085c12a81f70476169201ac00501ca028a010c53700ce15640f58253040d00160018001098a08642708005062a09f416e834d017e097a002c003098a2f1c01085370ab614545558b6b0a76002c46184130a3a00144f08355144600d401d8587058201440fb82410361014600184c5178e008428a85370582) (ReplayFast.packedGroup 6 0x5643de40478a5214f42ff85ad024a0f1c51283350a5214f430385cd0c0a158c02387b915fa09fc57b8850815300fc5c04075807e0022027c0010a5201a45d880a900ea14f42ff884f0b5a013c42340a9800214a45d8853d0bfe216c42f8865078e11cc11e881e80eb00045d8853d0bfa17fc03a8b81001a001407c881d05e21e3203ac53d0bfe177c03a808110ba21841e38b2e80d327fc03440a1819e0a7204cc1bb066a1602034c84d001210ec07a8001000625cc31f8069067e015c216836d170101a6294853d0c0e1734302856302d20494023c6850d1221544228b7500d207ec56a84f1030e078c26b8584804b03fc3fb401385f21cd2004c047001200940094009808e00dc0508099008e004c1fa800905ee0bd435f40a1808e0264361801307ea0bec3668009022d026600983f50132002402380368133004c20080470a761e5c17d82e4808f028404c804701a5028636c80998132004c20280470182026436d80128133028404c85210866000c051c4cd0a9902860098407008e03740098407109902663e080478a76004c1fa8047001209aa023c013008e14ec17a82e4808f02a40098405008e04543dd40478026101c28f8003099a1b74426401d84fe0072020c48b00da0cf4010403d81420422015c09916321eaa00ec2830f61004e00e801310110076009801d10c60bb441e401d8056004c29d8415003a1b7c17686d6803b00040594013802600440018001003a011c035853d0bfe177c00984cd0146201c40582c716c209841088bd0802703640008041003a011c01e82f70f3e1b143cb80130f4500f600184cd003a073c01e85291436125419a8515033a28e206aca01099a125428a80d4808300f406c8a090bfe16b4015801d020e000c0e780e1178e0cd428a804105f20bdc512870e8083131431f8b77087a278201ec0d9141218142b185ff0bbe174c015853b082a000400e804702220104059803c8223041c0158004820f007402380a2820b00044f5401d8056007207fc2f90e6503be17a876a80eb2e142398b4f006b06ec19a8034808b0bdc17687808083230445f84750a16117c16387a7042209840e3895b17a222ec2668429158a22f201ec6f50dee11d4285845f058e1b1c1088261038e256c5e886ef099a10a456286f2804f0be417b870c8027044450485fd0b2e0c0c303857f0c0a158c2e3852908ea00f403a850b08be13541638295094e099402281df048629440cd8591002604ec2b48027008103862628a1a81b31fcc42486d90056000429d84150167044405989b1027e0e444cd8953026626f2059c0b307220a7a06acb7704ad02ce14f89690349028617c82f70e0d026617a82f90e2901d623a84d9069e129201ec47509b60782015c02b087600f403580010a7a18142b185c70a7601d43f988071012000c04c82e301421dd4285863f101502860e5863f01b2202a03ac02b00ea2e040018099839e032a03ac02b087600f403580010a7a18142e3851f0a7601d4429885110921b6405082e30166132404c40b3800621540e580d88143071c065800280eb00ac21d803d00d6000429e80b3014218142e3806b000214ec00181cb01960b8c03a80d9089502ce00181cb01961eda04cc53b0dba105c04c829e8117117c05982c6805700dc01e853b01161324138800303960904051802a811714ec06a82e3000600f403587270e52072c000853d0c0a171c04580d988ea117c26a82c70422129c130823903ba15ea06ac00303960342058c67b016205ac28a813481a328042668b570386126c1a28200819f145c06a40c38806030a066c0ad02b9032e082805680a31444028405780da015a029c06d00a502b623c80ac818f0ac406840bf879e0e0a05bca0102d902c6500821480430934010409992d2033a01ec01504ea000a01ac21317362eaa00ec53b05c6000406c401581e200541cc801d01e22aec00a80330a7602dc462401d802a03c401982d30a76007454680f303fa03bc2078155029e07fc0688462803b005407880991576007423e8033000200d426e80ff0a7a04842ff80cb0b5a2de41538a78806b02c4078403385a600d40194015802a0a1429c80f105a607b415e8a35018e047415c401581e200541fa803b05a6046c08c802916b5005607882d3002a000429d80d8802b00f4078853b020201b421d80cd07d2105c0808a7900da0b4c00a8a71017d00f601d80f101c200f409080ca807b0b4c23b81cf16f229e401e81068243120c00140ff88321cfc178870c81c300ec07882d30a76038407f84170232046e4b48bcb023d046608c82ff05e21adc395829f0e81046608c82f30d821e0414f877082331c1c387829f0d6903fe07880e101df2aec05b40e185a614e414281ed146a0ae415e80ef023902c613682d3151e071c29080b101c103c6023803b006e00fc00140c58e92057c0784005800a0bdc06240eb81fe034e17c82ed0d6d011e000803b006e03dc07580d307ea0094004c047020200245c841178d720bfc36141098e5a0bfc3b940f988e603e207fc6b905e61b4a078c749103903ae29c828503da0b1451a82b9057a03ac30840d3806e0044078853d0bfe17f42d6859701fe003423b81cf16f20cd4082810901a60bc440d8a251039034e0698a250f19042617b82ed01a628943c0410580da06ca07fc0f10a7a))) (q (q (ReplayFast.packedGroup 6 0x232c03188c8801b158402d80310545002e5e98238800f0ef4099898280030004169800715820a8a000c2d3000e000407980fd13c6016a003c38f000e000429082d300162afc21b8325001a1054080848b0306035c36e80250171002e2078033082d001e0058a710002004c00a843d05a600a4001833b000e008200ac013000200540e78013000200540298a23005609ac53882cb023e0b4c01481050122009a00ac01500b20d1a009c003036a000c00084e9005609ac53882d3005215b408d86170042007c0568013020a009e3768897101a009c183402b81e61502013c8b910f60ea44534015887610f41a3400d81e60032000c2d30001004648b88fa80030004019801513c6009a006c2d500560c82000c0110a760034135841500020b4c4f5400d802200bc16a803505460514000853b001900d616a8ac0805f0b5400ac011005e0a6c2fb8287002a083c105826903dd004e048801300d100be0e78002801b27ac00688c480570a74063814a804f158402d8103054500961f183390141004e0448097078100461c78076801b0b54192806104a20e6418880a703fe0a6c2888abb0156049c226846b09e6155a005c2d71439002620b8a84800b002400288088013003401a800900160014000803d004a00440098527007d00465ac8011006e1fe2006c03500ea002a004c00b004e0014004804f0019005e12e855880231fdc1fc87f88017002c01a8005001202d402580108017001400587fd05da1fc2005c0350016001400480010056005c293801316b1005e01e853f0eda17fc2e98017008a0be419b8730805700d40048001008611cc1ed8a10802f1fd45b987f68017009c004800b000a02a400b803c801700040048005004e00ac20580f5008e1204077800b066a2d643b64027806a01040028009004e004401780f30169009e01a8041000a002400080110166009c02284030091009e01380498ff60be41ba8736808b1fdc17c83750e65009e2a185fd0bfe0114013804905f21ce439a852701f101263fe8b5901f21fe2013c08116620cbc2808027102501163fb8811101e0be429380270e65010600280b5006a01d4020400d807a0034015404381e201aa020c041000a000402280430079011602282f90e6e1cc439c80c30e6501163fd87f50ffa030c3fb4043816600d2020c005002200241ba8035806a001407640358fe6001600280f7000a00d4024403f87f200de4da8044806b00241ba8035000a1eda01ac00510a500be0ea84cf054200bc28a8b1a805f075450082a103ca14540eb40278a7e17fc2ef85d308e61db401a8ad8803b133428e8582800b002400e8043000a0fd40178003006e010401f802680830fd401b83750e8e0fe4062403781f60cfc4ac402f803a001401b800900860fd4020802f00e1009e17c82f71686009a020c037000a007402a8003000a0fd4021800900a602da017c43701e6290c017817c806f002400e804306ea021a006c0fb0161001602080430002001400680370a5201ba022c1d500c9003600080c90a5214fc2fe85ff0e8e03e406240058086002401f8009003a010c02083750a52000429f85fd0bfe001400680f9008901be29f85ff0b5a07543a380c500cb019451240578a22096425185588083010c00e8009008202a407d80570866102c1f6833f000214a419a876d002e05fa02bc0010a5203ec219840b07da0cd43b6805708660fb42998491021d015e07d8bc50a2e143c219840b07da015c072817e80af102c170402f805e2e72020c009003a010c03e80b701f602c429480010a7e18142b185ff0b3601b4020805700a6032c21d8147066a0cf419f80e30c7e05840c182ed00de033c1bc82f706c21e0a03ec0830086002407d807d006d020e00485290086000404183750019020e5a780991709010e06680430006002411280830f8e0fe43e44083809e1f02021c01d010600745a28003008610dc28e80a2808700740218083819a1c5a021c0850106010c0018001019a2e0404d808b025e1f4204dc7e90fca1f841e38b30810b2e0404180430006007400080cd025e14a4042853f0bfe16b404d8a250f8a1f540608475013d030629f86050ac617fc2ef8429013f03043f3409b8fc61f6c06087e4810b1f743ec80c10fc1020e5c080830136000a041c003063e010c0018b810396131404189e08087007400180430012013c5184043819a000c00e8009010a1c5c04f833f008614ec07a8b53021a02fc10e40c18752030204fc52900020bb422587b509320302042c003010a10e431f408580061314066801d0002027c17c85290a7e17fc2dd87230e3e1c7404286230e41027e04f8002819f20e441d877d09322812023c0f5008d033617a801c81830c6c2c4406580ca0cd406d816b0a2a29fa05bc0fb006e02c605b8a0103aa02c453f8973068a076a00ec01d009902ce00480a981f601f616c866080d302b407180cc802f2afc00b4047886e060c03e8a7d059a102c5648480803b011c0048529000214fc2ff800300d200fc0278979170214a426681cb109216b41e38a25164611bc00e85f280d3211c027cabf086e0b3407a840b030605f42408a9d068a0cfc0a680df038600ba023c84d009e00040348847008e02a40408b2f078e2122054c0a90011011e004804f007e01a45d880010012013c4238169008e) (ReplayFast.packedGroup 4 0x44001836f00520004290829100f600ac11181c7004a0dd4267805d01020624007807f0b16080c0fb84130042230c12b800d139e27144a9897b037a00b4052856f00bd001e0148003002201b4080808d034602fc0c681c70061000e00480030002004c0c581c7151e19841ba80070a2e1444143800b00ae005c102801f046a099c033831703222b2a009c02b0006197a003c007151d0026001865f0021001e264810b03e20e2a001c02f038e001c06a8002800f000c0498007052e071c29084cd02ea034450d850d0c19001e0498013038e0b1416c82db00520a8428a8287051205d408f800700a2006c004801480270b1403c400785b6024c0e38029058a0b641508289023e14540ba82870a2200040138013001a001c00dc0570035009e113801b002e08241338067062e027422784ee802f07bc1248016801b009c25a800c802300a4008403180022aba015c001005500be00082db005700a45574015918600542098112800f001c0754029800606d40008004804f20fc17688668037080c1ec40118002006a003c007002223a2012c1c701d1008643582ed1085007e11f817914e9003642082ed10d1002e290800d0b5202f4047800a802b1bec37e86f90dfe1c0437881a70e05004e00988cb118e0ffc38140138ed2231c38188171086)) (q (ReplayFast.packedGroup 2 0x39a003c00315cd00160018ae7000a296429b830d000e094c13b89650a7201ca003ca49000b002428e8007099a183c0058005000e1334006827906a608845b48b62801b002428e8007099a1b72005c007003a00260268023099a28ec13c812f04da0252003c0af0007000c00c8003007600aa001cb7b000e) (ReplayFast.packedGroup 1 0x7147e048400180390012000c05780050001002600180ba80030024427800105cd00260018172800b00240e580048013020426681c30396)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16158 : (runProg 6 (evenMask 217) (s16158,get4 s16158 0) p16158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h80 h84 h93 h100 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s16158 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5444 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z1010 84),Z2252,Z3860⟩,⟨⟨Z293,(R (R Z5665 u36 36) u100 100),Z293,Z293⟩,(R u57 Z1242 57),(R Z2556 u117 117),(R Z4412 u93 93)⟩,⟨⟨Z485,Z6768,Z485,Z485⟩,Z1553,(R u57 Z2940 57),Z4896⟩,⟨⟨(R Z703 u94 94),Z7049,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1962,Z3446,(R (R Z5226 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5515 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1075 u93 93) u117 117),Z2334,Z4012⟩,⟨⟨(R u71 Z333 71),(R (R Z5687 u36 36) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,(R Z1339 u94 94),Z2619,(R (R Z4496 u36 36) u100 100)⟩,⟨⟨(R Z544 u107 107),Z6799,(R Z544 u107 107),(R Z544 u107 107)⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),(R u126 (R u121 Z2998 121) 126),Z4944⟩,⟨⟨Z779,(R (R Z7192 u28 28) u80 80),Z779,Z779⟩,(R u71 Z2021 71),Z3645,(R (R (R Z5254 u36 36) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5579 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1128 u94 94),Z2402,(R Z4220 u107 107)⟩,⟨⟨(R u71 Z370 71),(R Z5758 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1393,(R (R Z2741 u54 54) u61 61),(R Z4770 u93 93)⟩,⟨⟨Z580,Z6833,Z580,Z580⟩,Z1756,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4970 u93 93) u107 107)⟩,⟨⟨(R u84 Z894 84),Z7508,(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z2081 u100 100),Z3739,(R Z5348 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5619 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1182,(R (R Z2480 u46 46) u64 64),Z4304⟩,⟨⟨Z456,Z6736,Z456,Z456⟩,(R u84 Z1440 84),(R u127 Z2859 127),(R (R Z4838 u36 36) u100 100)⟩,⟨⟨Z632,Z6925,Z632,Z632⟩,Z1879,Z3326,(R (R (R Z4998 u36 36) u100 100) u117 117)⟩,⟨⟨Z935,Z7708,Z935,Z935⟩,Z2166,Z3805,Z5379⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5450 u36 36) u100 100) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u84 Z1019 84) u116 116),Z2280,Z3864⟩,⟨⟨(R u71 Z318 71),(R (R Z5669 u36 36) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u121 Z1271 121),(R (R Z2582 u54 54) u58 58),(R (R Z4423 u36 36) u100 100)⟩,⟨⟨Z489,Z6774,Z489,Z489⟩,Z1584,(R u121 Z2952 121),Z4924⟩,⟨⟨(R u7 Z716 7),Z7061,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1974,Z3495,(R (R Z5235 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5523 u36 36) u93 93) u100 100) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1079,(R Z2346 u125 125),Z4072⟩,⟨⟨(R u7 Z337 7),(R (R Z5693 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1364 u28 28),Z2652,(R (R Z4508 u36 36) u100 100)⟩,⟨⟨Z548,Z6812,Z548,Z548⟩,(R u65 Z1689 65),(R u57 Z3022 57),Z4949⟩,⟨⟨(R u65 Z843 65),(R (R Z7200 u80 80) u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2044,Z3689,Z5270⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5589 u36 36) u100 100) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1143 7),(R u127 Z2430 127),Z4236⟩,⟨⟨(R u65 Z418 65),Z5835,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1425 84),(R u126 Z2813 126),(R Z4775 u107 107)⟩,⟨⟨Z592,Z6850,Z592,Z592⟩,(R Z1760 u100 100),(R Z3120 u128 128),(R Z4982 u107 107)⟩,⟨⟨(R u84 Z902 84),Z7572,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u57 Z2089 57),Z3759,(R (R (R Z5354 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5645,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u84 Z1213 84),(R (R Z2504 u80 80) u128 128),(R (R Z4324 u36 36) u100 100)⟩,⟨⟨Z470,(R Z6746 u116 116),Z470,Z470⟩,(R u30 Z1455 30),Z2878,(R (R Z4844 u36 36) u100 100)⟩,⟨⟨Z652,(R Z6940 u80 80),Z652,Z652⟩,(R Z1921 u117 117),Z3353,Z5054⟩,⟨⟨(R u84 Z947 84),(R Z7759 u28 28),(R u84 Z947 84),(R u84 Z947 84)⟩,Z2185,Z3827,Z5400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5467,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1023,(R (R Z2290 u100 100) u107 107),Z3881⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5675 u36 36) u100 100) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1288,Z2605,(R (R Z4470 u36 36) u100 100)⟩,⟨⟨Z503,(R Z6786 u80 80),Z503,Z503⟩,(R u127 Z1589 127),(R u121 Z2957 121),Z4931⟩,⟨⟨(R u71 Z745 71),(R Z7075 u80 80),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1987 7),Z3521,(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5527 u36 36) u93 93) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1088,(R u126 Z2384 126),Z4114⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1379,(R Z2664 u116 116),(R Z4716 u117 117)⟩,⟨⟨Z555,(R Z6819 u28 28),Z555,Z555⟩,(R u65 Z1704 65),(R u121 Z3046 121),Z4955⟩,⟨⟨(R u65 Z851 65),(R Z7288 u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2064,Z3712,(R Z5327 u93 93)⟩⟩,⟨⟨⟨Z141,(R (R Z5593 u36 36) u100 100),Z141,Z141⟩,(R u71 Z1163 71),(R u127 Z2441 127),(R Z4260 u93 93)⟩,⟨⟨(R u65 Z427 65),Z6717,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u84 Z1429 84),(R Z2821 u117 117),Z4794⟩,⟨⟨Z596,Z6865,Z596,Z596⟩,(R Z1787 u36 36),(R u127 Z3255 127),Z4988⟩,⟨⟨(R u84 Z906 84),(R Z7633 u28 28),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u121 Z2119 121),Z3775,(R (R Z5358 u36 36) u100 100)⟩⟩,⟨⟨⟨Z265,(R (R Z5655 u36 36) u100 100),Z265,Z265⟩,(R u84 Z1221 84),(R u57 Z2509 57),(R Z4372 u93 93)⟩,⟨⟨Z477,Z6753,Z477,Z477⟩,(R u62 (R u30 Z1509 30) 62),(R (R Z2904 u54 54) u64 64),Z4857⟩,⟨⟨Z657,Z6978,Z657,Z657⟩,Z1925,Z3382,(R Z5208 u93 93)⟩,⟨⟨(R u84 Z997 84),(R Z7810 u116 116),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2207,Z3833,(R Z5425 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5509 u36 36) u93 93) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1044,Z2310,Z3988⟩,⟨⟨(R u71 Z329 71),(R (R Z5681 u36 36) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1328,Z2611,(R (R Z4484 u36 36) u100 100)⟩,⟨⟨Z525,Z6793,Z525,Z525⟩,Z1606,(R (R u121 Z2964 121) u125 125),Z4939⟩,⟨⟨(R u71 Z751 71),(R Z7133 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2012 71),Z3613,(R (R Z5250 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5535 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1123 u94 94),(R u126 Z2391 126),Z4204⟩,⟨⟨(R u71 Z363 71),(R (R Z5705 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1389,Z2671,Z4738⟩,⟨⟨(R Z569 u28 28),Z6824,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1743,(R u121 Z3059 121),Z4960⟩,⟨⟨Z859,(R Z7375 u116 116),Z859,Z859⟩,Z2076,Z3733,(R (R Z5340 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5608 u107 107),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1171 71),Z2459,Z4282⟩,⟨⟨Z436,Z6722,Z436,Z436⟩,(R u84 Z1434 84),Z2837,(R (R Z4826 u36 36) u100 100)⟩,⟨⟨Z609,Z6894,Z609,Z609⟩,(R (R Z1815 u100 100) u107 107),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z4994 u36 36) u100 100)⟩,⟨⟨Z910,Z7663,Z910,Z910⟩,(R (R Z2159 u46 46) u58 58),Z3782,Z5363⟩⟩,⟨⟨⟨Z287,(R (R Z5660 u36 36) u100 100),Z287,Z287⟩,(R u84 Z1227 84),(R u121 Z2541 121),(R Z4396 u93 93)⟩,⟨⟨Z481,Z6760,Z481,Z481⟩,(R u62 (R u30 Z1516 30) 62),(R (R Z2926 u116 116) u128 128),Z4866⟩,⟨⟨Z696,Z7012,Z696,Z696⟩,(R (R Z1949 u46 46) u54 54),Z3388,(R Z5222 u93 93)⟩,⟨⟨(R u84 Z1002 84),(R Z7844 u116 116),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2245,Z3840,(R Z5434 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5445 u36 36) u100 100) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z1013 84),Z2254,Z3861⟩,⟨⟨Z295,(R (R Z5666 u36 36) u100 100),Z295,Z295⟩,(R u57 Z1248 57),Z2560,(R Z4416 u93 93)⟩,⟨⟨Z486,Z6770,Z486,Z486⟩,Z1554,(R u57 Z2945 57),Z4901⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z7051 u116 116),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,Z1963,Z3447,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5517 u93 93) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1076,(R Z2342 u125 125),Z4056⟩,⟨⟨Z334,(R (R Z5688 u36 36) u100 100),Z334,Z334⟩,(R Z1340 u94 94),Z2623,(R (R (R Z4500 u36 36) u100 100) u117 117)⟩,⟨⟨(R Z545 u107 107),Z6806,(R Z545 u107 107),(R Z545 u107 107)⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),Z3018,Z4945⟩,⟨⟨(R u1 Z814 1),(R Z7196 u80 80),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2022 71),Z3649,(R (R Z5255 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5584 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1132 7),(R Z2426 u63 63),Z4224⟩,⟨⟨(R u1 Z389 1),(R Z5759 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1421,(R (R Z2744 u54 54) u61 61),Z4771⟩,⟨⟨Z581,(R Z6841 u28 28),Z581,Z581⟩,Z1757,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4973 u93 93)⟩,⟨⟨Z897,Z7518,Z897,Z897⟩,(R Z2082 u100 100),Z3753,Z5349⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5621 u107 107) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1197,Z2485,Z4306⟩,⟨⟨Z459,Z6739,Z459,Z459⟩,Z1443,(R u127 Z2860 127),(R (R Z4839 u36 36) u100 100)⟩,⟨⟨(R Z646 u93 93),Z6928,(R Z646 u93 93),(R Z646 u93 93)⟩,Z1893,Z3335,(R (R Z4999 u36 36) u100 100)⟩,⟨⟨(R Z940 u20 20),(R Z7734 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2177,Z3806,(R Z5383 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5451 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R u84 Z1020 84) u116 116),Z2281,Z3866⟩,⟨⟨(R u71 Z319 71),(R (R Z5670 u36 36) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1276 121),(R (R Z2586 u54 54) u58 58),(R (R Z4424 u36 36) u100 100)⟩,⟨⟨Z490,(R Z6781 u80 80),Z490,Z490⟩,Z1585,(R u121 Z2953 121),(R (R Z4925 u36 36) u100 100)⟩,⟨⟨(R u7 Z719 7),Z7064,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1975,Z3500,Z5237⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5524 u36 36) u93 93) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u30 Z1081 30),(R u126 Z2377 126),(R (R Z4074 u36 36) u100 100)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5694 u36 36) u100 100) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1372,(R Z2661 u116 116),(R Z4602 u107 107)⟩,⟨⟨Z550,Z6815,Z550,Z550⟩,(R u65 Z1692 65),(R u57 Z3033 57),(R Z4952 u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z7253 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2053 u36 36),Z3707,Z5314⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5590 u36 36) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1145 7),Z2431,Z4246⟩,⟨⟨(R u65 Z421 65),Z5850,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1426,(R u126 Z2815 126),(R Z4785 u93 93)⟩,⟨⟨(R Z593 u80 80),Z6851,(R Z593 u80 80),(R Z593 u80 80)⟩,(R Z1761 u100 100),(R u126 Z3207 126),Z4985⟩,⟨⟨(R u84 Z903 84),Z7577,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u57 Z2095 57),Z3760,(R (R Z5355 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5650,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u84 Z1215 84),(R (R Z2505 u80 80) u128 128),(R Z4334 u107 107)⟩,⟨⟨Z472,Z6748,Z472,Z472⟩,Z1461,Z2897,(R (R Z4846 u36 36) u100 100)⟩,⟨⟨Z653,(R Z6942 u80 80),Z653,Z653⟩,(R Z1922 u117 117),Z3373,Z5193⟩,⟨⟨(R u84 Z948 84),(R (R Z7764 u28 28) u116 116),(R u84 Z948 84),(R u84 Z948 84)⟩,Z2187,Z3828,(R Z5418 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5475 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,(R Z2291 u107 107),Z3966⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z5676 u36 36) u100 100) u107 107) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u30 Z1293 30),(R Z2607 u116 116),(R (R Z4472 u36 36) u100 100)⟩,⟨⟨Z515,(R Z6788 u80 80),Z515,Z515⟩,(R u127 Z1597 127),(R u121 Z2961 121),Z4935⟩,⟨⟨(R u71 Z746 71),(R Z7076 u80 80),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1990 7),Z3524,(R (R Z5247 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1112,(R u126 Z2386 126),Z4192⟩,⟨⟨(R u7 Z342 7),(R (R Z5699 u36 36) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1381,Z2665,Z4724⟩,⟨⟨Z557,Z6820,Z557,Z557⟩,Z1706,(R u121 Z3048 121),Z4956⟩,⟨⟨(R u65 Z853 65),(R (R Z7297 u28 28) u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2070,Z3713,(R (R (R Z5328 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5594 u36 36) u100 100) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u71 Z1165 71),(R u127 Z2443 127),(R (R Z4266 u36 36) u100 100)⟩,⟨⟨(R u65 Z428 65),Z6718,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u84 Z1431 84),Z2825,(R Z4813 u93 93)⟩,⟨⟨(R Z597 u80 80),(R Z6879 u116 116),(R Z597 u80 80),(R Z597 u80 80)⟩,(R Z1788 u36 36),(R u127 Z3256 127),(R (R Z4991 u36 36) u100 100)⟩,⟨⟨Z907,Z7639,Z907,Z907⟩,(R u121 Z2126 121),Z3776,(R (R (R Z5359 u36 36) u100 100) u117 117)⟩⟩,⟨⟨⟨Z268,(R (R Z5657 u36 36) u100 100),Z268,Z268⟩,Z1223,(R u57 Z2512 57),(R (R (R Z4374 u36 36) u93 93) u100 100)⟩,⟨⟨Z478,(R Z6754 u28 28),Z478,Z478⟩,(R u62 (R u30 Z1510 30) 62),Z2914,Z4862⟩,⟨⟨(R u30 Z658 30),Z6988,(R u30 Z658 30),(R u30 Z658 30)⟩,Z1928,Z3384,Z5209⟩,⟨⟨(R u84 Z998 84),(R Z7813 u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2212,Z3835,(R (R Z5431 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5511 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1046,(R (R Z2316 u46 46) u61 61),(R Z3996 u93 93)⟩,⟨⟨(R u71 Z330 71),(R (R Z5682 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1336 u94 94),(R Z2612 u116 116),(R (R Z4486 u36 36) u100 100)⟩,⟨⟨Z540,Z6794,Z540,Z540⟩,(R u30 Z1620 30),(R u126 (R u121 Z2992 121) 126),(R (R Z4940 u36 36) u100 100)⟩,⟨⟨Z764,(R Z7168 u116 116),Z764,Z764⟩,(R u71 Z2013 71),Z3620,(R (R Z5251 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5539 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1124 u94 94),(R u126 Z2393 126),(R (R Z4206 u36 36) u100 100)⟩,⟨⟨(R u71 Z364 71),(R Z5708 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1390,Z2677,(R (R Z4739 u36 36) u100 100)⟩,⟨⟨(R Z571 u28 28),Z6826,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1744,Z3071,(R Z4966 u93 93)⟩,⟨⟨Z864,(R (R Z7449 u28 28) u80 80),Z864,Z864⟩,(R Z2077 u100 100),Z3735,Z5342⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5610,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u71 Z1172 71),Z2463,Z4292⟩,⟨⟨Z440,Z6724,Z440,Z440⟩,(R u84 Z1435 84),Z2838,Z4828⟩,⟨⟨Z620,Z6895,Z620,Z620⟩,(R (R Z1816 u100 100) u107 107),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z4995 u36 36) u100 100)⟩,⟨⟨Z915,Z7667,Z915,Z915⟩,(R (R Z2161 u46 46) u58 58),Z3783,(R Z5364 u107 107)⟩⟩,⟨⟨⟨Z288,(R (R Z5661 u36 36) u100 100),Z288,Z288⟩,Z1232,(R u121 Z2542 121),(R Z4400 u93 93)⟩,⟨⟨Z482,(R Z6762 u116 116),Z482,Z482⟩,(R u62 (R u30 Z1518 30) 62),(R (R Z2929 u116 116) u128 128),(R Z4874 u107 107)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z7032 u116 116),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z1953,Z3390,(R (R (R Z5223 u36 36) u93 93) u100 100)⟩,⟨⟨(R u84 Z1004 84),(R Z7849 u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2246,Z3854,Z5436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5448 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z1017 84),Z2258,Z3862⟩,⟨⟨Z296,(R (R Z5667 u36 36) u100 100),Z296,Z296⟩,(R u121 Z1265 121),Z2576,(R (R Z4421 u36 36) u100 100)⟩,⟨⟨Z487,Z6772,Z487,Z487⟩,Z1555,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4921⟩,⟨⟨(R u7 Z710 7),(R Z7053 u80 80),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1966,Z3469,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1077,(R Z2344 u125 125),Z4060⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5689 u36 36) u100 100) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1341,Z2634,(R (R Z4504 u36 36) u100 100)⟩,⟨⟨Z546,(R Z6808 u28 28),Z546,Z546⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),(R u57 Z3020 57),Z4947⟩,⟨⟨(R u1 Z817 1),(R Z7198 u80 80),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2023 71),Z3670,(R (R Z5256 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5587 u36 36) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1137 7),(R Z2427 u63 63),Z4228⟩,⟨⟨(R u1 Z398 1),Z5772,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1422 84),(R u126 Z2809 126),(R (R Z4772 u36 36) u100 100)⟩,⟨⟨Z587,(R Z6844 u28 28),Z587,Z587⟩,Z1758,(R (R Z3118 u116 116) u128 128),(R (R Z4979 u36 36) u100 100)⟩,⟨⟨Z899,(R Z7562 u116 116),Z899,Z899⟩,Z2083,Z3756,(R (R Z5352 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5632,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1202,Z2491,Z4308⟩,⟨⟨Z467,Z6741,Z467,Z467⟩,(R u30 Z1450 30),(R u127 Z2868 127),(R (R (R Z4840 u36 36) u100 100) u107 107)⟩,⟨⟨(R Z649 u93 93),(R (R Z6936 u28 28) u80 80),(R Z649 u93 93),(R Z649 u93 93)⟩,Z1899,Z3337,(R (R Z5000 u36 36) u100 100)⟩,⟨⟨(R Z942 u20 20),(R Z7742 u28 28),(R Z942 u20 20),(R Z942 u20 20)⟩,Z2180,Z3821,(R Z5387 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5452 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u84 Z1021 84) u116 116),Z2284,Z3868⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5672 u36 36) u100 100) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1277 121),Z2592,Z4452⟩,⟨⟨Z491,(R Z6782 u80 80),Z491,Z491⟩,(R u127 Z1586 127),(R u121 Z2955 121),Z4927⟩,⟨⟨(R u7 Z723 7),(R Z7069 u80 80),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1976,Z3505,(R Z5238 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1082,(R u126 Z2380 126),Z4084⟩,⟨⟨(R u7 Z339 7),(R (R Z5695 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1373,(R Z2662 u116 116),(R Z4696 u117 117)⟩,⟨⟨Z551,Z6817,Z551,Z551⟩,(R u65 Z1694 65),(R u57 Z3034 57),Z4953⟩,⟨⟨(R u65 Z847 65),(R Z7270 u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2058,Z3708,(R (R Z5315 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5591 u36 36) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1146 7),(R u127 Z2435 127),Z4248⟩,⟨⟨(R u65 Z422 65),Z6614,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1427,(R u126 Z2816 126),Z4786⟩,⟨⟨(R Z594 u80 80),Z6856,(R Z594 u80 80),(R Z594 u80 80)⟩,(R Z1764 u100 100),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z4986⟩,⟨⟨(R u84 Z904 84),(R Z7588 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u121 Z2115 121),Z3762,(R (R Z5356 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5653 u36 36) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u84 Z1219 84),(R (R Z2506 u80 80) u128 128),Z4352⟩,⟨⟨Z473,Z6751,Z473,Z473⟩,(R u62 (R u30 Z1504 30) 62),(R (R Z2899 u54 54) u64 64),(R (R Z4847 u36 36) u100 100)⟩,⟨⟨Z654,Z6955,Z654,Z654⟩,(R Z1923 u117 117),Z3376,Z5195⟩,⟨⟨(R u84 Z952 84),(R Z7774 u116 116),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2188,Z3829,(R (R (R Z5419 u36 36) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5476 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1038,(R (R Z2292 u100 100) u107 107),Z3976⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5677 u36 36) u100 100) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R Z1312 u28 28) u58 58),(R Z2608 u116 116),(R (R Z4474 u36 36) u100 100)⟩,⟨⟨Z519,(R Z6789 u80 80),Z519,Z519⟩,(R u127 Z1598 127),(R u121 Z2962 121),Z4937⟩,⟨⟨(R u71 Z748 71),(R Z7078 u80 80),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1997 7),Z3570,(R (R Z5248 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5529 u36 36) u93 93) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1118,(R u126 Z2388 126),Z4196⟩,⟨⟨(R u7 Z343 7),(R (R Z5700 u36 36) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1384,Z2667,Z4734⟩,⟨⟨Z561,Z6822,Z561,Z561⟩,Z1712,(R u127 (R u121 Z3055 121) 127),(R Z4957 u107 107)⟩,⟨⟨(R u65 Z854 65),(R Z7300 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2071,Z3718,(R Z5333 u93 93)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5595 u36 36) u100 100),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u71 Z1167 71),(R Z2449 u107 107),(R (R Z4268 u36 36) u100 100)⟩,⟨⟨(R u65 Z430 65),Z6719,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1432,Z2826,(R (R (R Z4814 u36 36) u93 93) u100 100)⟩,⟨⟨(R Z598 u80 80),(R Z6886 u80 80),(R Z598 u80 80),(R Z598 u80 80)⟩,Z1791,(R u127 Z3257 127),(R (R Z4992 u36 36) u100 100)⟩,⟨⟨Z908,(R Z7645 u28 28),Z908,Z908⟩,(R u121 Z2128 121),Z3778,(R (R Z5360 u36 36) u100 100)⟩⟩,⟨⟨⟨Z270,(R (R Z5658 u36 36) u100 100),Z270,Z270⟩,(R u84 Z1225 84),(R u57 Z2518 57),(R (R (R Z4376 u36 36) u93 93) u100 100)⟩,⟨⟨Z479,Z6755,Z479,Z479⟩,(R u62 (R u30 Z1513 30) 62),Z2920,Z4863⟩,⟨⟨Z663,(R Z6993 u28 28),Z663,Z663⟩,Z1931,Z3385,(R (R Z5210 u36 36) u100 100)⟩,⟨⟨(R u84 Z999 84),(R Z7828 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2242,Z3837,Z5432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5512 u93 93) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1072 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z4002 u36 36) u100 100)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5683 u36 36) u100 100) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1337 u94 94),Z2613,(R (R Z4492 u36 36) u100 100)⟩,⟨⟨(R Z541 u107 107),Z6795,(R Z541 u107 107),(R Z541 u107 107)⟩,(R (R Z1653 u80 80) u94 94),(R u126 (R u121 Z2996 121) 126),Z4941⟩,⟨⟨Z770,(R Z7173 u80 80),Z770,Z770⟩,(R u71 Z2018 71),Z3642,(R (R Z5252 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1126 u94 94),(R u126 Z2394 126),(R (R Z4208 u36 36) u100 100)⟩,⟨⟨(R u71 Z366 71),(R Z5755 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1391,Z2735,Z4746⟩,⟨⟨Z574,Z6828,Z574,Z574⟩,Z1746,(R (R Z3092 u58 58) u64 64),(R (R (R Z4967 u36 36) u93 93) u100 100)⟩,⟨⟨(R Z885 u20 20),(R (R Z7484 u80 80) u116 116),(R Z885 u20 20),(R Z885 u20 20)⟩,(R Z2078 u100 100),Z3737,(R Z5343 u107 107)⟩⟩,⟨⟨⟨Z194,Z5611,Z194,Z194⟩,(R u71 Z1174 71),(R (R Z2475 u46 46) u64 64),Z4296⟩,⟨⟨Z452,Z6726,Z452,Z452⟩,(R u84 Z1437 84),(R Z2851 u63 63),(R Z4829 u107 107)⟩,⟨⟨Z621,Z6897,Z621,Z621⟩,Z1871,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z4996 u36 36) u100 100)⟩,⟨⟨Z917,Z7672,Z917,Z917⟩,(R (R Z2162 u46 46) u58 58),Z3789,Z5375⟩⟩,⟨⟨⟨Z290,(R (R (R Z5663 u36 36) u100 100) u107 107),Z290,Z290⟩,Z1235,(R u121 Z2547 121),(R Z4404 u93 93)⟩,⟨⟨Z483,Z6766,Z483,Z483⟩,(R u62 (R u30 Z1519 30) 62),(R (R Z2930 u116 116) u128 128),Z4887⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z7037,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,Z1956,Z3430,(R Z5224 u93 93)⟩,⟨⟨(R u84 Z1007 84),(R Z7851 u116 116),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2248,Z3858,Z5437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5449 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R u84 Z1018 84) u116 116),Z2261,Z3863⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5668 u36 36) u100 100) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u121 Z1270 121),(R (R Z2581 u54 54) u58 58),(R (R Z4422 u36 36) u100 100)⟩,⟨⟨Z488,Z6773,Z488,Z488⟩,Z1556,(R u121 Z2949 121),Z4922⟩,⟨⟨(R u7 Z714 7),(R Z7058 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1969,Z3471,(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u30 Z1078 30),(R Z2345 u125 125),(R Z4068 u93 93)⟩,⟨⟨(R u7 Z336 7),(R (R Z5691 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1358,Z2635,(R (R Z4506 u36 36) u100 100)⟩,⟨⟨Z547,Z6809,Z547,Z547⟩,(R u1 Z1672 1),(R u57 Z3021 57),(R Z4948 u117 117)⟩,⟨⟨(R u1 Z823 1),(R Z7199 u80 80),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2030,Z3672,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5588 u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1141 7),Z2429,Z4230⟩,⟨⟨(R u65 Z415 65),(R Z5814 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1423,(R u126 Z2812 126),Z4774⟩,⟨⟨Z588,Z6849,Z588,Z588⟩,(R Z1759 u100 100),(R (R Z3119 u116 116) u128 128),Z4981⟩,⟨⟨(R u84 Z901 84),(R Z7568 u28 28),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u57 Z2086 57),Z3757,(R (R Z5353 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5641,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u84 Z1209 84),(R (R Z2503 u80 80) u128 128),(R Z4316 u93 93)⟩,⟨⟨Z469,Z6744,Z469,Z469⟩,(R u30 Z1453 30),(R Z2874 u117 117),(R (R Z4842 u36 36) u100 100)⟩,⟨⟨(R Z651 u93 93),(R Z6939 u80 80),(R Z651 u93 93),(R Z651 u93 93)⟩,(R Z1920 u117 117),Z3351,Z5016⟩,⟨⟨(R u84 Z945 84),(R Z7754 u28 28),(R u84 Z945 84),(R u84 Z945 84)⟩,Z2183,Z3823,Z5398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5464 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u84 Z1022 84) u116 116),(R (R Z2289 u100 100) u107 107),Z3875⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5673 u36 36) u100 100) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1282 u93 93),Z2596,Z4464⟩,⟨⟨Z492,(R (R Z6783 u28 28) u80 80),Z492,Z492⟩,(R u127 Z1588 127),(R u121 Z2956 121),(R Z4928 u107 107)⟩,⟨⟨(R u71 Z742 71),(R (R Z7072 u28 28) u80 80),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1986 7),Z3519,Z5241⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5526 u36 36) u93 93) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u30 Z1087 30),(R u126 Z2382 126),Z4110⟩,⟨⟨(R u7 Z340 7),(R (R Z5696 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1378,(R Z2663 u116 116),Z4704⟩,⟨⟨Z553,Z6818,Z553,Z553⟩,(R u65 Z1695 65),(R u127 (R u121 Z3045 121) 127),(R (R Z4954 u36 36) u100 100)⟩,⟨⟨(R u65 Z849 65),Z7283,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2059,Z3710,Z5321⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5592 u36 36) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1158 71),(R u127 Z2437 127),Z4256⟩,⟨⟨(R u65 Z424 65),(R Z6716 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1428 84),(R u126 Z2818 126),(R (R Z4787 u36 36) u100 100)⟩,⟨⟨(R Z595 u80 80),Z6863,(R Z595 u80 80),(R Z595 u80 80)⟩,Z1782,(R u127 Z3254 127),(R Z4987 u117 117)⟩,⟨⟨(R u84 Z905 84),(R Z7628 u116 116),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u121 Z2117 121),Z3763,(R (R Z5357 u36 36) u100 100)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5654 u36 36) u100 100) u107 107),Z247,Z247⟩,(R u84 Z1220 84),Z2507,Z4364⟩,⟨⟨Z476,Z6752,Z476,Z476⟩,(R u62 (R u30 Z1507 30) 62),(R (R Z2900 u54 54) u64 64),Z4849⟩,⟨⟨(R u30 Z655 30),(R Z6972 u28 28),(R u30 Z655 30),(R u30 Z655 30)⟩,Z1924,Z3378,(R (R Z5196 u36 36) u100 100)⟩,⟨⟨Z969,Z7808,Z969,Z969⟩,Z2196,Z3830,(R (R Z5422 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5506,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1041,(R (R Z2293 u100 100) u107 107),Z3984⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5678 u36 36) u100 100) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1317,(R Z2610 u116 116),(R (R (R Z4478 u36 36) u100 100) u107 107)⟩,⟨⟨Z522,(R (R Z6791 u80 80) u116 116),Z522,Z522⟩,(R Z1600 u93 93),(R u121 Z2963 121),(R Z4938 u93 93)⟩,⟨⟨(R u71 Z749 71),(R (R Z7080 u80 80) u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2007 71),Z3572,(R (R (R Z5249 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5530 u36 36) u93 93) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1121,(R u126 Z2390 126),(R Z4200 u93 93)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5703 u36 36) u100 100) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1388,Z2668,(R Z4737 u93 93)⟩,⟨⟨Z564,Z6823,Z564,Z564⟩,Z1729,(R u127 (R u121 Z3057 121) 127),Z4959⟩,⟨⟨(R u65 Z856 65),(R Z7303 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2072,Z3719,(R (R Z5336 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5596 u36 36) u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u71 Z1169 71),Z2454,Z4276⟩,⟨⟨(R u65 Z431 65),Z6720,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1433,Z2829,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨Z599,(R Z6891 u28 28),Z599,Z599⟩,(R (R Z1813 u100 100) u107 107),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R (R Z4993 u36 36) u100 100) u107 107)⟩,⟨⟨Z909,Z7661,Z909,Z909⟩,(R (R Z2157 u46 46) u58 58),Z3780,(R (R Z5361 u36 36) u100 100)⟩⟩,⟨⟨⟨Z271,(R (R (R Z5659 u36 36) u100 100) u117 117),Z271,Z271⟩,(R u84 Z1226 84),(R u121 Z2535 121),(R Z4390 u93 93)⟩,⟨⟨Z480,Z6757,Z480,Z480⟩,(R u62 (R u30 Z1515 30) 62),(R (R Z2925 u116 116) u128 128),Z4865⟩,⟨⟨(R u30 Z664 30),(R Z6995 u28 28),(R u30 Z664 30),(R u30 Z664 30)⟩,Z1937,Z3386,(R Z5213 u107 107)⟩,⟨⟨(R u84 Z1001 84),(R Z7838 u116 116),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2243,Z3839,Z5433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5514 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1073 u93 93) u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z4004 u36 36) u100 100)⟩,⟨⟨(R u71 Z332 71),(R (R Z5685 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1338,Z2618,(R (R Z4494 u36 36) u100 100)⟩,⟨⟨(R Z543 u107 107),Z6797,(R Z543 u107 107),(R Z543 u107 107)⟩,(R (R Z1654 u94 94) u128 128),(R u126 (R u121 Z2997 121) 126),(R Z4943 u107 107)⟩,⟨⟨Z771,(R Z7178 u28 28),Z771,Z771⟩,(R u71 Z2019 71),Z3644,(R (R Z5253 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5575 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1127 u94 94),Z2401,Z4216⟩,⟨⟨(R u71 Z367 71),(R Z5756 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1392,(R (R Z2740 u54 54) u61 61),Z4768⟩,⟨⟨Z575,Z6830,Z575,Z575⟩,Z1755,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4969 u93 93)⟩,⟨⟨(R u84 Z892 84),(R Z7502 u28 28),(R u84 Z892 84),(R u84 Z892 84)⟩,(R Z2079 u100 100),Z3738,Z5347⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5618 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u71 Z1175 71),(R (R Z2477 u46 46) u64 64),(R Z4300 u117 117)⟩,⟨⟨Z453,Z6732,Z453,Z453⟩,(R u84 Z1438 84),(R u127 Z2856 127),(R Z4834 u117 117)⟩,⟨⟨Z629,(R Z6922 u28 28),Z629,Z629⟩,Z1873,Z3319,(R (R Z4997 u36 36) u100 100)⟩,⟨⟨Z932,(R Z7683 u116 116),Z932,Z932⟩,Z2164,Z3803,Z5377⟩⟩,⟨⟨⟨Z292,(R (R Z5664 u36 36) u100 100),Z292,Z292⟩,(R u57 Z1239 57),(R u121 Z2548 121),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z484,Z6767,Z484,Z484⟩,(R u62 (R u30 Z1520 30) 62),(R u57 Z2939 57),Z4892⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z7043 u28 28),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,Z1957,Z3437,(R Z5225 u93 93)⟩,⟨(R u84 Z1008 84),Z2249,Z3859,(R (R Z5443 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16158 ok16158)
