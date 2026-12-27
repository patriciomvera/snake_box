import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s38553 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 1044953871141371930) (lf 57349)) (node (lf 29139809902627) (lf 1144019866924613656) (lf 29139809902627) (lf 29139809902627)) (node (lf 127007083520195) (lf 102260353220660) (lf 127007083520195) (lf 127007083520195)) (node (lf 108203214782563847118798918) (lf 720657312494387220) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000834017453136398098442) (lf 3359083) (lf 1044936279626416164) (lf 81000834017453136398098442)) (node (lf 97318390292645) (lf 1026906483658752028) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980237) (lf 8043699252721969889338) (lf 13758980237) (lf 13758980237)) (node (lf 7315693645) (lf 6125057699778824273932) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220629) (lf 105557411561483) (lf 8560145030894435418160) (lf 1220629)) (node (lf 12819308695) (lf 864785690750451752) (lf 12819308695) (lf 12819308695)) (node (lf 14564368533) (lf 8412724213885960978504) (lf 14564368533) (lf 14564368533)) (node (lf 1693419988264583272) (lf 7674539170375017906196) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214846491) (lf 1053962166686400523) (lf 999917878491463760) (lf 2214846491)) (node (lf 175926223028272) (lf 981879282806980652) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202699612319) (lf 1026940568519524438) (lf 140202699612319) (lf 140202699612319)) (node (lf 3408153) (lf 6493947550754970746902) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204363) (lf 3260747) (lf 891813892027105312) (lf 1204363)) (node (lf 56627600613411) (lf 125351037157400) (lf 56627600613411) (lf 56627600613411)) (node (lf 128106595147973) (lf 1026932871938015284) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266394310) (lf 1071978764957499486) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385031) (lf 3375481) (lf 1071975469576732708) (lf 385031)) (node (lf 7449468971) (lf 8486367050803601473564) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 9371927876426256826426) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485231) (lf 7010528436916257636364) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954848892909928580) (lf 112155286732811) (lf 936856486981271620) (lf 954848892909928580)) (node (lf 1107989973884518550) (lf 136347495333928) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1794139) (lf 1026932871938097228) (lf 1794139) (lf 1794139)) (node (lf 1007725) (lf 6272631656766815633428) (lf 1007725) (lf 1007725))) (node (node (lf 12819095703) (lf 1144039658134208523) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 105564659515436) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179345) (lf 17046683734) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244321) (lf 7305703369191469744150) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1351813) (lf 3424599) (lf 8781541979780278698016) (lf 1351813)) (node (lf 1333122667527872548) (lf 1144040757645852696) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 8560262142083443769540) (lf 126450683002932) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282196222757368004680) (lf 8559955859918876213260) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1187857) (lf 3359103) (lf 7231979452087373643814) (lf 1187857)) (node (lf 35737416622121) (lf 8265096193911231774748) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085573321) (lf 8412634137495366893632) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007715) (lf 118759604977676) (lf 1007715) (lf 1007715))) (node (node (lf 50031738740763) (lf 1026922976333217803) (lf 8191237178713918963774) (lf 50031738740763)) (node (lf 102816283967642) (lf 1117004865827602472) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245001371) (lf 8634112166567665778764) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 882806691967041556) (lf 3162371) (lf 3162371))) (node (node (lf 87046201075363972919820304) (lf 1053928081825431576) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042021443) (lf 116559775957036) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772475619) (lf 9372063002007264231514) (lf 15772475619) (lf 15772475619)) (node (lf 3309867) (lf 6272613645666841002010) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1638544) (lf 3514795) (lf 828755800930730020) (lf 1638544)) (node (lf 8633913990596238000266) (lf 774704901304713244) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 1035953265466703924) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261609034) (lf 7453178237092054122508) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 14027202705) (lf 139646432641035) (lf 999900283755282474) (lf 14027202705)) (node (lf 3959857203) (lf 119857237147676) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 8486529200181396406336) (lf 14295916739) (lf 14295916739)) (node (lf 958549) (lf 8781559983183671934988) (lf 958549) (lf 958549))) (node (node (lf 18143888236557) (lf 1144026463994478603) (lf 8560289157077627813956) (lf 18143888236557)) (node (lf 140200686117051) (lf 1117015860944044072) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825498701915) (lf 119860995244116) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293453) (lf 8560181044298291658772) (lf 3293453) (lf 3293453))) (node (node (lf 3422855203) (lf 1053936877918584856) (lf 3422855203) (lf 3422855203)) (node (lf 125908377247941) (lf 123156845821996) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474425509) (lf 9371999957110039068772) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359035) (lf 828755800259641370) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548871) (lf 3342661) (lf 972867690203217952) (lf 548871)) (node (lf 29139809902597) (lf 1008918473160097816) (lf 29139809902597) (lf 29139809902597)) (node (lf 126457260597442) (lf 12482723892) (lf 126457260597442) (lf 126457260597442)) (node (lf 128108608643239) (lf 101165808132128) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 95118293049477) (lf 3506539) (lf 972881984123027492) (lf 95118293049477)) (node (lf 96768634470564) (lf 1144000075715215388) (lf 96768634470564) (lf 96768634470564)) (node (lf 5436465223) (lf 9371864826031473524794) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324327) (lf 7010501415318493364236) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 29139004497941) (lf 123151745089547) (lf 972891880533131312) (lf 29139004497941)) (node (lf 16577405079) (lf 1008900880973791272) (lf 16577405079) (lf 16577405079)) (node (lf 12618104422856248672326) (lf 126457259802696) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905775456441) (lf 6125039689778361270292) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2080595991) (lf 1144034160575987723) (lf 8781695128555888640080) (lf 2080595991)) (node (lf 106115691389105) (lf 11543150636) (lf 106115691389105) (lf 106115691389105)) (node (lf 9371954918371161129118) (lf 1026943867054456918) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195163) (lf 6272613643467817746454) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3178833) (lf 7674701306558673305632) (lf 1597587)) (node (lf 10847144904496058220550) (lf 1053962166686400536) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399367) (lf 1144026463994478644) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266164902) (lf 6051198665889813790732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81605370723245044590002182) (lf 3473785) (lf 828759099599880230) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 7527172387765978988572) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 125356808634426) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712696983726) (lf 972870987395973132) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47830836387863) (lf 125351036878859) (lf 1071965575314260038) (lf 47830836387863)) (node (lf 34638576050203) (lf 12482723880) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844703002650) (lf 1144026463994560588) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544902529118) (lf 7674584206371291693076) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 35736342749209) (lf 16643981323) (lf 35736342749209) (lf 35736342749209)) (node (lf 14161584323) (lf 8043699245025388494892) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 123159932829786) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211559) (lf 936849887629803542) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 8191291205416773091360) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 17046683672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 139646433148980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608659657) (lf 6493929530858903093260) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3288604689) (lf 3506559) (lf 7674737338654227218470) (lf 3288604689)) (node (lf 91880723694654925561987088) (lf 9150539909450900865052) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8265082710607389065360) (lf 8412670166292385923136) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811059) (lf 7674701295563557027852) (lf 811059) (lf 811059))) (node (node (lf 85232590957989897410068490) (lf 981890277923356683) (lf 8560181067388035842110) (lf 85232590957989897410068490)) (node (lf 35738356244511) (lf 1144030862041055272) (lf 35738356244511) (lf 35738356244511)) (node (lf 1794253) (lf 9150639015030982262860) (lf 1794253) (lf 1794253)) (node (lf 3260675) (lf 999900282278887444) (lf 3260675) (lf 3260675))) (node (node (lf 106113677893777) (lf 94560953106456) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042054213) (lf 1053936877918928940) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 9371972933313251541088) (lf 15772442787) (lf 15772442787)) (node (lf 3522861) (lf 7231844337501482516506) (lf 3522861) (lf 3522861)))) (node (node (node (lf 221195) (lf 3391845) (lf 828759099465662500) (lf 221195)) (node (lf 26941055131661) (lf 7822194192156302082076) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551710789) (lf 1144039658134208564) (lf 59928551710789) (lf 59928551710789)) (node (lf 109412288176132714901618730) (lf 8781343810401557757964) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 3422724115) (lf 864776894657298443) (lf 7674701312056231444522) (lf 3422724115)) (node (lf 1466531) (lf 8634085118581622439964) (lf 1466531) (lf 1466531)) (node (lf 981901281160872082) (lf 128655746220096) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147495) (lf 8781650055176219508748) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279039888305635340) (lf 14227767303) (lf 8191291226307494019142) (lf 1279039888305635340)) (node (lf 140200686117039) (lf 15435874344) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701855) (lf 8634103163766457532500) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244303) (lf 8560199058696801173524) (lf 3244303) (lf 3244303))) (node (node (lf 6644097059) (lf 125351036878872) (lf 6644097059) (lf 6644097059)) (node (lf 7822338331541218279556) (lf 9150611975841031946284) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127558718603428) (lf 9371999958209550696550) (lf 127558718603428) (lf 127558718603428)) (node (lf 3522875) (lf 7453250302382673575962) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286739) (lf 3260743) (lf 8560036935707285307424) (lf 286739)) (node (lf 88255274378863047984037892) (lf 981901273039798296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 1026926274868150324) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608413863) (lf 1044925281758674980) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 6346382602072256233604) (lf 3285391) (lf 8560172045895129923620) (lf 6346382602072256233604)) (node (lf 96768634421388) (lf 8412553052910864777244) (lf 96768634421388) (lf 96768634421388)) (node (lf 6375989323) (lf 116560715481146) (lf 6375989323) (lf 6375989323)) (node (lf 69826438291503) (lf 6272640659568023879692) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801187861) (lf 94561490010123) (lf 1044953872617766960) (lf 46732801187861)) (node (lf 16577454247) (lf 1144008871808172072) (lf 16577454247) (lf 16577454247)) (node (lf 136903762026697) (lf 139651399532616) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905708339384) (lf 7010483405318030360596) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 6375596055) (lf 15033171979) (lf 6375596055) (lf 6375596055)) (node (lf 106115624272048) (lf 8043618180232095678508) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332689952801) (lf 1053967664244621398) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326235) (lf 6125057705276382412822) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 7674728328156437577760) (lf 1409392645)) (node (lf 15503515811) (lf 1035951066443415576) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 1035944469373550644) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498665) (lf 828743704692031500) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695889) (lf 3219847) (lf 882806693175001126) (lf 1695889)) (node (lf 11745452199) (lf 7822338307344378200092) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 9371999934020294885434) (lf 1712209) (lf 1712209)) (node (lf 9372022478413690945710) (lf 828759097855049740) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10256777031044682629126) (lf 139646432870411) (lf 999913478834339920) (lf 10256777031044682629126)) (node (lf 11585104749883086422042) (lf 12885426216) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967070931) (lf 9371927886321861476428) (lf 14967070931) (lf 14967070931)) (node (lf 140204310388959) (lf 7010510426915794632724) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 35736342732817) (lf 774704900767711256) (lf 35736342732817) (lf 35736342732817)) (node (lf 15235342531) (lf 112161729380396) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 9371972930014716657754) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 972881983183503382) (lf 3326247) (lf 3326247)))) (node (node (node (lf 188423) (lf 3211615) (lf 1071975469308297248) (lf 188423)) (node (lf 102815948431523) (lf 864776894657396764) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314784459) (lf 14630469684) (lf 129207314784459) (lf 129207314784459)) (node (lf 128108541542600) (lf 972859992279531532) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10805715085) (lf 105557411430411) (lf 8781587019075087368230) (lf 10805715085)) (node (lf 106114751783085) (lf 1026906483659030556) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229187940496) (lf 12885606464) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023635) (lf 7453367388276404027404) (lf 2023635) (lf 2023635))) (node (node (lf 102815008776339) (lf 13422911560) (lf 999917877283504190) (lf 102815008776339)) (node (lf 69823216705567) (lf 128649974693928) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843357) (lf 9372062994310682837068) (lf 1843357) (lf 1843357)) (node (lf 3416479) (lf 972881983049285652) (lf 3416479) (lf 3416479))) (node (node (lf 1008894837821505680) (lf 123151745089560) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926681079912863791333380) (lf 8265123224305089069100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930430971941) (lf 9371999954911015813216) (lf 59930430971941) (lf 59930430971941)) (node (lf 3309873) (lf 972865490777276442) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1269899) (lf 3539301) (lf 7674638258362913259556) (lf 1269899)) (node (lf 26941055082509) (lf 8633850931400998748188) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1117021358502264884) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207851638955) (lf 6493974566855176880140) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013707411) (lf 85771235803164) (lf 855785096081817648) (lf 12013707411)) (node (lf 1387172460461703204) (lf 9150611967044938924060) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1531287650685304852) (lf 8412634141893413404744) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7986798679) (lf 7674521155976508391444) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397517) (lf 123151745466379) (lf 1044953874094161990) (lf 88521223397517)) (node (lf 17114325179) (lf 1144042956669141032) (lf 17114325179) (lf 17114325179)) (node (lf 105784551419033653416149022) (lf 126458065109076) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195157) (lf 8560226080294565445652) (lf 3195157) (lf 3195157))) (node (node (lf 15235063971) (lf 139646432870424) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 9150638997438796218412) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 136355146301546) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 972874286870429722) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1138821) (lf 3490121) (lf 7674638256163890004000) (lf 1138821)) (node (lf 125355869642914) (lf 1117009263874179096) (lf 125355869642914) (lf 125355869642914)) (node (lf 1477237857281687620) (lf 1026930672914726964) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 135805726941383) (lf 14497022075) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046286980775231620) (lf 3359091) (lf 972891879727824932) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 7527136358968959959068) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1144016568389910586) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485287) (lf 7453232280287582666764) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 85771907383428) (lf 11543085067) (lf 936853188446388286) (lf 85771907383428)) (node (lf 1107989974287270054) (lf 5771788328) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 136354476007636) (lf 116561923440716) (lf 136354476007636) (lf 136354476007636)) (node (lf 1040507) (lf 972865490374623252) (lf 1040507) (lf 1040507))) (node (node (lf 14966595743) (lf 15301640199) (lf 14966595743) (lf 14966595743)) (node (lf 106115221553312) (lf 7527136367765052981292) (lf 106115221553312) (lf 106115221553312)) (node (lf 193520556703776) (lf 1144040757645852758) (lf 193520556703776) (lf 193520556703776)) (node (lf 3473693) (lf 828753600967917590) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 7453376406470775062560) (lf 4630683653)) (node (lf 57727112241189) (lf 1035953265466703896) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668971721) (lf 1144030862041055284) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500738633) (lf 7453151215494289850380) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433759) (lf 3441021) (lf 118759605190694) (lf 1433759)) (node (lf 16040452263) (lf 9150503880653881835548) (lf 16040452263) (lf 16040452263)) (node (lf 12396576851988690042896) (lf 8412616123096857378880) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007735) (lf 8560081960708442816524) (lf 1007735) (lf 1007735))) (node (node (lf 153933775577110) (lf 918836587893719098) (lf 130856380727406) (lf 153933775577110)) (node (lf 102816351084699) (lf 112155958018088) (lf 102816351084699) (lf 102816351084699)) (node (lf 14698569883) (lf 8634103159368411021388) (lf 14698569883) (lf 14698569883)) (node (lf 140204243271870) (lf 7010555462912068419604) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 53330676293657) (lf 85767678558232) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 8043735273822407524396) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 9150639022727563657306) (lf 15504023779) (lf 15504023779)) (node (lf 3457321) (lf 999917874599149590) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1179780) (lf 3375457) (lf 7231871364596804927524) (lf 1179780)) (node (lf 129205167022243) (lf 1026906483658653724) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634004080183119200394) (lf 1053965465221333044) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030211084363) (lf 828747003226963980) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1450129) (lf 119852807421963) (lf 972874287944171562) (lf 1450129)) (node (lf 97318457409680) (lf 8265123215508996046876) (lf 97318457409680) (lf 97318457409680)) (node (lf 5704933395) (lf 8412724209487914467392) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 7674755338759085572108) (lf 1728691) (lf 1728691))) (node (node (lf 8043618172539944263818) (lf 1008918473160097803) (lf 8191246189211708604484) (lf 8043618172539944263818)) (node (lf 11732696719070832476190) (lf 1144034160575987752) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1008926177527169180) (lf 14227783764) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3178765) (lf 8560172037099036901396) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453062800) (lf 918828887084204056) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125908377182403) (lf 9150566939844758159404) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280612) (lf 126459138850916) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424565) (lf 972867689800564762) (lf 3424565) (lf 3424565)))) (node (node (node (lf 42334217805837) (lf 3178857) (lf 8781442902787499622436) (lf 42334217805837)) (node (lf 11068262641749675245580) (lf 954848888547082268) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724082885) (lf 7527136375461634375738) (lf 114912724082885) (lf 114912724082885)) (node (lf 129207784521898) (lf 7305631306099873546252) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14161207443) (lf 1026906483658555403) (lf 7231979457584931782704) (lf 14161207443)) (node (lf 12819308723) (lf 9371999917527620468764) (lf 12819308723) (lf 12819308723)) (node (lf 119311307530437) (lf 13422477384) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783975) (lf 828747003763834900) (lf 17114783975) (lf 17114783975))) (node (node (lf 10537361549) (lf 139646433148935) (lf 972891882277961802) (lf 10537361549)) (node (lf 17114325151) (lf 864785690750517292) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862875) (lf 9150639019429028773972) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227927) (lf 1071975468502990868) (lf 3227927) (lf 3227927))) (node (node (lf 12013887651) (lf 105558888153112) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 9372062976718496792620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365639) (lf 666609718516678668) (lf 61029808365639) (lf 61029808365639)) (node (lf 3440961) (lf 7453340374375221149722) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 6125057710773940551712) (lf 155653)) (node (lf 29140078338083) (lf 13422362648) (lf 29140078338083) (lf 29140078338083)) (node (lf 127007486189767) (lf 981886979388424244) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798886) (lf 792714906532446228) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017453136196747268) (lf 3391851) (lf 7231979450987862016036) (lf 81000834017453136196747268)) (node (lf 97318390292621) (lf 1053928081825628188) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 8633995063081749282874) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315693613) (lf 6272631652368769122316) (lf 7315693613) (lf 7315693613))) (node (node (lf 46730922074131) (lf 109955994943499) (lf 972885283463266352) (lf 46730922074131)) (node (lf 16577454265) (lf 954857684640038952) (lf 16577454265) (lf 16577454265)) (node (lf 972894631594852500) (lf 123158724870216) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1693419988264583272) (lf 972862191839690772) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214846487) (lf 14630469639) (lf 1044953874765250640) (lf 2214846487)) (node (lf 175926223028256) (lf 1008900880973856812) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144037465621479630) (lf 1053962166686400598) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3424537) (lf 828747003898052630) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3342667) (lf 936849888300892192) (lf 1335435)) (node (lf 56628003282983) (lf 704536) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512069) (lf 1053954470104891444) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394278) (lf 5534689831825006821388) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 385055) (lf 3408249) (lf 8560289139485441769508) (lf 385055)) (node (lf 4228243495) (lf 8633941003393546321948) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 123157785346106) (lf 13893198023) (lf 13893198023)) (node (lf 140203773452495) (lf 7305676342096147333132) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 116558702747780) (lf 116553870114827) (lf 118760410644548) (lf 116558702747780)) (node (lf 16711688377) (lf 954865381221548072) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 1053954470104973388) (lf 52232909840411) (lf 52232909840411)) (node (lf 208915397509228) (lf 6493992585651732906004) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14966579351) (lf 15435874315) (lf 14966579351) (lf 14966579351)) (node (lf 5570617411) (lf 109962706092076) (lf 5570617411) (lf 5570617411)) (node (lf 123710025179297) (lf 1144050653250650198) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277089) (lf 972874286601994262) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1613957) (lf 3490135) (lf 7674755349754201849888) (lf 1613957)) (node (lf 1400875) (lf 15704342552) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 128649974693940) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 8781316788803793485836) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2214731789) (lf 3383707) (lf 7674701309857208188966) (lf 2214731789)) (node (lf 35737416605737) (lf 8412670146501176623132) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556937) (lf 8633995066380284166208) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007699) (lf 7231979437793722482700) (lf 1007699) (lf 1007699))) (node (node (lf 50031738707987) (lf 1053944576715079738) (lf 8560172060188781084734) (lf 50031738707987)) (node (lf 855786745484361882) (lf 1053958868151468072) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410684874907) (lf 126457528238156) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 891813891221798932) (lf 3187075) (lf 3187075))) (node (node (lf 87046201075363972919787536) (lf 10469212184) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 46734412161093) (lf 9371900847131911159852) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 8486529217773582450784) (lf 15504007363) (lf 15504007363)) (node (lf 3391789) (lf 6493974574551758274586) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13422952580) (lf 3539297) (lf 7010528450110397169700) (lf 13422952580)) (node (lf 8633913991695749628042) (lf 7084324429206577840156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921925) (lf 1053967664244621364) (lf 44535388921925) (lf 44535388921925)) (node (lf 109412288176133265261609002) (lf 7674539165976971395084) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1204243) (lf 774704900767711243) (lf 1044936280029069354) (lf 1204243)) (node (lf 3557187619) (lf 9371927859933582409756) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 125357211287616) (lf 14295916691) (lf 14295916691)) (node (lf 958517) (lf 8191291194421656813580) (lf 958517) (lf 958517))) (node (node (lf 15944730714125) (lf 116554004594699) (lf 8781650085962545086532) (lf 15944730714125)) (node (lf 12953575599) (lf 1144037459110920232) (lf 12953575599) (lf 12953575599)) (node (lf 53332690034719) (lf 123159530176596) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326221) (lf 8781541973183208931348) (lf 3326221) (lf 3326221))) (node (node (lf 6644080675) (lf 11543085080) (lf 6644080675) (lf 6644080675)) (node (lf 125907840311429) (lf 9371954890327439704108) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 136354743648356) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391803) (lf 7010528444612839030810) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 8560027928508030550048) (lf 155659)) (node (lf 55528894308389) (lf 13690830872) (lf 55528894308389) (lf 55528894308389)) (node (lf 126457663258823) (lf 1144016568389681204) (lf 126457663258823) (lf 126457663258823)) (node (lf 135805726957799) (lf 936836691275677728) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 112710479093893) (lf 3162479) (lf 8191210142822503530532) (lf 112710479093893)) (node (lf 792728653582860428) (lf 7527109337371195686940) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 8043735281518988918842) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833871) (lf 7453223273088327909388) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46731190542357) (lf 327687) (lf 8191291214212866113584) (lf 46731190542357)) (node (lf 12819259559) (lf 1026915279751708712) (lf 12819259559) (lf 12819259559)) (node (lf 12618104422856248672278) (lf 128656283091016) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775325369) (lf 6272613642368306118676) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 4228112411) (lf 1026943867054456839) (lf 8781695136252470034526) (lf 4228112411)) (node (lf 106115691389089) (lf 1116987273641361452) (lf 106115691389089) (lf 106115691389089)) (node (lf 1144037465621381278) (lf 15033172054) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244315) (lf 828750302432985110) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3211601) (lf 972881983854592032) (lf 1597603)) (node (lf 10847144907794660253702) (lf 14630469656) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564270279) (lf 116554004594740) (lf 14564270279) (lf 14564270279)) (node (lf 9076870067985174806694) (lf 6124985642184786214924) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187979) (lf 3506553) (lf 7010555472807673069606) (lf 1187979)) (node (lf 11879702695) (lf 8412616103305648078876) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 9371972912422530613306) (lf 16040714439) (lf 16040714439)) (node (lf 1076488969238724782) (lf 8191120057635816423436) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10256524826167014998022) (lf 425991) (lf 936859785516154954) (lf 10256524826167014998022)) (node (lf 11585104751532957909034) (lf 918839882200645672) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844702937114) (lf 8634058123372137234508) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544902529086) (lf 972867689397911572) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 53330676293663) (lf 16644137080) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235326147) (lf 8265060173910305767468) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976446263456) (lf 9371954915616207143002) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227943) (lf 999900282413105174) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 8560226086891635212320) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 1144050653250650136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 1008926169741606964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835915977) (lf 828744804203675660) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5436088337) (lf 3539327) (lf 8191246172719034187814) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 9371900838335818137628) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 941365585509941392) (lf 116561118134336) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 679987) (lf 972881982512414732) (lf 679987) (lf 679987))) (node (node (lf 102815008792731) (lf 1008911876090232843) (lf 7674755366246876266558) (lf 102815008792731)) (node (lf 69823350956091) (lf 119852807929896) (lf 69823350956091) (lf 69823350956091)) (node (lf 1794205) (lf 9371999943915899535436) (lf 1794205) (lf 1794205)) (node (lf 3318163) (lf 1071957876316946452) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454621) (lf 3489988632) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042086981) (lf 11543429164) (lf 55531042086981) (lf 55531042086981)) (node (lf 8634112179769926238370) (lf 126458870415456) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178801) (lf 7305631313796454940698) (lf 3178801) (lf 3178801)))) (node (node (node (lf 352267) (lf 3424613) (lf 7010555471708161441828) (lf 352267)) (node (lf 59926672416811) (lf 774704903586414620) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 15435874356) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962059) (lf 6051252709085342334988) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1812127763) (lf 918820090991050763) (lf 972888581595545642) (lf 1812127763)) (node (lf 1466515) (lf 123155772080156) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 9371999937318829768768) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 8781695091172493295628) (lf 8121147479) (lf 8121147479))) (node (node (lf 1279038238836817932) (lf 14227767307) (lf 8560226107782356140102) (lf 1279038238836817932)) (node (lf 140200686117023) (lf 1117019159478976552) (lf 140200686117023) (lf 140200686117023)) (node (lf 52232909938767) (lf 125358553464916) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260687) (lf 8781559987581718446100) (lf 3260687) (lf 3260687))) (node (node (lf 11208532131) (lf 128649974415384) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 9371972904725949218860) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1044961022799544484) (lf 136354877866086) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3162431) (lf 7674611231267590848538) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548883) (lf 3293511) (lf 828755800662294560) (lf 548883)) (node (lf 125905692565667) (lf 1026937269984591896) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259987013) (lf 1053947873035026484) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526599) (lf 101166210785318) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7526974222789667537028) (lf 3309935) (lf 972886382169604132) (lf 7526974222789667537028)) (node (lf 1433647) (lf 8633913981795782049820) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 9371900854828492554298) (lf 7449731147) (lf 7449731147)) (node (lf 13503516619794991923246) (lf 828753600296828940) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 83417800140907063963435012) (lf 954857684640038923) (lf 1071975470382039088) (lf 83417800140907063963435012)) (node (lf 16577454231) (lf 105557411659816) (lf 16577454231) (lf 16577454231)) (node (lf 136904298930377) (lf 8412670172889455689804) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905708208312) (lf 7231844334202947633172) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10805829787) (lf 1117015860944044039) (lf 10805829787) (lf 10805829787)) (node (lf 106115624272032) (lf 8412553061706957799468) (lf 106115624272032) (lf 106115624272032)) (node (lf 193520556818512) (lf 15301640278) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375389) (lf 6493992586751244533782) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 972885282389524512) (lf 2483134469)) (node (lf 15503581351) (lf 1053965465221333016) (lf 15503581351) (lf 15503581351)) (node (lf 128107668906181) (lf 1053958868151468084) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500755017) (lf 7010429357724455305228) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302667) (lf 3375485) (lf 891813892429758502) (lf 1302667)) (node (lf 12819226795) (lf 918820091662532636) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 136351925076026) (lf 53331750395977) (lf 53331750395977)) (node (lf 974965) (lf 7010555458514021908492) (lf 974965) (lf 974965))) (node (node (lf 10671546515) (lf 864793387331960843) (lf 1044949475108126800) (lf 10671546515)) (node (lf 105015911276715) (lf 1026930672914726952) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967070923) (lf 8634085144969901506636) (lf 14967070923) (lf 14967070923)) (node (lf 140204310388927) (lf 7674593213570546450452) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 53328528777233) (lf 85765396856856) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161633475) (lf 9150503889449974857772) (lf 14161633475) (lf 14161633475)) (node (lf 6778806307) (lf 126458467762266) (lf 6778806307) (lf 6778806307)) (node (lf 3375401) (lf 8560145016600784257046) (lf 3375401) (lf 3375401)))) (node (node (node (lf 319495) (lf 3277151) (lf 8560289137286418513952) (lf 319495)) (node (lf 129204227498147) (lf 900805692213231644) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206509461699) (lf 1117012562409111604) (lf 129206509461699) (lf 129206509461699)) (node (lf 136355080093896) (lf 6051225687487578062860) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 11879456909) (lf 112155286503435) (lf 8560289140584953397286) (lf 11879456909)) (node (lf 106114751766673) (lf 1035913683047989276) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 1144019866924793920) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 7453376395475658784780) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868947) (lf 954875276826345483) (lf 1044953873557291070) (lf 120409073868947)) (node (lf 11732417495893935505438) (lf 704552) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1745101) (lf 1026937269984608340) (lf 1745101) (lf 1745101)) (node (lf 3449251) (lf 8560145015501272629268) (lf 3449251) (lf 3449251))) (node (node (lf 1008911880453079196) (lf 327704) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 117111478853827) (lf 8412697176895033917484) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139018789) (lf 136354475212896) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326257) (lf 6125057707475405668378) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1400971) (lf 3408231) (lf 972874287541518372) (lf 1400971)) (node (lf 59926672416805) (lf 94568469331996) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124497688531386436) (lf 1144042956669141044) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 130857656139978) (lf 828750301761896460) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14161191059) (lf 981870486713761803) (lf 936849889374634032) (lf 14161191059)) (node (lf 1387172460461703188) (lf 9371972895929856196636) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12544308434414017740820) (lf 112163608428616) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114800375) (lf 5903651739295679725588) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805813403) (lf 125351037157383) (lf 8560289158177139441734) (lf 10805813403)) (node (lf 140200551866543) (lf 16643981352) (lf 140200551866543) (lf 140200551866543)) (node (lf 105785658228184424664121374) (lf 9150621005030519259220) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227925) (lf 8781587009179482718228) (lf 3227925) (lf 3227925))) (node (node (lf 11476983971) (lf 1053944574500093976) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 9371999926323713490988) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616135) (lf 139653681234026) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 909828290133966874) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 972874287273082912) (lf 1204357)) (node (lf 1026915284114751620) (lf 1144030862041055256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477237857751474246) (lf 13422362676) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 135805726941351) (lf 118761215402064) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385041) (lf 3391859) (lf 8560226089090658467876) (lf 385041)) (node (lf 7449485359) (lf 7822284264148849655836) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 8412697184591615311930) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994831) (lf 8560036924712169029644) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 954848892909928580) (lf 102258474123275) (lf 118760007991358) (lf 954848892909928580)) (node (lf 1107989974287270038) (lf 119852807651368) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136354006204616) (lf 9150539935839179931724) (lf 136354006204616) (lf 136354006204616)) (node (lf 1007723) (lf 8191075026037589147668) (lf 1007723) (lf 1007723))) (node (node (lf 10671579287) (lf 15301640203) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 8265006130714777223212) (lf 1597507) (lf 1597507)) (node (lf 15101321433) (lf 15704342614) (lf 15101321433) (lf 15101321433)) (node (lf 3490077) (lf 7010510428015306260502) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 7674737335355692335136) (lf 4630814725)) (node (lf 57727649128487) (lf 15301640216) (lf 57727649128487) (lf 57727649128487)) (node (lf 14564335817) (lf 119852807929908) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738601) (lf 7674512144379207122956) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695903) (lf 3473789) (lf 999900283486847014) (lf 1695903)) (node (lf 16040583343) (lf 9371864809538799108124) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502292496) (lf 109964048269376) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974947) (lf 855785093665898508) (lf 974947) (lf 974947))) (node (node (lf 153933775577108) (lf 954865381221548043) (lf 7305793463174249873470) (lf 153933775577108)) (node (lf 104466155454634) (lf 1026932871938015272) (lf 104466155454634) (lf 104466155454634)) (node (lf 14698504347) (lf 125358016593996) (lf 14698504347) (lf 14698504347)) (node (lf 140204243140798) (lf 7674638249566820237332) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 53330676293649) (lf 1008892084880637976) (lf 53330676293649) (lf 53330676293649)) (node (lf 42336097181763) (lf 8412670155297269645356) (lf 42336097181763) (lf 42336097181763)) (node (lf 15772459235) (lf 9371999951612480929882) (lf 15772459235) (lf 15772459235)) (node (lf 3195179) (lf 1044953870872936470) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13422952580) (lf 3408225) (lf 7305658340891777351716) (lf 13422952580)) (node (lf 6862972516324592599178) (lf 1053928081825529884) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058124478226456714) (lf 15033172020) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030211084331) (lf 7010456379322219577356) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1712273) (lf 123151744958475) (lf 8560081977201117233194) (lf 1712273)) (node (lf 105564995960976) (lf 8412697168098940895260) (lf 105564995960976) (lf 105564995960976)) (node (lf 6107619411) (lf 8634085138372831739968) (lf 6107619411) (lf 6107619411)) (node (lf 135255098540210) (lf 972888579582279692) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 8043618172539877081226) (lf 13690830855) (lf 972891881875308612) (lf 8043618172539877081226)) (node (lf 12953575611) (lf 1026943867054456872) (lf 12953575611) (lf 12953575611)) (node (lf 1826911) (lf 1117009263874195540) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 7453376399873705295892) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 954857684640038936) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 9371927868729675431980) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678058756990325784612) (lf 9371981942711529554020) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3473717) (lf 828753601236353050) (lf 3473717) (lf 3473717)))) (node (node (node (lf 80999653353768227677749252) (lf 3228009) (lf 855785095276511268) (lf 80999653353768227677749252)) (node (lf 11068532859376786292772) (lf 85767678754844) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912724082829) (lf 8412580091001303466042) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742821) (lf 7453205258689818394636) (lf 7315742821) (lf 7315742821))) (node (node (lf 12013756563) (lf 10469212171) (lf 7305766433879904206896) (lf 12013756563)) (node (lf 12416606375) (lf 136349911810076) (lf 12416606375) (lf 12416606375)) (node (lf 14295916741) (lf 1144024264971305032) (lf 14295916741) (lf 14295916741)) (node (lf 2089207) (lf 7010456383720266088468) (lf 2089207) (lf 2089207))) (node (node (lf 10805813389) (lf 139646433148939) (lf 999917878088810570) (lf 10805813389)) (node (lf 9371810785588751483038) (lf 918828887084269612) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202833862863) (lf 9371999948313946046548) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277079) (lf 8560289130689348747284) (lf 3277079) (lf 3277079))) (node (node (lf 15235113123) (lf 1026926274868150296) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 864793387331960884) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808365607) (lf 666609718919331852) (lf 61029808365607) (lf 61029808365607)) (node (lf 3473729) (lf 7453376403172240179226) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 6493992592248802672672) (lf 286725)) (node (lf 29140078370853) (lf 1144024264971190296) (lf 29140078370853) (lf 29140078370853)) (node (lf 113263121064130) (lf 1026922976333217844) (lf 113263121064130) (lf 113263121064130)) (node (lf 108203214755541699262988326) (lf 1044916485665652756) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 95118293082253) (lf 3441003) (lf 7305766427282834440228) (lf 95118293082253)) (node (lf 95119232770189) (lf 10469408796) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 112162668904506) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 6493992581253686394892) (lf 7315497005) (lf 7315497005))) (node (node (lf 29139004465171) (lf 116553870016523) (lf 972886382974910512) (lf 29139004465171)) (node (lf 12416508055) (lf 94563771711528) (lf 12416508055) (lf 12416508055)) (node (lf 52232641372183) (lf 9371954905720602493000) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307161204) (lf 8559982885914686996500) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 4228128799) (lf 14630469643) (lf 8560289163674697580624) (lf 4228128799)) (node (lf 1441187619047604256) (lf 1026915279751774252) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1008928926708908190) (lf 14630469718) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490073) (lf 7010456384819777716246) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3391821) (lf 118759605141536) (lf 1597579)) (node (lf 10846892702916925472774) (lf 139646433148952) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 119311039013063) (lf 13690830900) (lf 119311039013063) (lf 119311039013063)) (node (lf 8781695141208057757862) (lf 5682263784414951669772) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647199) (lf 3424633) (lf 8781695104366632828964) (lf 647199)) (node (lf 7449468967) (lf 105563585773596) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 9371954898024021098554) (lf 14966972619) (lf 14966972619)) (node (lf 140203773452463) (lf 7453250294686092181516) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 5771788299) (lf 936857586492899398) (lf 1237015)) (node (lf 16644571321) (lf 102260353220648) (lf 16644571321) (lf 16644571321)) (node (lf 50033349713947) (lf 13690912844) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089087) (lf 828752501322055700) (lf 2089087) (lf 2089087))) (node (node (lf 14966841503) (lf 15704342539) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 7822338316140471222316) (lf 13356277955) (lf 13356277955)) (node (lf 15101272273) (lf 8412724223781565628506) (lf 15101272273) (lf 15101272273)) (node (lf 3227941) (lf 855785094336987158) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 972888580924456992) (lf 10000375941)) (node (lf 25841543503907) (lf 1144042956669141016) (lf 25841543503907) (lf 25841543503907)) (node (lf 58829979623499) (lf 704564) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196222757367775272) (lf 5903633720499123699724) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 3288473613) (lf 3408255) (lf 972881984257245222) (lf 3288473613)) (node (lf 35737416605713) (lf 8634031075386093895708) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724066449) (lf 112163071557696) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007667) (lf 7305766414088694906892) (lf 1007667) (lf 1007667))) (node (node (lf 85231410240267290920763402) (lf 12482723851) (lf 7674737351848366751806) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 14227767336) (lf 1564735) (lf 1564735)) (node (lf 1843419) (lf 9150621000632472748108) (lf 1843419) (lf 1843419)) (node (lf 3195139) (lf 936849887495585812) (lf 3195139) (lf 3195139))) (node (node (lf 106113677910173) (lf 1116978477548142616) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505183301) (lf 1008900880974135340) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 125359358771296) (lf 15504007331) (lf 15504007331)) (node (lf 3440941) (lf 828750302701420570) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1138699) (lf 3342691) (lf 972870989006585892) (lf 1138699)) (node (lf 1417261) (lf 7379472334386467536924) (lf 1417261) (lf 1417261)) (node (lf 59928820162635) (lf 15301640244) (lf 59928820162635) (lf 59928820162635)) (node (lf 109412288176133265261412394) (lf 972862191302819852) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1543675923) (lf 85765396856843) (lf 7231979454286396899370) (lf 1543675923)) (node (lf 3557187603) (lf 8412724189696705167388) (lf 3557187603) (lf 3557187603)) (node (lf 14698569923) (lf 9371972915721065496640) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 999917873928060940) (lf 2023543) (lf 2023543))) (node (node (lf 18143888187405) (lf 981901273039798283) (lf 972888583474593862) (lf 18143888187405)) (node (lf 12953575583) (lf 15301640232) (lf 12953575583) (lf 12953575583)) (node (lf 69825498701911) (lf 9150593983432754987092) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162383) (lf 7674755343157132083220) (lf 3162383) (lf 3162383))) (node (node (lf 2886000675) (lf 119852807651352) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 8634103141776224976940) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474179749) (lf 139653278580836) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440955) (lf 7231889373497756303386) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286731) (lf 3211591) (lf 6494001599448057430048) (lf 286731)) (node (lf 55528894341157) (lf 1144026463994478616) (lf 55528894341157) (lf 55528894341157)) (node (lf 126457663250626) (lf 918839882200645684) (lf 126457663250626) (lf 126457663250626)) (node (lf 131407277777095) (lf 936836691678330912) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552835717) (lf 3244399) (lf 8560145024297365651492) (lf 112711552835717)) (node (lf 96768634470540) (lf 837755298369716252) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449747535) (lf 8412670162993851039802) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833839) (lf 972867688861040652) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 46732801155093) (lf 327691) (lf 8560226095687728234544) (lf 46732801155093)) (node (lf 12013854871) (lf 11543085096) (lf 12013854871) (lf 12013854871)) (node (lf 12618104419007622332438) (lf 9371999941716876279880) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136904835801273) (lf 6493974571253223391252) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6375596059) (lf 1026943867054456843) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 1144008871808237612) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144036915530023070) (lf 1117015860944044118) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277083) (lf 7010483406417541988374) (lf 3277083) (lf 3277083)))) (node (node (node (lf 873787397950750852) (lf 3244369) (lf 8560145022098342395936) (lf 873787397950750852)) (node (lf 10847144907794593103878) (lf 1144034160575987736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638012103) (lf 981901273039798324) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 6272559594774731063308) (lf 1908841) (lf 1908841))) (node (node (lf 1302673) (lf 3539321) (lf 7674638259462424887334) (lf 1302673)) (node (lf 12819243183) (lf 8486403079600620503068) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 126456320278586) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712696787118) (lf 8560054939110678544396) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 84023517438318590189256710) (lf 425995) (lf 118760813297738) (lf 84023517438318590189256710)) (node (lf 11585104751532957909018) (lf 1008911876090232872) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696388194831515674) (lf 119860458373196) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902398014) (lf 8560027921910960783380) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 35736342732825) (lf 17046683659) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624729795) (lf 8412634126500250615852) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 8634103167064992415834) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 7231979443291280621590) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 999917875270238240) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 774704900767809564) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509478091) (lf 1026940568519524404) (lf 129206509478091) (lf 129206509478091)) (node (lf 136904835899593) (lf 7010438364923710062604) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5436219409) (lf 85763786211339) (lf 8191291208715307974694) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 981870486714236956) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229322190992) (lf 9371900858127027437632) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 111830139851395718072385586) (lf 8191210129628363997196) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102814874558611) (lf 12885426187) (lf 972891881472655422) (lf 102814874558611)) (node (lf 69823350956079) (lf 123151745466408) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843413) (lf 136353133035596) (lf 1843413) (lf 1843413)) (node (lf 3326211) (lf 7231979442191768993812) (lf 3326211) (lf 3326211))) (node (node (lf 123708011454609) (lf 105557411561496) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042021381) (lf 1116987273641639980) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876069) (lf 9371981940512506298464) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 7453205266386399789082) (lf 3211569) (lf 3211569)))) (node (node (node (lf 614411) (lf 3457381) (lf 7231916400593078714404) (lf 614411)) (node (lf 24741897609229) (lf 8264916049926136627228) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710733) (lf 1117019159478976564) (lf 59928551710733) (lf 59928551710733)) (node (lf 131407411962027) (lf 6125039685380314759180) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10134659219) (lf 954848888546885643) (lf 8560199070791429079082) (lf 10134659219)) (node (lf 12550824099) (lf 9371954881531346681884) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 136352327729216) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800679) (lf 5903633724897170210836) (lf 8523800679) (lf 8523800679))) (node (node (lf 1279039888305586188) (lf 1144030862041055243) (lf 8781587036667273412678) (lf 1279039888305586188)) (node (lf 12819325103) (lf 15704342568) (lf 12819325103) (lf 12819325103)) (node (lf 69825364451415) (lf 9371972926716181774420) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293455) (lf 972891878654083092) (lf 3293455) (lf 3293455))) (node (node (lf 11476967587) (lf 426008) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 126455380754476) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 125909249589412) (lf 139653412798566) (lf 125909249589412) (lf 125909249589412)) (node (lf 3244351) (lf 972870988335497242) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548899) (lf 3342663) (lf 972870988738150432) (lf 548899)) (node (lf 125905692565637) (lf 1053958868151468056) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874311) (lf 12885426228) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526567) (lf 101166210834470) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046280383705464964) (lf 3342703) (lf 8560181053094384680996) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 102265050841116) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1026922976333447226) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538181550126) (lf 7010510422517748121612) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 83418980732527781374738436) (lf 981879282806915083) (lf 882809992917844030) (lf 83418980732527781374738436)) (node (lf 16577257623) (lf 112155286732840) (lf 16577257623) (lf 16577257623)) (node (lf 1117015867454554312) (lf 8486457149184428113996) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1121531562716496056) (lf 7305631310497920057364) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805829783) (lf 1144037459110920199) (lf 10805829783) (lf 10805829783)) (node (lf 106115624206496) (lf 8633913990591875072044) (lf 106115624206496) (lf 106115624206496)) (node (lf 193520556818464) (lf 1144039658134208598) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391773) (lf 7010501420816051503126) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 8191237162221244547104) (lf 4630618117)) (node (lf 126455515504802) (lf 15033171992) (lf 126455515504802) (lf 126455515504802)) (node (lf 14564270277) (lf 14227767348) (lf 14564270277) (lf 14564270277)) (node (lf 66527500754985) (lf 7231790286609372577804) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1433739) (lf 3391869) (lf 909828290939273254) (lf 1433739)) (node (lf 16040452267) (lf 8633995046589074866204) (lf 16040452267) (lf 16040452267)) (node (lf 44535388905489) (lf 139650460008506) (lf 44535388905489) (lf 44535388905489)) (node (lf 958563) (lf 7453277316283856453644) (lf 958563) (lf 958563))) (node (node (lf 10604437650) (lf 900822184887795723) (lf 122060287705182) (lf 10604437650)) (node (lf 105015911276699) (lf 13422362664) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070875) (lf 123158993305676) (lf 14967070875) (lf 14967070875)) (node (lf 140203773386943) (lf 972868788909555732) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53330676293661) (lf 864776894657298456) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 9371864818334892130348) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 9371981937213971415130) (lf 7181492323) (lf 7181492323)) (node (lf 3408169) (lf 972888580253368342) (lf 3408169) (lf 3408169)))) (node (node (node (lf 581639) (lf 3318163) (lf 828753601907441700) (lf 581639)) (node (lf 129205167038635) (lf 85767678656540) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314768067) (lf 1144034160575987764) (lf 129207314768067) (lf 129207314768067)) (node (lf 136355080077512) (lf 6125012663782550487052) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 14026940557) (lf 116553869885451) (lf 8781650069469870669862) (lf 14026940557)) (node (lf 864788446912544912) (lf 10469687324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 119859653066816) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 8560181039900245147660) (lf 1859795) (lf 1859795))) (node (node (lf 6862900449933387776138) (lf 112155958018059) (lf 8560289153779092930622) (lf 6862900449933387776138)) (node (lf 96114251527134608856825886) (lf 1053962166686400552) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1745053) (lf 1035944469373567060) (lf 1745053) (lf 1745053)) (node (lf 3514795) (lf 7453367392674450538516) (lf 3514795) (lf 3514795))) (node (node (lf 8265006124671624773776) (lf 94561490010136) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907571876035) (lf 8634058105779951190060) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930162274341) (lf 139653010145376) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375413) (lf 6493992588950267789338) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1663115) (lf 3424615) (lf 8191147092427720228900) (lf 1663115)) (node (lf 59926672416781) (lf 864776894657495068) (lf 59926672416781) (lf 59926672416781)) (node (lf 12248998395249496195084) (lf 16643981364) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130857656139946) (lf 7010483400919983849484) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10403111059) (lf 1008892084880637963) (lf 999900284157935664) (lf 10403111059)) (node (lf 11363716796102272647188) (lf 126454307012636) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1531287650685190164) (lf 8412670170690432434248) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16712130791) (lf 6051225691885624573972) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 128649974693899) (lf 8781650087062056714310) (lf 86322065875085)) (node (lf 140200551866527) (lf 17046683688) (lf 140200551866527) (lf 140200551866527)) (node (lf 105785658228184424395685918) (lf 9371981933915436531796) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162391) (lf 999917874464931860) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 12482723864) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 136350985551916) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029942616103) (lf 9372063010803357253738) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375425) (lf 936849887898239002) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 8560081971703559094304) (lf 1335429)) (node (lf 125355399856260) (lf 119852807929880) (lf 125355399856260) (lf 125355399856260)) (node (lf 1477237857751474244) (lf 954875276826345524) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 131407143297191) (lf 999913474338046032) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647185) (lf 3506547) (lf 999917875538673700) (lf 647185)) (node (lf 3154468903) (lf 864776896133988380) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 8634058113476532584506) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994799) (lf 8781397853597086302220) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 116558702747794) (lf 105557411659787) (lf 999903583229689918) (lf 116558702747794)) (node (lf 1107986675349635222) (lf 123151745187880) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136354476007624) (lf 9371900864724097204300) (lf 136354476007624) (lf 136354476007624)) (node (lf 1007707) (lf 8560009907512451268628) (lf 1007707) (lf 1007707))) (node (node (lf 12819095707) (lf 15301959780) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 8412580083304722071596) (lf 4765294659) (lf 4765294659)) (node (lf 15101321425) (lf 1144042956669141078) (lf 15101321425) (lf 15101321425)) (node (lf 3522845) (lf 6494019608349008805910) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1155205) (lf 3359063) (lf 972886381901168672) (lf 1155205)) (node (lf 57727649128485) (lf 1144039658134208536) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638077641) (lf 123151745466420) (lf 15638077641) (lf 15638077641)) (node (lf 57731139051561) (lf 972858892767887372) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695919) (lf 3506557) (lf 1044936279760633894) (lf 1695919)) (node (lf 1450033) (lf 954848888681562140) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502259728) (lf 7822338327135587500096) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974931) (lf 909828289194442764) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 102260353220619) (lf 7674728344649111994430) (lf 1269787)) (node (lf 104466155454618) (lf 1053954470104891432) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245066955) (lf 9150611993433217990732) (lf 122610245066955) (lf 122610245066955)) (node (lf 140203706269886) (lf 972874286467776532) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 87045020344130017658339344) (lf 1026906483658555416) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734412128323) (lf 8486457131592242069548) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789635) (lf 136354072559706) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 6051252716781923729434) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13422952580) (lf 3440993) (lf 7674593222366639472676) (lf 13422952580)) (node (lf 8633859947400709554314) (lf 10469310492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058123378647646346) (lf 1117015860944044084) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 59930564976683) (lf 7231817308207136849932) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 11879587985) (lf 196619) (lf 909828291207708714) (lf 11879587985)) (node (lf 105564995944592) (lf 8486484144393913319452) (lf 105564995944592) (lf 105564995944592)) (node (lf 5839151123) (lf 123158187999296) (lf 5839151123) (lf 5839151123)) (node (lf 991349) (lf 8191264172823892541452) (lf 991349) (lf 991349))) (node (node (lf 1286173) (lf 13690830859) (lf 8191291225207982391364) (lf 1286173)) (node (lf 106115691405487) (lf 1053965465221333032) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034775) (lf 1144030862041071700) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244301) (lf 7674737328758622568468) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 1008900880973791256) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 8412724198492798189612) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076771388835266596) (lf 128658162139236) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506485) (lf 7453232287984164061210) (lf 3506485) (lf 3506485)))) (node (node (node (lf 81000833945388945089052676) (lf 3309929) (lf 936849888569327652) (lf 81000833945388945089052676)) (node (lf 11068532857727317475340) (lf 981870486713958428) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758980293) (lf 105565599039546) (lf 13758980293) (lf 13758980293)) (node (lf 7315742797) (lf 7674566187574735667212) (lf 7315742797) (lf 7315742797))) (node (node (lf 14161240211) (lf 1144000075715018763) (lf 7674701315354766327856) (lf 14161240211)) (node (lf 12416606359) (lf 139648446742556) (lf 12416606359) (lf 12416606359)) (node (lf 14295916693) (lf 119860189937736) (lf 14295916693) (lf 14295916693)) (node (lf 2023655) (lf 7231817312605183361044) (lf 2023655) (lf 2023655))) (node (node (lf 720662262378037388) (lf 1008926169741606923) (lf 8781650089261079969866) (lf 720662262378037388)) (node (lf 1581121) (lf 954857684640104492) (lf 1581121) (lf 1581121)) (node (lf 140202833862815) (lf 136353669906516) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293463) (lf 8781695095570539806740) (lf 3293463) (lf 3293463))) (node (node (lf 8338730055520019054755) (lf 1053947873035026456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 918836583665713204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 65428391780423) (lf 792710508485935116) (lf 65428391780423) (lf 65428391780423)) (node (lf 3506497) (lf 972888580521803802) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 828752502127362080) (lf 548869)) (node (lf 55528357437477) (lf 112155958018072) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035941177416278210) (lf 1053944574500094004) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 131407277777123) (lf 792721503602212896) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112711552868493) (lf 3457387) (lf 7674701308757696561188) (lf 112711552868493)) (node (lf 97318390243469) (lf 1116978477548339228) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 9150503897146556252218) (lf 5436465227) (lf 5436465227)) (node (lf 1957999) (lf 828752500785184780) (lf 1957999) (lf 1957999))) (node (node (lf 46732801122323) (lf 5771689995) (lf 972888581998198832) (lf 46732801122323)) (node (lf 16577405095) (lf 981879282806915112) (lf 16577405095) (lf 16577405095)) (node (lf 65426780905495) (lf 125357748158536) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716307144808) (lf 6051252713483388846100) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 6375612447) (lf 14630871130) (lf 8781650092559614853200) (lf 6375612447)) (node (lf 175926222913568) (lf 1053936877918650412) (lf 175926222913568) (lf 175926222913568)) (node (lf 1144037465621479582) (lf 1144034160575987798) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3522841) (lf 972862191973908502) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335443) (lf 3457357) (lf 999900283084193824) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1008926169741606936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035271) (lf 1117004865827602484) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076843046387410583718) (lf 5903624713299868942348) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 647215) (lf 3449251) (lf 828755801064947750) (lf 647215)) (node (lf 7449600047) (lf 9371810766343270563868) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 8634103149472806371386) (lf 16040714443) (lf 16040714443)) (node (lf 1144045712696983758) (lf 7674611223571009454092) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 47830433718291) (lf 119852807651339) (lf 999907981276201030) (lf 47830433718291)) (node (lf 1531963) (lf 981886979388424232) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002698) (lf 1117004865827684428) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 69826438225983) (lf 7010501419716539875348) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1318945) (lf 1144042956669141003) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 918828887755554860) (lf 13624713411) (lf 13624713411)) (node (lf 15101272225) (lf 8634085152666482901082) (lf 15101272225) (lf 15101272225)) (node (lf 3162407) (lf 909828289865531414) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 972891879459389472) (lf 11074117765)) (node (lf 58826892337187) (lf 16643981336) (lf 58826892337187) (lf 58826892337187)) (node (lf 99739700883462732043010058) (lf 136347495612468) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835916005) (lf 6272568601973985820684) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5435957261) (lf 3441023) (lf 8560145025396877279270) (lf 5435957261)) (node (lf 35737416572945) (lf 116558702215196) (lf 35737416572945) (lf 35737416572945)) (node (lf 1008921229322191048) (lf 9371864829330008408128) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 811091) (lf 7453340366678639755276) (lf 811091) (lf 811091))) (node (node (lf 85232590831888008332066826) (lf 105558888153099) (lf 972886383914434622) (lf 85232590831888008332066826)) (node (lf 35738356244527) (lf 1117009263874179112) (lf 35738356244527) (lf 35738356244527)) (node (lf 1794261) (lf 128656551526476) (lf 1794261) (lf 1794261)) (node (lf 3227907) (lf 118759605043220) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454623) (lf 1144000075715018776) (lf 123708011454623) (lf 123708011454623)) (node (lf 42336097181701) (lf 1026915279752052780) (lf 42336097181701) (lf 42336097181701)) (node (lf 15772442819) (lf 9150612004428334268512) (lf 15772442819) (lf 15772442819)) (node (lf 3457325) (lf 7010483408616565243930) (lf 3457325) (lf 3457325)))) (node (node (node (lf 106507) (lf 3375461) (lf 8560054952304818077732) (lf 106507)) (node (lf 26941055131685) (lf 7527046286976412385308) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 1117018059967332404) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288167125515646877738) (lf 8191048000041778364428) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1812111379) (lf 837755296490422283) (lf 7305766430581369323562) (lf 1812111379)) (node (lf 1532083) (lf 8486511165991677591580) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 126456722931776) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 1044953870201847820) (lf 8523817079) (lf 8523817079))) (node (node (lf 1279039888305635348) (lf 1026937269984591883) (lf 972891882009526342) (lf 1279039888305635348)) (node (lf 17114341567) (lf 1117018059967332392) (lf 17114341567) (lf 17114341567)) (node (lf 53332690001951) (lf 8486529211176512684116) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211535) (lf 972888580119150612) (lf 3211535) (lf 3211535))) (node (node (lf 3422871587) (lf 123151745187864) (lf 3422871587) (lf 3422871587)) (node (lf 8412670172896167502018) (lf 125355869110316) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 127558718603460) (lf 128658296356966) (lf 127558718603460) (lf 127558718603460)) (node (lf 3506491) (lf 7305676349792728727578) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 828753601639006240) (lf 548875)) (node (lf 55528894275589) (lf 116554004594712) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646665) (lf 105558888153140) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 792723702625468452) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552966797) (lf 3260783) (lf 972885282657959972) (lf 112711552966797)) (node (lf 95119165653132) (lf 8043618171436002656284) (lf 95119165653132) (lf 95119165653132)) (node (lf 5302214727) (lf 8634031091878768312378) (lf 5302214727) (lf 5302214727)) (node (lf 69826438291535) (lf 8560027917512914272268) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 29139004465157) (lf 1138728) (lf 999917876343980080) (lf 29139004465157)) (node (lf 12819161239) (lf 1116987273641295912) (lf 12819161239) (lf 12819161239)) (node (lf 136904298930389) (lf 136352864600136) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905708339416) (lf 828750302298767380) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 4228112407) (lf 1053965465221333003) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 7527109346167288709164) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 1144037459110920278) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 7305631311597431685142) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1089541) (lf 3293521) (lf 7305793446681575456800) (lf 1089541)) (node (lf 11745419427) (lf 1026943867054456856) (lf 11745419427) (lf 11745419427)) (node (lf 119311039013061) (lf 1026937269984591924) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500755045) (lf 6493920523659648335884) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433745) (lf 3187075) (lf 855785095410728998) (lf 1433745)) (node (lf 16040468655) (lf 109961632350236) (lf 16040468655) (lf 16040468655)) (node (lf 8781650092566125297862) (lf 128655343566906) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712428351662) (lf 8781415867995595816972) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10256777027746147745798) (lf 1138740) (lf 118761215950928) (lf 10256777027746147745798)) (node (lf 11585104751532957843482) (lf 1026926274868150312) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825607806998102042) (lf 9150566957436944203852) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544365527102) (lf 828753600833699860) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 53328528777241) (lf 85764591550488) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 8633995055385167888428) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 125358956118106) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 7674701301061115166742) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 1044953871544025120) (lf 13221798021)) (node (lf 102816082665643) (lf 85765396955164) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206375243971) (lf 1053962166686400564) (lf 129206375243971) (lf 129206375243971)) (node (lf 136355080093924) (lf 7453160222693544607756) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1187981) (lf 102258473893899) (lf 8560226090190170095654) (lf 1187981)) (node (lf 11215908654132681310224) (lf 1008892084881113116) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1008921229322158224) (lf 1053947873035206720) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023651) (lf 8560145011103226118156) (lf 2023651) (lf 2023651))) (node (node (lf 120409073885339) (lf 1144019866924613643) (lf 8560226103384309628990) (lf 120409073885339)) (node (lf 69823350956063) (lf 126450683002920) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843405) (lf 139651667968076) (lf 1843405) (lf 1843405)) (node (lf 3350935) (lf 7674701299961603538964) (lf 3350935) (lf 3350935))) (node (node (lf 864779649745649808) (lf 109955994943512) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 97926090784102505085681668) (lf 1144008871808516140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930430971973) (lf 128657893703776) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244337) (lf 7674566195271317061658) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1155211) (lf 3506533) (lf 7305703376888051138596) (lf 1155211)) (node (lf 59926403964965) (lf 8412490002516081475612) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 15704342580) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407411765419) (lf 6272613637970259607564) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10403094675) (lf 85767678558219) (lf 1044953872215113770) (lf 10403094675)) (node (lf 12550824083) (lf 125354795368476) (lf 12550824083) (lf 12550824083)) (node (lf 1531287650685304900) (lf 139650862661696) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8523800663) (lf 6493929535256949604372) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521223397525) (lf 119852807929867) (lf 999917877820375110) (lf 88521223397525)) (node (lf 12819325087) (lf 1117021358502264872) (lf 12819325087) (lf 12819325087)) (node (lf 52232909938719) (lf 8634112170965712289876) (lf 52232909938719) (lf 52232909938719)) (node (lf 3326223) (lf 8191291198819703324692) (lf 3326223) (lf 3326223))) (node (node (lf 12013838499) (lf 136347495333912) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 128654404042796) (lf 1630279) (lf 1630279)) (node (lf 127558718357668) (lf 9372063008604333998182) (lf 127558718357668) (lf 127558718357668)) (node (lf 3277119) (lf 7453277323980437848090) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 828759099197227040) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 14227767320) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874309) (lf 1144019866924613684) (lf 57729796874309) (lf 57729796874309)) (node (lf 127008828350631) (lf 101166881923120) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046286980976582794) (lf 3482023) (lf 8560199067492894195748) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 9371783744745506291740) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 12482953274) (lf 7449731143) (lf 7449731143)) (node (lf 110621361574202983892762670) (lf 7305658327697637818380) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 117108525670533) (lf 1008900880973791243) (lf 891817192172601406) (lf 117108525670533)) (node (lf 855785096216887446) (lf 116553870114856) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123159866671304) (lf 8634031101774372962380) (lf 123159866671304) (lf 123159866671304)) (node (lf 136904768684216) (lf 7674566191972782178324) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 12819112095) (lf 1144037459110920203) (lf 12819112095) (lf 12819112095)) (node (lf 869299194036617376) (lf 102266124582956) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1585320401457250336) (lf 15435874390) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440925) (lf 8560027923010472411158) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 8560172043696106668064) (lf 2483200005)) (node (lf 26940786663461) (lf 1144037459110920216) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638012101) (lf 1117009263874179124) (lf 15638012101) (lf 15638012101)) (node (lf 57731273269289) (lf 7305577262904345001996) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1695883) (lf 3416479) (lf 936849888703545382) (lf 1695883)) (node (lf 12819226791) (lf 112160655638556) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 9372062984415078187066) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958547) (lf 972874285930905612) (lf 958547) (lf 958547))) (node (node (lf 18143619768341) (lf 918836583665713163) (lf 127557845844072) (lf 18143619768341)) (node (lf 105015911211163) (lf 954875276826345512) (lf 105015911211163) (lf 105015911211163)) (node (lf 14698569931) (lf 9371954907919625748556) (lf 14698569931) (lf 14698569931)) (node (lf 140204243271902) (lf 6494019607249497178132) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 35736342700049) (lf 954848888546885656) (lf 35736342700049) (lf 35736342700049)) (node (lf 8338874188302428700867) (lf 954857684774584364) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 106993846205060452603936802) (lf 128657491050586) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3424553) (lf 972891878788300822) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13490069637) (lf 3342687) (lf 7010510435711887654948) (lf 13490069637)) (node (lf 129205167055019) (lf 1008892084880736284) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043708269824413548682) (lf 1026943867054456884) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925227) (lf 6272586616372495335436) (lf 1925227) (lf 1925227))) (node (node (lf 1319057) (lf 5771558923) (lf 828759099868315690) (lf 1319057)) (node (lf 105564995961004) (lf 1144000075715493916) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107603027) (lf 9371927879724791709760) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 8781541968785162420236) (lf 1859763) (lf 1859763))) (node (node (lf 8043492070650799079562) (lf 981896874993221643) (lf 972886384317087812) (lf 8043492070650799079562)) (node (lf 11732696719620923834398) (lf 14630469672) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1679517) (lf 1053958868151484500) (lf 1679517) (lf 1679517)) (node (lf 3383707) (lf 7674728321559367811092) (lf 3383707) (lf 3383707))) (node (node (lf 1008911880453079184) (lf 864785690750451736) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311491) (lf 119858310889516) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280644) (lf 9372063005305799114848) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391797) (lf 7453223280784909303834) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1155085) (lf 3457383) (lf 8560081973902582349860) (lf 1155085)) (node (lf 59926403915789) (lf 918820090991247388) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124496039062568972) (lf 17046683700) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130857655943338) (lf 7231844329804901122060) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 12013723795) (lf 1026906483658555399) (lf 1044936280431722544) (lf 12013723795)) (node (lf 1387172460461588500) (lf 128653330300956) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14564368595) (lf 116561655005256) (lf 14564368595) (lf 14564368595)) (node (lf 2040055) (lf 6125012668180596998164) (lf 2040055) (lf 2040055))) (node (node (lf 10537361557) (lf 704523) (lf 8781695123058330501190) (lf 10537361557)) (node (lf 17114325167) (lf 1144050653250650152) (lf 17114325167) (lf 17114325167)) (node (lf 123710025195727) (lf 128657088397396) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211543) (lf 1044953870738718740) (lf 3211543) (lf 3211543))) (node (node (lf 15235080355) (lf 954868679756480536) (lf 15235080355) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 139649520484396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 139654620758136) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408193) (lf 118759605092378) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 855785095008075808) (lf 1597573)) (node (lf 125355869642884) (lf 123151745466392) (lf 125355869642884) (lf 125355869642884)) (node (lf 119310502125765) (lf 112155958018100) (lf 119310502125765) (lf 119310502125765)) (node (lf 135805189808295) (lf 1044949470611832912) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385035) (lf 3252619) (lf 1044953871812460580) (lf 385035)) (node (lf 4228243499) (lf 8412580074508629049372) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 119859250413626) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485263) (lf 828755799320117260) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 116558232961156) (lf 109955995041803) (lf 1044939579503476798) (lf 116558232961156)) (node (lf 1107989974287171734) (lf 426024) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1117015867454554312) (lf 1008918473160179788) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1007675) (lf 8781370836397368541204) (lf 1007675) (lf 1007675))) (node (node (lf 14966579355) (lf 1144039658134208519) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 8633941012189639344172) (lf 5033730115) (lf 5033730115)) (node (lf 15101321377) (lf 16643981398) (lf 15101321377) (lf 15101321377)) (node (lf 3178785) (lf 7010555464011580047382) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1220741) (lf 3408215) (lf 8560181050895361425440) (lf 1220741)) (node (lf 1333122667058085924) (lf 15435874328) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 15638143177) (lf 125351037157428) (lf 15638143177) (lf 15638143177)) (node (lf 66527500509225) (lf 8191020978444014092300) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927837191354318986) (lf 3539325) (lf 1071957877524906022) (lf 927837191354318986)) (node (lf 35737416622125) (lf 8043735265026314502172) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912858317001) (lf 918839882871832640) (lf 114912858317001) (lf 114912858317001)) (node (lf 974899) (lf 936849886958714892) (lf 974899) (lf 974899))) (node (node (lf 50031738724379) (lf 981886979388424203) (lf 972885284402790462) (lf 50031738724379)) (node (lf 104466155389082) (lf 13690830888) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245066907) (lf 9371972922318135263308) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148553160883421374) (lf 855785094202769428) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 87046200935750735069642768) (lf 1035913683047514136) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530505150531) (lf 8634031084182186917932) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789603) (lf 139652607492186) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 6125039693076896153626) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1638532) (lf 3490145) (lf 6494019616045590200356) (lf 1638532)) (node (lf 8633913991695816810634) (lf 1116978477548240924) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058124478159274122) (lf 1144037459110920244) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076604459) (lf 7305604284502109274124) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14027071633) (lf 1138712) (lf 936849888971980842) (lf 14027071633)) (node (lf 1466419) (lf 8634058096983858167836) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 9371954901322555981888) (lf 14698586323) (lf 14698586323)) (node (lf 958565) (lf 8560199054298754662412) (lf 958565) (lf 958565))) (node (node (lf 18143888236565) (lf 13691347020) (lf 1044953873959944260) (lf 18143888236565)) (node (lf 106115691405471) (lf 15033172008) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690034767) (lf 8634058127770183745620) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260685) (lf 8191246162823429537812) (lf 3260685) (lf 3260685))) (node (node (lf 2885984291) (lf 1026915279751708696) (lf 2885984291) (lf 2885984291)) (node (lf 125907571875973) (lf 8634085127377715462188) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474425541) (lf 9150639028225121796196) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522869) (lf 6494019610548032061466) (lf 3522869) (lf 3522869)))) (node (node (node (lf 81000834017446539126980612) (lf 3342697) (lf 118759605174308) (lf 81000834017446539126980612)) (node (lf 11068532859376786243596) (lf 1008892084880834588) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 112713566560397) (lf 109963645616186) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742765) (lf 972865489837752332) (lf 7315742765) (lf 7315742765))) (node (node (lf 7748434236364146507923) (lf 3489988619) (lf 972881984928333872) (lf 7748434236364146507923)) (node (lf 12819308711) (lf 94561490010152) (lf 12819308711) (lf 12819308711)) (node (lf 14564368581) (lf 9371927884122838220872) (lf 14564368581) (lf 14564368581)) (node (lf 2039929) (lf 7305604288900155785236) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 1026940568519524363) (lf 8781695125257353756746) (lf 1302559)) (node (lf 35738356162593) (lf 94563771777068) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612367) (lf 139652204838996) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326231) (lf 5903651740395191353366) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 12885426200) (lf 1351717) (lf 1351717)) (node (lf 113812943986883) (lf 954865381221548084) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029808136231) (lf 1044912087619141644) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 8560199061995336056858) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p38553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c5615a86ac8edf1dbc0545313815a02e416c53118cbe112a987c591237d4c363b280a8a4e349c4113489b916e226c366530b86520d4a984c37f059d4a262c884bc84574a2411547ef91221fba983c0b905b54c163bc878aa4fb005c054927d0e891f0642a87c0a50301cc94053038b22122c8df5301834604d297dc18b00d24bea403c89f100d4bfe0f6828ca5fb065409a48158fe6205297dc353028a4be63f888550f1d4a8695080a8a5ef011c14292f583da085a3b3c767015149fe19480a924fe0512979c38f064946fe05484bd237e1d92978ca83070d0b5606982d4a5df0bfc1ca52ed8dfe0c92124c32904914bae26d855d0a514ba62ae8dc8a5cf0674156837aa5bb02e496e52e580d60922963c6dd258d48ce16183868f6f48cc3db52e386960e02970c8c50fc722dc3f152df8ef21e8296ec0ad05b54b6e01f91d2a5b300fc8fe52d78e1a0c9296ac0dd05b54b4e41887f30ec51d863e088550ec12b1615582da950722943fc474f8e9e20c24f5ca1513d630cc0858a82942b2854084810d1589285650a811113814b4614382d88e071c0c967c723114622dc45a52cd8fb61ee644b87b8a59702b494747058dba135c38247558eaa20e2964c4d10b294b1e3738702a58b2314423c8b7108d229645388a48edb1db405452c3908621844644835916e20d2960c6e305c20bca396c6ef0aca1cb295fc2e105e11d463a887229183230c460924ea57b128405f52bb83d6085a957c6e3255d4ae605886aca55f0b8495752b784961eee054927d0f7547ee02091faa56b07942ff822ca567227c3d552b180a202a49458130a55f0bc4918832c8fc3230c3f047cd8dc60bc492687028eb71f343ad52ad8f761f363e682caa55722c43ad52a9a4d60b2a8d6c6cd0e4646b444c52a78eae1cb293bc6dd0eae493a433c5d90d9a49dc43352a591621eea944d2890f554a6e029929aa54706040b080a900fa4a863b288af0eb14a7e062827105954a7640a874f81521d3c3b747698ed202a2407c89f101d4a6e0f28226a5330e8428283fca52f28fc52492958d12290a949c041239d4a463ad87cd91621f32947c03f00b14a3624d80bea50f4a1c0544779913e1de2945c7792513227c3b452878ed6479c09547d181521db4166874b8e961f423bac8af0ee94a161058b888f1b22443c65283841636223c4c8b10f114a060f68262901722bc405527f8f1249f64588766871b0e341bd527b8f3e06fa0acc07102b149e606780588ef71dec44887ac8ee322c43b852779186226210fc073043d476e03a91da8f5f1d2c3d75275807a0162939c8c5110722dc44152718f5e02a43a5876c843f0acc12f42198432007410f526f886a017a0adc07102b549b60f2822482b703d40ad526b81521f2c4578764a4d30adc933c1eb046949963758bcea4c71b9c395919da33a1c02930c3a50811497e00f802b042d46de02191b6a4bb1bb492dc72b0eaf23043ab88b391661c8a92cc07102b548c691887e083eb07d40fb86daa4af144492ac64b0e1d1c1627888390e0a1d563aa88aaa4a706bc2ca5251827e059a927c6e72469487690e87e0a49b228c3ebc8b70fad1d4e45287530ff20e02925c2bd07011d0e3a188290971492637883f10a11491e05e858aa48b1bdc1918712a487217c3aa92418ffa0e0a91fd1df005948f60dc8382a477164c91cc835116e216a91bc1b5070548d638c872c8fb31f641c192338ea61fe2918c8c30fa948be17991e18e4647843ec522d8dba1c12915c797106f229c41b4845908a230c3c952298de61ce2913c0df073148963ee813b0f0b1d543c25223909a21843f352219066487e4618844a43b230c450521b8a1220cc41ec8c31079486619e833f05da097290bc797242b229c3ec5213804e00a42e5521183f60ad412e520f8566096a906c2b104b9482e38092098b26134645288a710b9131e26380b109a1481e37084d509dd481600d802907d1480e0f781ed0681480619e834100e607b4159825ca3ff0d8419e51fd81b201628fcc54d23f147ee21f805ea3f3074c0e88197072147de0788118a3770eb48dd51f580ea128c1d6845ea3e735343178d42a3e30464013821c8f4f0b2c3d388af0f9547be05680b10b0947b60d185848fd722bc3f551eb816202ec0e8405b81ae016a8f4c81123cf22443bd51e5816e00b28f1c72310d6478645388b8a3bf07bc0f886daa3bb128c20251db894a117a8ecc6f30b05475e25680bea3ab06642c247158dea1c528e9c0d700b1474606b81d9886a016a08dc0ed0235074e0ec80ad03a5473e21e805ca39b144c38b51cb8de61c4a8e4c49f099d471e06c805ca38b10dc02e51c381ba0e3c16d51c1896e202c8dfc8af105146f615786aea37701d425184568b0f06642cf81d08b07161c05d8582a37312742148406a36f036c218805aa36b12742148404a3231c8c1c088b5116e1fda3a8c8b90ea61f6445a8751114646428d9c71d088a19f48d8c527235f1c8c42291ad918622ca8d5c2b504bd46a60f9825a8ccb1c7433e84450cc9469e36e87030bb246964518869916e21a28d1c71d0d0a468613d87c78e461f1c44b88baa33f1c74222852ca33b22848cdc8c31181466636e86eb0e09465e07e8156a32b1384271802ca3271b748c8c7050d7e0bc28c7c67f16d9463638e855d09b6149a380c6dd0e01) (ReplayFast.packedGroup 6 0x8729e3d2ab10194f160cc80df26554f0e0288505115e47a409853c18062014406193bd112e4efe3ba8758a77b059403d53bb85320dfc1a953b98b8219ca9dbc29906fe1db43f88352a76b0314235803524e14ece77085ff1da54ec62a2854f02ae006c04953af807a024a9d6c19b01ea05529d5c53f232d4ea62e086aca74f17cc34953a581b2471602191c4a747031c01a847100fd4e86020843f00b94e7e21d8060a73b068409a53578b924d5a30cc5210b09184e30986190db54e6e37d8736a60f4c1c0e742fd85fa0c241d7c3b1075e1b6a93fc06b053e49fa3ddc06b053e0ca43dd45a98b52131a9ccc3ab07d14e5e8e98195272b006c09a5393885601729c8c48b10c14e3e00d8058a4f71dd493d538d8b76179a9c5c329031605129c4c2e706810d7e1af80bea3af06948eb53878d5e1ab42e08678a70b0e741fb535d83424d729c1c227002a0fe29bcc4ad26f14e06254840ca3af0aec8eb537f8952102a9bec5bb0cf14dee2548404a6f31cd49b4537785c20caa9bac47100f9473e06d91cea6e7487c42c8592a6e33b4c2fb8edea6df1274202536d852e17d43d38226a6d71414098536985761aba9b3d203042d4d962a2858aa6c71cd42c653618aa2073a9a6c04100b14d2639a837aa64f17dc992c39d07f14c6639a858aa623478c2ee51f7913a47dc08c85e101e64c3618186daa61315340e9424b852a092a95ac723255f1ffc1c143ab87560ea436d52ad831a2182953c48d09714a8e14a82670497077c956824a8eaf1d5c3945299916a217c2c952898aaa047a93bc0ed259604d293ac0ed02691d6e3ad807a863f1c343294091812a155c0484317862e1b4c18f527180ce4c9a931c05324e108ae029822aa3f31c6495351f181864a8a461c053269909260358248917f122c94448bd85324c2245dc06d262122e60369324916f0a8c98c48b180aa4ad2457c4912531229e38c9276913f15548fc489d809647c244bc1832691225606c927491271c7c957488b8e32498a334c71b0cd1199e38d86668cc71c6c33146618e361982297c71d0a5d14ae38e852a8a4f1c7429345db8dbe176a2eec6df0bb905160348144844b014c112407f80ce01fa041c0670105092e035824a828f01a40a3414980d205221fcc05507f101ee033807a889301b422443f780aa0fda1fec05507f90fee02a83fa8453014c114422d80a608b2113c053044d04c60288130825b0144096412f80a204ba095c0510255111e036844680fb019c03e408180ce020217ac6e305e90bce37182f285ef1b8c17b44f58dc213d2279c6e109e513c637084f085e31b8c178424d80d60932225c06d08951ca638c872886571c7c195452d8e3a14b2294c71d0a510cc638f8330865f1c7c197432d8e3e0cb2383c6dd0e0d13be37084ee8e571c64395472f8e321cba2ebc6df0bad176636f85d890eb229c43a4841914e210240bc8a7102d1e0e453878290d7229c4354887916e2272412c8b710491f0e45b87c28f2b22dc3ca4747913e1d1a43dc89f10f51e9644f87a48ee7227c3b94861915e4c323a0c8af0e81206e457888a900322bc40d47ff90021ffa3f4c8010fd11f7e40087de8f9320043e4479d90021e723c3c8010f0d217e430885e909b2184426484390c2210a41cc8611071206643088188f3721843cd4881912e221a43bc89710ed209e44b882690db225c436474d91861d323f9c8c3110116de3f985b691231fcc44a487f8fe621fa42bc7f310ad20c63f9883090131fcc404485590aa224a43ec85510f9214e44888528f4722443d1474591621d12402c8b110091c8e45f8722916b22f4391489d916a1c8a44cc8bb0e45219645c87228d9b2274366474d91321b322dbc8650b6d005e3a680168e931d2400b47478e8e005a3a2c745002d1d063a08016a6bf0ca40c5829f06a54afe37192bea5d71c74975472d8e321cb292bc6f524ad48460399210a41b01cc906520f80e6483a8fbc04b23ed115e03a8456813301bc04c409580de025222cc07508b1117603a845c84c701cc131425b80e6096a12ec07304b9097e039825ea35301cc8d4426180e60982049c06f012502460378090812f01bc04b519780e2465a0abc07102ad05560388154a3bb0eb48ee51c78082471a949c0db2525474602191d0a6bb0aec95e535b8f4206f29acc5bd076d4d5e2e3802c942b285460342c9853203241bf82c8a6ab16a40e953538332168c0e853518b46074a3f6c7790fd94d3e2d1930b8332162a936d1eb0b151fc642a87f08f570a8c029818b26161eac936534d8546062c194926d06b21eae3d5889f0fd94d2e368873a90471fcc411534981ca04dc0955347851e4d1606982daa687082c8d35341832a02fa99fc1eb04394cf60f5821aa67702b4058858c8f771eec1265339808247f28d5c07323551dae020805c8a4b14948d640a98ed602a299bc03d23a549e601e9278a66b01048e95333885a0172998c0e1093a02fa997c4db23654cb6070932b893e02fa994c01d00b14c9e950807e80c7010c0314765855e0b6a3a1c0a90e861d9296fc7891019070e96f81c2a64b0e84988422b845602a2991c0e1263d4c86406881d9162207298fc073055202fa22dc07508b54a2e054928b0259117e03a845ea63b0aac05f5319831601a498c531b816202f416c531981d64ac298bc0b105b5)) (q (ReplayFast.packedGroup 6 0x559e2d8867b0bb155962dc85e8aac7195432995618b7217b28f8c06923e13f2e40e87a88c531f5c17b46258c521b3c3124e798306388a72fce5f1f96058c73c4e5f82ca057c72f555f8eaa481aaaec6e70e51556e2288672aab30d2c92755578742111aaaac8a32aa71f5c178555184164afaaa7c7d92581524e41a9492a3171bcc38851758dee0c8c38850d5821a13d2869d4d905e104c6116877b0261432e8ba90d3219617cc86a5175a31645cc2fa9174a31717dc2ff918aa89f513c42c53a98c4e4ea4314554d8dee1c42aa5c3812a931ffc46555478fae0bcaaa2c3610729550e2a58584aa830434a9d94bb258154fe2a38584aa7b16e4313553b821a512aa9cc43f00c154de33786710c414eee0c293baaa6b0a5c931553384c654c6173833caa5f066c09a552d83ba0a941135519807a5462937c04324dd009600f8025005654ae8ca8502903f201c40f55298956101aa93c0bb0162075aa92c69b0b82188223fc47f0ec30e9c22b407b8df61ce2002c53f24b1000e1948269000a051400180110ec100163c7878d0f821d7c124800500f5548e29181488ec30a543b05521831203ac098551f80a206443b6551d876a1b6aa8dc29d04595466067805caa2f500c3835513894e19ac1da845894271bac50985451b09284e37486eb1b2e1af436e9517068a0dc464b8a130ab61cd4a8985c10d7e1af49dc86750886090c29392230655284e37287370d0e1a646cd8a130d721aec222867d1132220433055178dd61af437286e91b2e1b7439d87390ab61a64a8955159102212aa89cd9b2366284e2a78d2493d304d41904845908a27a44de810d158527a60848111142521164f48a81021630ba0b4c84502d1544637c87368c731a0431c550f807e017aa86c6f70ca21c3aa85c6c905e954262d885d6aa0f1af435f94beaa0b1bec1b3873a8c730f1431c85d6aa07065ca3654f18b7253c2a1ec5e90bce013ca1e55018ac2149aa7fc08f051953f61ea83df005953ee3418207058609faa7cc0490131478637191e0a9ef429c85a865f217d53d637a8710a9e7042ca2554f18c92179aa77c2711d3d53b61d0927ca9d751bc2ca46cd8d9a53a641c84eea9cf11148c654e58b0a1cf2a71c6870e553be67878ef902c238c2a70c2f329bf1f7c456922ca9bb01bc039828ca9b71764a6cc86d0fb5535e78381611c5153562a281d0a9a709b41338eb2a3c3478495f54d191461f5c95f54cf9d1209a483554cd8b621762a65c4450cc1532608682f32976530aa63c10d298553162228526a987135c27854c1888a199aa5fc4f1297b0bcca5dc7df10754a260378021003201c4944817ca97300640118216a96f181c36d54b5913221b42eb54b39102198aa58c28d016a02ac16d54a58032008c10e53ffa7fe198a77dc71f110d39d677d94a51e22058c73a4efb9df63f1aa53c7df294d52be170922ea95b158429454ab8eaa13c2731c16502be398aa07d40f10c952a6a1d84eea94f22b43804efb9df6059472d54a582be058471954a382c639faa50c2b103e608d2a4fc2ab24cd09de37187d7110e09dc17b525d8e3219fc344925ca93b07e40fd86daa9371b6c0fd8340a9334634a4bc55d292b211ca49c85b0b29524607084cca91f014c0ee8740a91b118c2388ec6a2f745ec2c89044a917034c1418094a9131bb4395548781ba52160cc80bea90712ac205548185520a04a3fc1ed04b5230646088a0a8fb4694380547b8b621772a3cc46708c638d2962d2c50a5151de4118016a8eb197c95154738a46111a3b0c2690ec151c6025811e8ec301ec3b092e4a8df217c45a546d80e60acc05f546b81ca03ac712546981f64962a33c7f707054a2e028928aa60b06240a2930502595196027802c8b87170ca31c6fd0db5518624b85f307f1517e05e80b1046a007402e545d866e483aa2dc66328b30d14121833aa8af1aec39442dd81a6025216bc2dd015e0b5aa2ad2150ff1514e1ad82e70675514663a8b1f0c763192a27d19b0e5151362d785d8a8971354278544389aa510a433c5af10cd51262b2872d288f1654a22c85f1191510e39684f1106e231a08ec12300360472a20c6e11131035606a84cc87db1b8c44c43e787ce007c1f6543f81aa0252a1ec3a707d150ee41c88b4a87315842ca53eb8cf64faaa1bc83510d2175c36384eea86b0f2c23b54338ada14baa18c34b065d50be2b28594a85b22644408666a8571b542f485e7009e0ea41f4542987c217b23f2c7e5242a4b02a13c2550681505ea0b84f0a84b16ec3395423868a0cf2a10c79b1169507e41a856510b6164aa0ec3dd0bcd506e2df802ca83315842955417907222ac916541580d201b49ec941389ae5046424940f906e13c2a06c6e72459502e402882aa813228c916540783721662a02c5bf0b7a00b2a01ca8307055006088816aa7ff220444c53fd868a0e0a9fdc7e10f254fe612a8674a7ef1c8c35c922ca7eb22cc17087e106614fce12a833aa7e3209c42553ef85c20cc29f6c1ed04b94fae036806b27b54fa639d873906760ad425686aaa7cf4b3c91653e580d2019c9f1c1b502d14f8697593df90924f76452922ca7b716c433353d989ae14b29ebc0531026203c3d78769001a089a9eac06d092621829e9c06f01a202fa9e8c01b042d4f3e1d2841f08094f360248092a7970ca41ac53c98096) (q (ReplayFast.packedGroup 6 0x5b4e0da92b4ada321bc43887df10725b4417a5663aa0e598a1c2c79d0ffe06d41a0833b027a0d149f1838500ee0af414656d18d9613cab67c67d0cf634f2b66c1ff05e15b2e36991fead9301dc14856c784162d0ab62c7dd0fbe20e439186c309e55b0e1b896c18df61ceaafed5fd09e55afe37193e6a9271594a49944aad7b0b9c2e156bb8aca53aab5cd14d228e104489f56b780861102b5ad2af1195575eaeb873aad6719ec44356b185ce5abe1b7833aad5b0d04b55c33b033a055ab54c71b0b6219ecb53d1e30bb15a960889414ad470ecc07e91e508bd5a86451884723195a7e0da81ad145d5a76b22922ca49b4934383569bac8a1c02b4cc56d0a4d5a5e377856d23f15a56a228592ad271c64a3749fb93f62a7ab48c6bd246927060da89c089a316542688700ad1f00a422f568d8aca3602b45c6e727b95a2636e86df18cd558eab185eead0f0aa41315685804e00a413180bd08bd59b605c80bb2cd95a0e0ce837aab1b56341c356818052007c08f44c5898a02fa978d2f124594f6e33d93daacff1b2c178567b86e259eaab5c71b0b6a1ba4ab5567d822259dab3dc6fb0e7d48c69189376a95f1c7c37194aea43b0d2c963921d26ed59e641c886eacef4b0492692c6abcb129c15a966c8d6f579435a86b70cce59d6a8a852cabcb22cca16921f2bc959ce37c862aace30ed41d385e6acdf07ec0f685e8acdb098c015845eacd71b9c9ef9642acd30f6ca785667863659960cd80f502ad598e91695ff91461f5c41a95feacc31b2c2785555aaaa1c1ab2fc3450e5559764518706aadb221c43288a3242a55b4380565ba31a3682b2cc345027a0cf2b2bc6470b7243d2b2ac1b502d955fe323957eaca750ec279565185be0cf287ac6f50c41405e87990170b2243d2b27c6891a1159363448dcaac971a246b85649822204344e356478d1231aab22c6291145590e26b9500a443135c9ec922109dd26d6088810d136959062b09574ac7f03343a153438c764d0ab1ec38715061c02a0bc4d5282d58ee2cb9639a43e2162b1bd21510911c160858704ac6b007c10e563383260e52b18c0b903ad58be268870691832304916562d8b6a1a24334562b8696325ab14c6eb1891589e088944aa82f0444a0b562587b617b2a0bc6eb282d588e1f19621842a17b2b0fcafb022235f2b0ed21505e5586e36e86e1186d50b638d942cac331c6444388a3258d585e15482daac2b228c38049fb835e27eab09c4f52c2352ec17b560f836a059a4d9c1b9136558360f982b104c5582e379873aac1306d4676560795ee19ec57756058cf63712b01c67b1ad5580678c8f6d0b223dd2affc4f12bfb1b2c17953f58e3e4fd2afdc7192bf31b9c9f352cfa59e1c1aafbc6eb27cd301e38f871b180d57d638c871b18e557ce38d93e6abe3319433d8c6e80070a64001527f831649fa3ddc18b0f75534e06b8060a99f534ca6755ef819a0b3a9e1c19127854f2e14f93caa74f125c9d3536d84764db2af6c6d7067951ee33d947a8d53064c354558180665602a91c18d2a454dd60639374a60b03ac98253b18aa24ec29dec031277950ce26d943284930a7c12448bf819622fa45ec0c9117922e624788b891630a8445848af80aa22baad3c4872b4d29be0cf8a6eabd7067cac855838062560aaf4c0f52a5d225e0288896a66703649994005833e0012ad0c6092b41579e0cf93aaa42319b490851a9856246a2af2c6c70a59578e034806b27dd578625695df856a02faaeec4a9279d576e19b8394abb31c6438e8988abaf1b4c19d55d5841a09f23aac7552331574e90f852caba3191c38882ff0c45573e1738318ab9b143c38955cb8dde1ca2ae4c3610e71571e1b3807aab8b18c410386832899570e31882070d06570611f944d10d21ed2adfc02700360872adec45726f956ee36b8626ab7316ec2f452bb80824aeaadbc4a7056a19bc35555b5895a069439a8588aa370794a8d55b380960482a3dc3cb28f5528ea518ddd0d02351aa51c67d0cf634ea732ce6529463f426f7c6f10dd61bbc6f755b19476282c1e58a16ab5f1bf42dc8620ab5b036416d55ab86820a04900400581fa0012ad4c43b2a314ebe06793ae823700fc08d519d8dce467439455a7873e118c22355298c1a54a2906c1f32419569607e854324b1535606b9538a73700ec20b85d307a12a069cd837a94df12942a0858894b3171c2278672949f293c52c8a61041629ba52cc205040e2a02527ca4d14b2083452746a982e653540ab46a78d4e02f435455a384aa0a22ad0c6cf0daa07d4938c2ab046946fe14c80cd237d04a61ce848908e200d49d192710eba04a440783f6ab3f0364a9c559d80c2017c058959b803e10123d2c6810bad08463ae87a50421566626984eeab2f135c277557383ba55caacac7530e0d51bea378598ab27168430c55918a82055aac2d5850ecd563e27486da9ccb05940af8e64ab1b217c3fe558b8da21b6419055898b4a133aac3c1910a0a04b2ac1c1652b05561603581e50e89560e061807cab0309c403f557f8b72179a3a7c74f097555f60ee8224aaf71f7c17b55798e024934179557783ca498a94dc29d253555d646092c6aae708dca9a55718de61c3aab7c14f2a61537ea6f92c0aadb1afc17941e98aa2055a0f3c1e903ce1d32ab5c7010e9a2282ab4c811101e479c3b4800b0259) (ReplayFast.packedGroup 6 0x497434485b528b554266e88bab2df5355ec128d572a11603e1dc85ee9aaf60842aa981d0e3a1b8cbca9791027a090c45a884d25d6603c6ab5509b04a60842aa981d0e3a1b8cc1384452a121b8cba4582785ce1c743718d7b0dce158445a91f9109a0d1419e813d25d6355ac12c5551a31608e0dc8386b04315546b1581f85520e52bf2c5272fca14b2bc4c1ff2f114826904922cb03b6074342867d177d607668b867f1749604ebca814b029a604a900d1af303534e6c0192010bd9308e69c8c23170d606e26b8528b03352b49ec8d51088a37d2c0bc4d7233d605600e802b07d1604ea29920d0df627a2c08c71d0e36369ac07c4450d6d603635e94a8b017600c90085e8a8c716e4a31566b888a59aabcbc71b2f2d60269fb87df05e21b1435f93e6a95b135ca564babb01219f433f8baab01334cc3428bdeaf6b5ed444358079aee19fc5e0580589de464e41d88390fbe22ac8c94d5f8e3a1c6c6af58038dae16fcbab580185860e02bffc027023d5f0601384e92f815ff6bee833aaff715942b08d84aff304d418b5639888a58e2bd0c6f306c25f1c91484ad0b0a02ccbd05373a5d615749b957f788b65fd625284a72db95f9609e97e4989f1c7438d8c4eac73164cb1c852aafe7157462357f1afe231542ae8c48afe315942b08c3aafdf31146128c5129ce31babf6d781184a314463797c318ed5fa6bf48b1eafd72c7c31f8c1aafd318d463552cf8dba4b3a611c68518455f9e19e833f00e65f72bf2c55b2d955f8e0388073067d5f8625691d4aeb35e540a697952eb2052c09a57dfa05645342c89150afbb0bb4177802cafb716fc0fe57d9a0120dfc8395219867e0cf403986d3243148be371922ead975b2cbe357d78e3a22cc90f92eb0a5a32fc2228cceafab1c7438d8db8afa715748d957d1888a5eea9fbc8ad27ed5f3e154825caf43067cbd0521986c2486419f97cd856a1ce2bacc2e706e21becbac8320af9702f42c2567b85ce59ec1b886fb2f930cec90886daa6970dc49a557c786c21ceabe2c8b3243e467abe1c4452e915f0617685bf0db55efebdf867d0cfe2ed2bdfcbf30d0a352abdecdf30cfe2fdabddc55d26e64632bc0d7810cfa19fc5d857b98966342abdbc5b50d12516ca4457b59b6e19fc5eb4bb3af6a19f433f8bb2af6b2fc43428d48ae23090cb8857b3af0219f469657b183920e52bd7c2df05e15eb61a2954baa961caa4f4c35b05ce27a2bd5c20505e1572e2b695caaf5319fc5f057a78ada5572bd2c6270c465e8e2558404af4302e40d29218af3f0d14bb057498e3622cc90f889911021584a0c9501027a1b1c35e866723f2090cba4579d8aca4672b2dd65b1b7d5e6e8ef8216ad33136cb4c57618dee0b9cbb057998ada362abcbc7190e3a36eabcac2e706e20cf2bc9c2432f230b9c1b8833aae371c74b8d578f910e5e363fb8386af1706d4bb3816c9e3f074c78f57898c5a17aabb0c33d0676052c0a69760af0f5d9c0b556eba8a60d6cb7557858aca494abc1c27105ed5e066a3868517dd5dfe2b0855d1b395df64208848aef704f45f257799bba1a0c5f757778dd65afab0ed61d0d721b14a705775861e0d0abb9d2c72aa7469c45186c92aa5434e35f90d2aee32134bb7c68111695db6b228706aed706bc0b3576984160bdabb3c6e30f2e1e7490a87230d8a0bcabb2d4d928995a362b0968c961308341058b08aa174854a8557638ac25c72bb0d20d13d15d7e37e85c50db55d76106820b161d5d6e2b685611b195d66906833aae9b1b54368974caeaf0d0419e82b304b9587636e961caeab1b749f357538966164aba8c6e70dd6361aba7c6e90dd63662ba6c2310c555d2e121942c8e071b743815749868a0cfab1ec1b52c795d1e36b833aae8b4b24916561dad7e219435f961cae8708145ad5741840e2c72b9fc2e706da0ceab9ec5611092231ca0c973bacb2493ab9cc2e72e6f1bdc36d57358dc6221a5dbc4db176d1d4e3a98700ae6748249634d5ba31a356ab98c2e70685542645a884d231a3572a3ec67b28fa5422b97c4db1ab55b668c68c2aa4e75b64939971cae5b1a0c44354e9a9d221bab95c55102ae0d02580c20d04162c02b94c3cb24415a86b508700ae4f478ca845725821a13c23a8c6e11b7631cc5f98df50e3a1a0c1068750ae2b1f7cb8a57238d020f2ca54486b90d61fe2b90c13d04860d02b8fc6e92d7d5c7634486ed0e515c6e26b94a8ae3315b46c45717840e469ab8ac6bf05e15c4e0869662ae2304f419f570f841a5aa2b86c10b13e15c2e2828e3ea97b52f427a570990fa204ab83d5731c555c16173945306b61bdc191920d06315c0e2b28728ae030fc4319922d115221dc300541b8bde17a41f1941aadff0d1492556fda9b20bdab7dc7190dce5afab7cc63b16915bde0dc946eadeb1ffc91956f38ff25bc63c1813aaddf150c36d54a98dc252a2b72c6e12dca22d2b76d45505ed5bae90695ceadd3598417a56e780ee05b2b72c8392a755b8ea5e953aadc304f40b3478790761e1c09d49e7836a06b44f356dd8de61cda5dec71b174a5b745de56df808e0262b6ec67d2db554761d9951caaf755ec39156db91322204b6c4bad8cf62eb2b6cc5b50d12198269cc67f0cfa2dea5f2c2e706b60cf25d7cbe50d061a045d74be597ca1a1469c4bad8cfe19f45d656d78222598ab6ac0470125)))) (q (q (ReplayFast.packedGroup 6 0x11ca3e4c7c9058a2eb46e24c21841a5d025d6d7051759304e37784db0ada4b1491a4baf906a512a5d6c7c92f66152cbb0834519ba36a46ea8c5b17c208346c586ef09b615b491a88c5118e232c3eb88410ffe28d41c182f7026e142a5d5d60b306a16125cfd64d1ba91f26b8287c896e315746d04819903221ba50ed44724691f262a582c50aae1f245d697b32f2e2dc45cf968d143a2eac3718c649757221cbe188c519a6364250ecbad1a4230843778a1c973f34fc6f08d9518d2136c2ae86e323652dc66d88d812d1a1bbc6268a1d8dc65e7c8fc47c9858a155cbd9854b143a1b7c5d69797173e2ebc5b897c30e4622cc3e4921f1756310c1738cd704862d445e4820d18252eae36f8887118a334a5b8c6df2f2e22cc90f8b7117e6539c5e74b718dbe5e5c459921f0e461f245d58c731b3a0834975813d05ce0d045b8824318270b0c13d4baf975a2e7c5d786df2f2e2eb444388c5182532fe459921f110e2314377872d25d6515c2924c1399a634925d7c6df2f2e33aa5cfc6df2f2e2ebc65f8c132f862e7a609c6df2f86221c39188b31826333c46287df243e083439692eb068a04f4bd7833c997f158436f8cc3197e16c437784db23f25f5c8d69457868a04f4b284a1d858a155cbd9854b2f2e33546df86df175a221c46287f72ec20d14396923d143933ae6948a0d0aba5fca66bc56106760d041a2813d23f21af42944cd3af3e1cb25d7ccc719a6335c5d78cea8e5f158437088870e5e2314a2b5661821a219491788372cc11cbe2b088871166231490f87f30e5e52b433183452e216116086957aaef35de433f867b17cd513ea278594b08736fc9758da0b08315842b28a1ca937526cbab57278e365c9a4e5c207139560fe38e871b1b6d60f638e871b1b5960ee15a9228a96722642d894b2b07348f4c1bd45505e560d691484ad2c1560ce1ff83b6898b12942c244bf897e1312c18d5150cc160be31685d8a9b70bc431694dab05b156c9fe960aafa706e44ef4baf89b65f4a5d6cbad175d60a62ae8594ad531b7cb544f67b0523d9ac15c71b0dc2478ca3d58299f6a04dc8225827ac6e0bcab09c10d2c2560962f3804f042d0b162a582c4b03b1934ab842c58aae0b12bf7c6eb27c10b162aa82c518b65fbc61a55d18b725742bf7c6e1189e5e04459921f2fdd539605e82b529c9606e2568584b0331be439c58178dba57eab7ac1b92dea1c8ac01c4a508b55ffe90f8528afe706e4a75541fa83e481abf6c01d2ffd5e661e184b32def48ecacb56d9909220dcacb4d2b8e3a1c6c6954bb3896633da162cbb32f660b12b2dc55b068a582a5dec4b32ded0b162a58bbd2db20b125d5c4452cb50b165d582c50dc62ecc2ab9798afab53f42f35799af2e5e042aa88b30fe622d44268887118a0b9cbcc813d2faa36fcbdb8db2afab5f04ba48561295a1114b8e8d14af834bac69498171ab95b3616f96ccadb32ecc2dc85552e72155cbcc814d2db216e4b9c855528555e86906925d85fe0cea5dec54b0aaa155cbe08bb30c8e0b1437182e72f421c6cbc088b5109a2ef492e8d4f302e36fa92ed7d517852ef638d88b5109a2ef492e97ec977b5f545de8ba5088a2ee2bf6d4ad17ad497638d88b30fe622d4426925d295a36cabeacd7f0e3622cc3f9925d1ae15f062a58bab8aae5e0416286e30aaa35dc5d597a1827a600c5d9855505ce5d5cb9c9793804e00ac2744babaf2e22d44268df3295a36da162cbb3058a2eac90c814f2f415b8e08696e297570b142ab8bab0dc6373c38d87230f925e4abd9c3712ec15e4e66e8be116be0814161979304f50b166ea85571b9e152c2aa82c51ac55e6617386f72eae00acbe042c58dc636a469a84d72f3246ca15fc2c5057e02a2bc4d71d1b955b66abf83d509d14d2e058858aa4330d8490c4db58e321c6c6fa4d65910e23143974d5b894a11626abc3c3240d2ece2a58bb298671c6c4434bb38aae15545d9961b184630cc6298c4f2bee30ea69cd5fb18a930ce2aa8bb3186630dc2ab8c2718ba586c26b8c712fe646ca619c55717661554b0d8d571a72313c2aa8c332696308c60e8445116a2134b6c4c338aaa4d2c6194d578aae2ecc2aa961b2fda34e66118c4f2bee30f25d9c5571aae2ecc6de4b6f97e20b9c19e8345246a1afc5b782f097672ecc6ad86e326952dbe1028b6e9767356c37197d5176622d4b8d83b9109a374cc0c813d05ce34e26adc5552faa1b8c5d988b5109a35946bc8d1b088a356a6abc5571aae36d23dec1df0e8e1ef49724db5a85a5ecc3718db506e25e441218db70e3622cc9f387f30d76198c343807a9b6b5ecc37197971b6a1af49f34db5af661b8cbcb8865114a4854a5483b93036607435f86e91b6a16e4bc4581daf2e5afac0dc6e32f6657eac05c1ed2f9d50b62aa8d609aaf155c6ab942d0dc64d2cc0557898e0e5e24178567b8b7217aa9a5c71d2f2a04f4bc088b5109a606c2ad934b2cf5602ec059781303960862378592b03b0b9c26b871d0dc622d4b8d884d077234e409e94ad25d6467c6ce580baf020b9c38e86e3116a5c6c42683b91a7204f4a5692eb1a5150b6a168dcf1756135c38e86e3116a213469a919f2a1304f4bca545b8ab61ceaa16c2e70e3a1b8c5d588b5109a542426b945b088a467c09e8341048650b435d86e310ca2294380862d3015516eb7d8d36a4bb) (q (ReplayFast.packedGroup 6 0x4196832826704e23aa2832ce8d04d24192bcfc34b06595e66154825eaef70aa41578674aca316ecb285777a1e23aec138907aaca317a4b289773809e179abb0d2ab26eb00d49ba41ef8dae07bcc125759833a49629e8c02727a15d3e1d3802cac331b74b0c574988ba16f41d385ec825b039409657418566098ab9dc3b308ad4e7618e939d063111d62dd84748fb31f64178561b8dc6586ab97c2b704695c5e15d86b0a5f3039c9c592f927955c461a58382ae1f1bf4b82d6370db55be610282c304f15ade10292bead170c74b3fc0f90db5597605780ad06f559462dd867925ea17a2b1bc2e92c6d55ae36e956a88eb11d433a563785d600b2afdc49f099157e615c8234abef43bc8a9832920014b861a5923525c20cbaaf9cd37088a36aaa8ac6d906314fd637193f4a9b70d2c195547b821a3c62513d841144e15b450f53e7945a4f862ae8a24a58b013408f51219a2212cc6a74ddf81e203cc36d4db9821a524a6d6c2eb063135a695f834b24611d96a6892c688eb16ec23a85e70cf2152c1d384a71a7111d63b2862d0aa216ec33c84a70bca11d4abf869d29e2182c2a585550aae377c6a285570b7619e42a5845700520ecc36d844305be15542a581ff1ad20a1c16d80ad01ba49640be810105ea1f543ef921f115a1c1c6fb8dbd0f925d6c2934d69aa320a3223ac5bb0cf2129c35785510b7619e42538687015e0abc15d854b29fe13342dd867908ae0ecc2dd867929fe0a3403b85e503fe18b42218d451b5a1bdc32686db05be4b142aa8d69224211d46968d19190a590cb1b92be88eb36e417887db0faa209c8cd921f27c212cc23a83c3192235c41a59488a7c333dcb218cfc9b7332ec6658db919a944866818cdd1a6a358c65193e107860d2c386913e9ad337546888d7f1a9e35a41e184b30e1a44823ddc1e50f754f866818cdd1a6a358c65183c3069644526b4cdd51a2235fc6a784b31ad14b162aa8ddf98ee314462d8c1b186a30946dcc5612f3136b60ff8db91bbe37dc6e98dbd196637ac2b092bf0dda36b2961c6eb1a51469619297f8a1a71c04963974e9b331ba46cc4ddf99ae1c0445187d7257e327c64b8ddf196936e66dc8c749bbf15b48ce4db9981231dc60a834b11151d961478289010a1d926d6c7d50fbe466c45687290e0237da6a2c54b0b76095433a8679094e155c22b83b31a89364661284b3183535a61e1915a9a8b095417397910b864da419d435f86ba0d7a69cc55708ad34beb5b80588c7316c431c4cd78dce1bac6d04cbf8ada3112639c20d2ee531c62d8866098c71c6438d8d7a89774b4c25d4c5d97ea083463a4c598fbe59fa621d7ff1165305eaa4872a97c71bd42899254979f1bbc2b684db258a1ca25e1c55105890dd61ba814b06792ede26b8bb68f93135cb97472f86e65f3419d42c58e5e5974162872f1786364416287c90e5e2f0c6ef86eb18c62f3c2a3983d2ef25afa5e7c2c50f921cbc5e18ddf2eb237843738d691b2213542b282e70a962f3c6d64bdf8dba57ca5e1c2c52ef22f0c38d872f1b262e1e36e95f68e5f0b9c3974b6f8cc254542954b5d8e365f123a8d0d30bb11cbe2aa8b6f0ea22e1c5ef820d0d061cbcbac8dd10dce5dcc31d8b5c970f1d445b7872f2eb219ec5c386df28f62f8a5fcc14f06792f262b68b8c96df1d4462c8b6f0ea22e0c61e86eb23492dbe3a887c918b927c6961850a8ea32dbc4f8875117860b1438e965117925de4bbb4b6f93e22f0c5c38b6e979f2e349164b878cf65bea5b7c9f10ea22f0c33d871d16de2e1c36f9795027a5fbc582820b30112dbe33d8b6e970f5ddc5e74b6f8dbe51ea4f8c9f10ea22f0c5b78b8697e3135c5c6c8a31142211c8cd973b0a512e1e62186eb245a310c45188472ef64baa5b7c9f10ea22f0c5b78b7f0cf61b7c5c38b8d15fe18ecb0c4b878dd62e1a5ead7ef18892dbe5e18bd50dce2dbc58f4bd593e21d445e18be5027a604cbf78c48970f2e1c8ff4b6f8b6219ec5b74b87827a4f824f8c7510e3a2f0c36f89f1170e1a0c45a884d0e3a310c97595f9027a5e5463948c18dce23024f8c75117865d6433d86df2bf61484bf8867b0e3a1b7c60b94eb037227c2463c72d2d16231a3a8cbc30ea21b9c38c8bf10a962fe45ea867b2d7d2fe634193e68ea31d442a397591b7d2fc65f8872517861b7c2a58b810d0634e25f8c75117b3151c6284bc38aaa1cba5b7c63b2e2d1d4639797590f92152cbcb8b6f0ea219ec5e194db18ed2f0e5ed965118a92dbe36e8bc31af630e4b7c970e8e5f1f241628de30f92374c3e497110dbe5d646da854b0e5e2fe45f88bd90b625d2465f8bcc8e5f0b9c3e497110dbe5d646da97051166487c39187df110e23142a5872f1bea31c46dc8561295a04f45b7472f8dbe1f24bac8db52e225c1445987f3243e221c462854b1bee5edcba085571a5e309c6a2872f295a335cb8786fd0d0e04f4906862d0c4607ecbab57418dbe5f0cc15820d18a55c46341867b17e15c163e48d7cacbb0b146e256518dbe1a0ca3d564da5a612daa6dc6df3012221cb8d85d32cb9533606684b8a8f70834c0451a58cf62c74610863b2349515e0a7979484f7090c13d51a58e024694a6653e78dbe4f9aa23d4bb09e54fc6bff87d499ff144467f4cebaf6202fa669c3cb079233ca667c2430ccd330eb3c947a975b536cab84473a7e2) (ReplayFast.packedGroup 6 0x38d2c8fc0ab003201629c4c07300e24e2296fc80f07f122be45792df2a4563b637c85c131d9647631d820b2c8a4b1ac8dc71b323319f4443591785060ab41a0819d017d63ae31d98eab22b645412897fcb22b00b40a997e6abb7576c14659138b7600a412a82ef27f24df41a084a702a6115ac88c07300ea4df2b10c3e52c41643e12a95a3321b0a3c0698092b2170ce436d4c178696305cb88574385ca04141795369894e4da262bc54123a92e0e3408750825f03940974b1d963a315c1038b8296132c24ba18bdca507082c52f4b4da5062d32c84c6c905e1641e0a78be499d761d467556158d065852c82c25528a55c9e14b8226aceb202c40153e78cf65c9a564cac9021a2a1a513ca2727ce28da0e1c0cd03852dbe37e83208ccb2dbc22286650d8e59d25b7c67d088a2dbac81c5c10ce9640612a8259043563fe1058764b1fb5414a4395c6b1f759c422c56cb8332064cb6558f98672579cbe458f78b821a6433a58f586f204d2c79cddf005963c618c831d03425a2c09a5615841a1d42a1bd4372c2963be36d830b0c5563b634c8620b1d7082c3a858e98d32571ac73c0d703a15746ae89228a90f12b4a4358e58d325b72c71c4ad094a4ee2bd9c19f2f65638637c86990c4507062c881c0b1bf07ac9e44c738dce1a0c63958dd8ac25572905c6eb0aba482a4f8c4d50dde1cb42b289f083d315140f458db873e112440f83d0812b00f404a521ba40e135490d54c589b65312b77d6ef068139ce12a833f06761b5c07d95eb0cf12c86c6d8b211ce51e9e13880c50f4d636e0b28e729cab05940af8e54b1b3445c2fb90aeaa2b1b44a8a58d78d4e1aac256873aa1ef0ad41315081b1ae420487b82372179635ec6b823d047242a2c6bd06904764152c31d8630e7558ae37088869f93143c3874e7799a258ac6d04e5d9cba058c0af8e769cbb39740b28fc89f8b3f1471b4ef79dee38aac6ad36f1e27007c02e4f039c7a3c0c0b08f189dfb3bf40b08f129f8b3c540b08efe9def3bdc0b08f089ce739cc0af8e589643058c7e24211b1a608445b94b0f96ce2c841068b0e98cf08141038c66b1a7634c5b2862f16d1634e31a863b1bb15e6e020979a8423378c3188dea806700cc13882112b01634611a830703e9633ea4e825ab19b12943b058cb83e6183c11a58c98a42055ac63d49d241d631637f86549f0b06147c244cb815a02ec26558c3833e0552935c06b00d2395a0e1c29b24d657ba095c1833182070c09558c1826e38c2c5fc4712b064e6c404c8090ec54e7e06d939e95cf01042f3821c95432b9c4df81b9154162f606b819503ad62ee2dc98b98c8e17a2c5bc0af00b12b1606c8ac4823f00fc08f58b581ae075a66fc01b00b92a9e25183ad081921fe2fa952d0f6221fc3214a01a7ae0fe44fcc00f002a498a4dcc9f9037206d44dc49f993f206bc54e49c7938e337c50081af154d271e4e38aed035a28da4e3c1b9036a271ac59c2af262e46f2ad0d5a1293e17b2c58c67f0d2562be24c848d0b25554e24c86968ea3554c35d8750aaa7554c38058ad890e12e2c55c231042d1e1e3c384f490a315c40a3878910a162a6343888ab14f013cba740d588f60352c52c5130e1d628e44394eb0fee60b2a59c6df2965557eaaf940cb1432db4c4fc67d167d35263408d48b13b095c12782c4a51b064c03880df2519626e1cf803b0e910e360cb838c82eb05d40ab589988c64e6a995c0db034a4caac4bc48f07420fda0fdc25f04b607ec339536b83224daa9dfd583277e225ac4ac66f2629624e2dd8674b1234b04c47d4bb2895516e1a2945ab11b201c1e8588b8b824fe2c44d5492e21621e066838689bb039426e850ab10b110c33958838cde1162c40c13f25d50cb6170832cb0ff135428451e3a3c61e92c3ec11109e961ee38f82e10e9952aea558700b0f320d49035747a7f20954ba3587787ba53c2bfcc2b5293a54cabc6c61d2bf157be14d95eea797062c9e5412d826e04b2638c67b18e1579633795e4ab030314ac053bd81864ef2650c71919415e0e38c97f8ad131b8cb44412980a204a2943c051250d4ede0c293b6aad30144ab455d18dea5742096c183025948fe020923e84ef5e0c390827504ee5e32bc1c88710ca1fdc90a9783070d5cb636f972ca88b164ca229234b0eb0b4c16880beb0e71bcc39b82bb2c1561c608492c0b0df154408e586d8df21a9439c586b82224b02c34d251242f485c96058678e720ad4397833f01f6055aa01d4030e01619617094e182125382a43c2af290d618e1b58369017d60dec1b9710b0c306d42ca585f9be219f46a6585d85220a3c1688262b0b7514c1ad828107296166021805ea57302bc95c58578cea46a431547d985c20d2c3ec58558da21b4c07f4095819e0252c29c5bd07b2179a001c0c5000561462f785e90b7a0fa2c27c6d70d9e0c6ac26c61b0db5612e37e8626b09319f45c344e389be138c92c58478b7e084c2f45841acde098ac1ec0af2c6160960c992589bdf00b40a697e69b3337bc6cc56d98aca4a62b21d6d92c85604e18486daaf3f0b84bcf57ff833e05f2104c209257d5fe638f871b19615fce38f8c0a99431c7438f8ca0afaf1a1433f8c82af9b090c9bb57c5832e59740eb54ef8696600286bd0d729de4182ba7c0752e9d5f0e2c48a6f2f67069419e50d9a0ca436475b826d20e5))) (q (ReplayFast.packedGroup 6 0x38daa05c2af01ae502c16d46418c8264e2ca2c39f313151ae05e80b90e4a1c9c71f99450b151a4e1588e2d00d60aac71782b91c86014414980bd01720334246876f0ece22443c486930d2a197c39287271c7238fc2c685210a823894a35813186520522008c18f00a2002c3b492b125660044116400b801600340985953845a1deca90595183066542b3fc0f72cfd65467118185329f0c3c719594d9c722a9c71b594b885638f2ca4c65704c5651e06c80beb28b168471e594380d60a7c3b45323852e0a7471793231c5946d61d691b4a8cb0eaca32546187f251842f885f71c8638ac99495f8b1970334208882d2e194c3e9a097091c5e121c065805500da54d4c658e3f030e4c3ac65d8cb3283060c0c0993b9c4657a471258cbaa6a0154036848701961d9c40e88611c7a121c036843f23f638a4b838e373196163c93780611c6a02b405886192b4d5c1e9bf85f10c225c1ac65c487105249bc71a9479082212daa9ac293052a0a5c14d8e2d1c56632c7215341882238d4021840f00bd471611b81dd052e122402a80cd016212b42538e3f1c7201b49a08e27030e1644a9a88610bee20a4720993b0822471471a593b891212dc8e29478a6831224c9d934110261ebc112534187424d04c9fc3f90bee3902c9bc1eb1c524ca4b85c1f703e638b40ff80b101b238bc14582672e1610b42118e410bd6648411e8b0aae1700ac20248a7892a229c71f54d5a9aa38f2b84d59f1c79502e1c78e30a683625c9a093971c454d0606b85051c7a38fc21f85a326a6470e2aa85168c87006c02d4641873a64ec244991f0c82470c2e98e2f019a4bcc2fb8e2b0572190c1fb9341094e38e4b86940b31314d0606b9341017e388c0cc970a8c87174c1ce880d100a62643218e3890fb08f48e18e2e8c87204c43e993b0c82470c2538e2f0c8617cc72185f71c560ae4407991f09120154066993701ae02fc0bf81970ed20a6471952f3ae120fe28e1ce310c820abc8e146419c7a474471a839d3276390c0d585f328c238bc409933910fa648432086ff25e638c2c9ec0cd097964ee20899399c7a474471a59378be201b471c806b1c5a06acadb8e42b163388cb96c3051c615c26b848642aaef0bfc718545d87420e7c71b8e350846018a931c0530ede498c411801508954e9e0359576a52708ec11b8e411c524db49498e3aa6db06ac995ce4123f638f2927c0c9030e21ea453c48f091238e471d8075265522364468e2d25361ec444886930cae197c71c854123e9223625481a528da0cdc06b8e270306388c29a815a90f717d411d829710f601ac034800d1c5a38949b68227066e0acc13287b104be224432b869290f70a5c02992630eda4aa40ed81e510aa0994716869328ba483c32b83332ead15a634984610cae11622b3c3011c610b368ee8e3883570a6c066848900aa1054c9b81ab2bde08ec11e8e311c5638a499a82ff1c4e38cc0c282cd28c20e6c00783a10ede46fc3a18e391122164423093a71c7e195c6ad42cdb26e06acaf7823d1c5238c499a8e27047638ac17f8e33030a033414d82cd04ca122402a8813101e21543b493a700d6195c9068e2c835706ac11d823d1c6238ac714933505fe389c1bf8e32835764dc2f984150536033424480551bf237ec16581ab07f2204c407887d10aa20b43218645274e1a54c5884bd2e5a22cc46287f327d61da41a78569249d06ae14d80cd326e0b2c2f984150912015400781ab07f6204c407887d10aa20b43b486450d2a62c425e834f0ad2229a0d5c00f05360334c9b82cb0be6105424480551bf206ac416888d0ed212f434a98b10ace1bbc1a791f883570e7471a8015001e0a6c0669937059609942f98415091201546fc8dfb256621ec11386431c5617343418043267a38a41338e2d241a195c9d3889110361dbc41484bd0356159ca7559378be6105414d80cd09121f3c3e587d3101e206c418946107f64e9c34a94cd097a0e6c1d085650cae118471c8d5b1c7d52de99c8e28865b1f94196460b8c1652dac9ad80128aa5eaa809c71b32693be62c89012976b1a0c3408bb496432c8477c4cc999920d2c6464a1b94a2286a4edc9db326e29a40868a60b26f04240858b7c93b7276c4d8811113a964d638e871f19393d5ea3c8f569ecb64d47b2846b1c7564d623884631c71417ec9a905f0532418ac9ac295053e41aa951c0c9254564ce1ce9460b26312acbc6861d00561032c97c01f080d4a1e0729286b15b118cb86865f10562074224404d809a0482b86c4633159527e255840ca8234b4c25c4b2da942527c1474a89a51655a4009c01307ed295e0cf853502b12946b24970d151126be4e689ae93a3135ca088526939b27340dc81af14a1273659681ad14ad26be4e889cd036a26ba0aac0fb02a92c4e5898b01165d64b6342827cab1b06e4ac68594b25711849df5167882e459ac66c0d900c114ce23e853331992d7633e8b5ca4a306d492859298e3e1c6c4a15927835a22d43cd81669e073994781561d82125872c92c325063560c6222867d3062149aa1dd44b0dc250eac91c6f50e1d60de13682691e45535e911852ca70f1b4c36b86209f874e1c33b4fbd85c260da738cf0d1ce2058c7e14ef5a9ae3bd2735ce6b1f7a058c78354ed891e53b2736c1631cd93f1696692be9cbf397c7e255bb8da656eac90ce290ba6) (q (ReplayFast.packedGroup 6 0x9c36d85c10b72187c716834303ca0ca43df8249049a099432f8e39097e02a49d3878d0292086c2908e2923b6081c71f873f0e4e32aa25fc02900420044242848d092e116471d8e37097e4dba3dfc0690146038c3df92a50f1a1d9c0a484970926148471b91f51c71187e19e8262862b185c30f86da8257112c1939948814f036c71d40a3862a390c8f48e370256028c05380e30042004417593630be2183c34c869b0626390407c84e71c46163471f936b27861dfc71c88150cde656471684151ab638ea9b1c0a305264c8e0138234862b0a9c18a8e32a3d3028ca0580a300520a9ca6a8e42862b55dc051412b814604accad8e428257038c09584a1095612b42538e3b1c6e38fc71c9341062a388c282936b23d2625a18ac0a301ea03e418a830f1c665fe4c9b485785d603d4187833c8257028c14980270256098c716829f281504ae0108293014600a400d80272fba04ac1c6c23506271854c26412b8052008400d97dd064e028c14980e3004e004407c84e701fa388c22f8e251c7204ac2f8861d1c6e0cf445793631c7d04ae35883712a665cc2051c2930042004471582971c5e651c71593231c760a7471682971c5e0a8c71982a51c86026c14980e3004e00442568e3f0146215c1c6837b04c60bac713837d071219b42c8968b062604ac7114857854a390c2538e39095638dc1d084ad1c7e4c8c71d829d1c5a0a5c71782a31c66029c0718327066e389429195230f161e4440788232b4e38d49d29341327d028e1528e43094e38e42568e3f264638ec14e8e2d054638cc05380a30526038c01387250d3e098c19383371c4a148ca91879110ae15cc2c892f2a6470a94721801109424c8a6adcd5b053a38aa399c7330cda1b6ac9dc191031a64ea981c1872605109e213936eae9b0ba4ba6975eb2a70a9428285ff32a5650615780bf05b612b4a825937853e38b2c58c48d054e1da245fc0110269190671b88bf0be6190472048bf9c6e0e74244840f07f2203c41688beb13338d471b839d0912015403a840f032a004425298991c860c1c71380d9328e4c7498f82ad1c5638b471985ff030a4b7cca15899894a0044c09c2af328d5c1e17580f93025547e2558011055e647cca34805852e03240ee82270f521ebc40297071c7e122ca8f989580da0b32b83c4ab26fe4774aee84050c1a38e471a839b3132390218fc5f10bee390421f831eab1310f40708060a57b0abc95e5333aad20fda993c0db00c1473e9bd801f264e39048e7801f266638bc1d68e3900da38ec2438e3d060e389c06499412e0e47ec7145327a6f60eb41d28e35264e120c7b28e3b082e33ca993d37b01b63c4a43fc01105260a6c3f5d9471c5d132e11c823b1c52471c717443988564772008c0111c6e657471e419581964bca008c0112b1105fe2089384802310e471d84890022388c0cd8e2500d205fc3f58e2b00a6065471380cb034238cc1518769101e15d471e4011887238ec24487eb1c56014c0bf8e3d0996389c06580110a0a38fc0d2819f1c66389415180690ed2203cac48575881e10fc21a8e41264e38d2008c4391c76132c71380cb09121fac715805302fe02b40088e33033a3894034887f0aea1da440783fb2837103c030457590fe10e471d84cb1c4e004471981a51c7e164424480cb1c7a1fac715817f01760a9414e82971c8638b471798cd081e10d41fd8e351022203c429882d0aea12dc39298951ec921fe71e87eb1c5602b443f4011887238ec2658e270912032c71e87eb1c5602b4151801110ff17dca9c8e4089971fac43f44399c7a10e4717843b319910e621c843b1c7910e63f58e2b0872390411d80ad00ba007c00d876b087239048db99210166132ca0d8b64ab1302b403044399c7a10e405d80ad2b115e36a4e8262a6530324979c3071c4d1faeb9680ad32c24ca472198b1015a39043f58e370be64bca3f5d3291c46014405c9937046a15c437e86171c5e38c4721829b060e389c06498b102fe0bfc17d8e330db60dfc45e87cb0fd64f541ab8e390e4a1c9c71f853d0b06153c8dd5329b16202b405c9329046a5e342f8860f1c6e4bce720805900c20104021840f1c6a648471e939f073a38ec24492f2a65302b4994595d817602b4215959b00b962c6c58995d015a657ccb0c64100c1657e11881251c8215c4717823d269a38a2caec0ad01724ca411a595b854e502a212c42523b9656628283fab2af003c71683fd0be25282caac28105b151860f98e2d0056008c1508e4328c2475c71f85051c6e535630e949ea8c30a5406c8e2ea81755dc7194d5b852a0a847178e4301c2128498e457181b20aac11a80590dfa388c1838e2732a2390400f802f0082010cc908e3105fe38cca058e351c8238ec20b83071c4e032c02880d900c238f42158e3709120e74a30880d1022203c402885332860f4471684611eca54dc6ad845d1c7e14842c885050ae10e7e243839f089121f615c84ab0d55190621f8e3c860f19041838e3729aa390499a8e2910fa64e671d940ba73e38f2183c87f29aa390406b86411c624cd40308e29085608f4717838f060e1c3c19251b988523c4c8dc487f9c56535472080d72816390cc9c8e2f2672018402c8e29081e010c11c992110fd502e715940b1c5e64e6a6a8e410476190671e94d51c82035c9cf8061266a38ec2158e290c82) (ReplayFast.packedGroup 6 0x441578309328e079c721809d1c46062403485671c6e01440518485094e12b4250876f1c7238fc71d8815074214149a083f6828b38bc0a485671c6e03dc71988a71c5e03dc719932903ce390c04e8e23031201a42b38e370146038c958850526f238fa07bc1492652079c72180a71c560274711818900d2159c71b805101460084013801104921d9c3b688b70d2605143c4881d0fe2141471683271c7e38f407b8263017e195c3378e390742112c290933b0b0a1c942d1835706fe389a124c5671c6e008400884be82934ca40f38e43014e38ac04e8e230312159c71b80a301c600a400880bd05760ad47198e2d065209243498149092a123c2908e3f1c72117c350858c83cf079c71793290a0d079e0f380bd0ace38dc0538e2b013a388c0c480e300220aa41568e2d1c66079419499531162141c71f8e3d0f5206543c48e3b2b260522283c5671c6e125c04e8e230312028c03480510ede20543b687af014e38ac2ff822b045a4a4c00a81dd1c5e0fe4714840f238d079e2b38e37092e029c71585ff013a04f4711818900d2014405180e3004200446fc8dfb05d603fc269877b0eda1dbc958822b0f5e20542828507252608b471f8e2f002a07740f3932d07f21ecc71d841504811dee2b38e37013a388c0718021002203040ca80bf1c76127c24d8e3f278638e2053c027014e1dec99492711c5d1dee3bd878f05620adc1558e2d1c661a4c717478f814e4c8a3bdc5671c6e00840088485092e12247218e3b05721a5e06d80be814f55dc05346138e6a4cea053c0a71c82184c0ca93291c7656247174613814e390471e86132b3e38ba309c09d1c4617c471980a71c82183c72180510ace38dc24b8189014601a43b687f10c26215401386931c5a0514193825b2c1a099432b86970ace38dc24b809d1c460624034805101460d2c3e841458ace38dc04e8e2300d2062407180a3256238f42828e3f00a21db43f887670f124edc1a981451c4e0df40ae93508d27159c71b809d1c4601a40c480e301464ac471e85051c7e01443b687f10ece1e249c5832926be05749db837d26a2389a309c18905621a4c7168e3b28d64f2a053ce33027a159c71b809d0042004431686130572029c25fc485091212fa053c09d0ace04f4316861305720c2430a85f11c4606240348e3700a2028c071802900360084008876d0ede02a43f8881523ce4dac71f84ad017e029c20a83f9074238e43bd87250b1a139cb87477ba7960d6471683270cde5832309d855270e188436a80fe862b03ec07e83148c1702c42024573b296036c8e78e3b091638fa2b3c09d1c46014405180290ace121425484a3093a38fc71c8e3b032201b40ca876f106238f42b98409081e107cb868e348ae7159c058801b080601722b3c02932961012213c18325e509363bd951a84931e3c3f887c10f164acc0f28249044a0b0c9af409d813a06ce00d98b6826346d471c409d813a04ae2b38e3281ef12140718027095612b42538e371c7e38e42919523074204aa04ed72d1c56014c07a8e2500d203dc05180e3004e0d140c5809d061215cc3c68131090a12ac25684a70ede38dc71f8e391046148ca9183a1065206cc22541318ae61e3404e830901ea38940c583452e5a38ac03480f901ee028c0108027002204c42f886130c1638dc72087bb049a38b430f84270cae19bc71f8e39092a148c931424d8316028c071802903ca0ca49d3929b0292123c3d485211c724a9422f865704991eee008823b0fd5109e30f866d0d321b6c9b2888e826315cc3c6809d061203d4712818b068a5cb471580f901ee038c0148027084e1efc3dd8e391042187c8ed8e2d0a4204c23ddc029013a1efca4f8e37061203d471280690146062cb968e2b00a603dc07c84270ede208c2b987ef068a009c1d087bb0c3e1ac4716872527951eee02980110cae112c290888f0db619b43dd488f8e6216323dfc09d061203d471280690146062cb968e2b00a600a407b80f9084e1dbc41185730f1a0d1407180271c7e223c71c85232a460ca4716861f0cae112c1d087be911f3894410885388be152422c482180a6195c33787bb8f7638b2213c4271c7e12543dfd49f1c6d109ea4f8e37084e123c71c4573813a0c2407a8e2503165cb4715805300d203e407b80a3015215cc24484871c6e38e43098aa68ae7027407a8e25031601a4051972d1c56014c18480a90042004424284bf814e02fa213c6ab0d5e19ac39886da8613008400880c1032a02fc2508e3a813b03d4712818b068a5cb471580f70146038c01080270022390c18480c1032a02fc71d849d093e126c71b8e3f1c7217fc3938523013a223c4109553117206ce32b861f1c5902760ca8e3b093e38fc24d8e390a4602743c68853028e15cc0ae858f036647ac71343099c8612fc07a8e2500d2028c0c5972d1c56014c3df876f10461db442a87af00520c2471f8d5b0bfe17d471b8e41154e10242138e39084238ec29195a71c69356e39383452e5a38ac07b80f50146009caa986570c3e546c71643098f7e00a49c08e371c625cb471585ff00a603d471280690146062c3b687af068a03e407b801b004e0c24a8d822d04561b6c71681dd252654cc7148e2f0b766404a4047bf892e124cca644bf8dfa17c472180f51c4a062c1a2972d1c56014c03480f901ee028c07180290036))))) (q (q (q (ReplayFast.packedGroup 6 0x55dc719818506fe0c7c71d848d1c76243448581c28263647c43f83071c4e502c24c8727117a1a5440d87ca814b647c43f83071c4e029471f8187028a38cc0988e2f26520b3445e4131814a38fc0a28e330e4e0c1c71381870932647c43f801101b24c7c716929b274e1ec40ca88911c76554c32f8130828b12640518e41323e0c1c7138011249e38bc1569946814b647c43f83071c4e05140528185030238cc4468e24828b028c720991f10fe0c1c71381451c5e4ca416688bd1c6621ec2468e3b063f10a48e742cd80a6647c00587cf0f964acc9ea82272a5a38e40ed8e29075a01040164145b23e21fc00880d9263e651c71682ad1c664a6c3d687ef0f52207406c800b00220c7c0a288c3059a0d620a2c37d25361ea495281e50696051218fc00b00221eac1a982cd9c4a0c9c92c85210a8238e4249945d117504ae1838e27117a04aa115c297091210542fb993d105a203c9599382814708ac72180a31c6e10b4158d5290493007c02f40a38456390cb848e2f2a6a0e3471d8195060e389c0518e23030601442448e3d087e0ac4c60985923f638d47148411059a1da4407824906120c7c71542cd80d6240c71682371c56183ca5042b18456390c1c68e3b060e389c9878e39094e028c711800b00220b342828e3f056201a471295eb0a8215442c242b1860e389c0518e23071a38ec0ca97091c5e54d471e843f0912060c0288769101e0ac44e7824923f638ac11b8e2885630e3471d8e3d087e0ac2166c3071c4e028c711838d1c760654b848e2f2a6a38f421f848903060b341588a88859b5c2471795350146388c1c68e3b09120c1c7138183032a38f421f800f26660ac620898591c6908aeb848e2f059a38f471b838d1c760ac4715929304550b362169895085a109c1c68e3b032a12340518e2300a25c247179535060e389c0c1842d0b221d3c166838d1c766164a3c444b885a1844a2f840a884f473c71f438d887a4c9a1abc4a730250c461838e27001616449808e3e861312242089324856310fc1838e27261e38e4244959f00c249bc02f82491c5e02bc0588e35003a007c409880f0536104411a8855105a53342f88568845738dc0d58e41045638ac9b685ff1c5254b495987cf2bde0df496b8e30845706ac720843f04561f3c407824989120184937805f015e38d400e8411073a08d42f883f884570c1c71388bd281506ce1838e27091212b471f93410b2264f20a4ce37016238ac0a48e29238a390c0d599611c81052614b8195090a02c49b68e43095a38fc9a0993b140217dc72093a11c7903de71793290956128c7218e39046a07ac0f98e291c5a08f4a3a40a78b7617b2051c00b117d027607092bc801700a42b38e37014e389407d80fd0016121424b8495091e12247218e3f1c7238ec2a0845f08ae19ac36d873114de130c993400b829238ac0058e3f0ace38dc0088e3d013a065499480f71c7638bc05e85a1055e0aa42c28e431c5a17fca8d8fcb0621027604e8e23084e028a0a2d2e504ca0b5a051c09d1c4638f402880a3036608ac72181450ed2203c0a48e2b0ace38dc00d8248845706cc0a48e2b0ace38dc04e8e2300a2028c2ff82b10ed208ac9599293045a38bc0ee94b68563159c71b81491c5617fc343800b1c7e029c712802900420044035806d134638b471c84a50a82117c05f933b0ce259ca0a4c00b1c7e05241588e2d0572390c03580a3055638bc994809d1c46014415b8e33031e1dbc41183110eda1fc405e80110612389c1bf818f0b1a1c941ab4311814e38942b38e370a42150445c8e38861305241588e2d00d6028c1558e2f265202747118051056e38cc0c7876f10460ae472180bd001638fc0538e250ace38dc71e85a3049a475471c8521117105260a483110612390a188c0a71c4a03f407d802707190c260538e2501fa159c71b809d0052006c0108027046a5c3c3048e410ae206ac717424d894a315a0a4c00b1c7e00840088e3b093e1a5a07bc021002203040ca80bf093e38ea005c00b1c5603dc15b809d1c4606442b38e370a0a029c71280fd01f6028c0718149256201ac0368e2d1c720cdcb06867106221b6a0a4c027029103de0058e2b004e03dc9948e2f055605263bd85f1046903de71980f70ace38dc071809d1c464dac3bc800b1c56064428280a71c4a03ec02880a32562650c71682b1028a390c18d86fb0e4e25ea07bc5671c6e038c04e8e2326d61dfc40a8779001638ac0c8850500a2028c07b92b13286655a07bc0a71c4a03f49948e2f055663442f8877a801703dc71785671c6e052472185ff049a027471181910a0a028c071877b00164ac2126c5671c6e027471180e3055238b4126936a829303dc717809d1c4606442b38e370a0a028c07182af06124ac40a2c0a71c4a00a4013806b00da38b40a28e3881ef027471181910ace38dc02880a300364ca41838e2701ee390c0a4876f102a38f4124c57500bd0526013806b00da38b471c814903cf19bc87b40f7a652027471181910ace38dc28280a30bfe4a4c07b4149814e38942b38e37013a388c0718327066e38cc9b587ed27750516253866f04c6054c22f40f7a7ae27e41fe40a781ee38cc0f38e2f0292159c71b88a700d2029c715809d1c4606240f38e2f265205142f895731c52028c115823b265503de0f380f71c5d079e0f38e430042) (ReplayFast.packedGroup 6 0x1b745138a2d265e28923d6c54d0a8e154c3d5867d3092587462447ab9a6234dc6948a0d0f5306bca4c47918ac2513a3c7c561292a14a223fc679051e129c23f478d8056096c13082b514b11906105864105ed125ec99849725391dee19b80048437009c00d821a8edb010402f474f8e3e5d523a5c255051d0ed61da845c8e630b843e646978cf652ca34ac6e323211a4e5f2945306b603d4a5083208cbf0f2c3d246458d82469a320d4d90bb515d62ba97508c371ae49674611a41a2dba2baca131b5115ce014801f023115c6085810d14fd15a62b4810b021a2a122b4cac7021230d22b3c567157e042461645678216043453e450780ea1294a424227844e3ae474782671d59132e57d810918e9130e69686811b5d12fe6d497fb1b7d127e6e585611bd912160cf84c488e70b9ca3444278da21b6418d43fbabf219d21d8c6f706b357a418d43578cfa111423994c486a71b3ca0e431f89b62f22188c4d5079613ba183c2550cf10b3e2288678859b1c74370920085971b5c367831882eb03bc0ba424d9f06058472540078916031c2338523028e1e443c688230ebe111c003807c844f089c86d826d20ed089e138826920cd06ce0659390832b15248fa41498d4e1abc2538678826314147b7412b889a4ee2052c5a30499028e0f5946480bb16848e440118a6a055a007c1f50469002e09585f10016003c1138e2e801f64e4005812b0be2029471b805d1c86028c720991f0022122420a8131057202fc25381b31c7220b41d092de801704ac2f880a51c6e017472180a31c82647c00580d901b638bc71d8489082a0524715861b001e08f47148e31008207ac17d802d062651941cd83b31c6a0fe471c880f3195003e0a48e2b0146390406c8e2f01b638ec0528e37082a12241838e27001e388c188993d105e1d2c45e994e801f052471580a31c82036471780db1c76029471b84150912030409585f100aa0c1c713800b03060654c9e882d105e20a4407874b07f20c241fd88bd001e0e8471a8e3310c238e402194612e9d0656095805d1c86036c71d80d91c5e030405885f1014a38dc0518e41060e389c0088dfb0b1e164471f819505324c647194195830610542448055032a202c430800f07f106560c1841509121f2c4148879059e0b2c25c864503721a145c3956907f505260528e370146390406d8e3b082a122406c8e2f018202c4057812b0be2647c1838e270f760a5c0ca822a8257029471b80a31c82647c1838e27025638ac2fb8149015e02c406080d901b61eec7178e3b04560a5c2448415032b0c4473c8a008293029471b80a31c8204ac71585f700ba390cc8f83071c4e004409881951c5d04c671580a500ba390c0518e41323e004411d8131017e12840a48e3a8263028c720823b014a38dc2fb805d1c860c1c71382b5057638b471981312535089e0528e3700ba390c0518e41323e0c1c7138011032b027415783571c7602fc71c81950912105425683a11c7e0fe42c8880f105a12dca3c81c380860162095c05d1c860c1c71382b9294257e493399511c5a0074714805900d6029471b80550146390406080d901b638bc71d829504ce08f424492a8814b029402e8e430956652c20540a58146390402e8e432a3e38bc05280db1c764ca4c8f800b0be218747158297047604ac3e787d3256620c411381db03ba38a4020802d074a0eb471a8e39028b105cb86412b828a38b402e8e432a3e38bc0518e410c3a38ac11d82970be2029406d8e3b26520c1c713812b0596388c132994b035638a44028e3c8357010497a414580ba390ca8f8e2f0146390430e8e2b04760a5c2f880a526520c1c713929b25661f3c0958e23030615cc9d340a580ba390ca8f8e2f0956028c720991f060e389c00880bf05260ae415a82bb1c5638b4719823b03ca02942f8822702634acc3e788bc814b0c1c713805d1c860aec7198185056a38b4035951f1c5e028c72082b91c5608ec0298293265204c471d88bd0f9621842438e39075a527a02ec0a31c82647c00580a50be217d42f98e2b1c6e528471681311c76065424681451c5201040f59267005a02bc1cd83a5075a017471a8e39081e62b20a2c0a31c8202942f98e370bea38ac2f88145015e5c2c11a41458146390405285f10be638dc2fa8e2b3296017602e945f325d04c606d91b8814b0294c9c40f785526552052c0a51c6e028c72081ab1c5e633471e80a51c6e028c72081ab1c5e10540ca83071c4e10d471a83090c82203c71f882d31325c3471c40a58146390405280b1093a128c71d8e3901ee38bc0988403238e018c71a848328f259ecc90841719e104c605280a31c82127471d80f71c5e04c41838e27095238fc2c88dcb0b5610ac265945f1c5504c65b484a31c72127471d80b10146390420191c700c6648424194792cf62cea07bc0a5094638e403683071c4e12a471f8187093a38ec2c88195090a02c414d80f716d2242c201874f00c651e207bc2bd016202f40518e41047608f47158e2901ee100c3b540a581463904c8f800b014a04c4717823b047a38ac714804103d600b41d283b115cd04c605280a31c82647c43f83071c4e004406c931f328e4c7471682ad1c5601ac0f28e3300a6132c0c284291c7608b40ca92b331610296c8f8011014a38ac0988e2f01b24c72098c0a51c560c1c71381311c7e)) (q (ReplayFast.packedGroup 6 0x49aea10960ea4c71a0c3408bb0a4a3082caa886312ec9493e0ff92bea4471bec2bc873aa42f0ddcc3647a98f5218aa900c6310bb547deadc83db0ca547d63ee92c0a3d31bb42b09234a3b71f5c74751b9821246e28eac1df10e9300e38e871f1805473e36f93e6a393067c0ac51c5a44650628dcd21724a146d60d78109244a4b028d3d4a72581452eac09291253d436e36e956ca12f0f6c9c65067870e4bc43fb86bf2a8d40e639d885f203f156cc304fcb8d9218027d2c6e90c6a1c027a4c6492ac92a0e1a58a829d7335dc33e8d189d1f216c3fb81b9247a516c2ca4e79894e115a565c2bb06f52a0e1c18a83258d294633e8c249437294450d8acb021230e2721ccaf0cfa321271bc029003e0482564cc850d0232a250cc13f022238da34ec69d27712846c2397d493df04fc9f892c08007058c00149e58ace284408889e491730444bb388b8938b2714564810b021230da4e2ca19138a04444f74e41821238ea71fc71f259d132e2658a469c7b1b5c15b4e3b835a3ef271cc6d705d65f5255dcabb2dae3472664ccc91ad922f645e940c9c6f485c45c4e35992238ce54a8111181110862f684210bd1336e51d867b14852ba679f901f026e3e92519c26305150a8e151829f214d27064e08cdb15d206b45194e31946a27fc0da89c29c5f374cb048afa9c5b057cb884e2ba9760bd2714caef18ca35acb6b8de29c4f1b4c36c978c9c4b1b5c369862306161ce2711c6eb19f11f1e37687c6824f1554093469385d61a4a115c23b045537ee37797029bf318ecc7f4cb1817232c2001c18b000537d62479556873f118c1cf48b181c222c20bfc48902fd37a62c7857490fb187443e4c578b82638206ac49b01a90f1e37f8c5682df05bc1e34de180ce49aa0adc19b02b537061b998668d9b1b8436646b78e3a1ada094c411025136ee02591f69b571294be14d9985d65a2a6adc6e3301134c6340982a9a531b749fb4d0d8dc25b12682c6eb2e0133fe06493b699f7062c97c4cd38d065752658c36929c932962a2972a98af1b9c6cc4c5385d25d7a5e4c5432d452d8e33986790956577a5acc21925fe0872551c0d12799150636e86e318a512162a0848482ef0674a364011833e03bc0bb80108eb703143ad4a9b882664ca4fec6cf0dae0eea4e0c9c1035e06e455149c1938227f2544c3cb286d29f6b1792528a0322d4b8d884d0a02149a525c565288929060858f18944b4b248cc4a058ac2511226ec4d50dd648b4ba288a3114222ac41a883d10be512c903850b09ba164c01c8183026e044c065877326b5280632594f493f3412c3869022939f0664936486bab8a21ac9194995837216520fec23103f9243637d979505ce0dc4b33490b827e310a481c10b295522fe0d69199117b2a0cb8848bb8c8e45d245cc11102cd22de6f586891be122c625084ce8f4f08dc3d347c78b6a1a24301427f80f21f1c13f48a7840a081c63248918d324ee2447c6fb063263d418e488d8dbe1b8467a487f8b821714131487b8cf219cc43cc2b50d5d21d603592b683af03740eb4855adfa513215bc31b063a0adc007482f8a1e1c5a410c6e1281d0e4e1c9873a90370d841c997c69033082c4094817891212e2404c035079e202403e48138dc62264391886d0fbe64242ec48058b5a1aeca7186748fdf1b8cc2247eda9a250323f5c8cb24691f4e3719660892f015424b47cb86961cb23e0cf2d20163a3c7cb90972136119c9df47bf99a633dc1e28d188f77152c2a895b48f6704240868a9a8f631be42bd86a30e6d1ebe1ed85ee8f5b18bc37487cc87270e4c1c894870e711eae03b826921ad1ea61d784048cc311c4235914a8baf122493f4597850206aa2b7c0d72a0515ae37c873a8a1b126c22b450188c611a494c44b5892251ca20ec06d29d9106e43286c10bad106612a99131a8a5ab21e3c0ef0326055a1abc0450125049e3d581271b461eb42a981271a5219f457e85472f2e15342888a251b1e33ec0d784b3078e3122093c7ab15fa14042a985470a9a160c0938d311aa234dc2ae8d37141a06bc61481091e36074c1918f48824f15342a387ad0f562bf40938357088a10646eb87a9149510662888d050f5228121abccff1b81049e3d6867d15fa151cbcb84f70aa615342078357083a14740938dab035e12cc62a83c78dc651ba093c40f088a136c2cb855d0ade15ac6e683f1024e14b409e813f194a1bdc1738be52e72271c0e983b520720eee1d78408824f1bc41f885b5132e265433e88491096205c4208875110214343308667024e0a845b186370832106c30283bb078e12d4ac2459789b6531442488471082216c9248dcd096606bc2cb441d945a289c52084db298a5df492443578f5a1eac57e84ff0a8e153420e8a3709661ebcabf8a2d144e28f41e283568f5f12ccbe88dc0883b103c28e957f1baa12cc0d787af1b6216c41e28b590c7a107440c87a48f5f11142ae963b23191eb63d58afd09fe154c2a3854d1ba2352c6dd8df50a22343452285831b3a12cc0d7855d09b6165c42d885d108e21049759249027a04fc6f48cb12afe2f946f081d3078a40d23d5cdf315fa154c3d587ad258648b42a685470aa657cc3d68a0d035e34c445188ab0f2a217c92985230aa6059c0848c288f5b151c2228a2d088a19f42a3961d18a91eae2a3979715fa1eb42a685530f56) (q (ReplayFast.packedGroup 6 0x41462a38ff0a08b1a64c4550418cbe59e4188437386e61a8439c4ff18e3a33f27dbc6992a213ed608691db05e53eae92185989f4f1c748d84fa1866e05627cec0dd2c2d3e3eb3f8134879f0e741e74f8b821a537a7c4c67d29953e1e38e87029f07144c9224f81868a47a27bfc48907ed3d9e29084569ec710cc2f64f5f8e3a21927adc5af0c812a263408a889dff1d549034ef58d0216bc8f14eef8b821a64b394eed84b20d02772c4df232d3a1e9d680f5033627a219cc6db0672633a40dc3612fc6206a735c6730cf20ad4c674e658566389a730cc7f09663212729d4a12b9d3946834870d20e5392e8ee94249c930f6c2f34d0d9a1a0bcc36286cb2ca5391632685110e1d38ae38786cf0bd52c765848b1c9897312c77a4aed95da058c0b08f1695db002c0af8e7c95b32b64567856d15d9312e735816502be394a61ed7f1187a312a133c2671d0d33feab283ea8c170e94211860a9793104c8b34ae7a2be45c42089182915f61f40888e2a800f001c3b6489788e200d4208839d061259d41e84857a5ae0c2230bd2ab2745175e033806d1cc1163629e84a52e75117e5fb82c319dd11661618bf480ff121c23384b725a601fa225c06b00ce01b4752431581964c0a186c6db049b139c272802c8317010410e85b915cd028e20083150059001e0208059015e499c00381eb0146183c30a8ae68147062c22580a28317010402c80af24ce07ac972821c8147010402c80af24ce001c0f5861715cd001e02081eb323e016405792670dfa3fc4051889708be010402c80af24ce1bf421b991f03d63fc421180a301c60eac93c93351f6e0c340c5933f0636178cad7932f25e64bc43098f8b1f063e9c7258fab049a0604003418b886e647c0208059015e499c1868fb708be1bf40f58ff108464ce405180e3018202c40569279266a10d417f845903164c9418980fd09ce16342c298ed2a66153c1ca8fb10bae39147768f8f1efe3e2402a848902c649fa2ebc5d706fe27fc6748cc519aa11147b345d79c924c8c7d08f811dde3e740b285d688b310dc22c418b85fe038c992831301fa062c7818f871ca23ed40038fb888bf010402c80af24ce07ac42b8437008201640579267084607acc8f8ff10dfa22bc09280a3266a188436d80fd09ce117c18d84350082016430992791e0610d493c817d236e16ac575843524f205f456a8ae10aba44d222fc435086e010402c80af03d6647c7f892670dfa108c051845f115e188436d80fd09ce46dc99c804100b202bc93382ff266a49e473a817d03d62f24a99910697931a6499d85ab2fbe2baa457c04100b202bc93386fd323e07ac05188979bbe215e2dc821c88bf01040f5991f1fe2016405792670dfa028c22f8ddf0b72637a22fc04103d610dc211991f00b202bc05892670dfa3fc41a283ab265a117c05180e3086a063c2f8927926724cd48db840f1f6e215c5e486d501fa139c310817d2a661a6499d88971cbe22bc4e18137207922be0058eff1eb6001c7af4897831e225c19391a904ca22bc00580671ec522be73288af1db64f0c77248afa7823f4482280072099225e0be812500a2225c0338f631cca22bc67f8ad50a0a41327b1c18f00a258048df8f3c97930144c8f970f0626518c43f933d064e099444b806717924f0467f8f3c9793063c028806720a2406c82282a708ce4ac244bc00b1cfe225c3be8eb70fe24eea22fd537241a187c5e4978d322a117a42bc4370082016405792671f6e4cb437e81eb323e3fc41d580a324f24cd421a8423091a12248b292f110ae410476b992b1ec54596243848922c9441e14692ba9fe30bac9944ab98e7216323e8c37f0fa122be7d18ff1220a441c457910e95672ae45c38ab2a6572bdc33e8ab6a64b07acad7821ca647014402a8fa09f6f4c8cc8f8435236e010499a933900b249e40609325061a3edc995818b208e225c09b8e630ef21e840de914d06fe4422995c435236e0bfc897430d80821bf40f5830d014603e49955325a36e3db2991c423008207ac02c80af24ce4c8c30a932f04394c8ead7932488b34bc41d381eb00824c8ca508235017a08741ed989308b14bc61d3804103d65d3c03a963725e20f6c99244bd891a12f2997c3d500e253f407e970ea65b4ce495d804100b2033c146532ba8c60872994d4fd04394c8e991932580824cfa991d5af084653c284bc64d212d1a762dd869d10f50136ad9804d0bd94c8618384a727f14c7e023821ca63b291c2658cb319da31d471d8df6996f1c6438f8cb6a63337146c985651bc94c3e34093f49f8f37dc63b96d71afd3e3665d8aaf036a340a7c2c5c904a619d20c5c18b0312060c0c78fc683173e140c0818b1f193e167c28f7ea61b095414652ff8dc60444abd52f9973e373a979c02d046a139ca3152f1894e57e43b084e706254b9632495aea5bf129cc41485780ea528437e96372a6e583422e885702a603fe27380fe828b03340a252d7a78e4e8a956c0732bc1480603492ac8973103c25c4c5f8b5e082c9004c3d98be15b461e52cdae323722964c36106754b0e9808320a57b00fcc7952b78ad2270c08889eca5631234b1f52a5b06e002a94fd63726194a6694c817ca53b518c11a529b85ae43ca94cc54b02b5038607084ce916f22dc6fb4ea380d6019c75152939bea4c84c4b5291a59a0902936c2553125) (ReplayFast.packedGroup 6 0x34be5288c6e915f404c4578c6f14a234ba694c6eb185522be6ad9193115e3ae25a7d2272fd245c42e882b70c6618b4adc87af068a0d9ca10941d1ab634a43ff8381047a2db438d971f170e2d3a8b8c5d1244e18cc31682b70bde0f7cadc86fb316e4142697d1711869037e28c858501be02b469754478b7254f41d297a4a55f068c1904a31a55e34a24d7c9af0c6a28c2a1bc6fb20a21ce415c8320a8432cc431a8ce6a83b503c31a98a0a81f379c33e8d42899b0f64266540b87c2179a9fbccc50d0a2e829fac6851a694f2e17397b6a02f290c33f89e2995b3094637844518a10ade15b854d27951ab6aaf8c44856f0adc35686351b9618cc2e893cb07ba1bfc31685ef03fe32b480b832517ca151c09e8d972fde36ca80bc007008237b46e59339266a01646cb80db2696159480b823b21750ade15b93cb8d5a4eee9e593f4856f1ab42e8862d0c660f749c6855316da627c2a39797078e5d52076c6cf0dae1b5415b80ed026a02e40d093baa7eb2c7c3aac9d3168a1d545a953f18c5a17ba9f3c0af27990aae11a82ab05114f2e31a8a3f18d65c4c6b84cad8c6a32b463587ed1bd9463e8c78b0c96d3379c33f8bec8c6718cc59a86351a1118ce31f863316d11ab69e186fd0ba218b49e583df00b2108c55080af016256bcadc86aca7af05ec55153d59ab652a461a53cb8ba216e437e862d271a17ac0208059000e4ae431153c38ba218b49d352efaf4a08c426685e6a44f17442dc862d0bd113362dc83e526b508ce11986ac81bf133406f949125de524491384cc915f22bc27743fba9420fea9e0d91f0c5a53f4a0285e6a77716fc11a82ca915f135c26a8c3b0d96135c26a88af15992a8621180072a7928c655081ad036a28c29dbc4f90db52b2e0ce8acaa75b5b5414653a78eda61642f753a18aca61829c8c2ab31a14e1e37d9791241a0d0a9c1c6fb06f215f439d536f8cfa1114b6d5237b0c2516c91b536d8d02221a966c1b51439329e38f8ca6884f109c0074da5a59a36920fdc1fb0ced1846173835b058a18429a5c0ad26954dae173835b0c214d9637f851c8c232f94a2996650c214d8e2a3858289bf137c36d535f827e2d729add1952e1d4d46c3c88c495772aec614436d86da0dbc05f435985ce0d6419e531f85124c7c14646258806189299fc54d16893e2eb5a872a99af284c66b48bfaa0a12b4ae345d1917e18ec37f8f8b16a6274c3759451021258742e8969ca3670b9c1ad966717c93e2e45f863b14ba22fc31d8f8b0aaa2d127c5c8bf0c76274c37f971328a12e3626d89ee917f1bfc45f821084ff1a1413f48bf9b264cfc5778f8b323e1bf451d88bf171a37943d8921706ce5414ae38c650ab615f42bc8699021202fc6d781cd09b627bc65482e725920d0c906987507292e3645f8d93267e3e2c57785451b5e136c2b6940d1146211c294813d027e2f9465448bf9b2628ec37e933f15de3e2c36e8ce3233206b445687ff07060d1445f873b0e72156c2bc86991b5e377426d91b30a9e34ea45fd33f1b263e2c5778ce31476379445f8ca905ce15145c68dae86870b9c1b896c3064215f4af481350686009ca995347a57e515497153418aae528a99fc5511f152e362b684db171a46627c5cf8b1b894bb6173979506e2401eaf483209f1731948038d930dd64bb46548a3b1f164cee2aa8d6aa5db0b9c9769795067a37941a288c6a5db04f40a797ef1b5d1a9635286a3017d401e6e28aef2676319480392ed17ca04f451d8109035e059cb788796a00f634c37e933b05ce401c1ad835917c9401e5778c6516ca338c0da8a3b03a604247879067113a08f4803533dadc20cf299dcaef195231941708d930dd64cea653c71b194d4ceea708a3a9c531bfc714533389ae511c960532f83960e52251c69b2a4a128c9dc52b1a5624ee2996d49d04c14bc6173819f06794b5eb328320a3631b7ca5a486b837221aa8d3c6832de9289608491a682d305a4296488d944a2234379895106460d9c1c9488d911a4cb46878aaf183658745015051b1ae1ce2678c6f910352236446855319e128968d8888d1fe22894ab8862d1a0e4cec9788c1a9f1b151c67e4a259a1e341c99690511f1a340c67c8ff1170e289496b855d0a9233f28d8ccbb111a341c999933b0a1e4cb436f8ff1265e3e348d88d02a677154c96b5333a0a21472997d32d155d296634c8a59080a63b2828c54d1119073e05880bb039d33c682892d719e14cb62aa888c8e7b15f4355873c97f31cecbf0873886eb0b9c1b8837517f22eaa994c6e3235d4c9617383712f2a57a4c9253038d3246aa95dd34705111ea636a86d90f5146fe1b097c730361ce23aac7552a7546c6a75965b2da5025e0698096911b33dc8d8888d237e341c5578c1b26064aec969932384aa5e42981c1111fe222d441c944b19f14bceb08953aa37f22347f885571a0e4b5c8df8cf2a5e3206459a52e58aba289296bc68119e54b4e33d8d0aa5771a0c5d152b1a3ba18aa921c1ad0212553a8f1c557155d46c663f91b119ed46fe4328837062233e28d8ccf92307280caa08c1aa2e352a435e97549513145cab847a587962a2435d86bd29d21e928b3c26321ee0acc39c51658b82615a8afd8ed2376224289ac69f2db941463408d0685ab5dec16a4ff1a0a233dc7f8854b0d8a1b0c5578c1b022252fa883c6530bd1)))) (q (q (ReplayFast.packedGroup 6 0x57146f151e59d9e453c23891428f1b171c3c6844ea2b71aec92d5157815e02c43574bc98d4e4d5c33680b523c91d5e38c875695cf2f245734bbb97761a043418ba497932f248ad841522ad2e7e5cf8dd087ff0eb41ff887aab8b1a046a64d13b21a0a225ddcbbb0d0a344aad9c6792a5219caad7c5d3112d564e2089142ab131054209913cab0b282c3408a3aaaef1b7cb5355738e3a1c7c64d52e98e3a1c7c64f4db1a5d236c2ab6c25b029147962e3952323ca1aba227c44f0cf155a61e58d7caacb1c7c6555557a4c62f9c3428d3aaa9f553c4f155538d06378aaa7c68314753d9688690cf046e426a7abc44f26f9000e888900121de454c7bb80031dcd3d567b28f571ea90fae01483ea81db16e407643e78aae0f9aaa3d5e9062d54d6a9a8a34aa6f4774a419424a9d353a468555358966282aa99d5330bea17dc8945533a16617cc85f4149829219d2a96d1dd0c1a5092a94c2b504b5548e33a867700ea4d5aa8fc5390db5546e9038bca83a302bc05c81d096e30a04c0544bf96e212faa81c6d7076d53d69bf94832db953b632394f4a9d3593c68854e58966353225fcd8b1baa15b425f4b71aff62dc425f54e3846263c2a6fc2af0d5527e64fc9046a9b30dc491154d58dd61c0a716d79f1c5a4b02a68c6812c312efe5388111177d106e38088a3114a21a420d54b180e601bca5853db8daa140a638c6c709e51ef6039806f051d1b4e22293eb18e24f6c15087bc86671b4c87b83330e712e3e33e8b8ea99b19f496754cbadae2ada9d2d519274a0a42a5dc71b0dba5acaa5bd4fd0bd952ce2b2975293b319fc33e89d8a95760045f754a7821204eaa4cc70711521ee4161820504812e6e0d78b9aa92b26449f288faa92306b44de548585862f2a4fbc28f2d0e0a424dac55718491ece4da87b313ed51e600e805e96032c04589820716f151d633f8ba0a56f4adc2b48a1693cf19f450549b393ce26caa39c13d2c1d2e5633e8a6693f75f5c5ca49bd954a06e45754151937a5a7c4fd8cd8804300840a852f18dc6646a7d0c36f25e112f6371987a819b033425e46458d7219120e0c0cb038139960ce8fa086a719341a942ab8b7a0aaa2ebc0690bad0cce1998e64a8df1b8c77d546b866e63e213bc6e304ed1e9e14b87a692171c7c48553ff8e364ffa23fc47f0ce90ec619183b088371b7c20d441d80aa1072a30c06f322d370605c8dc090a306344284129818e04a234bc71b0d2d191639086448f570af43d541b3830e06ca0e0c1870381517e036989aa3c31c7c8f0545dafc6645253fd7e32ff926f654f89bd03722b924d9c9b314fd515636887a89bff0adc57cd013259d29166ff92ce92071b0c38d8c6315f2240c522544faf064b3aa1bc519226d37fe15b871f0d721b0c38d8a93191e240c4f945798e3e1c6c2bc8dff152601e4641542186c2414216ec9a527d6266a143c28705b926be4d78886a83b154ca5153f1ac0635da9eacd2d0cfa36da9e1d44b1b254f061b0856aa7772e1c62253b79a4a19f46cd4da5ad1a36927dfc1a303421cea0a8c02900365ff4bf3824f02a202fa77bd7ff0b0939b677b8e551cda3efa9d6c5472f2d100e2018584a7030f2c66352ef827a2d728c9d3ad0511315e2a38b56946316e4a0549af8e3e1c6c6574633ab2e31422e8c6c309dd0ade31685d1056e1bec05189af271a0f7431949af81460adc2e8991f0c5a4f0c1ee8a31308e61dc2a685ef0bce38e410a940518ae0d141b394210aa650744d74c578df6151ca1b90510e7604ccbe54a318ba20adc0518c57278526be2aa89af1461463e05c97ca98af315c1ee86fb0c5a457e2f386d52f35315e1ee93f08c6718cc2dc991f0c5a614c9774b4f8bc64eda2bcc71f0e362e52239d5e908e60c82187c6eb0dd23102185d49f27021cda155c3d70bcd07bec49937d0d3e115a07fd4a10555037e71a82f681474eec31685d10af2611c15b80df03de0dc45a781ff323e16e42f383b9014603fc63797eb180e59a471c8a5128c6134c9ea40ff8ba20adc5a780df03de15e48c780a38c5a16e42f398470df6647c44898ed18ae629c8ee80a3061e0c2c6ef966901fe457a8c7c62d0ba215e4c2385b90bce0ee45a781ff323e463c8c996691c723ae4a3184d33009464e2e8862d0b72179c15b8b4f0df6001ca23518f969e07fc6ad4579856e07bc5a781ff0df61744c8f862d27a2085ca0291df09a615e4bf491930bce0ee42778b450c6a35c22bccb4f03de085c0f5991f0ba24f44a02925f056e037c1b881ff0df618b462b97a52cd25e048c741ef969e07fc2e8862d042a013c9c681ef0af25fa28c7c6dd1ab6301c44388a322e346646224b698b3e0e5206fc0df277522be37d92c32a0915e66ad8b690c6a463a06fcb4f03fe0adc37d85d10dfe647c31685b901be1ec490b93830e7615e439c80bf0d3207bc2f383b922e2153c913832506b215444575227b0ea07341ca5171a7a2497c274970e83df17442dc9171169d037e2e885b9169e0adc37d86ff323e18b4913944f0bce037c19281ef308e4f04a31946501f20c6a9e0cb4f0ba2647c3168e390ed907be10b81ef04620c6206fc62d0b72647c2f386fb117e5414ae39455308e0e4ca2e93c11c725c1c1868b6f3262037aa2ed39905f6511aa2ad3d1042e07bc11892c2a89f59a43b652278ba216e48b8c62d2ee5) (q (ReplayFast.packedGroup 6 0x602415b8f49078e5e041d444fb89f60d9c5b49504918708dc46144fb89f64ebc14849038bda16fcba044fb874a0adc08e84fb2f861924a7c9111213e3ddc773827113b513ee1e398092f020adc1d4d2cf2c32240a1c5c29106b60e441c58394874b0e941d482d300c10ea61d484fb074a571c15785512a0a0b642a591ee972b07f42664a459d722e5469744fb8dfe0e9427d956305a6018a27dc3a930125e0415b92d70aa20ea61d29809075216e452282d305a217b49e6828f00e613ecc0a91ab04c6571ca828fa1328113ee14780730b7217b437e962107b2308cc2e84fb293946ae52283a90b7217b41d282d3279a0a3c16886fd30120adcc0a82632356547c2ac51ab8a8a441ebcb92cf21ef3ae469795ff1d0f5c4c4e149fb81b20b62026cddf00990ea61d298090dfe0ea44fd82d305a2558c32993cd07ca17a4c23828f0d9e098c0398693280927ee1d2980913b26024bc082b713f63a1ca2749fb8dfe60244fd83a89d0f0b9c1ad9453241a2faa315d44f2f7e1b9c926862a965b599418b43a9874a602437f83a905a2604c329828f165a17a4c2086d70d9e0d6c5f28e87064129c608e90ef213e3b9c7bb826d13b50b2e2f685ef2b420b2a4ecc3670df6571c15798d68c5760dc4ec45798df641421d4d8092f020e941d48097056e1bfc3298579259d0ea61d298090dfe514cbe798150b7e498a1d2d809305616e453891ab05120a442f680890aaa1bf4c0a83e907520e94b5e960d21ee18aa12fc25f2f02441a12fc5b9099a097c0fe52d7858a513a8d5d80914e215446ffc2c52f02152c6ff4a71b0561bf42dc9809148a0a2414885ed29ba4f340248a7107b258dc26f8c232c1a46aca82854d23dd46ae37e80b1257210143154c2384a24d6a538d81507d24f9c1d496bc948b60ac2dc8a710dfa6024611873f03fa2914bc082b70dfe441c2669562a20f64a49674a71b05660246118a70948b6024c158c232f0229120fec2e903f9097e37e920d04be46ac99680bd0f51308e37e82e706b6514c5f2920d1d0e2dba538c2b714e127ee15b910713f629c6bc0944e93f70b9c1ad8be524ba151c96b49d9984629c44fd986513b160de61189fb0cfe1a14b5b8b3cb0571bfc32993a6b027194cab1804930a136b66d69301062d441e3679106b0173d24bf0c0a72b721bfcbf05809814e5cacc02d859014d547e173951f17c95ffe1b395c7117e4e0c91396fc87270d9c37d8392affb0f7c1ea8deeaf735ee46e74b558e362d52bfccc070e055fc6bea8f5f18a15fae6489207192d4f5675c959727a95f9e33e8df2afc310dc32957df87ba5f0a319c63318695f5e96797d597121a1461255ff82222e56a8395ff0e0129c65ca8a70afa3044486d57cb9df62ffabe1c6492cf55e6e06c8290aefb1c7496755ed987604fc53d53b186c20e548f596cb27a52a8e61a94c318a10e2e55181c7039a0e2c2f693b12bd95d9657b8caf30ca290abafcc3311455d4636e88872c32538638d8d4a945b1c0cb0c871d0d8a2b8c62a94e11459546e903951a88ff095423f574f8afa02faba2d90f00921d2aa8dd51b1a4917462e88886aa375bc4342951aad0f56e405386ff2d0d08bea50822f25755cc66898357015e098ab96d2d706794f9ec2e93e704c54976a50925cae5710dcadc49e1b152624a4ecc9d913c1498e32985ea971f5f3c1c4833a9617498c58549fb93f65f5c5c74b3b8d0a5862585cb0b0d0a2ceab6dd6db172d04ce37d813288b311645b9571f8e3e3242b8dc5bb2cb55816b028dceae3350141864261a4f20e34241425b84b60982b86c6fb01720de4828570bae0617a2522c2b714895c2634c989282670de40998320a56349e499c828c94d717049584a6594ce29ac6ab8a6488b311646765703ac4a194a312c6a30c495c061eb9562a8ef0e84a3b8df4adfb1a8434f80be850f011c143551182061d1a201c6f92a221ce431081a508055bc668c868517815b6e3428c84967f2cfc5b256cfa93a459a1b4c36930d95b266a186811bb15b1612196b588864df2b59c6492a595ab61039576ad4f1a0468c51f7a3ee029a77ac3cb1de95a8e3408c84ad3f06d49724b3f8d022cfab46cb0d0d0a2cfab45d5b9014e5a1e1ee8652acff115ca12473d817202ec1b5873cac2f585c5fa567393c61a145055667996251faaefd5df1b8959866f8867b1bc548ae91594f2acb7551c2f6565387c617b2b27c2bd2d91592ec3986aaa6231b7c9885569aad235326b9c8b5113220e443685dd0d8e16bc2798d72ac7f111435b563b8cf219cc350947e9dfb1bec18d93010e7539760f783a726f92ae672e8efd00151cfe8d5821f0e71096e12d920f017202f43508ab90e7d58be33a86770b8e115ab0ec159033a067c39d56178d0a3532ac7cdc50d0234d2a9ad53514053c869528f20aa8f0eacac74bebaa8e0cf25dacbb517d529b60dc8a6cac130adc96756038d7655dab00c4ad10f557ce6548683172d29b60d68a6cabdf2e843418ce2abd71a043914fab83723eaa6a4d6cf1a912fae69f868517d540b605c825d2d5d3ece7a98fb3026e40b2af0c08d0059554eaa98bf4944f151c51355df8d062f825e4c5c926ae2f240399522a1cb4394841826d1d855756c218dd4a69f549c9a755939afe592c6bb55038db2540aac4d5932b1244ec20b9144ab274524ac9914ea4b7) (ReplayFast.packedGroup 6 0xdc41ac43c7afbe56e4c8880a70d321334a96974c874b03b416886ff012e0c941d29781056e0f1cbcb92ce878f151c16843a58dfa16e4c8880a7099a0ba4a71431998a61332168c0ed1e920adc37f8097064a6014bc0851b1c324b3a152c0b125721ea2076c0ed0aaa03b416880970dfe0a941d286fb078e029c2f680ff0dae16fc192849306310f1e37f8097145a0adc1e3843714e1124e1bb9741051e0a2404282da874b0a9407682b70a960e9405389d8874b03b404b82a5056e0ee427d854b19421c1c45188350fc60e9496742a5812e1bfc1528389864a1632152c2d101da351437f8097145a1a9c2a59749071217b407f86cf064a573c28c9123225a42e489c849300a60a9493c907f00760a3c1488ec1066e3e742358ff723e240921c4c0ed05a20ee46a2854b2f2e0adc1c44a71864a50da1d4c20520d10b461e382d107ba029cbc08a2d01da0b1415b854715f10b4651682d1014e37fc07642d1856e03b451682d12f020b141dc8389075218aa168c2d1078f03b42aa83c6948b47bc9564a2d8aa203b24f0c345057a5652117c2e7200e0cf207fc22f01fd0e2638388a3106a0e24967407f818e01fa1e3c097056e1bfc28d83c692071a1cc4243a5874a351423a8243120635fc9038da092075fac4818ccb243a30d2481c4ef240e1b2c4f08cd0874b546cb7840ed856e1c1c0768903074a1b742a388a52ebe3d7c6db40ed920603b437d8097056e1c1c6978a2d148a1c1c45587850cfa4cac4e094a71485291645687ff1156217c9958cc5246e34d21e3c653064a44da093c6851a590116022973081db240c1d282b70e0e228c5168a45078e5d441ee80970dfe5e042f686d50dae1b3c2df832501da151c28180ff024e0c641a284bf11810f1e1d28a2d012e240c15b87071156217c1e38a71275a5d52538c67d2fce33a49db932b2742373a522ca2d12060adc38388a3074a2914ba88d4f281e1c1c450919b0a8e351c3448d3531ba34b2522ca2d12060adc38388ab10be0f1c522981717be37ca522c67d2fce4edc68594b31b9d28b62a683a492075a1c1d248bd990a30947168ab68ba31c745ed458d8df60dc4729979087531b741d488a30e021ae4c0643a9906a17421d2c2b70752163475c83a50e3635da315c71f0e36323a2c6c3a90b1a22f46ac86eb158e30d46489865142d0ea61d4858d056e18ac51690f712061bacbfc92cf2bfe1c7c38d8a92945b1bec1b89791049e4142481ce3f120518ae2c682b7014e22f41dc870711461f5c41a92070c5522f6ba280a68c57311464b986b15a90ea61e382b70e02228c41a87e30b1a22f41d48097056e029cba283b909de481c365862b1206278456b96d7189122f615b88bd18c643dc1d248bd812e0f1c15b8701114620d43f1858d014e5d141dc8d7f19965fac5638c35117a5e7c0af967693c3536c1a5824313c127a626a84bc92072a34aff8c008c57303caff8a9c8b1b5f8415b9781074a1ae4362871b0e0231bc45195790fae2efcbd58b5114ba505c5a143a58e061bac3748c4115a65f446aa42d3a6f2163433942d1ae56029a04bc3a51e920b442aa809685a3025cc0482d106ce152c1ad82b713b10b4616998090c560b442bc9809012e240c15b854b13b31c1c45188352f064b3c75c8d2f281e29149ea8e432e260b84276956b1485240e1698097074a4e24a298be502960944a50814d2ffa17b436789e88c570b4c04b829102f60e521b1c5bd0bd90b4e1b1836706b660241694363b0120d8c4ec809730120adc2a8862a86c7025c99783632a0a22fc1ca81992a850d8e04b932f06c518aebc092d689f70f1c38088a3106a0f1cbc1870307133ae490393b686c7602416282d2812f0e947a483a509f60f7404b835b06c660243158389120617b42f795a10daa1b5c367978d14e1240ec04809706b60d9c169c2b705a518aec0483a509f60f7404b835b06ce0adc31582d289f7025c1b383c730120d6c15b84fa8c57240c14443578daa38f2169cb691146434a165d505117e5c342c24097874a3a1c1ee97c3012e60241659505117e5c34a9f42cb856e0e9474383dd2f861c1c4518beb059660241d28e87056e025c1ee97c30e0e228c5f5862b0bda0b4c2a385ef2b421b5436b86cf0b7e5cb4c2e83570a060f1c0938a2d078e1c1c450919b1a5e503c25f971d2ec918ae15b8e870e0e228c5f59809262618ac1738be5171e009c2a3815697d70e9474383dd2f863d8c8838bea9ec70e9474383dd012e60245b482890bda1b543678f632f192da6bc186dd16d1441e1ee97c305ce2f9492e95e906421b3c2f64b2da8a62f94a508b2c9d0f0e947a4809730123a1cae388bf29be1aac7b1c1d107293a1ec0482b707533a1c1d44beb85ce514ca508bea9d0f3ae469796d71d0d0ea630d83a896d35e0444340978a9a025a538d39d0036344a219c5ed086617a204bc3a51e92602415b809706b60d9cbc184fb0dd2503c96744fbaf0643dc381438b82224caa04bc3a5012e3d241c582d1301215e4c048545056e441a04bc3a5012e0e2cc048b692b8e22fc15786ab086a5f0a04bc38b012e0e94c0482b72f0213ecbcc8a710c924c6ca6f95c7289d13eea298be52f9e009c98981e887170e94c0484fb22220e2c14491ab06c65d04c2085bf1ec546ae2d38394a22313ec5b483672a0a168c1ca4b69874a))) (q (ReplayFast.packedGroup 6 0xefe5d386eb1751092ec389584841f041415b83bf020a0adc04b820f1576092c173837127e6146a125c105056e174412585d517b61c1a2e8c2b7012e2a745ef43bf8dfe0efc2e88ab50e3619ec55945d18ba21756c758b3f02222cda2e8c67b1a2e505c69143bf98de1c6c33d83be8a37555c28d85d12c2a2cfc0888ba48ba32e3c58a451b97d629da1dfcb87183d092e71f8a8a841f195c08282b705b2025c3739619258e1a0c45687ff041e0b9c12583bf0aea2c2c28d8b7a8aeb4fccb7f95a28927044417b85d52bf90efe65e8c0d02226474595424b85b22a6453393f32b460d1415e8752841f0adc96388ad0ffe228c3f187d72c321a0c08282d9041e22f465e8c0d2cfa31e2107d2c7115a1ffc45187d715322a2c53b92e32e2248746fc92bf0192092a082c20f14aa04141b882e70d020efcc7585470a9a124c2ba833d027a17445c397ef16a917462a385d10e3a1c6c6c145d18d020adc2a398eb0dba1c0c45986bd243e2d448cf8b4a8aeb1a0415b98eb06e20b9c36e98110e060cf435e86eb0aea4bbc5a84493841e1a0415b83bf0a9a151cb0a98eb14aa2b4c53984930ba206d45eb92e5160917465e28bd10dd63e1a249c2d917410efe34082b7077e31bc38d870308371bac62243bf8d020adc4ec820f14aa2b4c2a38b1a841f083c15b86812c2a63ac52a810506e20b9c20d83cb16064fcc5a1871b2c11083e34082b70926106a082ca55056e28b43d482b70d02586419386dd2c2a1d4459f841b041e0efc2a385d115a65e5c38188b30dd61fcc56b89791b3a361c08286d28ba3151cb0a96190ba231023d4c6812c321ea438e854718a928b615b8a2d056e1a04b0c98eb08360f2c5a44a5596ba2c9c5918681056e1b74c75854720261c0c35e86eb16a22c9452a935f16952d7615b86811646106c1e5862b259d2c9e59182b718de301c5938681056e1b7438186bd0dd6151c6008c3b2bda2d72593c681239e1c0c1e58d2896471a045ca98eb056e106c1e58b231c7e0adc2a398eb259e1c745934b23856e38fc5914c538b825c3a5cac2b7172a1a0436e841b0796323c629871f0e061c8c35f86eb0fd2151c18798f7048657b41984c5398a60adc38186eb1801323e5ff871f1a521c0a5cac681172a1c7cb0c87a898a7151c6014c41ac2a58649328702945b1a04b0c8a2d08352e56b0c8c0a971f18ec5bd8b8f1729308e12194da88371b7420d86bb0d7252d25d4d6151f0e2ea25f5d61514cd2f6e36e88a317b65f2a5efcbbf18c928965798a3d144a32aa5c7c6830d022dea59fd0db0d721b14abc4ac9821a4bca550c5cd1a910cce0fc833282670bac09941fd8b8a07f2227c5c7089d0d4e1a98e4494971c6c9b740ab8156489a24bc413092d279621b8aa0915f0d9c457495f8df64bb234ec0bd0d3922563778a4a8f5b05744f2461b85d238e21e3c0d328c10b661e395c712be0abc45f82b70c360b643d698fd038a4f4c039828e8f5b571c1578367117e54149448ceb033e225496c817c85b30f1c4af95c7055e0adc30d950505b21eb42a891ee933b4e44190495f878e0adc30d83672f625414ae38395038a4ab4c8f96fd05120d9c9978dfe8f5b0adc2a5861b878e025c5c7861b167e1eb46078bdf0e061bac5a9490b862608ba3d6c0970c362cfc1e395050ab6571c45f8367171e4e0c9118c2317d6404c38186dd0d7a1bac6f48a5512162c9230dc3c72b8e2e3c04b861b12be303c3d698eb078e257ca82855b18b62a1453e89ec8f5b528c5df8ac90d32082c17087ad2d91257e30d83c72a0a156cae388bf06ce2e3c04b938324462fac4af899c98475ffc03980191a252676c7586dd18061c0c35e86eb1bd230044858a7a92bf1a04a51895f2ffd186e1e38b8f012e26746078c230c361c0c38f8ca89847563ca82855b15de29f4ac24c0f917e54149c494531f4261d412793b105212676a82855b117e571c1b3938324462fac4ce95730dba1c0c35e86eb1bd232544858ad0933b528c4ce97fe97d74e24a29922725592f7e38f8b2897b71b7445187a51df62ff25dfc68118492ed612a8e732bad2e3e04b8b8f2aae2ed4c758bbbac2a2c325dacb1f2aae2ed258dcbbb16321bac58d4bbb840e2e225dacb89172b081c4ec4b1b9f0e2c6a5c7c3c7012e29c45b280972aae319465491e1040a2f9a538d5052b8e1beca29946b17c913ee34c9818878f0adc53883c709f62da4c758b7496d31a046a74a71878e025c6f243c796d215541e386e70e3213ec04b8b8f14e21c0a5c7cb8f012e371469d86e71ad6586498c8d93241211bcaaf4b8f8aa22da627d8097078e2da4b0c8a718d0229c459f4b69ac3256143738ac930ca2bba569c255321e006c00f854716221b5cb559426878f0f1c04b8ad32c312c46183932108ad2b4ec8294a2953b1a04549cab72bfe3462546c6812e6929c66fc8c84945b0f2c61c44fb89f631da3d4d6290e0513ee04b86ff28a213eca688c2489f7025c63243c7812e13ec1e387a9176a0adcb0a98eb1621276632296030e051ea61e38c768a371a045dd991d0222299a27dc0971bca0f1e15b8097078d124e1e58c34878f555cb0c43a585760e52168c5b90bda0f64b108c231729097e2dc85ed1e92616204bc0ed0b72025c2f68f49274a17a204bc0ed0b7217b407682d12fbe0e9415b80970dfa0f1c37f832504be) (q (ReplayFast.packedGroup 6 0x420a111c15524de1c2c386811b034e144411185ef008211ca111c1550a26088c10c870d023649e40d389d525b203640be80592bd200747ca8fb324e22c7452981b904720c8c58949d5834e49e408d81550a22144c10c870b072a11cc01f817d2bd22aac7ca4473a4f2152c9448059015e02b40078473045e05f44ea96812c6e0c82111d27904464ce4556c04116b1294e79881371f35088e19192790551055608d9279034e0554947822282ab1bdc0aa870e84572c74843908520ae41ac115908c82ab046c06c8a5300ae1934922927902aa0aa42a8908915572c740dc8aa996022c4c60882051739294e93c81a72a1e088e70c8ec8823749e47ce811b267201043b6851302ab1bdc5ac864d0e1d046e7ce9279034e046c386870b273e49bc289950f00c2017c71c80af015a007400d9589046a04d47d983210dae0b9c0aa85eb1cea2aac52986311559046e08d86f70e1d046e7ce9279034e0e347d885ab0a9e151408d950f00c2017c76480b1003e59949bf830508ae39d4b5c8a53155a2aa41118f548237153408d811d1d91046e32681a70a8a153493c811b2cca39d47c182a9149e4222154c28f05220aa4ad64f9d864626f27cacf27026e3e52094d08720c642147448f952106417ca67812884473b2c8628053044608847ce4fb1886e61627cec03102ca019c8a6913f08e24dd43ae8759036645441e7842d26fd0f3e403913f2d72451c1e7839d2a213b267d881371ea126f64de81af1d913e1e4f294f09d93524466e4db18e1a43fa330c661291a3b224ecc2b713b136966d88da51b293d8e15b86e70e05308e3648c2310091a769be869d28fd3cde1ee80a69e271b8cabd4f0188e2470418447a991462284423919b0f513bf608e8f0e9df70c2440692ab2746081c44b48178822205a3bac33528d1004e3ba880b0a0a125400995869dab5e4c8ef4db19b4a36c274dce9b1daa275a77ac1970332582a357d52722ae58c43574ed58586278a760cbc10586332a74dc2c313fd3a1e1d7830a937326e450f4e7396a6398ea428cd09cbf48cc5d14a6b8d3229aa729c0bd262d075e0eb80b925a90fae00d83ea9c8b547422b4e3fa4f25e6c0304e3da05a055cbab42ad855a48a271cc40b081202c478947138dee1c4a70cd5e902f937fe17395e92ee92f765ce97d317b903b607683e187c217ba44fc89f073137a685984952175366615b888a9b0f3d147a084111e85079602981e49b07191c3884d7396ca0b0c5f343ff858609fa0fec25103f90a763248aa707fe527ca1241e583ca0a7443a4d558a224912576d64b2db9018e0318ae695732ae472f841115da3f3c5768e631e013526b9795f9245134aea50972f06751b4e2b086d29a5319348ba4d23842a0f94ab14d178b7e084c2f64ceb8daa58848ca45738ae6009265ec5612476530a650d4392472530a647c6f72b99322e29e858498f316ec0a44a558222504c52a4a1d8dda2872636d25315f531764fe92610bcd0fee2dd8c5d0dee4e745d294a107f65c6c05382cf302907ae0f583fa98bb1bdc01383fb1b313156a3a8ce8987b152c61e400f801e08d261dcaf3187631a2007d793001d310637086e3186930ee0888d6c97d71b843718c2e97b71b7c9b648cb91961cb25e8d49725d52cb61ad8b2d0dfa46ca3c7c4d70f1d2f1610596a89753512c91c9784974f0b0c5c4420d841a4a14586420d840e083458f4ba5a73a49a4933831b017204d2213c6f7084e0c5a5d0c00b254a09c479b49d5a4ea4a624e5c7192d7527264e589c9041627525cac02705d23bf254ccc5d2b8a1b7c54c8d731afa0f2c8f94b8f9f1e484c09a43b185ce0d6c1d88be496f722fc2c2950496bb14748c043d388a60f4cc194b558a1e49124f9c71f0e3627ca5a8c6f70daa1b64c784b4b8dbe3bd2595c6ef0ada1d5a341c68316552d2638c96d896874d446fd4b3985ce4fca595c20d2aed2c9e17393230e5e0dc482846cd89aa1bc43664b258966507a559c6fb15652c8e6e994e51a1d2a6636f889910da513454c8c6c939708344e548678dbe219a58dc15f25d52a6636f8a98960317345804b15ac8e31ba585d675079d2b4e43f960d30952aeec8186790d365cea559c3712b9d2a76b00867295332194a85957688035a3c92c43ff88020ffa545c02b2c6929de2b28c4493ef27dc6f74a6784320b6252dc6832d59295609f94ac945b3a6c2ff8ed48aeb07fc2ba4a258e9615d404697dc93ef096453f44038d32170420149e1ac0e5b5c6bb4979adae322a481ca292f0a360a45ec20b14b51ea6c6e89032a011d4e5428c51186a316ca618561295a057c2ca46d38aca2b322eac02902ad092e5ef89d8820b025c08282b7049631945778b3f021228ea125c10505b2025c1258ce329460b9c15b80972aae568c4f093f28497025c08282b70baa2bbc36986eb0e02228c3eb824b19511b4e08280971b251af66ca86eb1449174645188ad0fae1f8c3ff8e2c8a371c64ab243bf85ce15d2022c04513ed083e1e584f2820b083c08285d10da60efcc7585471a561af21dfc2b7020a1b4cb0a85d10a36083c5698547077d1b4e0828c248a37041410785d10a351af615b87030dd62ce228dc2b71c7e151c28d45d1820a174455b810505b2025c66286bd2b1e130cb4f8d248d7b151c10745d5812e2f7a2e8c54d041d146e967871d1901) (ReplayFast.packedGroup 6 0xad41ca828d02f6161a3d7c62720a10b464ce8c7f2d86156c40d8cbb05a2536467c8a0319fa1ebc26d97251066487ca84852890371bcc191881a85a3280c681899d18fe0b440848375155d0b46379899d18fe2cd44ea8cf705a20bdc3ee879b0aaa5e54a398aae85a30b9c1b8888d12a207fc1028ba326460b449f449d5821a3a3c2b8c7d7106a15c24cec6f312a2306c17088091a06280c1c9899d19763ed467b49cdb12233e24cec85718350e4e191839290af15544048d03155e06bc08498691f1920c6c4487ca901333e48c187af8a9a33da3adc75b0ec7155c679475b911a344415b86e70e02228c6838ff117b51d6641a87d7092658aa385c1ff05b1198608481af30d1189e6a28bb48ae30bcc3659724899b0b9c92e822e88e72a2c5884423856e31ca1fcc6fd099a0b9c9cc43cfa8b24682155c6fd0b720aac51885e707c65e94c558cfe872f392cb2b42979ae6338a115c555261108a64e48a3a844b2f5c1618b568447397c59a41dd8da2191c38741c18ffe1f7c3f48e2c83170854109802c82ab1bdc19241298d9e1b5c4ce984e82370ae4c6882fb0625040e14b82372af9014e2f095be805f00bc15e81a7072a040a01dc1dd046e1e9c14b8224805f00ec017804300b2036487f402f807604a408d815525b2036499c8ec900c2016418290c5211244fc017914d087a062c8a9402fa27e04a47648305218a42240ee8053005e046c93c81c122a610b47a884b11d96019c23883cf0eba560a0e0c62d03170adc11c85d30bde2d9a0aad0ff007749e49cf926f02aa103c21f842b00764ce400390fd1d6643e488090fb2156032c24485f71e020c240d79761101900ee0aa842b087e49bc094939f24f200ec84690871d1241ac842908325b211c47ca8f272b060c143ae9057101e17dc1844155b19a543c030805f1e7202b400d8137026a3e7a01dd26f02524e7c08d843f085600ec8a7913d228a43f415b85d325b23d3c09b8faf060a430c11c85f716ce59ec5b5403b885610fc207926f02524e7c93c80cb00760adc0aa81038252046c192403b834e450c8a491011d9e479401d839d25b2019c7a98fb302ca560c18288090eb2431c081948e82ab032c215843f081e49bc08d9279034e05543d78223072a4b640c5926f0236155c0e085d315e206bc2a78dc6844711848a1914922023b3c1ce92d91ea6155c0b289c509d620220aac0cb085610fc207926f273e046c93c8155228645248808ecf23ca0e7496c8c271ea604340848808838304a408d8f4d08e605941828a5f047243020aac37d085610fc93781290236069c2f7839525b2036402c801b0316055489d8f4d08e605949808305228243040e081dd047217dc3d092b30451062e094811b24f23b0c00585d3026e2d9c7268239060a3a520aac5d308e234f2094d279034e3aec061911b273e49bc88c911508e204a45748f3f2b061d8c418815500c2017c056939482ab10ac40b911682534e7c88c92791d7649bc88a84712a1e00fc207843f0856016488f9117015e12241ce8817105a203c40383f9273617c4c6c926720f5046e08d911b0236055406d911924f204a406c97771d7641ec9379115274611c43ae88070316543c21f842b223e445c1ce939a8317046c0aa927901b2069c1cb80ad15d204d400d80f500be05f428989bc82ab046c93c8ebb025241ec0308059008600fc88a8f3f22364e7ca9c842b2232447c88b839d317d04a608d927926720104003876d00b2103c06d81290c5a462c8e6934b223243c475d90af223a019c33041298236446c8fd911e8237046c0948041000e1db402c80af0162055432586f524de108cab893a882ab1db432586f50e1e1db432580070dea10ac31385c5031504a693c815504464e7c937857102526334a87805f003600bc11590871d1241ac8418f9500ce105c182930120ae422c330c053052e0c52115c5d321f23d34761847304e208f40b283050eb60a5c86041298ae20c8c08d81550c5a088c937967b273e647c37a85f124f22f8c21585110e1600fc94792d9023a49dcb40811f015e58dc01380f3064237bc629831315a648a42ab828b025208acaab97830cc22bfc58196e516091c2e38590871d12420c8428f2708e20c249e395828e17069c2e98473060a57a4860817d047227322b8c32302360554316822324de59ec9cf85f124f2069c2b88be30856054438588570472198496c817d2bd22b145294857a10e3a2484188972109198611e866121f11c2e59781b916b5198611e90fd1d663bec87d45718646046c0aa862d044649bcb3d939f0dea63342b886612b3a5622330cd01037232e22b8c05f00360184056950f0c5a3f2409a959d1f2a56245998cf5183208f40868f3888e73eb409b8f4c8457533c87290e921ce56bc750422382aa18b4c91811a82ab046c2f892790446192c386950f00c23b2406c8305218a36c476581552111088e08d85f124f23b3c8468223220209c48a9822b229210acace422ba4f23b3c9cf926f229e215c8a14223a4f23b3c08d81a725b203647d98f5300c201640b28be30036454c9cf93010a22453c8aa95e90b2205f42b88ac082ab07743d382372e4d046e0aa926f273e1c3408d8223319a1db403080b100be007c2039589015e007411a81a724f2155c1ca85510a964e9c1488cf308ae08ac33081b91552)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a4033805501b642dc245840501820a6c066882910c248040c88b34800342ec00080d3216a0eb406c90a905360a5485f90a725be19bc0ca416182c23f6a069c0db216e122c069882b103a4aac0d9826981b242a20d9c0db216e0a6414a90af214e033c74981b30c1642c20d9d5a726ea1484291815d1cca3f6a069c40501b642dc06084b708ce3a4c069993d2151000600080cf1d2501fe20280db327a42da000c0010013035c807400180ce036c85b90bb0916101405781a716b620040d98001001203648548715216a119c03f844904ca09c4134865720aa4fb4853471581b64774553842b085a16ac85e8715056e264a5adc40501b642dc06080b1105212dc23890b1279e42e2202c40521712cee7978b3b2169101606d90b701622d9c20290bd082e2d6a202cb67081e0ac45b380b1217e10145add3cf216112ee0b2927b0259101620290bb01b642dc24680c101b2033c06b90a91d26403c2388b5b0b2212ea202c0db216e12345b3840f018202c405695dd23ba42c485a840500da118c014801f00b603640678135201e42a47498f9916b60a6c028818325412d9e20780db216e42cc208985921612d6eac091fb20a92cee0ae81611fb603bcac84b359fb62cceaf48f98965f07fcadc4b13a4be4f442744b0f8d7e552a581c6fb2586582a580cd17308e1934c0a4aff84260854b8c4af184320b5c83b4ae9937a38c2560c05500da51da168cd4505a12abec3587d5243e1f849ec96c527dd2a660da87ff0f3a0e1cb27965494a75dec8c94a038dc234324fdd15b236127360d78ca085eb0bd4b6887dd0bba1d7e41c8c7088db090cb5a852c857f455c0304245a4be029a0dec5652d2a37ea054c75f08da124403680c3277a02a40de8203048a0afc8d049518dbe2faa42bc1af0b3121465d08f20903714842c1476184ae0b12354c52310a114e629c8b0e822f045c8ca45398ec2319cbae8b8a84af2f9417382570a721aa437e85c10db51aa6354990504ae641c2a385490762193c1088219023a04144e28f2d1c0a2a643b046a9b20a095cc838a7117ca14ec0a9853906b60b9c2dd9463284a21ec8ab931b0d520e5212bc35b17ca6414a298257103605cc4fd839490376414a29825713f60d6c5f299051012055c00d91d30729202698996328ec714d42c1476196ce319c5f4475b8dfe5c0404b44a3a7f65002111c2231a1e0adc1118d0f1836128c63f875b03fe4afc3ef88ad1c461c023adc2230eb634443b1888c8947128c55785510eb634442518aaf0446343ca2b8cfd2f2a04f468197ef19f11d6e2518aaf0446343c3ad84a3155e15443b08cf31836088c68792c711461f5c40481ff257e31fc2518aaf1036351459d8ba29037340c3b08cf31836088c68792c711461f5c40481ff257e31fc2518aaf1a16206c2a58cfc903719f496388a31106211c2b084452aea5404a0c83450d8e04f4667833e9013088c3b1cd0f012e1d8625191e28cd3090c334472d8d0e1c9ca1284430a5d128e60d815d0446343c396810503fe128c50181092ed91c0e39197150e051cb61118d0f0aa633dcaff84a384460adc687447fa4624b021cbd429281607fc316876485a316ecb11854904aa4fe41838f5714fe5f749b494272d5e465c6294223872e154c50182d11a2211fc681822319ee128c557810b288633e21cbc47f1a0633cc1cb8d0705a234441118ff117b62314396447f8ec211fc65d476189462abc11183971a0e280c60d8109035a2cd41c1820b2dd9128e2ab855519f20e5c6838cf31fe233dc26a972288ff20241d88c7e84470d141cb8d071fe211fc63f8c1b166a082c2518cf704462ce468592d31a624bfc8f18cf289470ec465d8a03183654c409e83971a0e2cd410586f70dbe3fc41118b391a164b4c2d88555155e042493582f71a061f6c7e4886d305d088e17383b11976280c60d83971a0e2cd410586df17460b0c1118aaf2ade0cec67e824323461d8a111c109035a088a23fc3971a0e306c1708a0310ae33dc08694c9297a33f42a487be872f0e5c50143fb8b76351412a80a708fe0b3cba2439798360b4468884a318fe0fec68183b119760e5c1a2923d0fea466c396c72d19f10e5e2518c7f072e1bdc173831b2b9e360ca508dfe87f7128c63f854d19ee04341cb82d10dee0b9c6c183fb0aa21a9ca74811d1e95128e42b8cf7021a27321cbc2d11a22306c1918cbb14060e5c63f834b10ae0b844048cf71a060434c1c4397903616e432386f705ce294c4a88ac1058a0e5c251938d2ca20aac3b0866f2ddd2b062a88a5292a3294c40d85b92e72191c50183231976306c1688d1112a262e4c238551042a46546818cf719f2297e0dc8db894a7206c2dc97390c8e280c1918cbb183625445578109035a088cc5c984703fe08548ca8cf7159233e2111cb351746088c4cec2052dd9206e60d8323103626746818cbb166a2e8c16182050dc63fc42a78cf304fe1544557499d864632ec1688d11166a2e8c1618205268e31fc1738d0914061bdc0dc82230fee1fd43eb919b05ee0424557854b24ba33f47c0822e90373424501832319761bdc1688d1119f2206c68181b9106231fc2668345247a5524396481b85a2306c3718d11101231fc173854f0a8a33cc20c8cfd1496342a3d7c3832a925222168c2d11835161e1b086270e725f1c3d794df015e) (ReplayFast.packedGroup 6 0x385485f94f70d1a17f432c86890ed6415401b874503c202842928fda814b0024807819900020302050c055002642d403680811e5e03941d080370e8a076c004900f0332123c40e84490cae37d4290840f00020284857818f014a02a4060c1d50b4642e2054c0811e5e00dc3b892ab0012403c00a815d02e2044c7498203010502961be8355064e337cc1240a1866e5d0204ecf9901023cbc00a812e813705ec148405d81023cbc00a881123ce04ba028c013216a014485b805d216211ac04d8e9280bb014485b846121720024807842f0b5101462308013216a0024807846708c63a4c9eb90b08013002402880a880130024207805d216210d485c405d802642d41d0805d00a242dc2c880cb0922118c25b882d013a203c7bf4051a17210ec028409bab5242e2028d0b90b4a42e40288013216a0204797805d0922061c0368001098e133c230849d2166015406087672556560cad48e9280a30004028809b013a6354859409d80ba02041ce850502c242e2028c051013710ec85c405180a23e640408f2f0136038c073952f1fb5026e0288f99014a42a48e390550142026c8db90b100ba061c00990b501023cbc00a8001013a429c15182a103be42bc85f945f26ba22c43d1807100de163c72a81be813b01447cc80a521520a4c8db90b1002642d40408f2f00e6027485f82a7215e068499890b3217256a4749959f08d642f4ac193c71535027600990b500ba12440408f2f013a22c40cd858f1fb6057c35440a580020a6414a829b215e429c85f807326b9014600990b5236e42c402e80511d2654640408f2f01ca004c85a8491002a103c21481d92165017685c90bb014a0174054c0c30151017685d80a500020172061c0811e5e059408a40c1818602a6a8c8e92814b10d405280811e5e10d48588039081e004c85a831521660e8424780150b1e168428990b70196118c25b882d087e203c40390bd061206541e840a588760c5421f90b1002642d485b84630196103c85990bd014a3f6c0cf8817105a20ac407881d0612569ca99852130350296c8f8013216a42dc23180cb01023cbc01c83a1091e015403680150002384c70a80e702be045474980a9028a4a9c05290a9217e415415791d7328a174c857880331b649fc3a08657214e076c141825c8153057c0c080e708c600e41d0805500da20b4415880f0ee6201c3a38789312e0c2408983d105c616cc0a384db0de2173c8d640a5802642d42318001028a4a9c85490bf055e4b42009c0131d26029480780811e5e0594060811480271204052900f002a033485b80cb0152129400940a9a172101405490b90b36025413293af02ba00f406690b70912015405480a5201e032c0408f2f090a3f6c03480e70302152c2c2845b034a42bc93f90a70cde522c85f90a9054e1f42054c0a5201e033485b80cb002a004e85d81870b22004c0df815d275d004e85c84050f3e0e6c00a80a921621e8440790bb014a403c85c808102fe0e74009816182c23e621cdc0a92162103c20891dd216503361d690b8814b033485c80811e5e02947ed816303234e7c08a40a580ce02a485890b901023cbc00a839b1f32039405290bb03220fa49468293084a42cc6f495870a0a1dfc9458815018a4e1485484132b3e42f2212c42521710fa685c839b1f32029485d80811e5e039405490b1002a42dc1f48405887242ca1f4c41109120766ac385050efe20549c240a9a172020479781d91d2602a408a816523a2403a1cdc0f525f902a605490b883b3012400081d92171045685c926f022904b62598222822b42dc85880811e5e00c40198315216500ce2448471082200ca054c479075901460c180811e5e03940288165018600c403680150002384c70a812d09761ddc3bc91e70b1e4aac3b887a12b060454089846108d613ac858804308620fa4afd839b217602a43a443ad8936000421d85a509910e762828b32862b42e4134c001085601820f3c17f006a11c458541958c5e291a069c553098d005600a90b701834e7c85c4015a4f2000400a81c3216100ce063941100f90056000941b1d2611c401a81950032006c020905503ce42f42e980c101a642a4840958100661d7400a988c81a70024238803501a6403c1f7839d112e0f44a998803290e202c85d817f0a0a4bf47cc41e78002018421f90b883671e0409d40d38002034c7cc8137251e3cba0cac00100b1034eaf480010102034c85c41618002034e9c7926f21623f6c797815f260242ec060840f087610ac85b8de90196164403f80cda4f23a4a060c00100c10206000928e80ff11c4b269374801342e421590b2800342e400080db216e030400490b300aa12240678e9301ae403c06690b108e200d406990af010210fc85e8817105a20ac407881d25560c2403f95330a42184a069c0d7201e03648548067080a036c85b80c1053206143a140cd886a0206202822280ff0304056958300fa37d459d4009880a10ac111400181b642dc85d80010b220022000d0bb000242cc0678e930012019c02a80db216e101418a80cd01b642dc245840501b242a414c8295215e429c03f882d1056203c40e92ab010242d41d08467312e12d422385051fb614847cc833702b5020606d90b7018202bc33780d32b0241540f693ed03ce099419b81610101034e230847125be0e9c85840cda17e)) (q (ReplayFast.packedGroup 6 0x29d2151c6fb26490a56a1480968527095c1928ab284eb191cc914269aef64d12125d5d10de662947e4918b2afe511c08d854f2855091e0888a02840f512c86a83c319f1080ebb985e883c31794a81818a83b70b9cb9641d586760cfc17781e8837f1bb43788da2837702d405b86b083231a14432418fa4be4bd4ade4145827e2aba0a1c5951ac50506377856509aa1c6437096bb28762d2445a875723f206140658843091a0a9c943850a8273150c8cb41138de20fd4c3f40e7925624b436e80e7186a0654628871d09ae063c60481bf0cae075460a819118b645c445188ab115a1e5441a8847110e1e1442f87ff0c662a8c0ed8145040606ec089855f0a4e121c2c941138286050401c87690ede1dcc3bc8823022607840dc918d2a4204e20ddc1bb310e1662101c1d5056e063c60a8c09068e56541608b1e83c3148c1cf8592828b06540c8814518b5076e09f9861036a4f8c9ec855f0ac60e0c1c3834704ea4ed20c8c9ed0322284c0738c35032a31443828551150907560c4818f032206fc0ea81db01871a641b48fb70df2030a0edc1d5037e0654628871d03125fa4bf081db0aae5f5a0edc18f181206546288a85027e06240df85bb0322039c61a963b08864f6442481d9914a1c1a0eac191037e24bcbff818f181206546288c5b03aa155c542813f17a907560738c5b03220df40ca8c350ab20574a82855b09ba31120dfc2b718de06440c78c0901ce30d40ca8c5109ae06fc5288557150a04fc20d870111461f8c42393d90a5219742ad832f068a5b020dfc1952efa31420c8cc7701ce30d40df81d5032106fe63b82b7258e22848cd819518a25e9c622419198ee06fc15b92c7114620d463781890dce063c60480e7186a065458a94f1183618cc1e18c250aae064432c874e837f31dc0ca8c51031206fca12868703b107561dc86ac837f110c63b81bf0aa2064663b86e7031e30240ca8c5101ce30d4542813f27be4f620c7c19518a206240c88c6f0b76063c9fc868703aa31dc0ecc2b7197e46720eac18f03224c8c63741cb86c2189a0c7c1950dba063c8b888a50aae5fc20dfc1890b76065462880e7186a316c0b0940c8323039c15b8c35032a314438388a3106a530c0c880e7037e195c15b87071146211c0e58c5b186a065462884d7184a32b4b3597e518ed072e0df82b7032a314438e86dd0e0e228c44380e7056e1c1c455885f1146211c41a8c1518b606545288557150a1d4c63b86fb019906fe15b819518a20b9c0df8c77258e0c7c62241bf856e0654628871d01ce30d4509854f0e022944b1588a2832b0654637871b0a9234bc9dd419581ce151462d8549032a31dc61a8c25302e3114373955f0aca11bc90441958a8a06242a4809703fe3094497819503425f545c481bf26fa22441218c6b0dd2152c542807904fa4f743e241bf8312152404b804108aa24bc0c48549012e06540d08b892faa1bfcbee8c45037e09649648b1f182a0b5c1618b87064a385a0dfc189125e06542a48097042e06862dd830704260854c898455005906562a4854b188a2a1460486eb01ce30d438f8c5b184a48b477f9755115611bc42f885713d906462ab92b6831306240c7cc4501ce30d48cc88a3106a4adca25418981ce30d46228c652332228c41a8311136905fe1a58c0882c3135c3d440e78aa6155408281ff056e039c1258c6481cf2f642a98b1f0a9a039c111987718d63e9445186e9056e309462d86dd0e3a311490596a108ca221a073cbd90a9a316c2a98c25056e1c1c455885f01ce5d4a0a2cbd518a104be63782b728f904560d789ec81f304f41a2953081cf157462240e5974e2c7a066c1b52a2e1c1c1a290391155030e2dc970922ca638c8d498cf28fe1084a2a40c181120a32054c76d1c7d029632d80a186963662041c19731cd0206a2688710fbe0bc4362881280fb49d409a80f90a05017658c820716fd014610c805117ce3194192807c80a3020402e820d00a22e243a895570aa62f04b8989e280a301740408083041a086416b80a1182a2e9c02840a180ba0204b0a409d8a9e1544082408397762c7a040c2b700b901f616b829707522d9202ec2d708b2086429c8051864a41a201bd7a91b9d00c63628bac802b433c8c485ff22d5004e86885f722d900266db977f1b9d000685c82690012403c9cb90b30012403c0008f990026141485d90b926a6057493c81911d25004e02880811e5e3e640728013216a42cc1d0848f00aa0024807806d00ba625c04e8777103a4aac6fa84490a42195c00a90bb0a463f6c01b815d02e23a4c018807d018a020c3a290a904ca076c12397cf214d00de004900f0326103c3218156802b42cc00990b50742123c7cc805100ba0ff404e8777103a112432b8df50a421df43f892ab0f1217c4004900f0002066401b92ad214e005405280a1215e02a47ed81572392006c0148a7e81530a7c1be85f103120ca41aa87250d4d028625687352e2d0056004900f0332000495690a701023cbc072815d01423f6c9c58015215e072cada40a182ba002480780811e5e01c40b894871d2642a401880c500f90056004900f0332000495690a701023cbc0728015260a4e2c19390af05764d2201bd0b3002642d41d0848f1f32014402e83fd013a1ddc40e84490b6a37d43be87f1312e103c0408f2f01ca015403680011c26) (q (ReplayFast.packedGroup 6 0x205c496806d00d2208c295855b231a5064a82897a904701a4424884f10821e743f4846b2bc6208c4d188431052136c2ae9249076224d2421d2450a2220c61d8893a9047208c32591749053258c2aa88ee9047491428b83b10aaa239a40bd415102e27b408588e51046155c490482380da01a491083c32e52247c6948928902f01b403493d9109220dca6388dc902b20544b747e58fca578a40ac8d9124e01a440a8965076224fcaf187e70f3611ac2aa88f2902b55041d8893e902726a41d889451026151c4b5481380d2019c49695e30a961f9c47d879b2801031e4d1806700d6031c40a8e911d2e56dc2f98e9c818f268c409806700d63ab4adb80c6902b019c2fa85f71dae19bc751481380da019c9b88e989023183cafc480b840a2422401c949100315144a547f18b9a1f4637f80508c7718ec01a47b78dfe0adcb0a84b4816b01cc03a80b5016e3f0a2eaca7f0baa0cfa129c02b0b92094a0f8c21d03e2094e12986748f675b3c1b887388f470bc425a47a1843a1ef233ac6751cf219e23cfcc5b13da26cc0d78a748f1308345f34405880a1ce20cad2cf0d8a0652317c62f18b51e063748701114622a43eb88771f960bc23bfd8072e26405a0cac2f103291df62d7863114b50e462ab985e81070e4404183988ef328fc3188a3a8eef10b4ace46ad95b215943564775963a08a40d78a4e8ee71c5c4f647718332639a3b7cf751f7204dc82647698de63a1a3afd093211e104484c475d84161d5631888548ea718c4ae0474f93da11fc4fa42f584161a041e582f48e0b170430691bb0ce50176382805d187d1c1610587048e9315442634747955a0a423a1d5bf28e11d0670d8b488e6b042c4f64717841628ea38ac1551f911c161028bc68e070bdc25a46b18df65e541b897912d86067c52287388d5b1574571466d8cda1aaa354c60d26f65b7234dd071215a08e47b242ad855e0ab234acbe105863372346cef53169197680d8fa3026e3cf232cc6590cb91a0e341868d201a08f4808468d847208dc80e4683a00a400c11d900a8cbb26c44eb81b513b919665368b9b14c5190e1e496128c671f7cc84462fa57e328a313c5bb0cea31e48ab8a528c270b0c0dc82410f6e48ca308c5af0d05182e37a92548bfb144c32685e58e1e055438b45cf963660a22d9d343006916a62d489ed0dba1c6c443867d1416155c2a989c32dae285a2d4c6e72811168e08885a184160bdc320875f0fb9158e29289ec85a34c8c168455f8dc61a548f08723057a07fc3f497cd051114e62b08d648a4b082c01a44f38cf63d8a22fc681103109de289981c84e307fc2a9809682db16eca05403584ee15540b6827107622cc44e98a5d006a2c7a138c27704e2315a1c9c1b9106109c613b8b2907262c7c1388b5f0cc2274a1c9c55514b909de58f82770eaa2dca13bc277168a117c58f427784e20e4c5ba8b45163e2d7c59884f314ba06d4088827689e72c7c598839316ea2d141388b5f13a604340dc8ca10a962d5a1c9cb45163e09c45af86f307262cc44ea89d28727243c1c9416d82da274a095c12b14b10eb6c8883ac83cf10440f344dd82162732267cf871e910f4e27083d289770f0c59243578d9e0d5a130cfb104c112de12b96ea837f1ba40df44b581ce31d224ec19d0ee904ae34d812a89234c7457d42d38daa0b4a247c43727490d0e37d8342891b0bec92e448b8b822f22055c0ad0155121e12b936a8903095c30844638222135c09f89ef28b60cb2138c9d3163e154452e8463166200d60848270806700d4019447983fe155c16c44638aa2274c231816c88cf0f0c111445f87622ca422f89d288cb110cae987d484e309c499f827114ba06b42328b29143215145ab446588ce1fdc232446794ba20d4a798b5288cb29740d68383068a2d4ca7996e310760b7c3ce933c84e329740d6837d16be074c1388b45023a3c3c0aa89d516ea09dea498b5284e72a6441d427194ba2d7c0d6816d0dee119c59482e704e20bdc3ee87d70f361fdcb079659247909c617386e304e20e1c3fb87950fae583cb2a82f3027a1b1413b8887161a509c1398b6c84e307fc15e827108ca2c32233ca5d035a3ef496091db16e9119637182e72b462db438d8273256a596493542738aa6627a138c27104e65e2a0b6ca5d16e62c7c08482b708ca2cc40d6816d16be1c1c59f976d20ce22b413981ff15322c320b6cb7302da228c963870114262dd20b6cb3114ba2c7c5b987950fae0bdc17981ff0d7e0414380940308c222b43ff83870532452c0b6446596e6297458f8109056e119c5ba940d2cee228c594879517ca04f4232846b82125daa233cb7314ba0adca82855b14fa11965af8a5d16e6335c15b8701163e228c08487d705ee07fc2a782d888c72d541d88b4516522c7c22fd54116a5092e323824a888f0d2c61141a185ce068420c443b8dba1c0a21cd5bf02ad10d6aff8d62886316d47c4442f827e535ca18442985be1b6a212c67d2981106e3798b2681871a6437c95c9018510161b882e72f924eacbca43fd86c21be439c869919e20b9c1fad7a1045d0fa6af3990a875b06841fd43a988be2dd21d0ce9b13a50e7610292912f550e6eb7186c52dc90d567a2870d1ed90d1e5648d628653105478a41319eba04c47784315a56e2142063ca2d1dd501fe063807e8613584427942c18f66) (ReplayFast.packedGroup 6 0x5e47238e83316a112c033800b00d6155c7378e45026e129cc49822880930b9c1a097910dee0b14036806700d6437474f951d1b5605c4870817720c2034404580490a1a029c04f898d1842245a068c06b20c201b486e80671d3e034404f89171016316a0bbc06b00da43740338e9f008e034404f8997104625f20adc10d1ac5035633386b50e45027e77c90de8097012c034806b013e26b44a6894525c21bbc4bb40d188f650fa04fc04b1322023e4d6856512ed012e00686f300965fd4047809f2c165b74c3980d506f2034206ac66f0e7d034603280bf019e378204fc08f00960034034806b013e378406a815b1f820344c1e850682b701ac0348fe300d201ac16b8fdf06fe253206ac04b034a5fd4aa1409fafea1bcc39f866f2452069464598c6811f012c379800d011e1cfc33796dd24521decc63408f809605e424297f50de6019c035960b2dba0674ad28e9f05f21b6c335854b0801012e006804b02f2023c00686f300d201b40358fe90e7e0acc0fd806d00d201ac7f4800d011e483c0fc91a91fba4c0c7f98ffd13461bcc034806d1d0e1c347fd85f71ffd023e006804b0de601a4036806b2452023c7f48ff923521cfca9492111fba07b40bd82d51fae3f347f7823706fe2402047c00d02f2012e379806d00ce01ac75285d70e7e012cb059229000a4844735404b8de6019c036806b1d4a1cfc2eb920f318e07e43bd8edd31ca3af474383011da60b5c72785051d6a398c483400d80da019c035808f0a96012c0f883351d4a175c006960b2dba61ccbac849d004e03f43998262801b0ecc04783350bae019c036806b1d4a012c0068ec72cba05da006c06d066a019c047800d1dc2152c02581f104a63b72006c08f00ce01b419a804b0bae2b2c76383b30a96056c72781f11dba099406a85051da63b6c9e78ed1013e0034abf8da4813f019c036806b10f23a92006c06700da01ac752800d013e17c430e860d1d323b7c2e9822d1d164acca4087cf1d6a08ec1648e7b0082035c9c943b38a96012c04783350bae07c4036806700d63a9405e80bb24b2009c131913500ce01b405e85d702b6393c76e96831d8e0ecc25584731da50ece03680671dba094c77043358096152c19a80bd01765fd4253837b076a0ecc3f294692b4a19c4b9b433583e2012c2a5808f066a37841da84570de6155cb05849d1c89115e6f0806700d62b2c75084a929fe4b7422b44a980d6019c6f0815b1c8e3aac8dd8ea308e7141406a4457a4b200a469c43b5811e37840f8804b2dba0ed4973828c876b019c047806b1d5e07c4b6e8eab0096152c1298ea0866b1bdc19a43b383e25b74025854b011e01a40338e671cd2094c72d43358096152caf2855703e25b74025854b011e46ec22b8e4500520cd40ad97590766205440b894a8767019c7668ec51c9a14144b8897b0ac225ba19ac1f12dba012c2a5808f00d2019c7338e6904a6396c17c8e5884a71c9c06a89970aba26220f8c04b0a96023c034806700d607c40cf81a50bae395caf292290b0507c62a5804b011e13148ec85d724b251a400280270db61614033806d00d63a9405e84ad095221fc12989a28097155c2a5808f0766012c37997f52fee391412a8473066a3782025c3b30096152c047806700d60ed40f885891bc23aac24e86b70dee391235bc08f00ce002c035849b2a4e3a9c73785910aaa358c46d810d18b5162619b825502fa549c22d41f1811e152c1d981f108e71d2c6a297472a2611ca1dac06900ce01acc018a6f04aa395a1d9c08f00ce152c036806b1d4a175c19b825502963b1c5d583b32a4e39ec2aa8829076a1d8c76e43b580d201b4033806b0e4e3b842508ed90b2225644be86b7131d0ece047806700da175c0358ea5066e3b1c0a582550a960ed2025c54b011e01b4033806b00963a942eb833704aa052c76383b317560ed6033806d00d63a9498a85891dc21cd476e43b381624a3a129d3b3046a3a62025c54b011e094c02581f1876a11741d9973880971d2c6a28453009607c2129c45b0e96094c6a293c8902f265c1a58ca281ab251c4bd834b1279023e2a58831011e03542aa806900d620ec40b8957127e4c3c493481780d201b438e881727b120ee034806b12a624ec9878922902f1b7c42688172ede248240bc84f0fd2213436f95e32ede24da06ac83100d201b406a894112fe24a4af187e70aaa21349ec896681ab20c440b8179011e1554580883b01aa0a14053848f2b710356580883b0b7601a4035937d1cba03548dd85e71fca3fac7f3864d08231044111483b8de601a4036806b2fee459c7f44831902e05e4bca4829abb201a4036898912c225b437093d9243e22cc33e8681134e35144d0481782f2152c40b48238ada25c240bc06900da26444d68985102a5064425884d1102232417395310682509c1a2828505ba47a4c5d89a2902b01a4036806b129a26b44a28985238a50c2245c48b060d1ade33e86b690271fa446547e5acda5a1492c47358e4e26b2103c8130aa2204c4d48735125a4914289854f0fca151410388cd2d4a2362103c06900ce0434a0a820711e620ec3ce94008fcb01a403388eb11a6255491594008e6b204c4d492450a1e248c46a88ed02121f94418416b80d2019ca00873502d5204e4c88813135201a440a892d102e235c975884f0fd2578c1d888ce902f)))) (q (q (ReplayFast.packedGroup 6 0x5ac48989232bc6068449d416b80ce01acc96409f904a05ac230808f001a0adc04f892312da585441d93231225027e00682b729a1023e047800d056e269404f93ea811f269400682b7011e027e0ec8884811f023c00682b700da01ac4cd895d012e19f40ff86670d925554496408f801a023c034806d135a503445188470a9205c44c2408f80d201ac04f88a30fc6023c1a28371065e2512047c16f1346027c4518883108e1f8c3ca804b00da01ac4d2808f0b6a199c33e854d12ba155ca4a416f813e228c4cd816f02ea5e54173946309a6211c034806d2d82156c29f852f130905d6006804b06fa1bfc0bb9463064a5454b06817482ef0034025837d0dfe0bac0bb960d1c4e02e48d24177801a012c1be86ff064a05d6033806b02e905be37d806700d60dc41bb816f28c65e3417c8175a4f23a7a0b7c37706f20dc42dc816f001a012c1be86ff00d201ac14a84e325020c947f0416f89a600341bb837906e20d1441a87e30dfe01a4035814b0a8a05bc17f81750a2a05dc10f97411a2e0ee4277832f127505de034806d00d643acad28fec82eb16e400682b700da01ac3248e490c4a6104c7d90ec82df003415b86ff00d605bc28a86493082438a0b7c06900da44b4ad28ff6811f01a4036806712d624b49ec94012bc6261447d956f1289012e0068049129a228c3f188830096023a0b5c06d00ce1a04a1a414b908e1f8c034806d01a2052caf1816a8297211c3f1893b2bc60342047c00d0dfe0b7412b89452bc612d2025c1751146220c42387d70f861e54034806d04ae2f9449689a502ee24640b781ff009623ec2a8814f029626444c28b7b011e14aa025c06900da019c035940105e225ac36486670aa6012a0b7c00d00d201b404b85570a9e303c4c889ad0a9205ba0bbc06700d619fc048827c82eb251445187e32bc6039c006416ba7b224fa068c06900da03420b4c25505a2189a08bc911122650049ec88e30a962452068c92327b2249a04fc00d00930adc383400d840e2534024800d12310126024892d0123081401a4049925a0124045c2c300690126068806700d609e43e2921505ee042446e400d801a01b404580490122045c47988f511ca23bc04f918c822f0124048808b040e045c0b4897d12924f943c987e12bc61ac449f4169840e2534024809113522644034806d27ca06d43c9879b243e1ff4c16852a822f01a40368067124e247462d8925036a136c0b4409f909e1fa4af186b111cd02462a6806900da02443c9921f0fc205d44d480490de6022c00689272bc624fc6e0890d2f2a5e4499196c30686579c08d87b28123003447d816b12d50126024800d11fa081c4a7808b131201a4036806712f6136c0b481ad11c1012608b899100920244068809f02ee05e42a6896282f3027c034806d00ce4f64427879d280224b20bbc06900da136c033806b085e304c5e78169068a1a1c0d6974713e905c6a1989768123022c4c2809111122134034806d27b215344b540919352022c034806d00d602440b8962d05ba268c13a89850a1e05d69ec896a82e301a40368981286625d2048c2dd109e1fa44d289a9040e01b4035962d0122268c5f186470b72153c2a6942b2e71045e0688207011601a40368067022e26244a781b502d2136c4bd416fa832261208bc06900da01249f28793243e506404fc9850117022c04f8931013e26a400682070a8a239448e8c5b27ca06d43cd87fd27fa05ba04fc08b135a027c4d4800d0a8a1bcc08b8ca32f2a5e441b882e726465b0c0a9853f07d2093c3d98b030c2a414208bc547022e027c1038171126624ec9f281110f2e20dca25893c822f151c08b4171af2a14d4b614117840e0034474808b11fa151447a89a90de623b44ea88cc813f03442a3811700d2019c2a28c5b013e358a08bc11700d201ac9f287930fc2578c1978345011626a4498816fa7ca1e74431901f2c15045e290800d040e01a440188e9123a578c3f3879b08d62342045c2070116253204fc4a32bc5022e04f808b0e3201a403580d127ca1e4c3ce87e1286215244ae80d5128a0eb44cd40d58dbe57aa068c00d11f5027e103880101161c6404f8549075a15144ac898d0d021b7c03680671132209c23b83cb0a8e358a04fc945069624b400688fb24862372048c06900d62514a18894c811701242a489a5011615144c8408b801a1c6402588fb00da01ac9f287990f3a220406a404b8cfa2572024c207129900364d482070aa2152c006804b058a1bdc17380490aaa022c04f951d0121027e024804b01a20cdc4a6800d00da019c08b8ec7013e05cc73d409f80da019c04f411782f2034606892790bad0346045804b05ce1bdca8e85550a9600341628049012319c427497388117022c0258049313a0b9c37b854b001a0b14032801b005227dc1b7814d00ca155c0488e45017e033c2eb4091829a006c0589527012205f2063c6f70999022e006804b0092152c045894d00da019c93c85d7066e05bc7638e7b013f0dfc16b8eb48117003402582c50092096417386f70a960194a8e86712e72377c08b84e88093012c17386f70a960034162806700d60d04b58833b00920bfc045817508963aa438685571c8a46eca9280c68117012c006854b058a022c92f82190b76155c33a408b80960b9c19d800d0a96012418096b106821bdc162806700d6) (q (ReplayFast.packedGroup 6 0x228c3eb83f5012e07fc21dd2bf19090fd6073804911461f5c04b81ff257e0fd416e88351922325c6ab822287c70fd4073804911461f5c1f1809703fe037a1f1c3f507c632441fa80e70092228c3eb8439a56e4b021f1c5b9085207fc2f683e307720b743ad80e70092228c41a82b72bfe16e4277920709a623c4b87442987ea039c201c049114610063eb80dfa57e037a1fac0e70b720a541fa85530092228c1ffc7d703fe4afc15b96db06e50fd6073804911461f5c2dc829503fe4afc1fa86fd042633acbd786da87eb0adcc8885533252250ca668938877f0b9c12b835b07e90ed63b698590bd90ece02488a3056e1b7444396190e3a36fa1d6c1911a9d0e1610a9623012d0dde10c810486e710ec35c86c50f990dbe1328685096a0dbc01a867f056e5db438388a30fae0bc416f86bf06e604447608d632c7a332a1b9c26500a21bec57b80a70a9209169e8824486df532cb7842458b761b6caa3824509d100360069286828300340a04343801a125a19ac00d24f9005e0068016865f00343a24311801a1d9a17ac00d25510b762dc86490bce1bf44f28f4885671bf42dc82e731e108c600393890caa0acc04b956307c618243ad82e70dfa1b6c3078231005a03f404b823105ce5d5c23e942485ab0dc403d42b397ea1bf425b84b508b20b5c01a8205000e41a2136c10d0c5108ce37e984b04661882107c3cb04161a0417a86c90d961774b3c820e84971f8490f813f08da4fba0e8cce5270233320d2c81326ed067e0ce819f2c1505ae0b58daf1b7e074445d832306ce06920e8ca2b1b7e2d5c6288cd503a22f5c11282051b0a2b246b0824b0a9a36a2125cc510de63a3cac687d70ab65adcb618c9e83a328ac0b58daf1b7e31446c281d1193e106c12586b083a30b84aa08d610aaa2b840d68109244a0bca0b5cc51029605ac6b083c914561494b09416b9b7e052c62881d10a1e36a45158b570c7a082c0b5826d193e46d42aa8ae084fb089466a426d9b7e095c9918cd50c262f5a0b5cc511b6e559c43887df257e327cb61837102d507462a68da91b7e3144ab8862d14562d5c35892e9193e117c8da826d1a59052e6df814b1b7a088c0e8827d03a2314413b8daf16ae082c5158ac91b0907463798c511b5207446d78353145635844ea8d2919a9074662881d11b6e0acc28895710c5a2f145ab42b383a236dc33d983f1ac231443e98a2a83a3074416a8db31b520acc64f82dd1ac233543798c5113aa28aa16ecc510b9a2d5c928855309850ace62882d51b6616bc379837305661444ab8862d16ae082c018845f0aa634b2018c72100610b56325840285671bcc17383712d86003c19081a31755094e66183108297052c129427d8a9a35820a5c27d0df6045c173814a84fb541415b855b04fa36a41598ae114fa28aa159cc5114565c4ca16427d8a9e327c16c82b318a1094e116825304f90b266b096d715c109f664f8c5104fa130c04b82b383fe4afc3ef88ad2332361213ed1e103fe025c6d78279b1d600d2136c55715c1094e2ab8c5115c25b5c2a98d60845b1bfc15141fb840e154c0fd42078e02228c3eb92bf12f22a3a0fdc2b70e02228c3eb92bf193a4bc464041f98a9e025a0f8c43917c9076608b876114e107461b391750646192c0d2c6f30e762e546a48dac82f704342b841799c0e5bd20bbd0d70f5609b483441758bd252dc3294171ae06193a0b7d88f05ed05ae7d08baa82975f1cbd991be822f4e0cae383672a0a22fc37d945304ae0b9c39792ad01564e1a068c15902ae006c2ea408f835e3824a75406da7e609541a283850fd501a638c83fe80cf07449e2404b896a335cb4d400d801a012c032c8a30091012e00682b70e0e24b43f195e3128a019c42387d70f8601a4036804b00ca023c0ff82f10d96151c068816b0a5a255a068c06900da14b448a408f80ca003408b806680cb154c033404b8096019c45687ff0fae023c032825501a2113c512808f0a92027c12a81ff05e20b7ca1396af0aae10e2068c0670a8e003403380d103fe045e2aa810481a3023c3eb8067013e211c17886cb01a2257400682b717050346034806d0a5a25fa04fc3fb03fe0bc416f855300d70eb420c4067813e019c4a9854900ce01ac45687ff12ca248c42387d700d201b408b81ff05e21b2c2964067813e211c3ca806900da019c9ec814b0a920344a00855711e5052e0368069108e4f643ca806712ae2484a00854b11d5045e047804b077e052a035c171022e07fc0ba816f03fe1f0c025806700d6022c13c41758f86012c033806b122609e4161890482e31f0c0258067133605c448994fb120905c64cd87c30096019c035816f19a653ec47f416f922201b4034884727b224543ca806702e9045e423879500d201b403381170f86012c033806b02de248cb7c890482df01b4034884727b2003404b85491309027e0068461013e05bc0b88177012e266a0bbc06d00d2211c9ec87c30f2a019c0ff816b122a24440bad4010a96238a0b8c06d00d2211c0b793d908c205c40068097020a152c4bf417188c205c442387e3011e012c032806900d624a406885bb042a084c0d0824d123650c449883310df610a20b8c16f00da01a442393d908c21f8c3ca80672bc650040b8897f0a9623e20b8c08f00ca06844a2416f88c21f8c3e1808f001a01944b3809703fe) (ReplayFast.packedGroup 6 0x18c1d2854f0092228c3eb88a501a21064392840f02961b7407581991ebe039caf9954f0cc2293c95f40ebaa0a10645bd81a30df60d9c5fc84610ab6587415b86ff06fa154c1ca811d0a3203ac7dd8f77209e0a0c9df8ee6874b012445180d108321c94031840f02961c7408281ff0fae1b741b48887070b2f7c95f96a286d304140ff87d70dba221c1b0cbdf01c34afc654400380060384199c4190595066658e862e8007038415b80d108321bfc39e81590df622fc1b395052b8e4144a6f864f0a9e0ad405781052daa22740019353055d03861b382b70e0e228c3eb80e1020a154c71480e7006a4adcbb440e18ad603840cc933907290a7e23d82dc81c31be439c80e100461a9437c87390d4615ac20c80ab0b09038620c838481a303841b0841904ae4864533829f01a2055c013825d0a9e32c214fc0e104ae48641b0880881c3106407083330d6103861b08bb508321bec6e0942080cf2bbc07395ff1ad5018eae394d3053e0abc03188bf0d55018e34f806700c6008cc3a83670729018e070829f318a223437f80ad29064e0c1b485530a2a018a1b4c76b0209038607082af855e0e92070c4a100ce0ff403380e129ba128a033d8c5056e541424b8369080e019c9b28219209e1dd484f44a3aa0a0d9c0338394880f092444698c5053e22fc24b86ff080e616428e8ae686d3125c20c80b316f50a7e14f8369092f153c5334369853e1ec41b483fd86ce4e0c05580bf0047008c00c87a086671ec41b4836127825f8c055974e853f1be4c6284190dfe0df41b395052b8e63a42ad849707fa5874251887d16de0ccc14f44a3883263141fe84972a0a63a41b3836906fa128a1fed50507fa3e840f88c0e8947156c37c86ff2c3a2b4c14fc51d01d70adc8a98fbb200257dc87780eb194627d414f8a7d25f5125ea8288bf23da10662a48367092e152ca8285810afe10642a28105294a61d43b88394893b155c53344978a9610642a48376890f5f5495f96da88fb19fc57b44258df229aa20cc54b0a8e151437f85190a8e047420c81ff0dfe109415b80490df654147bb88a30a6217843eb86db08f70b7c3d144258a8e4ada20cc549012d05c637f82ab02e10f1e41a885b0b2a584c61e43798de227a2009c0130bea17cc86443379b7e37446e684311a6d0b7637d8379255e1cea0ddd91103750a3632698a4847f3f1411f41a183420a3417394631146012416e86471af90a361738341048654c41a29795034223140358eb92b2635fc39594890d661aec9ff8d6e83430b9c03581a1084a0a3412183372f2a54c41a2854b18c610642a28ccb1ac611ec33e88870d6a0f1a23dcd151a3a2ac43768689036a3e2a20ccc6308fa31ba1e3c883110e198c3718c310d1230e219bc3c7012e0a3419b825103420b9c035847b05ce1bdc0638d2b2b9d0f1e212814f02a60a3412181a105ce01ac9c481ff042a2bfca0286e50df610646318049056e22a443b83c71af631bc75c96fa878f148444187d7299a307459b8d151a3a2ac4b4e85b50f8e0884344962d2e86043c5608600851b1094173806b2712332c19d8341068a053c0a983c7042a501420c82b72b2a0af49d7828c878f0cec144828f1ca60f1a212c2e700d6357c75c842488f7346c6bc961b3235109662088868833106437b86fb1a3635e4b0d8c63323110660d08883108e0b9c9c484190dc6121c173938916020c346af847a88331b6c2698c37183a30c46378b010b6a0c34616919f2e4210920d0c84705ce4e2437e85b903fa518c0928419186e307432398bb040650ac0d0830d18562f8c6b08c6f29ce358a20cc1250dc6106410a98bb07f6121e75c8c331af1106617381fd0b721bf49c4830d0832357c23ec6e308f73ae444342dd85ba50aa23bd22f0d962082239c73b17f23bda187c6bf05e20c3a236c3d906c511ae2709358886b080c97a43bfaca6025a1c2c48705560adcbbc8af885571bf42dc80e707c60b9c36d823104ca0e1415580971626152c02488a30fae025c0ff82f10d8a229415b86dd03222a4a155c2ab070b16e41c2940b0462099416e8434870b0f8c2dc86fd052a07fc1188265054a039c15b837304ca4fdca4c968c84630f8c2dc86fd05ce1b6c1c2823127120ace0fe8cea84630efc07385b9070a0a540ff82b705660efc16e86fd07c60a942dc8385052a1bfc17386db09c2137c33a92f50462080a1dfc2dd07c616e437e8385077e502a1c2c3850557049416e82ab086b1bf41f183bf854a1bfc118c32504610e1609282dd01ce1bf41f185b905ce1b6c02488a3106a0adc04b81ff1ab65bc4aff925f27a213a42a58a6485675e041b942318dfe08c415942a5877e12da092c6fd0b720e141f1938905ce07f418682dd01ce0a942a7812483fb084c0fe41258dfe14542ab82e700920adc358812508d610d42368abd159a1b4c5f8446dabfe356221ac435159d11ae56b96d71ab904962c18557009a0adc0928dbf08d6286c7ba446b8aba11aa092c557056e04942b2846b886a1ab2092c6eb05ce1b6c2698049114220f48cd850b246a04941a28321067a03f4003965a87eb2f9407e81e9038e576a152c097000e1bf41f192ed012e1bf42dc83e327120b9c16e83f50db60a943b544579d7257fc99543f584aa4c8418382d12dde39121f1c3f50aae0f8a225cb970cfe32ba1fac0e70092))) (q (ReplayFast.packedGroup 6 0xc6df840504de2f4c5c88df9160d09be1d18dbd009222ac42f88a30fc6000c6df82b70846326c56d8d8107660b84b3b8765285e057c1378330880b2e043db8c4c872f095c2dd83a31b7a000c6df8c51193e0e5c16441fb874636f40018dbf0dce0adc0fd840183fe0ffe2a9810485930e8c1648dbc87fb05ec42d43a394562b841d88c51074636a48da8c9e87473e0c11192450a1e45d41918a2b023a159c1d143a58212043455f43a38eee3ec41c68d868713082c321437995be240c6d34127824e2f5a167c71909e636da141c5c9004e09641768283059e5aaa1b9c55300c90dbe45188ad0fae1ffc17b815f24650d9e11e803486c349e41484349949204346bf4339a3c2328a06ec0dd260d0cd66ee86891bc90cce6fc803485ab042c5d442af8c8e2a220b4c0b51a8a05a2143c0b502d101b6173806c81131c544174085810a022459c82e706da509c990814d26ad099e6c88c5a81d747745b185c113f9019e1b896c327061bec2024065850e0adc02488a30fae20d4032806701d6099c637811109262cfa133c065009252ec45140eb83de019414380eb0e360abc45e8c6e81d707bc03285cd050e012416a88a280cf07bc03285cd050e012445182d50e360abcb638c6e80cb0adc03380eb00ca57fc07340658dfe12d41438049115a1ffc37f80650006332c0758d63036a0e0c1c38299115221dc45187d711420adc13397431aee00d46b889690b6a0b1c374838919224afc1048349097a080411b86030c0a1a2c1d1833481d707bc0738ac703de1bec02488a11146099c075858d091a4bb2075c7d7066607fc07585ad152a2bd41bc8ad486674afc54a4287850e07bc02488a30fae16ec13386fb2fc207fc07392bf1ab60bdc17882df0db60ccc71a93232de21524589433384ce5f840ff80e70092228c3eb81ef05ee4afc71a804911461f5c13397e103fe039c00181ef05ee044417886cb00ca1bfc6ad8835264613bc1dc836f14e50a7e2dd86ff2fc2194c21a4267855607bc14f81050432012445187d703de0a7c08281ff06664c8c1338721070a0da2133c9d904cd0cce0f7829f020a07fca51804911461b74186c887055f1c8438d8d5b18dd0a7e0f782870092228c3eb830d053e0aba186c1ef050e0124451806705ab1bfc36e88870cf6278425a42af8e3e1b1438d8c07142a0bca033c2b703de019a14fc6fb03de0b54b61837105ce5e54af385490626076a143c04911461f5c0f78e290f6e039c0ab80352646082caa88e350c510a0e1768eec8463316c651958f28dd08b62ab962e83df07bc00186ff045a4c8c02881ef2f220194c4e945726465e5437d85bb0672155c5898096845b155c118822d03fe1bfc25a804911461f5c21d422d845a012445187d700ca08c40ff862f03de20d415b86fb0e4a1e9413385bb32220a0c24382150426039c95f82f10d960b7c277830d08de0f0c234814b2f76325a141c1ff1ab6039a133c04911461f5c15b8361048a0dcc6024231845a025c118824517be5c4cac242458e3e5822118c097190a0adc3d28ca8845b5c7c02488a30fae1bfc25a8c91257e07fc04b8d1917b635aa10dcca7110d07be03281ef058a1bfc25a8049114620d415b877f259e1b0c315972513e507be00186ff03de086c092838884370124451883503de515c11682b704364b3a116c71d0d861c6c6af8c4f2e4a28a210dc6ff096a336cb8993f083df07bc1168721043508b602488a30dba26ba0f7c1ef0092228c3eb82b70aae025c0ff81c9032907be02488a30fae0adc1168557012e07fc0e481ee845b404c10dc04911461b749a0888680cb154403241f9a0265ed20e2c04911461f5c15b809703fe07e20abcbc11796505c53940658a9e039c08281c50a8a01949c1822d0436055cbca422d838a04140ff86fb00ca0b9c2a28d5b048a5e020fcc48706e501960e2806507fe04120e2c04911460714991854f0dfe12d408281ff080107be36e888706e6300a0e4cd2f257e390a0e2c1c50a8a404c02488a5056e153c36e90f710c90716001822c83330b44035409d83fe02720b8d545022e05c20bbc2e7121505c6a8296cb17ca14d45bd40c38e3a310a025d0d702ee099c75840159bd62c8c26386530027004c00a400382e20664001804b0186153437d83672b8e049415790508333030c2cf950482e3012c00180c332225ffa099c1ff0e0503ae37f970b012d030e001804b04ca106406182310595030e00198e90b76030c04b81eb03fe012445187d708321bfc14f8b7a818754141b386fb0006012c20c86ff0aa604945bd8bf9231e02ccb868395001e47dc1408133089e062a025c003009603ac06181710bd1030e00180eb0b7207e4061833281d707fc025854f03b2030c001804b0aae106421482ca8187000c02586ff01860124ae388a30d4247dc3eb81ff27a2499c23d88ae8097000c0cc809703fe1bfc15b88bf06ce571c15581c501d6537c99792b7009503ae0ec84190df6000c04b81c51daa096c07541c58a9a066620c81d90006025cb33925f03de404cbc0960881d7497c0f740d18e7612b439c4063a946039ca378ca88007000c2a880d100460344001950500c60714ae381c9255a521ca7f934d05b1018e031800306ce22fc37d8419072a155c16c95bf28e20a1c23940d1893a000a031c5550007000cc7486ff0c9e) (q (ReplayFast.packedGroup 6 0x19a06bc9df178e35ac5c295412d862e4a033d5711f62019a04acb8902222f02033c0670eee55c2033d24500ce3bd406b936080cf55c41c6806680ff067c0f440678a9e15442a685ab00fe096c2028095023a019c52b8f0284b7006c202825b149e09dc02f425b880a0254ab884070b1e1d7c111864d083101fe202854d0aa2153c04a9383080e163c0f4811f04b63c0c1b18a4f0ebe01fa12dc54d023e55c49c181e90aa210142a78095080e163c12d840f0c9a3c0c20cca4f00ff423c74690932132122403f425b8a8a1534274854f270607a42a88405012a101c111950f1e06096c527875e84b715142028095080e491437980a70bda0b5c36b85bf2936096c86c8a72880b1014203c5450de601042a68ed5043a09dc3b64405880a036420282ad080e491416d4407880a166c3de96dd080e02ecca044078f7a0ab4379986325ba02fa202c2910a9e15449d743f9817e51b4c1d43e5865e20321f1c5b90c8e55fcc23820307f10f3e5f18d968793151402d43bf8dbe469a1d2c1d3204d0e8e42d978515f50e5e17d95ba86fb31b46e942cb85961a9a035c2e700d50de6b59953686631c740f743298a92016a18dc2c317610a867af81ef8a96016a0b5c54700b502462dd83b480b7016c2aa805b0aae15446968da90122088c0f78d6109763612048ca2b1b0a05ac66a8091076235546b08c9f2a82314213ec3d907ca58da13dc5130e2505ae6288d85145609f40b581ef04f6016c52f91c3012214446b0427d84f636a20b5c27b1b5205ac2928a2b04f607bc39285832ff642740dc9335209907e61a5855e82d709ec6d78da9012205ac0fc822306a628ac6b08a5f1b0907e6048805b03f22f5c2ab8d2d02d61c946d4837d04fa19f46db84751a8a090c64f834b034a361213ec05b0122155c6d48d2d096605ac3718b491b0907e613d8da903f218b401a82050c2628aa0fccdaf130e09ec0fc8dbf04ca0df402d827d006a08149a38c9f058a16ec9c696512b72080c1d392f513ee624c1a28687161e64d213dc55100b507e639281ef82d602420a5c20505861b8c1e79190812302446db81ef029636f402d8557012e07fc02488a12336228c44187d718a234b495f867d05e2327c16f97b7055636ca0f7cdbd00b636fc0c6c55503dd052e0c68dbd0122016c392814b0092228c4348db71b5e18e42ab8d2c831b36f40488dbf2f2e36dc2798dae824f4b1c45687ff1142466c45187e32f3e4874541955925c602840c682a10192126443a4091863636bc02d80911b7a012445187d70aae351404b81ff18a24afc64f409197ae024402885bb04fa36f402488a30f8607e404b81ff24be19d4093827a8637314402d85cd1b7a00d4c758557098502460488dbd000636fc628831b04ae0ccc64f431b9b7a024402488a310d20adc0fc82d903fe559c6db41f98aae016a048c1f90122095c64f409198a236f415b832700b636bc0fc85bb32220c6c6de80031b7e4b1c3b288a303fe20d416c980b0aaa029cadc83bf0f1a0ee432980911772566462941f99b5e0c6c6de80031b7e1b7415b92c711460ca419381f8865336bc18d805b1786327a18dcdbd00b6155c04b81ff000636fc628831b1a8a1fb464f431b9b7a314402d8557012e07fc0018dbf0dce36dc2aa8d612d3a04342d440d58d021c64988863301a9063e2dd937d0cea0e9c229801f031e029a167c3c90445081e45687ff11461f8cb8892e32546536a02dca2b040e1534628805b2e263582164c64d02bf1bdcc52405b9b7a31440af820700b6088c2fe8daf05921734103854f09850b26164805b02961c646b096e51b090b26103805b02961c6437b8fc9006a18b440c426f835a4ad407c992680b7016c6de8ae118a204240af804911561e14137813a80b72b84103854d023a016c103840f2a32017c03094d31e06006c05681e880b7057c02d8ae104df06b466a405b82be081c287811d18a20e9402d870d081e534c993959d1e3a0ca478b405b881e3c3c0e7935523a2016cacd8d86844b0b9c19d8251067a59949c486f703b60c6c24698bb28c655fc07e9464840f081c0af8cd51b522b840da826f097e165443187ff044a0e1a103c2c90446081c6de826f18a22b84515810902be074c66a8da9036a12fc2c18f1b023a144482642c9881e02a2137c2070e4a05ac6de4207840e1bec0af82b719aa36a40668ae0840f36fc0af8ae11b520124455885f19aa06d4a178d8483f707b49e88e3c82bf057c2a7820703f6057c12b83a31b7a012445187d7000636fc38c8541020a07fc17b854d0f5a4cac44341fb83f6081e1d180e71b7907ee1d18dbd02be153c08281ff000636fc37382b70a9a081a0afcda9074636f402488a12336000c6df826f02be195c164971d059e36cc1f18dae82bf163c1d18dbd000612fc1d18dbd056e000c6df919d11820a9c13781fb04ca0124455885f11461f8c3738c51193e2b844c182e12cee1d941a8973309a262bc0af80cb23aa0cc2137c257059209bc6db42c98b1e0e8c6de8003097d09be1d18dbd056e000c6df85a914fa2b820fdc58f074636f402488ab10be22848cd80031b7e0adc13784bf03f612041bc85a92e3a29f456e41fb874636f400183b304de0e5c0fd82c8872f31bc33f8b8084df0e8c6de804911461f5c001825704de0e5c08281ff090e0eca137c3a31b7a) (ReplayFast.packedGroup 6 0xa3a0c9cbe50a8e616c0c981f0830f170c629412f862a061c103812f020a0adc02481ff114621a4ab38cc504ae351a097c555025d081e1038315190a353c19980e6840f061c18a80031989061e097854d040e0c5464280491146211c0c3863b062a173410693232f2a04f46928d352946039c975875100b607fca2b8104840f039c31d83151a4a1bac2928730830f0c546a7863b048a195c0c3820701cd0a6e19b8c5a840f4b1c6fc82e1040e1d920c3c187062a3212122c1870e4a0c54196871909e5061e37383150b9a061ca518d470b6216cc0734187862a04bc1068b39068a153469288c71a6904be15b82a10f4a04bc0c382a1062a09146428719041a0124450919b1146211c43482b7062a0b9c59c8255284e0d1409e8d99100a1a1c33b844327b2016c2a5810503fe17645df8759156d09160978065048a061c1508049115a1ffc45182b7062a2da4644829b05ce58ac10685750c8904be03282a1062a04bc17a871929c10bd618a85cd29465822097c049114621a415b865f0d761b04097424585420adc3d2831505b20c5403282b70092228c43482a1048a1734a518187108e08340ff86452ace1764a268c831a9616b46a082e717ca514c37e86db027a0a145b883f51a6652b402d9907156a4bfc637424585420c540c38257056e1e946424187830e0c9c02488a30fae0c542e682450e160e120c3c71f0092228c03283150dba061c5b4888685370194677418785420adc3d2871f009222b43ff88a12336228c3eb8315041a09942e686dd198a5564b8892e30142221c24c80c9030e0a6c4ad82f52aa22f7a097c04911460f2c546812e85430c5468c83152d4e012445286dd05420c5408281ff056e191402488a30dba4db219dd2d906c10cde3e58c1e865b320c6378d4b1bf22cf2192d519238e2ab218ec55319210c562ab8553256e039c02488a30a4a18a2165c34f06a22fea106c7b70fe2012445187d710d20adc106956717de095c5cb92bf01cd0ace8cd844685631b7444396192fe504a636a8128855f154c1bb427da5062a1a13bc27d169d09368bd9178844b2e7c19b414d85ce152ca13808500b604f4986924b0fee1fd4423919b2d2214a2060c14d04aa122c183867701821704c5941fd8dc622ca0d0c4d70a0103b6088832c818f031c00a8d6b0aa60684111854d18ca1c6ca518d3b01da371437183b119c62ef451d41a18aa6528c0d0925701db378c15b80ed1b2506862a98d3b1bb2068420d8c651bca1b8c525816a83433764a518de30092228c4508883233603fc9e58de481ff000c15140ed8e36535200ac0c705ce0054076840f01fe358c0d08d710b6a07f46be82b70092019437488a3115222846bf9593110621dc8cd888b2f3a5edc30098dd068a19f49498669067507f600a81a11ae203fc6b183b11996106c6208d7f0d4e564c50b81b90562155c2a5824c83434e24173946303fa0494b3494f11afa53f445d80fd034103fe00a82c91afa049400a8d7105ce35f40248065114622846bf888323365edc2a78eb881db031c00a8223188203fc1128d710b6a09dc6be80652b2603b213bc00f0a9e15146bf824d9a32292c02d4225a71204946be854f07c503fe063801501fe332c38d938905ce358c13b82b328c616e40fe82af0c8e080c6bf942b049a35642ab84bf044a1bbc563834525990ace6b18ccb1ae2106c6bf86a72b261bb450b81b90f220ac402d8557029e0682158c11d256e3c7a13bcd631afa0adc024812500ca4b3c4508d7f2b263ae48cd98dd065103fe1118015076235f409280031ae2564c2da80ed9a0a356200ac0150eda0b9c06b80ff1a560d4c2a680ed0a8e09cc2c184bf0aaa0c9457483a484e71bec1b8855503b503b62a683530aa60b9c06b80ff002a34aca298be5048604f40768029115e151c02d84bf04e6353445b866484e712fc02d82e70092228c45088a5108e466caea82732e3a11146a1427380b612fcaea973d2f1103b65f283dd2712035c07f821503161a4c07786cf2a5610fc2f3401581ae09cca29835b294200541ee85ed0d9e08ba00ac0d728a652842a683b106b611b42048d230ca651741f080ed05960052139c36104b6093cad6425bae7e4aea07fc2e701fd031e6ee80c71aed03fe10982512fb6514c07f40c78aa6035c12d841b06a637cc2a68de71b36088c1f882e70dee0eec6a386f11b9e131cbdc8565224a51141a280c684b737c425a809703fe09242aa8af70212290a124d6450091035e9c482e70566518a03fc1ff04e5019e2a38f5f00b5012e289850f001e012c5248da10692550465a8787076233bc2a881ad15f9012e11183c31a9d003e033859b2dba1bcc39d825b00ce144c111850f080a0ac41249211001e1c3402595192a1e63343b6805f29a6006c2a8807f15724e9c18a80d713622934530838914d1012e9378066801f09249c198732dba019c28785450de6462c3038357001e49d413b85df009509de12486d72706019c28785130de60c74447927507d6012a124c06724de0922007c60f001d092637980670a26143c13b873b0a8a092402582f90db6017c00d84e88097019c289825b04461bcc39d96dd0562546420296c30a1e462c6c391fb2b3e101c025855113b5101e8d48b51318d0926033851304910ac637982b12f46462c17c83ae84ef377c08f425b8b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x6004919836f069a0d3c0d8852d0e5a10743c04189812a00d4102804911461f5c17b80e105e21b1445282b70dba06241d6961903225bc40888ab68313000c04a8035040a012445187d701c20bc436586c5114a16ec36e854d0a8e016c1d681910f5234d2070c0030b76005cbf081eb0dfe0a4a04ec257000502560018017006a0274bf08bed14e6154c0ff8fa5012a591204ec10503fe005c01a8bed14e63e9445187d705ee04244f1406797da0b0c67340178006170437e80170db2038403384fb0d321514c778e2506e61c12033c12f0556038400b82e700ce146c16f804911461f5cb048bdf013a0bc207fc12f1ada332c61782451585038603382ab032a005c173804911461f5c155812f01fe0b640ff80e1031103fe00b82e7055604bc02488a301fe146c1b4800305be1f8c3eb85c10dba32a444385550a962f7c02d92bf03fe07c4121832b1992135c0e440ff802e0b9c02488a3055604bc0328ca90e3e15541b440178556005c07f81958dfe299c02840ff8a9e0aac2a98065025e0124450919b0006170407f955b0d0e379498c955c81ff154c0328003002e170437e86db09a601244518847055604bc37f805b2f2636942938529088604f4ad98be500a1005e00b854f0006170437e8107032a03fa083c6db26420c1c083973a832b153400b40ff8556005c00185c10dfa1b6c2698049114607ec2a28abb04860adc09780650a364b3c5ef8ca90eca48740ff82d919c5005e00185c10dfa1b6c269804911460aac03380ff00ca07240ca8107002e08c2083c30704aa5bba00bc0030b821bf436d84d30092228c41a87d711420adc15585f10cae00d409781fb0dce15946a98973192a30fc69084f109de082425e81070eca0ef40f1801683f70194155812f0a3620d43eb85f10006195c01a86dd133e35b469f8cab1b2a31a427884ef05c208243758107257e0ef444d8201002f16dc00b41958006019c15580490b821bf436d84d301fe01940e485371142466c0978194839322848cd88a3108e04bc02d8da50a4e110c0cad3b90d0e55746f240ff8b821bf436d8049114604bc26f84e10aaa016c588871d06d1019e15585530aae09a2031c04911461f5c04b81ff090e0adc0e282b08013497c3ad400380ce1554001854700cd000e00480032f2e012445187d700ce018c15b80ff259d002603384eb025e031c00440ff8aa60722004c0670012018c173945317ca0d6c59697a12cca0c8436781fb0529019e03182ab001203fca2982e706b62f940338063294204cc08281950d9e0c842a4966482671bfc95b804911461f5c09941958dfe5c2c08240ff81fe0124451806701ce1f5c21c8c9081ff000c03380e7056e57fc57e806701ce598cb8985a913d5019e031800301fe00240339783032903364fa92bf13d9019e02488a31106211c162990717ca155c066805b027a08340338224841b0b9c02488a12336228c441831f276e365c9e58d9a832b012445187d70dba155c04b81ff0329028654b96d71925019e97597c11b390026001806300120a3c2a483b28013028402488a30fae1bfc00180ff00c612d41398ce9001219f463e8cc5041a155c0338cca84e7028402488a30fae03fc0318003001209cc2ab81c9812e07fc0e442738006018c07f80a100121bfc25a8049115a1ffc45187e30fae019c09282731c5a08346bf42738006018c07f80a1001209ca033c00300c603fc05080090dfe12d427582a300ce38ccb3140098dfe12d402488a1233604bc06680c705ce13ac00482a104f20a8e7e38afc84f319f402488a123360adc13c92f91a6a46742a484be84f313ac15b96d708ae2bd42a48278854319f42ab854b281e353c69a8279aec6016a004cdf32dae2bdc2a5805b00122fc2050c6ff01fe00d413c82a1096a315415198072dae028422582c508fa29ca050c049115a1ffc15b94ef0142487432d8bee85470a842a9978085430adcb0c82798092228c3eb8003006a1b74bde8278851f012445186dd012e07fc1864279910e1b1438d8bf32f5657d207fc54f00c6000c07f8d4f2fce025c0ff8d5b18ed049609280e681ff154415b92c711461f5c031854f012e07fc2a6827901fe586213cc2b71d725862033c2b7258e228c3f187d730d60b8457b8067154909ce18e8e42824b2a541068ac681ff1bfc381838b0969033606b812480c7033407f806304e31534134c12f1c5109162e88c8c80c7018c07f812f15de000c15b92c71156217c98c92531475086e23c876484275adc5f340ff8aa204bc6ee81ef025e371409780cd0aae34ecb35933a819b000c0978de4814b04bc6544067814a536a031c12f1b89000e03280670dfe000c02488a30546154c097806280cf01940c683ff03fe0dcc033854501fd019e03280cd055606341ff81ff00ce012445187d7042618ba07fc05b0e3a012445187d70dfe1b7407f81958392221a066c37300ca06341ff81ff0dfe151c25a82ab0092228c3eb830f00b61c74bc096be80cf019403380cd0556154c04b81ff0426012445187d70392229415b86dd1ebe065402d421384260b9c2a38d2b04e5033603380cd00ca012445184eb025e1b740639341043503360978aef0df60adc0668003025e338a033c049114a019436e83732f02019a106c271257d081e98696ff167104be097868104f2039a0f8c28904d2) (q (ReplayFast.packedGroup 6 0x104e7b48f7b0a463c121d3c3c9271a153ca1283a71ece02c40e1440f8a9e15441fb820d0d4e15341e48f7d031238dc1c4917f088a063a203c54f054609a401a829307ee1d7425a4405841e037a125c24b0fa9100e0c68105171a076a200c46709e90ffe05f835d86ba607c0ea43f78aa20fdc95b43f9874a42521fbc55116aa084a1f8cfa9026e408a1f5d1310a463fd218cd60b306a414405c861883bb647c18c84f903b90f8e2aa818c87c3487c1ecc157231a076a1ebc2a3041612d21e9c62d02be0842044cb55011107ae1e18034824f126c7b3412583d604942ae812687a3103c1e843c5881e0fda111c41504450f0e31b8222877b18f411143b3882e088a1d6c41304450e961f88222874714842ac43918a4213a21c5c52108b50e26290845c82b314840ac43858a42496202dc45100b50e062a1805a86fb14f402d437788aa016a1bac53b00b50dce2bb805a86df160402d43698afe016a1b0c53f00b5054e0a9805a829f053c02d435989ca016a1a8c4e700b50276991809c866f095c5e1433583463e3a199c64b0d510a762dd829c822f045c607419980e60fe2042d911033101be0378084865b0ad4336432b801e1a32193c00f06e90c7e1ec846a863b171c1e940ab816202aa18ac4cd06b10c3e3708b2a85a36444168430d8b721bf400442f5a4d603e4b6942e38222524a16cc3c504450aee34b82a2856f2c7455496d3149d054608e81d302a2211478c42b1a0421c3481e42af88822b9c11142ab98b6328c58e91e084fb21447aa8bb0819f033c3a34003800609f2151c0031bc50a8600183a2853f000c1be42958006291a149c0031bd50a3e001961e850f000c5914279800655a2139c003154109c6001961684d3000c92d42498006554a122c003196d08c60018458845b000c2484225800638ba10dc0031389084e00184ca841b000c45b420980061f220fdc0031b6907ae001975a83c7000cb3041df800626aa0edc0031b3d07260018d8c838b000c62341b1800633b20d5c0031a3506560018c268323000c693418f800635320c6c00315f506260018df082db000c5b0416180062dda0abc0031ba504ce0018df6825f000c6a841278006368a092c0031bad043e0018c86820b000c65940ff80062d02073c003179903860018b4681bf000c6be40a58a9e028e001985e81430434a57409d86e201ec9c1854505ce1bec19e8dc103b6465c1899050812f000c1c8406580062fd2024c3d706c5005e19a8dd880130b9c36d400381ce01942aa80170146012400480650006155c04b81ff0eca324200bc00300ca155c04b81ff013a002465a92bf0fbe22b40248065013a005c01a8fa50aaa35d204ac55500c715446b140498092228c3eb800300ca155c04b81ff0012039cb8980cc8007000c04e800900ca005c09786ff04223794654821b0969000e04a805b0142018c0018009002e04bc37f82111952338c1a5964080c71544032400380c6099400480170006195c01a812f1b86262c6518cd918b618d490e876503be049a050c12f013a3792031c09d001204bc031851b0092228c3eb80350dba221c07382132be5018e03285570012018c04ec18d00c90026032818d00ca154404a800900b502562a580648013148402488a3106a0024a618065000602546a285570aaa5bc41d940098142019400180951a8a0024c05809d088606ac9be40a180ca000c38e80951a8a155c2aa96f12c110276080852100ca000c04a8d450012602c00b82b721a6228c42393d9027a02742ab818f01424bdc0be40a19a8a155c92f86af2a4e59fa04ec065000602546a28760812b019400b800304ae4e2404e80948013019400b800304ae4e24004809d8a960954042930d3166394c11640098012025600182570fa10026032801700061bfc2dd8d4500120a7c3298c793126080c15d8a7e80cb01942a680a080cb02740738003012a028402488a30fae027c0738065020a07fc02488a30fae4afc455885f108e0284275809d0a8e016c17b8125192e173c65140a180ca04cc0824065800602742dd991101ce025400b80a5301639242a981ff0c5a0b44032854900b6153c86988a30fae4afc65180a102c23242052c0170dfe194c001809d02da0194adc81ff006a088c31f80e7012a005c86988a30fae0a1c06f409d825e364c0018095013a029402488a3025e09c49918ca9108e371457798810651029602488a30fae000c04e80952646039c082924f0149027604e8003025e012412b88a30a3609a42a98368813b039c09782b701c203fc04e8af32bfe35b207fc049114620d4073812f01fe043c54896271929043e02480ff11461f5c073812f258261ac61d8157153d038602488a30fae0adc09780e701c2043c0c48c7b08024afa0c4c049025e039c0ab85d11951055e02488a30fae0adc073809504ca000c32b8035025e23dc54892bf0402049a087c0e7025e1af2070c12f1bca0276001809516720d1412a8049115a1ffc0978d990d0e3e1498f82bd0702338a04ac0e7006a025404e80e1040a04bc422824881c3055c04ec2af012b027404a85530389025604e8035012a0814201409d812a00d4102804911521ee415b809d01c206242a9854900b6043c55282c30481043e01a820511461f5c17882e305ca1b2c17b88ad0ffe211c00b80030222043c6b88ccb1afe) (ReplayFast.packedGroup 6 0x1864068881a80931dcc01a40478e2e41f2001c265076202fc5f2835b04ae03d437e80d700060294be395c92bce05da001c0d70762099405f84b50436000c2a7808701ea16e42f4848f0bd9000e13283b1017e03d408b804700ee095c06b84b50746000c18680490721000e14a82a301260f5c001816102da1374070407784ca0ec405f825701ea12d45f2813d003603f418681e323fa01da06bc25701ea0ec413280bf020e045c02380d703c60a8c091818880ef0a4414a8077031a0424bc341238a9a154c010818e820f0ec407a80d704ca02fc0c940f581ea007c00d83b106b6514c12782570af208340c4825104864e2418a86cf01ee0aea07ac3b106b6514c12782570af208343538265017e041c10d811d002203d2083d453020e0ec41ad824f04ae15e4106818904862f9409e854d024a199408cc553031d041e1d8835b28a6093c12b8579041a1a9c13280bf17ca054c1e4816b0232086c07ac5191ef1029601e945316e20a14128804d17ca4e2437e821b023a029410e85b9061a0fa41fa80fd0a323dd4016812506b102960ff804d096a0854049c1e3043607ec78940478792011a043c2a3031e101401a404785ce00f425a86e302661c6412b818902ae011c151832901460fb4b9a8881118a5edc1498f4903b60a1c5a4404783b6013438c84b5031219ecb9a82a1052900f6052803d261a0954b9f95ac807b00f402680a5008e0b9ca1382552e7e02d404380fd01ea061c1ab8148810f0b9ca1382552e7e5ac405a93570916052409c8186808f0294173942704aa5cfc05a804d008e006c0148153010e024c0588122810f029405a804700520b9ca1380fd00362ce412a804d010e0db422686770d0e02d462983450526064414a404784aa01340238283089e5782023c2e704aa2ce4181810726ae011c12d40a5814a078c0fd82a30dbe01340c681b10266221c432885b242a20dc25a81cd051e037c17a95fd02ae153c13c41cd8a9a076c026818d02ae5e1414a40a5814a12d20c8c18d036204cc0d687ae814b064437181cd031207ec06f80a5110e22cc46287f3009a063409992ff048e4f2c0ff83b92ac20a4a052c0df039a01340c6813303b6029411282e302ad06460268191039b0b4403541cba05a63220b1cebf1fea058c7a241c98cfa33a20e3d0492086148c7e741ab85261bc41d2921a83431c741e4407980f20b5c1188dfd04fd066e06f8195a9920a5200ac5cd00d600520c8c1890b9a195c27580c70459062e2dd81072d9a0fea0bac6fb2e0902ae2aa80df0aa215540f780ab2c3605d40ab871d034105d62a881ef02ae15740ed410faaa2058207fc0ff032a043c1eb91e08183013419b81b1017e030425a40c38e3a1b8c3918c59018505a601682592a46052e33c8129894e3d9a091cf671f8504863778a052cb24dca060c2e703de1c74060814b0069030634280aa817f0194026c04d054602fc06097952f2204f40a782430aae1554b61855b0cf60b34b1f81aa818302fc9918188817f15440f781330e32013415186df017e155c0608255284e0cfc36b834527f2055c13486870a71030602682a3031216c42ab8273017e1b7c0c7844505ce5d2c1a040bf82ae013415180ab017e04cc38c86df2ee102fe055813d0266506405f84430312095c06040bf888a5064b4c81c8816f49cc09940b387d644aa026c1ef1a8a062405584b5012e154402640ab8aae063a026c4450e364ca41ec4045a43e466c2e0815703b60f64221867311221a1c6fd813280431c7436f8445235e0f62008c407079202dc008854f0aa2048c2a6802101560a24121804d02b20114053942507aa3d9a022c4070792153c2a883f7014a0a4c0c485b50e3a056410680450cc606ac44094408157008409187bd0a9a0f2405b85510a9e0fdcc3a80ab29be1cf4022818e8157101c09183c9016e16ec05380b30afa14cc43d404583120e2c10684451ed6011400e802702410086010835b0155008605b840702461ef405f854f0aa20d7c1ff80210252344cb57801d0dae05d2094c40702461ef405b80bf07fe02e41af8021072a0fec12881750dae187c0cd8128817f07340e3835f017e093c0ea412387ee12d40ff82f70fba20e42a683c92986037a026c4070df60f2425a80b70aa20fdc2c3804d2a0902de0918169016d048e1498123031216d4052854d0a9e156c2bd837304120834c18812f03560c3c0c840b7aa0a0a4c09181890b6a004426080b1016e101c2a7820d0d4e062c36785bd0b7e0f241c484af07de06fc0e585ef0c5a180443988830862063a0e5c54f0aa24f34a7e869330b9062e26085ed08420f5425783890791048e00884c10162101c2a7855107ee15342dd818b02d217b421983df279a16ac148838f02463d1a0c5c57b094a2a720b4c0b126990046149865303d6004207bc18b02e902ce0e380ad0166101c2a8854f2a0a05642dd8627284a3e147b3802902ea03dc1b2839482b31a9c43c86268023101c2a7855107ee05a41e486fb0022072c39d97c70e6e0dac0ac8413094e59c47b341cb82d2101c37d84b5079215441fb859f0afa01340e5835d284101362ad84028023101c2a686fb308e153c2a8804d1c6e1b5c2dd95050b361674008830b055e47fc2f1804482d3101c2a7855107ee103c2a681690c4e0f241d388790cde02ec2568159023a))) (q (ReplayFast.packedGroup 6 0x25c32e8e731e061dbc2ae8aea812f000c10c924503a608a4625803d1375024e38980028087000c026804306a66162021c04300b247f4067408780060d4c263404d8a06154c2aa8003275e4b64a8783530e8d010e021803f0a0500f6126909d0a463f6201ccca318b62b3c7208d8e802300d41058ca88007021c001803d007205ac008809f04e1004625a809f03b60134008856d0265004626d871d0dc607f490f919b009a3e9c00895cb0265004622180110d0e50940c494c5031d014636f8723116646c43f482b2808b5a5c0b5403d813a00f41164011810e0042010c2d901a90046001809d002200f404f8269004212d40c6810505461b7c04e82450e46219490a81c1021d008600181b080230144001c039012e00e42a680110dfa008400182a48043024c04f826901be03fc151804500420622022c093013e09a406f9689048a004402288b28147206c8984093813e00e40089877050e131c0b5812510362d72008c0b70072024c04e80ab002202f41ee8293017e0834060985300720f7405f81890b6a154c05181fb07de06fc316860101c221ca060c0ab013a00e40498011017a0f7405f820d0d4e154c14981bf018205aa070d735096902fe14e938c816f02dc01c80930156027435385bb2c42004405e8f3707ba345c0dd8ceb22ae154c2aa862702b20a0418e889f23d64a7c1ca40b7812602740558011017a02fc01c83dd1a2e02dc2dd99112c42038421f952a81c302ac049809d002202f401c80b71e6e624c14080bf0aaa4b6c1cc8dbb072902de049809d0156004401c85530526083405b816a81bf05ac01c40b78146062401c81bf024a030418f8443016d030605180de817f00e41ee82930bde4e349a686a7000e4d2c865812502d502f6149865303d6317404f80be815700e404980ab0aa602740608687041a16ec79b9893284a497c0f6816b1ece02f412b956c8183030401c80ab0aa6027404986a71e6e497c0b5812904ae1a72060c0ab00720a4c04e81bf012603042a680e11e6e4bdcc4940e18072154c13880e10072154c00f85550131030601c80ab0aa609c404983dd013a0304b45854d06c600e40738292818300e4055809d012603042a68293013a497c01c855304e2039e0df80e182d6037e0c48389024a206c8be8e210eae111409740c1a4be00e41ee8553284a15340b581251036049c8c391631dd211c406040d78a0a079a060c119007102ae04e80930526194c0f580ab2b721a9c10690a5018227f493085ea81830a4c0f58653006a45dc1d281c5040a039a055c29303d6194c92f8409013e030405583f701a3543c7b040c1852607ac32980bf898e0a1c8b580ab874a076a04fc5530071027604b8038812700e404980978aa60132049c1330e32084425a82a3007200d422f8118810f155401c407f8172491a01cc0ab00fe030406f86e100721c6445a883903b6086ca25407f896a024c0824039807209c401c80a304d201fc1e4806b020a025c0ff84b505c20bc43ee883910be00e40ab818f010e04cc06f81db240e1594c1040978072028c134806b020a01fc1e48157010e04cc06f8721014e0ee425a82e1012e02747a482930dda076c5a1921b0bf21b3204ec039014609a425a80a700fe0f2406f84c7050e481404f4097807201fc1e48157010e04cc2b281da80ff12d403f810501be0b840ca407f807209a403580a280f3110cb21805a8073027401c824900fe04140ed855700f101fe001803c80cb35a413593468073153c01c81890cfe037c0ed8065012e055c0c680bf020a03440d884b50436512c03f816e81a3062433f800300c902fe01c809703b601e606f8079096900e62a78038815704cc04ec09d096900e6194815701be076c26a85bb0cae1734230855d015659a41ed962505261bc405f81130a120fcc01c92072dee20cc258921f0a4e110c33c92f7090500e62ae84d501a2216c41a88472896149c01c8449103e0f42068c5950b26032c25c882d1056201c40e83d1073e00e44e840bf907e210441a884710ba512c2ab85cf031902ae0ab81db0aba037c2dd8515017e0ee42f385ed06f2194c02288590b2610440558007084902fe0ab81db0aba481c4198045035502ae092881b22dd02760ed80df013a146414a80ab023a0a54a9d883510b602ac0868157053e06340d7855b1e3254140e940abaa820304082409d8a9e0132049c2e101be076cb71829480f30a3cc48404d809a021c055404d809a12d40438213295d01360268105031e0764060809305ae019425a8035031a1b8c102827f00f25b7c7074093857a05c4118404d820a000c02684b5010e024c04e9795027a5d9c0c6822502cd024e0268212810f077c13480a304e216ec0498087020a0214183904532260bb41bb80f6810f024c25a81ef02d6063404380de814b0ddc016409f89d60a54962851f021a3db2049c09f0fba20e404980df096a531c14a409f8126037c37d8271014609a425a809f0aa206340c581450209027e04f80930745027e25a80c1020a0b840cd8093814609a413884b50126027c082813f07c5027e2dd8307013e110c2a683e10fa9024e0ed84db014609a42dd8271096a1554049830708ca027a049c10503b6136c0518269096a063412584b5020a0b840ed80a304d21e8c0ff8f370a9a055c1439372810f0444c4881da80ef) (q (ReplayFast.packedGroup 6 0x4c2c0a291810aca30020a2c2e7067a04f4a56814e827f06bc0858f1682570d140388895010627b47d58cd08243020c4f6810100e204ac2b08cbd0b26332c43181b90ffe5c445ff82e7024230aa09cc08319a104ce0418895205206e4668412b83de0472094c23b20b9028e05190cf047a02ce96c869a814708e411b92d9221901c662d800313da1bdc05185130c160a3461a83d30aa201c454240a3986a049c2a889ed023a2a1408581ad29a63c5a038c00302ba042c08e804986aa3dc2023c2cf239d00a60348a788003000c0598047005241f4000864d009100068998035010600a483e823d047243cc56280008053028c0018047025244cc32680030dee2a2cadf802900e22e9436c923e8253000c316954c8053000c02380b313da00d4094813900521934095820b20fa480c020821c825702cc51d40298052028c0959133025200d4a1383412942000411d823921e656ac83e412ba266647c0598035008e1b5c0958a110ef1028e0018a01008d00a600180471402000c09482ef0052009c09f804701661bdc09980a302560d44a1386db0b961934aa64129825204fe0018047231610fc8e54129808e04cc0518083008e04cc094902303de2ba2094c083008e04ccbe28129223104ce13d8002825302cc4fa8a490696020c05989fe808f44bc0998047025104e6059812a8267145c023c0830006543c7a280b30a1e011c099912502d6028ca8c832b1d7e408c0b28555010626e41d289be808f000c28780b313da05ac051918b29da00d48fd8046814702cc01e80a28267000c28780b326fe53d45139130816744bc0018139027e04cc288843f231605141f88f45007e047cb40811d00b203bc0588557269602cc0f741458006020c09c8511027e49e4099902324ee57a47a2817d02c6035c0dc82c0827304cc09c413f800604cc89785130273543c02f80611e8a006c056813507e104ce00194d3025e144c897412f8106000ca69983d316a62f40cb954d0c96109a094c00330de3d1409487128257020c1d0929a8253000c2898517024b154495b40df827a4bac0a7409d90be60a40b5408f811e31dc041800313da049c0d6800f03a6037c92b809d0aa6000c263826713f1027600192570c5a049404e8bdf025657c2092c00324ae003c62d8125098e099c7068e0b314504960019257001e316c0958a3118de319438d86df3145037e001811313da06b46228c6b01be000ca7a83a50249023e2a9808e824f020c60a4125856240fa08ac083181a0a6c5fe408f80061c942a68c5b022a041408c8719098e099c06f8c450aca06f4a2285930d0e2c541a2885f02465d1cbea88b5024a387470f89cf0e1a023c4f64123810605fc60a411580061bd409186471f92316c08a80030106046409186f50c8e3f2413384c718b616e46228565037a1a1c0e990f50c46408c824937b05f60eba092cc5b098e099c3a08c44824704642a6808317be316c263826703a61e7c70596928233000c089c511004901a601a80030232358c0078c35256e35fc38c80691ad6044c2a796a680d3000c0418ccb142e003c6bf8c351c763244620854f00d1046608c8083199606d409187f710b60e0c1a280030dee356450b92532f0a156c39d8d7e8247020c6658c350f2a1f5c95b8ec125820bdc179960f1922082c16f813d284e031a08cc083199606d41c387f90f06020c66581b5256e04ec50b411781063b02034c0831996005468c8bc1040a01a205ec083256e02f2089c20b256e3c4a041c0030646020a087c505214503d6aab938d2f01020e00180f50105041e16785a0820b1bb43778d9681ff043465081ee81ef2ecc68c40f5a48a10fc8ba40e7875a10447b840838006020c073811d248a145c1fb98591e8256749cf8f4308223d12073c003010649142a8851681c3473c63740b39ece02ca06fc1eb18d5035e0ad8c5a8107000c92280d72b3e1c342aa8b550105035e8ba80028183053c19e40bf868e362a05ec1d315d23bf205cc10d02f606ca05bcd6b1b26338c6328a5f1bc9027600181dd2afd025ea768002807b00f49f08a36807b15b401e407d83965d5a021d033208e104481e403d8ac2287a012c003248a17940018713000649142aa854d03a602741a9816b0aa61c247d893af087a02f416b9557008657a493b830100fa0c14012822f015a02ec0d18f67269a025c05b82ab007a2aac7388a4e8087000c922809d017a0b5c21e85530aaa4ebc7d8854d03a60d4c305816b008602e405680bb259601640128503003a3d9c36c823505ba562c40d819d012e02dc32e40438086000c92280bd013a0e841a982d7013d02f6001809d0aa615549d78353248a02f2021c003013a154c2aa93af06a6491402180bd85521d1c2cb92b08087000c2aa80431dca13f404e8553275e1c24922854d03a60d4c305816b0e3a0b5caab865d052e02dc36f881b00ee5e541a282d30432087c15b90d9189629ca021c003013a10b421e85530aaa4ebc7d892450a9a05ac27580430a060b5c94780b10c3202dc882910322123adc7d180d7221d02de00192451ce6000c92281d3006a2ba400192450d2a157482640ab93da08a4789409f8432000c1148e50813b0274c2c950f27b60ed204ed50f00061554c2c8573015249142a681d302d6154c28184c705ae4ebc03080ad01623b9403e86191ece) (ReplayFast.packedGroup 6 0x4096953504ce0a5468c4161837605c40b0429787fa265214ac1b90171068e049819103665464a87806100be4e7c0b580ad00360004c648b210aa6068a149c553012606cc263953500010a3e28b8092851b229c3c4406780ce00d2016d4b924be4f4402094790059073e2a881ce84eb06e40d7421daaee20642d78c6a83bf351c6a786891a85065e173819683b3119c0968d6281fb1db407e9859043903f6054876d30b2029c0df827528f2077ca69805f0036018407e83b5015e02b405882c50dae08d4355813503b20c8207ec77700c6010a07dc0fd01f61b6a0efd4d30b55071e0dd81872a79068e575812d156d04a637086e3005103c606b8ca318b64ccc6b140ababbe0aaa024c08f1509004e02480132a1d00fe0d782cf08ce068a009c035023200fc024801325b2047493c874305221544051c00125b21d0c07892db015603cc051828500e2058c80d40f38002426c0b1909881e318b434d80a3025102ae12c822920e100fe02480130002637c96d928f25b200fcc8f9279015e02c408c811d023e05544a896812fda03cc0788ddf05fe08d46f7831318a621fc0ef807b2f060a2cbbc80ab055622d441c934b009203bc0f78853038e06e4a6181ae816f0a141144083810602da001c31900050a2604192ba82a3020c0a841c9810607220ccc1990005003e0078002850f0b24001425b8106096a0f8c08303e1019e04180668097012c001428581062aaa141c28d000502260448002833f067c00140318062000a0e8c08303a10a060418e7284ff0ccc001427584ea000a13dc0830656000a13cc769000509ce305800284e3020c3cf426b81060ea2134c41b0005096604183a084af020c32c425181060aa2127cb03000508ae041822a82ab020c0aa424d81060a5a0ebc08303ad092e0418af08493020c72942458106398a11cc0830d5d08c60418bdc845b020c74d422581064b7210fcc8f000508767158002843755340014215810657ba109c0831381084604189bc839f020c0e7420d864e000a104c353000507f684b800283f7020c55441ed9f92000a0f5c0831ced079ec52800283c7020c23a41df97c6000a0eed8350005076ec0e800283b3020c54041d5a316000a0e9d5710005073604195268397543400141c5a4ae000a0e1c513000507063878002837f1c2400141bd8dee000a0ddc6f5000506d637980028367144400141b18106331a0d7c083199506ae0418cc48347020c660419b81062a920cbc08306f506560418ce28327020c66c41918106074a0c7c08313fd06360418ce88317020c67041898106339a0c3c647000505c6325800282db020c16b41678c9a000a0b1c70d00050586388800282b7020c5bc41598106275a0a9c083173104c60418cdc8207020c67740d981063392059c08318f9004e001835300264a3c057811f2fda03cc078929c8027000c32680130146417484d823b0165004e001835300264f4408f40138106000c06c94b100020d4c326855125b24a3c08f92cb25620554b4081ef0c3602c407986db099e186419685bb081a2bb4009849f2216461411d90cc81b3000c1a9811c8093000c1aa804880ff040c93c87a7001501c6041829704162e9c55440499ee20584041804900e2485cad6406381062ba2024c083000601240388be301b2018c0a98f71006a056479d92dd0b163dbc09f81ef00fd01c60418f7102b600d40ac8f3b25ba000c041813101b2012400080710b15056e001808302b6058c79d41658006020c0b1c2ad2b59057e0af8002826303640318f71000205940b18f730262059c7ae85f31bd9059e17e840c8263054c024813108563db20b2c00302a60004b05811305f21da4098416381b23dc401a91bd02b23cea089c0030602582a06cc0831ee2394c0b0407f8106074c4e38f1680c7000c04180490002018c038c1553149018e089806300e2054c03f8f6f0aca056c79d80d9006a37141058ac91469056e0ad8f7080ff020c3928f7100fe4d2c16d81619e76056e0ac803482a7020c7b88049006a056479d80d902a6163c0ad8f1719a206e4511415b810605640eb8f3a82a7364c31881531b15056611d823d1e66001c7944153879e000a0a4cd950ac2362209fc56d0aba3752089c003022601260018049027e633479d413f86ce1db479440d981b2070c9a685ee81bb020c06e40c79ac6154409940638266031c031413380d22b1a095c0691585048603489b6818f020c0638345199622547d58a0e818f285c041807119961b8c0dc8fab280e5a4c1a588630ffe608c01a80831d82324459c8d770cf6031a038c0710256048404189ed199606e458b8029280e218c3ff971124662ffc5be82e70aae0cf459c8c1d027a053c63785612c7104864f6812b024201c40a488950266069c2cc885b10c6211c3ff808319a25c4409f4149810601c44f6812b0292056466886ef0aca06f426a82d50b260a9c53a885b10ba20d442388412896051428582cb026e054a0acc149069e0d340ac413f810627b42c78c01028a29ec0e9813e82b327b4a03885d1082216c41a81b9188a054e001808300021c342c787250dde15940de920730fe49e40a9807f2b5a055c8258e7d203203141a1415781064d3a0a9c0832092461477181d7068603148854149810627b42c78725024e0d2c0dc9407208e216c0e99527108e)))) (q (q (ReplayFast.packedGroup 6 0x6c0298009013a2e3c3508329051205b44ed825701323c347848f070076002a04ec00503a6059c02f4029801e064401880050e4a27b40148271202a3c647e8902b021633ea043c02712bd00c6015811d041a0014a8781db04e6003c0438035015600c44f68b8918d6319443581268063021c00780052a1e076c0558035051a040431487f70062553c10a95f3037202741c34031a3c23c4c65486c10061021e01580052a1e076c3a1833a805700140124027800a009400082ff037a00140e9807b102207d4b60860f057241440fb81f30056009c1c8837d0cf100169378004808300040de83011f7e021a002c00102c601040028219037a457a002c001001e058c01a811b036601040b68149041a4e7c13d842b01f21a0c2f78005022602dc05180f320ba08ec83840a3801e09ec0b686830bde02dc93c815d01460a040aa9095021e3e5a051d06d1d0a41bc7c9907508e214142c885571a3d00160008163023606cc0078035008205b40a4939f04f617bc106842b01f21a0c93c815d037a001436a85ad0dae0b7414680fb014649dc947811f064202c42ab80e301de631c3dd861901ea04a41138e112aee08c2094c1290302051c3c5880f02aa41b48378a9b20f1055611d905b1d0200cc82c41299fa608ec7ea40fb8002058c0de855702fa04f4af4848506420d14c63827d0d061f040ab8128800b00040b1803502364e7c020816d04f606cc0078149041a10ac07c868324f2647c0de984b066a17ac14681550aae05f40cf8485000a03ec3e083b7070a1de40ba836900ae066413e8157826e3e4c11d8f9082ab647c0de815481f3000413d9279323e06f407c82ff0daa5b04002817d02ab5fb4b4092bc8293064408e800904ae276c78e8f0d026a08f47834041837a010413483712d863e84a98807b010e0d840bb41359e3a3c34003823b1e1101060008163008104be4f681b918b504a64f6889313e9010693c8251269a010499c92b1015e2d649c69280823700040078517006a058c0de94d302d60184c66876d0aaa02b404382ff00c61a0a043c00f010d04160008163037a4e34adc991104ed03e600082ff023601ea04ec08b01ee2fdc0078be1036a09644ea8bc1048a027407c8a72813b06e4084809d23e903e6045800f17c209640da89d50aaa2f0207bc259011603dc5f0834b2486154453940f784b20e4c12240dd81162e5a05ec00f00d202f406e87190e3e1b1464c96e318150376094806900ca03660d6800f00d200d406c875904161fdc56481eb070503660d6800f18ee3024b8887f7175e311205ec129057a0b9c02e81a104dd01960d0824d035a0af40078c651bca38ec65482e700ba4ad407c88b880bb153ca5195a3284e4fcc12a95bf033a329201fc069023a04a401f80dd00ba06b470083872f1e1fdc3eb88352786512c2498c44807f01a401f805d93da153cac295b1048d00fe01f811d1c0601a402e81ad070e1fdc3eb962b05ee153c5ef405d835a07fc1c387f70f2a5b9c148403f823a01a400482191e4608a40d683870fee20d4a25805d16090026000811d02aa099495b803f001205b4045803500ca08641468f2280cb099414198592a32017c030876d014e214400e80af04b90026004803f256e0474045826502da06441088f0c801300fc95b8265023a00d41618009032205b40318f0c801300fc01a82c313da081495b8265023a002410c816d1e450026000800f13da099495b8035040a0bdc3ee8839007e0b0c08e815502da380c4e18069040a099497f8a49202e01942dd89f50012134c278403f807e063a049c16f027100fe01a92b7024e081417b87dd107206bc09c94f30335000600081d5007e10fc04940978492537a043c0772d8100fe01f8001001e15540d1403f8002003c1474001807e154401f8001043e4ada000c03f043e00d4043986f0126070c10d86510be21db479295190eee49bc9cf800b1e863d0477d8000810f00fc04981c3012e036201fc087017a15540b08097012649bc9cf950f0002155ca9a80f71e82076401f82671a6902f604980bd0126068c28b40f781ae131c14d8001021a03da043c087012610fc10d40bd836602f2075c5cd050a272206cc1bd00c2017c05780ad003a006c11a8135273a065c18b4087810e1734328821a810f024c0758517010e154c14f4087829203ac09781050aca021c1d2818903720a8a043c105025e15940a4809301d6145c06c81bd0aa6021c000812d03560e4c0dc8e6105ce0eec89381572041052604980eb0526145a075c0eb01b104be08280d91b9603ac1d283b513fa16ec35392f92251041606c8d8b1b42365c049812f036604e451181b9020a1a240488d9a820b04143c8816a825f024c28b80eb82ce086a06ccdc501b2024c0d98083810628ea06cc18b01b2288451e8a2f074a1594152809326c6145a06cc18b0292365406c8dd50372024c28b80eb054e04ba075c0930ab6055c07541498126145c0c581490272064c1d2856526c60a920a4c0930a2e4d8c0498517031604bc153814902d50a9e09f816a825f04bc81381b91b120e94152d59d224d062e0498d9718c2370c0c58ddb1472297c0dc85651ace06cc151c12f01d7409c9a580608177102c05880bb01d50a8619e80c1027a2f4214fcdd5098e4484000429dab0a1a04041429b898e36440004267898e) (q (ReplayFast.packedGroup 6 0x1b601a80530e321df4039868700da27b45c481b914ee28741a2834b2e8e3022036c03500a61c64011877d0dda1c94343820b103202d403b954f2b0a01ec12a806d0cee158402d407b93ea155c03187d880db1c9405a8b3900da0d140a689c280ef06e43ec8077052e2f040998c9116720d140a640778e4e159491e8d5904da1fda039c023006a014c34485f10e4a005c6bb81bd162a079c521820b021a4be431481b90fee216c2ca80598e4e48f2011c023037a06cc0e040578e3228ec4f6845f1415008e02b803500a617c41e193a700461db402c80bb00e628ec4f68a2304160fe2039c035078602240398c451b26362c10581b929a6402a039c03507860e94a69855500c640fa02cc689274e1db401a83c3011217c43928b151b36005c97c83a50416159402c937f2145015e029871900ae17c401a802500e602243448725020a05ac5218bef1b364be42b682c32b1901ce01a83c3037a17c4146824b01ca03dc14080dd074a0b9c1dd805880af022401a82090aa6555c02b8c6514762f9c6e286e32de9015e01a828d2aae17c4318821c80a700d402980570be238e2029c073035e015c1e18127031e043402980d080eb6164a87932701ce3d62039c057078604e41d280250d1206340938105032a082cace80598eda425202bc68f0d2206f40f38127038204c40c781b3027206bca9d954105aa003441980b303360d1490f8144801b22544f894492886032c0c181370019014e1d28138808f2a542a88ca28083001443c81cf047100ce2aa8190800303f40004031837e0002013c16300010016002817129a5007e637804718c90016018819103de1c74013801f0aae555c2aa81a70006254401980ab000a53ac2b084d7295201040e84033806200cc0c8404180065e3c06e826b01ca03dc01a403b835e002cbc7402780620644013803385ce07340b995310ade0d02013c0310322155401881910aae00c400f81a7004e00160018005035e358c4a88041006a020c648820b0fb1009e018801f0322075c4a881a7006600ec38c804100a6563c01381ff0135014e001803501060a74b9183cb04161b1c988404198b62f7c4e58c448077000c01a8a4918ee04341078de48067000c0198d371852283414a81b0806700cc5ef958501fe563a019c7191166466c08a8477021a28240a08a068057056c0868158803f000400f8031039a00ac2dc81bb034e000c01981b30076107c1ef83d5072e071c11982ff322256e44fb81ff0772000c36d84d303de010401e80cd0fba20e442f84ef0285010607880411922010e0d78c350fb235fa020c3c72b2d00eea7880338056155400f851700631544015c01f0b4e0642013c33918b5007e0dd81c0803304f43c7814e801706bc0458bc0800b35fc001c00b004e000c00c8eef000a09cc0e98187242e021c018800f1f6249e41c6827b02ca1db4015947904c60a2c86c801f0aae05f4af4865d049a010c0758035022e2fbc12282531761007e0b28005000609cc007827b00561db493c802700323bbc90b808728f2098c86c828b0062276c12b8f188017009c00180191dde00141399217010e002c93c81650eda51e451940198002001400181d3037a09fc30683af05f201ea005c035000a000c0e9818702da08b404f4003810e00140e9862d000627b401a89f505c2007c116839d13c5000e13d8003001e002c3718019005600cc0b2801f006a02e46b181af1782045c0bc4033800a074c00f8557006500660058003000a074c2ab8019003e00ceaab97810053059c048401f800a059493c80a903b61d1a00cc0030aaa021c0078019194606e40594019a95e028413a80d68017002c0078c5b0372049a005c00f18b6000c043800503a618b46048c6b0e3e002c2aa8557186a3094823812d1696076c632400b800a0e340e940038062001400781910016000c1388a85011e29040344003800a003c0c880310016000c08480631e31000e0008003000a003c0e9838d24f23ec417c82790322018c823903d206600cc73f400b800a002c01281208017001493c800313da021c4fa8345001e064401889c301da04f47814003810e009c0de81dd00f65b040018073056a0cb4adb803b2602093cac598cf00160dbc0cc800503a649e43bb8165019e0784128400bad82077403d8003065a00ec980802b010e630c00781910062009c00281bd00ee02b4112800b24f24d3432e801900d2312c085807f1cd9006654281dd00f6000c196803b00560014018800b03a656dc130838d24f23ec4013824f05be4adca648f551561002e0158087037a27b409089f508c6270a001c00b000a074c00181670769000e00781bd0032007c001816a803f06f400c9051015e01ec04b80872d82002c01d98c3003e49e49a6828a803f002400781910062009c392816d0432276c12b8f0d1de63c247858f1111863c1a00cd6c1000a074c328807b0082006400f836f00ae5bf200fc041003e0064013800b0076093c16f96c12602562c04398c30ab6003c0de8077044a014c2a986790052110c02c808d247e0a2a02cc009176e276cc13852680a7010400f800b029601ea020c027001600ec12782e92d82003c0de804100ee02b402c40418cf201d4052403b8002009c0de82eb2e0e0c82005c07b001e06440188027000a074c0de86d705ba0c84020824f02d6) (ReplayFast.packedGroup 6 0xde00d8033000600dc62d8c77186a049c0dc9493188900de00d8033171215440044033803600d401b8033037a079c0d7813909aa01149d38194808b006c0d7820b059e0c22014c01b2ca200a42dd943c807b0b9c0609413028900ce00d8037035e00d401981950416024a019c01b006e06bc0228033007a012c0e481ab0aae066c16a813880974e34adc83b903fe584a024d38d2b7216ecb2883b90756013c9e886db00f205a41c09366808b04c401bc04d0096012401e871900da0174026804b009200f438c800300a6011401b938d2b7259440fe93d128f2629a029cd8b00361bbc1a3954102f607fc65188c500a601bc12f960480df06f4037405d803606f4026804b009200f438c800300ba2f84036958f1b161bbc1a3954102f607fc65188c500a6097c037c31525f2597a036c7ef0736280c0ff980f169901769fa8035040a1fba026c04b00b201342a8801b001229ca026c04b00b200f438c804d0a9e01742a88ad526565b9202ec2e700a6095404294272b7e5ac40f4404d809606f40f380590aa22a542a7804c80b306b405c404da5821f7441c84012a823492025c01b018e012601e8295003606e47de80490fae211c17982df1ab23244099944901be508a024c01b10b616542b28d58808f0ef408340459612577c789403d803600e60018d7f0072000c01e81bd0382153c025403d852a375201cc003020500ce23b86c30d8a52fa018c01b024100a602d9650804b04cc00dc555005206ec0e28031004a05aca8c876d04a200cc36d85c50b8201f400d805e80670b9c01240298052011404440298052046401980db0aa61322019c55500c60464014840b045600cc01c903b075a411c9379030807308ac1d9822330b240ba019c22b008a412c81f8411209e49bc81b4029823200a2018c0450da213dc0e0402981620182012c0030232154c01281bd008a07b4263402582d600942a68555005204fc01e8039027100a62a6881b30b20114014918522ba0eb4ace9168805300a41d982232b3a4562014d161082256748b940258b1e00a4012802702d6206c2aa80310066012403180468093163c09f8561007a04e464c8c4923722b5a023d04920a60ecc81a40338b1e034a018c4ff004900a62c78032802f0a34126944d10e21f7c17b8011974e049a006c011001a009c347801702ce00d40b68219051a41cc1268035004e18b493c838d1f6210b474680f3211e424c06284710bfe12e4ae186171055005e00b800d004e17c404881ca8023005c343801113da063c511802913ea0d2c018989304861d3c0d28a350aa2153495b403193ea27b401a8a3b04164944ac2854f00f500a61738b39284e09541a2813d0cee304c1ba40238aa23712008c00d002e016438c80111812049c0148c65188a0e4c62d8551009215a406c8a848023003400b80350dda0044011820b0061008e02c80b3006a009c31692bf047e1f542fd84bd004600c601481948047134c95f87db10da176c1dc804d035e550409c4011806a005c132800d0c5a1a243478011021a04240188023008e016612a92b100a5011e6488555152900c6008810d002e00d4006802703fe082c02980310696009408692b71ad6155c04a81671a3204b47d54031808a3242008c035002e099400686890d1e1a44343803103fe082c100804700a600a4008405384aa096a023c34b1f7a11fc0d481b7048621d4c498998808b009c0124031801a009c01282f70fae1fdc3478689001a18b401a82650046005c0188c91026601bc103403185ee1f5c3fb868f0d120034316803504ca008c00b87190d0e00c40ae85510aae1fbc02c804724da563a018c00d0c5a00d417b87db0f720904347868904ca008c00b802905ee1f743cd8017006232a457782e7284e06b4b704031857a0bdc3eb87f70fb621b400b8725016a0994006862d0d0e513403b8031017a011c173805c8063018c0398382802f0034018862d0d121a3c2f887250e3231bc022805302ce00d40c68a43002e082c3088023062a32ba029d2950d1231bc054800d0c5a17c4392818d006a2fbc161820504821ed43dc87d70ff60bdcc11810d25f21534ac940458d12003401a834518de1b8c31685f10e4a1c640c68a4300a6059c00b820b008a35dc0868b4b0c52077c3fb85570a9e084c1c14045801a059c344941d008a366a029c027004a290c637818d068a35dc08680a917de2674a554023a68e35a43ec823f058e06a40f2400d80a600d400683c3004601b40418075256e0f9c043810d00fe35ac2ab87be810f28ec50b820b059e424203ac5f1006a0f0ca8780751c723d82041cc65186a0b3c04198592a1e3d62041cc65186a0b3c95b83e700ff00d484880a9051901b6006876c80a74e9c006c06d00a61a2434382870106003463789ed18b63114c4985bb2b720e4cb3792f70b2e080c03f8c08810701b4143802300a617c43928687142e564c6b18d59312616ecadc83932cde4bdc2cb8203192201fe9868216801b014c03682870d1e1a442f887250d0e01fc94b8a3514460504c4981fd001a59cc12a834b13e901fe029802300da17c4392807f25f2362c597834680b3016414b406d806a020c318806c8107008c0298d6b037a31940f38a3b1b8a01fe0dc829702f61c9ca33406d82be00d4011806d18b628d410580be80e70d141a597471945))) (q (ReplayFast.packedGroup 6 0x20640868011000e18b42ab80568023155c5b4400f8006005400f8009006a002c10580210aae003a006c01b1ae1002e00d800b025600140048aef00b228ea005c035003604cc00d8009256e011a002c009032a001401a800b000e006c0d7862d02e20b3c2d185570335002e0008188800b006c0ca81af001206ac01a8011041d0006005800500020652002c01b0012002c0018001000a009400e800d1ad60a546e4400d803e0434006817b118a52241a2834b1b8a00f4654401d80360094002800100060074004800b15ca04ac5798a5f15a10096000801d00161544577401f803635aa002c01f00030014000401d8036057400380270002002c00281510036002c004800102ba001451d806902221b8c032803e8003000c0008bf70012000401a800304d6081400d80070c5a0d2494882f6800300d400687250be200740038017004e000200ec00b049a007200fc00b14750076003816d04320072008c10d031d0006000802a801f006c68c400b801600942ab8009001600d400d820b0c625a9c040400b8012002c001810d0022592400785571419003e0048035041618c400740118012002c08680350c621c6400885571696282a008c0090016044408689c2801f1a04040400b801200d4005800304161d54318820b0c5216bc3908f5b008e0bdc1e083cd0faa1f7441c8a490dda003ca258010801f1b8c17284d90e99002e00480350006002c318820b0c5216bc0078c5f07820f34a8382f70fba20e4a9d84f109b23684008c8c510e6003439486010c06125402a822107ca0f12007c86f10e220e43ef96e8801718c42d782cf0c81002601a8009000e007c0c38c6a8013002c004800f002e3192007c00f01520042007c02918b6003c2f88c77001a00aec6682bf222500a602280290b1e049c376800d13da06e43c88c171812001401580e52f5900ae00d8007004e0b9c060811d032200140258f18805300a42f88651000d00a600b801f98ca0026004816d0b9a086409380e5000e0076013828d20e5002602285cd00521a1c0068c6b00560074604801b186a001c0138273059e049c31691cf18de640c9dc85570486110c02d80091509007600d8007004e00346358273186a18b400e801e8057006c61a8007004e00346358273059e049c38c862d0b9a2f7c8e78c6f003a01446044029803630d402287250e32001c013862d0dbe17340148037005609cc167802d17be27ea016c01b186a0b3c016854f18b500b600d8c3516863112015c01b008a00a46048c35024e1c64003862d18d61bb45a58c17184a153c0974029803630d438c80070c5a00a46358b4b184a155c2a78329150a316c26e89ec8053006c61a8007004e18b413982cf01c2001c01382730b9a09542e0832503e10076343800d311631aa00cc171000d005e0b380068017009c0034005800e059c054400180024cd4a69933704d6001400381670016019c0068035000e009c14690a08017006c0028067000e059c12685af00160af401a80270c5a010411c90d90a9e0914820831b02a50006000801b000e543c0b8806702ce040401a862d023a155caab8016800309ac00c801b006a00440058007004e09641c6810d000208641468f2a8003001c0138167030e00040339379001a3de200cc01904d6001c00e817100ce1bb40b3842d086e10f438c801b049a002c01a821900e20a6415e8007004e18b48048f2b2fb2423c07990930192061410a83cd078213b402a84890ea6219c188822101d20cba00ec01b001600d400380272a3200b402f82591f62018400e80af005600a4795810d024d00a6013823703f600a4053825d20c900ae0038027174e0dfca3d4029804e00ac0fd8f35030e08d200cc259000e009c017902a8013135c2174007800e006414393a6800f006c01480190006001c4f68a49142e237c51a803113c606f401a8259001208149a389f505ce012416240318036001c0018a49146a285c0188a430066155c4f38141144500ce00d8007146a285c0018a4900c64adca498a22806300640038003149200a44f695b903fe00c403589f50fb235a4031824303c500c600d8a35142e155c1688329138629544fa4029800e063a00cc01b0006001c4f68a491476158c00c8a0b2b62035200cc5570006001c4f68031003204445248a3b0e321d643fb801b000e063c018811d13da06f401a8563008e079c0c88063070e3c1c15e81348033001c4e14015803635fa003c01b0066006c01c87190032001c08681af0dc6035c0dc8035002a002c5e0803b30460efcb7898070ffa35ac0fe802910be50e200ac01b000e4adc00c810d035e035c0dc80390e32000c0268d6b0aae0054648804303f207fcadc8eb8809b006c01a8719035e1b8c10587d919220b9c02692b5068a0cf4060813d0ac2030a026c01b0aae5a9a01cc01b0072006201bc12318ed006600d8007256e049c001804d006e316c00c83450372013c63b817f0099013e17382a08033006c1a28c49027230ac1a581b918020064a98404d8036001c001803718b631dc61a8c4513e204dca24404b803600244ed4045800631da01bc01b00670494003c033000631dc0938007181200dcb799710800f001c0198127008a04ec3c29240808b00cc0938037835a06e401b8a84800f0d1400340378aa2316a003c037037a49e4117800704a1) (q (ReplayFast.packedGroup 2 0x1e00b80038006001c0c38001147e002c0018007030e00240008189001a01642a88af48017000c00381870002372c0018007030e00240008189001a0a5451f400380160cc40078009000600440868a3a8023000c00585571a760044009812d00450046230874880070024005800f000e00d4001862d008e) (ReplayFast.packedGroup 1 0x5000600640008007001228fc01a8dd9001a043402c820f1a86155c57a4005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38553 : (runProg 6 (evenMask 217) (s38553,get4 s38553 0) p38553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h56 h64 h68 h76 h84 h90 h91 h107 h110 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s38553 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R Z7393 u44 44),(R u1 Z3 1)⟩,⟨Z866,(R Z4837 u76 76),Z866,Z866⟩,⟨Z1794,(R (R Z5331 u90 90) u107 107),Z1794,Z1794⟩,⟨Z2634,Z6111,Z2634,Z2634⟩⟩,⟨⟨Z271,Z3801,(R Z7529 u28 28),Z271⟩,⟨Z1103,(R Z4946 u90 90),Z1103,Z1103⟩,⟨(R u110 Z1959 110),Z5534,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u62 Z2789 62),Z6946,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z440,(R Z4139 u84 84),Z7703,Z440⟩,⟨(R u91 Z1373 91),(R Z5060 u84 84),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u110 Z2175 110),Z5687,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7063,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4635,(R Z7843 u44 44),(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5200 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2443,(R Z5790 u107 107),Z2443,Z2443⟩,⟨Z3433,Z7177,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3666,(R Z7446 u28 28),(R u65 Z28 65)⟩,⟨Z921,(R (R Z4870 u76 76) u107 107),Z921,Z921⟩,⟨Z1847,(R Z5367 u90 90),Z1847,Z1847⟩,⟨Z2660,Z6705,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z312 7),Z3858,(R Z7563 u44 44),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),Z4986,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z5565,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2866,Z6973,Z2866,Z2866⟩⟩,⟨⟨(R Z491 u90 90),(R Z4271 u90 90),(R Z7743 u28 28),(R Z491 u90 90)⟩,⟨(R u91 Z1393 91),(R (R Z5086 u84 84) u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2295,(R Z5719 u107 107),Z2295,Z2295⟩,⟨(R u62 Z3181 62),Z7083,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z748 71),Z4691,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R (R Z5244 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2485,(R (R (R Z5815 u56 56) u107 107) u120 120),Z2485,Z2485⟩,⟨Z3471,Z7241,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3719,Z7473,(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z996 u4 4) u28 28),(R Z4897 u76 76),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1865,(R (R Z5385 u90 90) u107 107),Z1865,Z1865⟩,⟨(R Z2687 u56 56),Z6899,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨Z334,Z3880,Z7597,Z334⟩,⟨Z1187,Z5014,Z1187,Z1187⟩,⟨Z2061,Z5602,Z2061,Z2061⟩,⟨(R u57 Z2942 57),(R (R Z6997 u28 28) u44 44),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z615,Z4399,Z7773,Z615⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5146 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2336,Z5743,Z2336,Z2336⟩,⟨Z3317,(R Z7129 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z782,(R Z4747 u76 76),Z782,Z782⟩,⟨Z1720,(R (R Z5274 u56 56) u120 120),Z1720,Z1720⟩,⟨(R u121 Z2544 121),Z5837,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3524,Z7295,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3763,(R Z7502 u28 28),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1074,(R Z4921 u90 90),Z1074,Z1074⟩,⟨Z1924,(R Z5403 u90 90),Z1924,Z1924⟩,⟨Z2740,Z6926,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z370 71),(R Z4047 u76 76),(R Z7649 u28 28),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R (R Z5033 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z5638,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7026,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z654,Z4551,Z7815,Z654⟩,⟨Z1583,(R Z5176 u84 84),Z1583,Z1583⟩,⟨Z2404,(R (R Z5765 u56 56) u120 120),Z2404,Z2404⟩,⟨Z3378,Z7156,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z819 1),(R Z4780 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1755,(R (R Z5295 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2590,Z5859,Z2590,Z2590⟩,⟨Z3589,(R Z7333 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R Z7407 u44 44),(R u1 Z11 1)⟩,⟨Z878,(R Z4852 u76 76),Z878,Z878⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R (R Z5337 u56 56) u90 90) u120 120),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2643,(R Z6309 u28 28),Z2643,Z2643⟩⟩,⟨⟨Z290,Z3808,(R Z7535 u44 44),Z290⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4951 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1984 7),Z5541,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2836,Z6950,Z2836,Z2836⟩⟩,⟨⟨Z452,(R Z4163 u84 84),(R Z7723 u44 44),Z452⟩,⟨(R u91 Z1377 91),(R Z5066 u84 84),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2210 u44 44),(R (R Z5699 u56 56) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3106,Z7069,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z716 7),Z4647,Z7848,(R u7 Z716 7)⟩,⟨Z1637,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1637,Z1637⟩,⟨Z2451,(R Z5796 u107 107),Z2451,Z2451⟩,⟨Z3443,Z7190,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,Z7456,(R u65 Z32 65)⟩,⟨(R Z941 u27 27),(R Z4879 u76 76),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1851 68),(R Z5372 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2664,Z6887,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z317 7),Z3862,(R Z7578 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z4991,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),(R (R Z5574 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2873 u120 120),(R Z6978 u44 44),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨Z500,(R Z4291 u90 90),(R Z7753 u28 28),Z500⟩,⟨Z1461,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1461,Z1461⟩,⟨(R Z2318 u46 46),(R Z5724 u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3232 u64 64),Z7090,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z764,(R (R Z4723 u56 56) u120 120),Z764,Z764⟩,⟨(R u65 Z1694 65),Z5260,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,(R (R Z5820 u56 56) u120 120),Z2498,Z2498⟩,⟨Z3500,(R Z7252 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,Z7480,(R u65 Z68 65)⟩,⟨Z1044,(R (R (R Z4902 u56 56) u76 76) u120 120),Z1044,Z1044⟩,⟨Z1894,(R (R Z5389 u90 90) u107 107),Z1894,Z1894⟩,⟨Z2695,Z6906,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z342 7),Z3885,Z7613,(R u7 Z342 7)⟩,⟨Z1203,Z5019,Z1203,Z1203⟩,⟨Z2078,Z5611,Z2078,Z2078⟩,⟨(R u57 Z2946 57),Z7004,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z625,Z4439,Z7780,Z625⟩,⟨Z1556,(R Z5156 u84 84),Z1556,Z1556⟩,⟨(R u126 (R u110 Z2382 110) 126),Z5748,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3323,(R Z7134 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z798,(R (R Z4751 u76 76) u84 84),Z798,Z798⟩,⟨Z1726,(R Z5281 u107 107),Z1726,Z1726⟩,⟨(R u121 Z2551 121),Z5842,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3534,Z7299,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3776,(R Z7512 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z4927,Z1079,Z1079⟩,⟨Z1930,(R Z5407 u90 90),Z1930,Z1930⟩,⟨Z2745,Z6931,Z2745,Z2745⟩⟩,⟨⟨(R u1 Z395 1),Z4071,Z7655,(R u1 Z395 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5038,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2131 u107 107),(R (R Z5647 u56 56) u120 120),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3020 57),Z7035,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4577 u56 56) u120 120),Z7824,(R (R Z676 u30 30) u46 46)⟩,⟨Z1588,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1588,Z1588⟩,⟨Z2411,Z5775,Z2411,Z2411⟩,⟨Z3385,Z7161,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4793 u76 76) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1760,Z5301,Z1760,Z1760⟩,⟨(R (R Z2608 u118 118) u122 122),Z5865,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3596,Z7337,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,Z7421,(R u1 Z15 1)⟩,⟨Z887,(R Z4860 u76 76),Z887,Z887⟩,⟨Z1819,(R Z5346 u90 90),Z1819,Z1819⟩,⟨Z2649,Z6395,Z2649,Z2649⟩⟩,⟨⟨Z294,Z3823,Z7544,Z294⟩,⟨(R (R Z1128 u94 94) u118 118),Z4973,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),(R (R Z5548 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2843,Z6959,Z2843,Z2843⟩⟩,⟨⟨Z459,(R Z4191 u90 90),(R Z7728 u44 44),Z459⟩,⟨(R u91 Z1385 91),(R Z5072 u84 84),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2282,(R (R Z5706 u56 56) u120 120),Z2282,Z2282⟩,⟨(R (R Z3119 u122 122) u128 128),Z7073,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4663 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5227,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2463,(R Z5803 u107 107),Z2463,Z2463⟩,⟨Z3449,Z7202,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,Z7463,(R u1 Z40 1)⟩,⟨(R u91 Z958 91),(R Z4884 u76 76),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1857 68),(R Z5377 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2670,(R Z6891 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z322 71),Z3868,(R Z7589 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z5002,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,Z5583,Z2030,Z2030⟩,⟨Z2877,(R Z6982 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R Z519 u27 27),(R Z4311 u90 90),(R Z7760 u28 28),(R Z519 u27 27)⟩,⟨(R Z1472 u30 30),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u110 Z2322 110),Z5731,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3254,Z7098,Z3254,Z3254⟩⟩,⟨⟨Z772,(R Z4734 u76 76),Z772,Z772⟩,⟨(R u65 Z1701 65),(R (R Z5265 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),Z5827,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,(R Z7261 u44 44),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3752,(R Z7485 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,(R Z4908 u84 84),Z1054,Z1054⟩,⟨Z1905,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1905,Z1905⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6913 u44 44),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z3999 u76 76),Z7626,(R u71 Z362 71)⟩,⟨Z1210,(R Z5023 u107 107),Z1210,Z1210⟩,⟨(R Z2082 u120 120),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2956 121),Z7010,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z637,(R (R Z4504 u56 56) u120 120),(R Z7791 u44 44),Z637⟩,⟨Z1569,(R (R Z5161 u84 84) u107 107),Z1569,Z1569⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5752,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3331,(R Z7141 u44 44),Z3331,Z3331⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4761 u76 76) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1735,Z5285,Z1735,Z1735⟩,⟨Z2573,Z5849,Z2573,Z2573⟩,⟨Z3550,(R Z7303 u44 44),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3783,Z7517,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,Z4933,Z1088,Z1088⟩,⟨Z1937,(R Z5413 u90 90),Z1937,Z1937⟩,⟨Z2764,Z6935,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z421 65),(R Z4088 u107 107),(R Z7688 u28 28),(R u65 Z421 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5045,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5657,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u57 Z3032 57),Z7048,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z680,(R Z4595 u107 107),(R Z7828 u44 44),Z680⟩,⟨(R u91 Z1592 91),(R Z5189 u84 84),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2423,(R (R Z5780 u56 56) u120 120),Z2423,Z2423⟩,⟨Z3413,Z7165,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4798 u76 76) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,Z5308,Z1773,Z1773⟩,⟨Z2613,(R (R Z5869 u56 56) u120 120),Z2613,Z2613⟩,⟨Z3611,(R Z7349 u44 44),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3658,Z7439,(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4866 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1842 u4 4) u44 44),(R Z5357 u90 90),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨Z2656,(R (R Z6555 u28 28) u44 44),Z2656,Z2656⟩⟩,⟨⟨Z298,Z3833,(R Z7557 u44 44),Z298⟩,⟨(R u7 Z1137 7),Z4980,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z5558 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2862,Z6965,Z2862,Z2862⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4243 u56 56) u120 120),(R Z7736 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1389 91),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5714 u56 56) u120 120),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7078 u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4681 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5236,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5810 u107 107),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3455,(R Z7217 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,Z7468,(R u1 Z44 1)⟩,⟨Z974,(R Z4889 u76 76),Z974,Z974⟩,⟨Z1861,(R Z5381 u90 90),Z1861,Z1861⟩,⟨Z2680,Z6895,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z330 71),Z3876,(R (R Z7593 u28 28) u44 44),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),Z5010,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u56 56),Z5592,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2938 57),Z6990,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),Z4380,(R (R Z7765 u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨Z1490,(R (R Z5139 u84 84) u107 107),Z1490,Z1490⟩,⟨(R u110 Z2328 110),Z5739,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7119,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z777,(R (R Z4742 u76 76) u107 107),Z777,Z777⟩,⟨Z1712,Z5269,Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z5833,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3512,(R Z7287 u44 44),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3758,Z7493,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1067,(R Z4915 u84 84),Z1067,Z1067⟩,⟨Z1920,(R Z5399 u90 90),Z1920,Z1920⟩,⟨Z2722,(R Z6922 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4019 u76 76),(R Z7639 u44 44),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5029,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2093 57),Z5632,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2963 121),Z7022,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z649,Z4527,Z7800,Z649⟩,⟨(R Z1579 u27 27),(R Z5171 u84 84),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u110 Z2396 110),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3372,Z7150,Z3372,Z3372⟩⟩,⟨⟨(R Z810 u76 76),(R Z4773 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1746,Z5290,Z1746,Z1746⟩,⟨Z2582,(R (R Z5854 u56 56) u120 120),Z2582,Z2582⟩,⟨Z3566,(R Z7316 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z267,Z3793,Z7521,Z267⟩,⟨(R Z1097 u30 30),(R Z4942 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1951,Z5510,Z1951,Z1951⟩,⟨(R (R Z2770 u118 118) u125 125),Z6939,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4099,Z7697,(R u65 Z428 65)⟩,⟨(R u91 Z1368 91),Z5053,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2164,(R (R (R Z5677 u56 56) u107 107) u120 120),Z2164,Z2164⟩,⟨(R u121 Z3055 121),(R Z7058 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u110 Z687 110),(R Z4617 u107 107),(R Z7833 u44 44),(R u110 Z687 110)⟩,⟨(R u91 Z1598 91),(R Z5195 u90 90),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2430,Z5784,Z2430,Z2430⟩,⟨Z3425,(R Z7169 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4829 u76 76) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z5312,Z1788,Z1788⟩,⟨Z2625,Z6029,Z2625,Z2625⟩,⟨Z3616,Z7364,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,Z7398,(R u1 Z5 1)⟩,⟨Z869,(R (R (R Z4846 u56 56) u76 76) u120 120),Z869,Z869⟩,⟨Z1797,(R Z5332 u90 90),Z1797,Z1797⟩,⟨Z2635,Z6127,Z2635,Z2635⟩⟩,⟨⟨Z272,Z3803,Z7531,Z272⟩,⟨Z1105,(R Z4948 u90 90),Z1105,Z1105⟩,⟨(R Z1973 u118 118),Z5538,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 Z2790 62),Z6947,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z444,(R Z4143 u84 84),(R Z7708 u44 44),Z444⟩,⟨(R u91 Z1374 91),(R Z5063 u84 84),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2186 u122 122),(R (R Z5690 u56 56) u120 120),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7064 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4637 u56 56) u120 120),(R Z7844 u44 44),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5201 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2448 u107 107),(R Z5792 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3434,(R Z7178 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,(R Z7448 u28 28),(R u65 Z29 65)⟩,⟨Z924,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z924,Z924⟩,⟨(R u68 Z1848 68),(R Z5369 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2661,Z6884,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z314 7),Z3859,Z7564,(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z4987,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),(R (R Z5569 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2868,Z6975,Z2868,Z2868⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4275 u90 90),(R (R Z7744 u28 28) u44 44),(R (R Z492 u76 76) u90 90)⟩,⟨(R u91 Z1427 91),(R Z5105 u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2310,(R Z5721 u107 107),Z2310,Z2310⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7084,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4699 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1674 1),(R (R Z5255 u56 56) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2487,(R Z5816 u107 107),Z2487,Z2487⟩,⟨Z3472,(R Z7244 u44 44),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3722,Z7474,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R (R (R Z4898 u56 56) u76 76) u120 120),Z1023,Z1023⟩,⟨Z1871,(R (R Z5386 u90 90) u107 107),Z1871,Z1871⟩,⟨(R Z2689 u56 56),Z6900,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z336 7),Z3881,Z7600,(R u7 Z336 7)⟩,⟨Z1193,Z5015,Z1193,Z1193⟩,⟨Z2067,Z5604,Z2067,Z2067⟩,⟨(R u57 Z2943 57),Z7001,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z618,Z4408,Z7774,Z618⟩,⟨(R Z1499 u125 125),(R Z5153 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2339,(R (R Z5744 u56 56) u120 120),Z2339,Z2339⟩,⟨Z3318,(R Z7130 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z783,(R (R (R Z4748 u56 56) u76 76) u120 120),Z783,Z783⟩,⟨Z1723,Z5276,Z1723,Z1723⟩,⟨(R u121 Z2547 121),Z5838,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3528,Z7296,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z3764,Z7503,(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1075,Z4924,Z1075,Z1075⟩,⟨Z1925,(R Z5404 u90 90),Z1925,Z1925⟩,⟨Z2741,Z6927,Z2741,Z2741⟩⟩,⟨⟨Z387,Z4055,(R Z7650 u28 28),Z387⟩,⟨(R u57 Z1244 57),Z5035,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),(R (R Z5640 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7028,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z657,(R Z4555 u107 107),Z7816,Z657⟩,⟨(R u91 Z1584 91),(R Z5177 u84 84),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2405,(R (R Z5771 u56 56) u120 120),Z2405,Z2405⟩,⟨Z3380,Z7157,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1757,Z5297,Z1757,Z1757⟩,⟨Z2596,(R (R Z5860 u56 56) u120 120),Z2596,Z2596⟩,⟨Z3591,Z7334,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,Z7409,(R u1 Z12 1)⟩,⟨Z879,(R (R (R Z4856 u56 56) u76 76) u120 120),Z879,Z879⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z5339 u90 90),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2644,Z6329,Z2644,Z2644⟩⟩,⟨⟨Z291,Z3818,Z7536,Z291⟩,⟨(R Z1125 u118 118),Z4968,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1986 7),Z5543,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2837,Z6953,Z2837,Z2837⟩⟩,⟨⟨Z453,(R (R (R Z4177 u56 56) u84 84) u120 120),Z7724,Z453⟩,⟨(R u91 Z1378 91),(R Z5067 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2212 u44 44),(R (R Z5702 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3107,Z7070,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z719 7),Z4649,Z7852,(R u7 Z719 7)⟩,⟨Z1638,(R Z5206 u90 90),Z1638,Z1638⟩,⟨(R Z2452 u107 107),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3445,(R Z7192 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R Z7457 u44 44),(R u65 Z33 65)⟩,⟨(R Z942 u27 27),(R (R (R Z4880 u56 56) u76 76) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1853 68),(R (R Z5373 u90 90) u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2665,Z6888,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z318 71),Z3863,Z7579,(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z4996,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z5576,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2874 u120 120),Z6979,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4301 u56 56) u90 90) u120 120),(R Z7754 u28 28),(R Z514 u27 27)⟩,⟨(R Z1469 u30 30),(R Z5116 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2319 u46 46),Z5728,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3233 u64 64),(R Z7091 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z768,(R (R Z4724 u56 56) u120 120),Z768,Z768⟩,⟨(R u65 Z1695 65),Z5261,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2505 u128 128),Z5822,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3501,(R Z7254 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,Z7481,(R u65 Z69 65)⟩,⟨Z1046,(R Z4903 u76 76),Z1046,Z1046⟩,⟨Z1897,(R Z5390 u90 90),Z1897,Z1897⟩,⟨Z2700,(R Z6907 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z343 7),Z3886,Z7615,(R u7 Z343 7)⟩,⟨(R Z1205 u56 56),Z5020,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2079 u120 120),(R (R Z5614 u56 56) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2947 57),(R Z7005 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z628,Z4443,Z7782,Z628⟩,⟨Z1557,(R (R Z5157 u84 84) u107 107),Z1557,Z1557⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5749,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3326,(R Z7136 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z800,(R (R (R Z4752 u76 76) u84 84) u90 90),Z800,Z800⟩,⟨Z1729,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1729,Z1729⟩,⟨Z2556,(R (R Z5844 u56 56) u120 120),Z2556,Z2556⟩,⟨Z3545,Z7300,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3778,Z7513,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1080,(R Z4928 u107 107),Z1080,Z1080⟩,⟨Z1931,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1931,Z1931⟩,⟨Z2757,Z6932,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z398 1),Z4079,(R Z7674 u44 44),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5039 u56 56) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2136,Z5649,Z2136,Z2136⟩,⟨(R u57 Z3021 57),Z7036,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4579 u56 56) u120 120),Z7825,(R (R Z677 u30 30) u46 46)⟩,⟨Z1589,(R Z5185 u84 84),Z1589,Z1589⟩,⟨Z2412,(R (R Z5776 u56 56) u120 120),Z2412,Z2412⟩,⟨Z3386,Z7162,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4795 u76 76) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,Z5302,Z1762,Z1762⟩,⟨(R Z2610 u122 122),(R (R Z5866 u56 56) u120 120),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3606,Z7338,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,(R Z7424 u28 28),(R u1 Z16 1)⟩,⟨Z897,(R Z4862 u76 76),Z897,Z897⟩,⟨Z1821,(R Z5348 u90 90),Z1821,Z1821⟩,⟨Z2651,(R Z6409 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z295,Z3824,(R Z7548 u44 44),Z295⟩,⟨Z1129,Z4975,Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z5550,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2848 u56 56),(R Z6961 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z461,Z4215,(R Z7729 u44 44),Z461⟩,⟨(R u91 Z1386 91),(R (R Z5075 u84 84) u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2285,Z5711,Z2285,Z2285⟩,⟨(R (R Z3120 u122 122) u128 128),Z7074,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),Z4665,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5229,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z5804 u56 56) u107 107) u120 120),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3451,Z7204,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R Z7464 u44 44),(R u1 Z41 1)⟩,⟨(R u91 Z961 91),(R Z4885 u76 76),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1858,(R Z5378 u90 90),Z1858,Z1858⟩,⟨Z2674,Z6892,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z324 71),Z3873,(R Z7590 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R Z5003 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,(R (R Z5584 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u57 Z2933 57),Z6983,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u91 Z531 91),Z4371,(R Z7761 u28 28),(R u91 Z531 91)⟩,⟨Z1484,(R Z5132 u84 84),Z1484,Z1484⟩,⟨(R u110 Z2323 110),Z5734,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3255,Z7102,Z3255,Z3255⟩⟩,⟨⟨Z773,(R (R Z4735 u76 76) u90 90),Z773,Z773⟩,⟨(R u65 Z1703 65),Z5266,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2516 57),(R (R Z5829 u56 56) u120 120),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3508,Z7263,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,Z7486,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,(R Z4909 u84 84),Z1056,Z1056⟩,⟨Z1909,(R Z5395 u90 90),Z1909,Z1909⟩,⟨(R (R Z2717 u84 84) u120 120),Z6918,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4007 u76 76),Z7630,(R u71 Z363 71)⟩,⟨Z1222,(R Z5024 u107 107),Z1222,Z1222⟩,⟨Z2083,(R Z5624 u107 107),Z2083,Z2083⟩,⟨(R u121 Z2957 121),Z7016,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z644,Z4515,(R Z7792 u44 44),Z644⟩,⟨(R Z1574 u27 27),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z5755 u107 107),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3333,Z7143,Z3333,Z3333⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1740,Z5286,Z1740,Z1740⟩,⟨Z2576,(R (R Z5850 u56 56) u120 120),Z2576,Z2576⟩,⟨Z3551,Z7307,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3786,(R Z7518 u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1089,(R (R Z4934 u56 56) u120 120),Z1089,Z1089⟩,⟨(R Z1945 u46 46),(R Z5414 u90 90),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6936 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4091,(R Z7692 u28 28),(R u65 Z422 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5046,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2161 u46 46),(R (R Z5660 u56 56) u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3045 121),Z7053,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u110 Z682 110),(R Z4597 u107 107),Z7830,(R u110 Z682 110)⟩,⟨Z1594,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1594,Z1594⟩,⟨Z2425,Z5781,Z2425,Z2425⟩,⟨Z3415,Z7166,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z849 65),(R Z4822 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,Z5309,Z1779,Z1779⟩,⟨Z2619,(R (R Z5870 u56 56) u120 120),Z2619,Z2619⟩,⟨Z3613,(R Z7356 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R Z7440 u44 44),(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R Z4867 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1843 u4 4) u44 44),(R (R (R Z5360 u56 56) u90 90) u120 120),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2657,(R Z6673 u44 44),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z305 7),Z3835,Z7559,(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),Z4981,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z5560,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2863,Z6969,Z2863,Z2863⟩⟩,⟨⟨(R Z488 u76 76),(R Z4259 u90 90),(R (R Z7737 u28 28) u44 44),(R Z488 u76 76)⟩,⟨(R u91 Z1390 91),(R (R Z5080 u84 84) u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5715,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7079,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4683 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,Z5240,Z1659,Z1659⟩,⟨(R u110 Z2481 110),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3456,Z7218,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,Z7469,(R u1 Z45 1)⟩,⟨Z977,(R (R (R Z4891 u56 56) u76 76) u120 120),Z977,Z977⟩,⟨(R u68 Z1862 68),(R (R Z5382 u90 90) u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2681,Z6896,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z331 71),Z3877,(R Z7594 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),Z5011,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2054 u56 56),(R (R Z5595 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2939 57),(R Z6992 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),Z4383,Z7769,(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5142 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u110 Z2330 110),(R (R Z5740 u56 56) u120 120),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7123,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z778,(R Z4744 u76 76),Z778,Z778⟩,⟨Z1713,Z5271,Z1713,Z1713⟩,⟨(R u121 Z2538 121),Z5834,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3519,(R Z7288 u44 44),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3759,Z7494,(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1070,(R Z4917 u84 84),Z1070,Z1070⟩,⟨Z1921,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1921,Z1921⟩,⟨Z2723,Z6923,Z2723,Z2723⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4023 u76 76),Z7641,(R u71 (R u68 Z367 68) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5030,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2095 57),Z5634,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7023 u44 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z651,(R (R Z4541 u56 56) u120 120),(R Z7808 u44 44),Z651⟩,⟨(R u91 Z1580 91),(R Z5172 u84 84),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2401,(R Z5759 u107 107),Z2401,Z2401⟩,⟨Z3373,Z7152,Z3373,Z3373⟩⟩,⟨⟨Z811,(R Z4774 u76 76),Z811,Z811⟩,⟨Z1750,Z5291,Z1750,Z1750⟩,⟨Z2584,Z5856,Z2584,Z2584⟩,⟨Z3568,(R Z7322 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z268,Z3795,(R Z7522 u28 28),Z268⟩,⟨(R Z1098 u30 30),(R (R Z4943 u90 90) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1954,Z5515,Z1954,Z1954⟩,⟨(R u62 Z2777 62),Z6940,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4111 u56 56) u120 120),Z7698,(R u65 Z430 65)⟩,⟨(R u91 Z1369 91),(R (R Z5054 u56 56) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u110 Z2167 110),(R Z5679 u107 107),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7059,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u110 Z693 110),(R Z4619 u107 107),(R Z7837 u44 44),(R u110 Z693 110)⟩,⟨Z1603,(R Z5197 u90 90),Z1603,Z1603⟩,⟨Z2435,Z5785,Z2435,Z2435⟩,⟨Z3427,Z7170,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z856 65),(R Z4832 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1790,(R Z5327 u90 90),Z1790,Z1790⟩,⟨Z2626,Z6031,Z2626,Z2626⟩,⟨Z3617,Z7377,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,Z7400,(R u1 Z6 1)⟩,⟨Z875,(R Z4848 u76 76),Z875,Z875⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5334 u90 90),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2637,Z6163,Z2637,Z2637⟩⟩,⟨⟨Z287,Z3805,Z7532,Z287⟩,⟨Z1108,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1108,Z1108⟩,⟨Z1977,(R (R Z5539 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u62 Z2792 62),Z6948,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z446,(R Z4151 u84 84),(R Z7714 u44 44),Z446⟩,⟨(R u91 Z1375 91),(R (R Z5064 u84 84) u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2207,Z5692,Z2207,Z2207⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7066,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4639 u56 56) u120 120),Z7846,(R u7 Z713 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5202 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2449 u107 107),(R (R (R Z5793 u56 56) u107 107) u120 120),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3437,Z7179,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,(R (R Z7449 u28 28) u44 44),(R u65 Z30 65)⟩,⟨(R Z938 u27 27),(R (R Z4875 u76 76) u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1849,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1849,Z1849⟩,⟨Z2662,Z6885,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z315 7),Z3860,Z7566,(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R (R Z4988 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z5571,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2869,Z6976,Z2869,Z2869⟩⟩,⟨⟨Z493,(R (R Z4279 u90 90) u107 107),(R Z7749 u28 28),Z493⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5106 u84 84) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2313,(R (R (R Z5722 u56 56) u107 107) u120 120),Z2313,Z2313⟩,⟨Z3211,(R Z7085 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4711 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z5258,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u110 Z2491 110),Z5817,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3491,(R Z7248 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R Z7475 u44 44),(R u65 Z66 65)⟩,⟨Z1024,(R Z4900 u76 76),Z1024,Z1024⟩,⟨Z1879,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1879,Z1879⟩,⟨(R Z2691 u56 56),Z6902,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z337 7),Z3882,(R Z7601 u44 44),(R u7 Z337 7)⟩,⟨Z1196,Z5017,Z1196,Z1196⟩,⟨Z2069,(R (R Z5605 u56 56) u120 120),Z2069,Z2069⟩,⟨(R u57 Z2944 57),Z7002,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z620,(R (R Z4411 u56 56) u120 120),Z7777,Z620⟩,⟨Z1553,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1553,Z1553⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5745,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3319,(R Z7132 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z787,(R Z4749 u76 76),Z787,Z787⟩,⟨Z1724,(R Z5278 u107 107),Z1724,Z1724⟩,⟨(R u121 Z2548 121),(R (R Z5840 u56 56) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3530,(R Z7297 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z194,Z3774,(R Z7508 u44 44),Z194⟩,⟨Z1076,Z4925,Z1076,Z1076⟩,⟨Z1927,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1927,Z1927⟩,⟨Z2743,(R Z6928 u44 44),Z2743,Z2743⟩⟩,⟨⟨(R u1 Z389 1),(R Z4059 u90 90),Z7652,(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),Z5036,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),Z5642,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,(R Z7031 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z663,Z4559,(R Z7819 u44 44),Z663⟩,⟨(R u91 Z1585 91),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2407,Z5772,Z2407,Z2407⟩,⟨Z3382,Z7158,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4791 u76 76) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,Z5299,Z1758,Z1758⟩,⟨Z2602,(R (R Z5861 u56 56) u120 120),Z2602,Z2602⟩,⟨Z3593,Z7335,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,Z7412,(R u1 Z13 1)⟩,⟨Z882,(R Z4858 u76 76),Z882,Z882⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5341 u90 90),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2645,Z6331,Z2645,Z2645⟩⟩,⟨⟨Z292,Z3821,Z7537,Z292⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4970 u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1987 7),Z5545,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2838,(R Z6955 u44 44),Z2838,Z2838⟩⟩,⟨⟨Z456,(R (R (R Z4179 u56 56) u84 84) u120 120),Z7725,Z456⟩,⟨(R u91 Z1381 91),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2213 u44 44),Z5704,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3117,Z7071,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z720 7),Z4651,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,(R Z5207 u90 90),Z1640,Z1640⟩,⟨(R Z2453 u107 107),(R Z5800 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3446,Z7193,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3691,Z7459,(R (R u65 Z34 65) u67 67)⟩,⟨(R Z943 u27 27),(R Z4882 u76 76),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u68 Z1854 68),(R Z5374 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2666,Z6889,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z320 71),Z3864,Z7583,(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z4997,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),(R (R Z5578 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2875 u120 120),Z6980,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨Z515,(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R Z7755 u28 28) u44 44),Z515⟩,⟨(R Z1470 u30 30),(R Z5120 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2320 u46 46),(R (R Z5729 u56 56) u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3234 u64 64),Z7093,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z770,(R (R Z4727 u56 56) u120 120),Z770,Z770⟩,⟨(R u65 Z1698 65),Z5262,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z5824,Z2507,Z2507⟩,⟨Z3503,Z7257,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R Z7483 u44 44),(R u65 Z70 65)⟩,⟨Z1049,(R Z4904 u84 84),Z1049,Z1049⟩,⟨Z1900,(R Z5391 u90 90),Z1900,Z1900⟩,⟨Z2706,Z6908,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z344 7),(R Z3975 u76 76),Z7624,(R u7 Z344 7)⟩,⟨(R Z1206 u56 56),(R Z5021 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2080 u120 120),Z5616,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2948 57),Z7006,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z631,(R (R Z4459 u56 56) u120 120),(R Z7787 u44 44),Z631⟩,⟨Z1562,(R (R Z5158 u84 84) u107 107),Z1562,Z1562⟩,⟨(R u126 (R u110 Z2386 110) 126),(R (R Z5750 u56 56) u120 120),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3327,Z7137,Z3327,Z3327⟩⟩,⟨⟨Z804,(R (R Z4755 u76 76) u84 84),Z804,Z804⟩,⟨Z1732,(R Z5283 u107 107),Z1732,Z1732⟩,⟨Z2560,Z5846,Z2560,Z2560⟩,⟨Z3546,Z7301,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3780,Z7514,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z4930,Z1082,Z1082⟩,⟨Z1934,(R Z5410 u90 90),Z1934,Z1934⟩,⟨Z2758,Z6933,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z415 65),Z4083,Z7676,(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z5041,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,(R (R Z5650 u56 56) u120 120),Z2145,Z2145⟩,⟨(R u57 Z3029 57),Z7038,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4587,Z7826,(R (R Z678 u30 30) u46 46)⟩,⟨(R u91 Z1590 91),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2413,Z5778,Z2413,Z2413⟩,⟨Z3388,(R Z7163 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,(R (R Z5304 u56 56) u120 120),Z1764,Z1764⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z5867 u56 56) u120 120),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3609,(R Z7339 u44 44),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R Z7430 u44 44),(R u1 Z17 1)⟩,⟨Z909,(R Z4864 u76 76),Z909,Z909⟩,⟨Z1824,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1824,Z1824⟩,⟨Z2652,(R Z6411 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z296,Z3825,Z7550,Z296⟩,⟨(R u7 Z1132 7),(R (R Z4976 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z5553 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2850 u56 56),Z6962,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z462,Z4223,(R Z7733 u28 28),Z462⟩,⟨(R u91 Z1387 91),(R (R Z5077 u84 84) u90 90),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2289 u107 107),Z5712,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R Z3121 u122 122),Z7075,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z736 71),Z4669,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5231,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5806 u107 107),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3452,Z7206,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,Z7465,(R u1 Z42 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z4886 u56 56) u76 76) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u68 Z1859 68),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2675,Z6893,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z325 71),Z3874,(R Z7591 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),Z5008,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2043,(R (R Z5585 u56 56) u120 120),Z2043,Z2043⟩,⟨(R u57 Z2935 57),Z6986,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z4375,(R (R Z7763 u28 28) u44 44),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1485,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1485,Z1485⟩,⟨(R u110 Z2325 110),(R (R Z5735 u56 56) u120 120),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3257,(R Z7103 u44 44),Z3257,Z3257⟩⟩,⟨⟨Z774,(R Z4738 u76 76),Z774,Z774⟩,⟨(R u65 Z1704 65),Z5267,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z5831,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3509,(R Z7279 u44 44),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R Z7491 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1058,(R (R Z4912 u84 84) u107 107),Z1058,Z1058⟩,⟨Z1914,(R Z5396 u90 90),Z1914,Z1914⟩,⟨(R (R Z2718 u84 84) u120 120),Z6919,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4011 u76 76),Z7631,(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5026 u56 56) u107 107) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2086 57),(R (R Z5629 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),Z7020,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z646,(R Z4519 u107 107),Z7794,Z646⟩,⟨Z1577,(R Z5168 u84 84),Z1577,Z1577⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z5756 u107 107),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3337,Z7146,Z3337,Z3337⟩⟩,⟨⟨Z808,(R (R Z4768 u76 76) u90 90),Z808,Z808⟩,⟨Z1741,Z5288,Z1741,Z1741⟩,⟨Z2579,(R (R Z5851 u56 56) u120 120),Z2579,Z2579⟩,⟨Z3563,Z7309,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3787,Z7519,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1092,(R Z4939 u90 90),Z1092,Z1092⟩,⟨(R Z1946 u46 46),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6937,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4095,(R Z7694 u28 28),(R u65 Z424 65)⟩,⟨(R Z1312 u28 28),(R (R Z5048 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5666,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u121 Z3046 121),Z7054,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z683,(R Z4607 u107 107),Z7831,Z683⟩,⟨Z1595,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1595,Z1595⟩,⟨Z2426,Z5782,Z2426,Z2426⟩,⟨Z3422,(R Z7167 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4823 u56 56) u76 76) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,(R (R Z5310 u56 56) u120 120),Z1782,Z1782⟩,⟨Z2620,Z5871,Z2620,Z2620⟩,⟨Z3614,(R Z7357 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,Z7442,(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4868 u76 76) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5363 u90 90),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2658,Z6677,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z306 7),Z3840,(R Z7561 u44 44),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R Z4982 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z5562,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2864,Z6970,Z2864,Z2864⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4263 u90 90),(R Z7738 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R u91 Z1391 91),(R (R Z5081 u84 84) u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5716,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7080,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4684 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),Z5241,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u110 Z2482 110),(R Z5813 u107 107),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3458,Z7227,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3716,(R Z7470 u44 44),(R u68 (R u65 Z62 65) 68)⟩,⟨Z983,(R Z4893 u76 76),Z983,Z983⟩,⟨(R u68 Z1863 68),(R (R Z5383 u90 90) u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2682,(R Z6897 u44 44),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z332 71),Z3878,(R Z7595 u28 28),(R u71 Z332 71)⟩,⟨Z1182,(R Z5012 u107 107),Z1182,Z1182⟩,⟨(R Z2055 u56 56),Z5598,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2940 57),(R Z6995 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z599,(R Z4387 u107 107),Z7771,Z599⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5144 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2332,Z5741,Z2332,Z2332⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7124 u44 44),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z779,(R Z4745 u76 76),Z779,Z779⟩,⟨Z1717,Z5272,Z1717,Z1717⟩,⟨(R u121 Z2541 121),(R (R Z5835 u56 56) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,Z7293,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3760,Z7496,(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1072,(R (R (R Z4918 u56 56) u84 84) u120 120),Z1072,Z1072⟩,⟨Z1922,(R Z5401 u90 90),Z1922,Z1922⟩,⟨Z2729,Z6924,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z7646 u28 28),(R u71 Z368 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5031,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2099 57),(R (R Z5635 u56 56) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7024,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z652,(R (R Z4543 u56 56) u120 120),Z7809,Z652⟩,⟨Z1581,(R Z5174 u84 84),Z1581,Z1581⟩,⟨Z2402,(R Z5760 u107 107),Z2402,Z2402⟩,⟨Z3375,Z7153,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),(R Z4777 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,Z5292,Z1752,Z1752⟩,⟨Z2585,(R (R Z5857 u56 56) u120 120),Z2585,Z2585⟩,⟨Z3569,Z7326,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z269,Z3799,(R Z7526 u28 28),Z269⟩,⟨(R Z1101 u30 30),(R Z4944 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u110 Z1955 110),(R (R Z5518 u56 56) u120 120),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u62 Z2780 62),Z6941,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4119,Z7700,(R u65 Z431 65)⟩,⟨(R u91 Z1370 91),(R (R Z5055 u56 56) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u110 Z2169 110),(R (R Z5684 u56 56) u120 120),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7060,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R Z699 u94 94),Z4623,Z7841,(R Z699 u94 94)⟩,⟨Z1606,(R Z5198 u90 90),Z1606,Z1606⟩,⟨Z2437,(R (R Z5786 u56 56) u120 120),Z2437,Z2437⟩,⟨Z3428,Z7172,Z3428,Z3428⟩⟩,⟨⟨Z859,(R Z4834 u76 76),Z859,Z859⟩,⟨Z1791,(R Z5329 u90 90),Z1791,Z1791⟩,⟨Z2630,Z6059,Z2630,Z2630⟩,⟨Z3618,(R Z7384 u44 44),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,(R Z7401 u28 28),(R u1 Z7 1)⟩,⟨Z877,(R (R Z4850 u76 76) u107 107),Z877,Z877⟩,⟨(R Z1814 u67 67),(R Z5336 u90 90),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2640,Z6307,Z2640,Z2640⟩⟩,⟨⟨Z289,Z3806,Z7534,Z289⟩,⟨Z1114,(R Z4950 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z5540,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2825,(R Z6949 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z450,(R (R Z4155 u84 84) u107 107),(R Z7719 u44 44),Z450⟩,⟨(R u91 Z1376 91),(R Z5065 u84 84),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2209,(R (R Z5695 u56 56) u120 120),Z2209,Z2209⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7068,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4640 u56 56) u120 120),Z7847,(R u7 Z714 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5204 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u107 107),(R Z5795 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3439,(R Z7184 u44 44),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R Z7450 u28 28),(R u65 Z31 65)⟩,⟨Z940,(R Z4876 u76 76),Z940,Z940⟩,⟨Z1850,(R Z5371 u90 90),Z1850,Z1850⟩,⟨Z2663,Z6886,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z316 7),Z3861,(R Z7568 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z4990,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z5573,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2872 u120 120),Z6977,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z497,(R Z4283 u90 90),(R Z7751 u28 28),Z497⟩,⟨Z1447,(R Z5107 u84 84),Z1447,Z1447⟩,⟨(R Z2316 u46 46),(R Z5723 u107 107),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3231,Z7086,Z3231,Z3231⟩⟩,⟨⟨Z758,Z4719,Z758,Z758⟩,⟨(R u65 Z1692 65),(R Z5259 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u110 Z2493 110),Z5819,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3498,(R Z7251 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R Z7479 u44 44),(R u65 Z67 65)⟩,⟨Z1030,(R (R (R Z4901 u56 56) u76 76) u120 120),Z1030,Z1030⟩,⟨Z1893,(R (R Z5388 u90 90) u107 107),Z1893,Z1893⟩,⟨Z2694,Z6905,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z338 7),Z3883,Z7603,(R u7 Z338 7)⟩,⟨Z1199,(R (R Z5018 u56 56) u120 120),Z1199,Z1199⟩,⟨(R Z2077 u120 120),Z5607,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2945 57),Z7003,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z621,(R Z4435 u107 107),(R Z7778 u44 44),Z621⟩,⟨Z1555,(R Z5155 u84 84),Z1555,Z1555⟩,⟨(R u126 (R u110 Z2380 110) 126),(R (R Z5747 u56 56) u120 120),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3321,(R (R Z7133 u28 28) u44 44),Z3321,Z3321⟩⟩,⟨⟨Z794,(R Z4750 u76 76),Z794,Z794⟩,⟨Z1725,(R Z5279 u107 107),Z1725,Z1725⟩,⟨(R u121 Z2550 121),Z5841,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3531,Z7298,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3775,Z7510,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z4926,Z1077,Z1077⟩,⟨Z1928,(R Z5406 u90 90),Z1928,Z1928⟩,⟨Z2744,Z6929,Z2744,Z2744⟩⟩,⟨⟨(R u1 Z392 1),Z4067,Z7653,(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5037,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2128 121),(R (R Z5644 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3019 57),(R Z7032 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4567,(R Z7823 u44 44),(R (R Z675 u30 30) u46 46)⟩,⟨(R u91 Z1586 91),(R Z5181 u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2408,Z5774,Z2408,Z2408⟩,⟨Z3384,(R Z7159 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4792 u76 76) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1759,(R (R Z5300 u56 56) u120 120),Z1759,Z1759⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z5863 u56 56) u120 120),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3595,Z7336,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R Z7413 u28 28),(R u1 Z14 1)⟩,⟨Z884,(R (R Z4859 u76 76) u107 107),Z884,Z884⟩,⟨Z1818,(R (R Z5343 u90 90) u107 107),Z1818,Z1818⟩,⟨Z2646,Z6359,Z2646,Z2646⟩⟩,⟨⟨Z293,Z3822,(R Z7542 u44 44),Z293⟩,⟨(R (R Z1127 u94 94) u118 118),Z4971,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),Z5547,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2842,Z6957,Z2842,Z2842⟩⟩,⟨⟨Z457,(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7727 u44 44),Z457⟩,⟨(R u91 Z1384 91),(R Z5071 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2280,(R (R Z5705 u56 56) u120 120),Z2280,Z2280⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z7072 u28 28),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4659,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,Z5224,Z1649,Z1649⟩,⟨Z2454,(R Z5801 u107 107),Z2454,Z2454⟩,⟨Z3447,Z7195,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z35,Z3694,Z7461,Z35⟩,⟨(R u91 Z954 91),(R Z4883 u76 76),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1855,(R Z5376 u90 90),Z1855,Z1855⟩,⟨Z2668,Z6890,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z321 71),Z3866,(R Z7588 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R (R Z4999 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2024,(R (R Z5581 u56 56) u120 120),Z2024,Z2024⟩,⟨(R Z2876 u120 120),Z6981,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R Z7759 u28 28) u44 44),(R Z517 u27 27)⟩,⟨(R Z1471 u30 30),(R Z5121 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2321,Z5730,Z2321,Z2321⟩,⟨(R Z3235 u64 64),(R Z7097 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z771,(R (R Z4733 u76 76) u84 84),Z771,Z771⟩,⟨(R u65 Z1700 65),Z5264,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),(R (R Z5825 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z7260,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,(R Z7484 u44 44),(R u65 Z71 65)⟩,⟨Z1051,(R (R Z4905 u84 84) u90 90),Z1051,Z1051⟩,⟨Z1903,(R Z5393 u90 90),Z1903,Z1903⟩,⟨(R (R Z2714 u84 84) u120 120),Z6911,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z3995 u76 76),Z7625,(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1207 u56 56),(R Z5022 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2081 u120 120),(R Z5621 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2955 121),Z7007,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z635,Z4467,Z7789,Z635⟩,⟨Z1563,(R (R Z5160 u84 84) u107 107),Z1563,Z1563⟩,⟨(R u126 (R u110 Z2388 110) 126),(R (R Z5751 u56 56) u120 120),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3328,Z7140,Z3328,Z3328⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4756 u76 76) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1734,(R Z5284 u107 107),Z1734,Z1734⟩,⟨Z2572,(R (R Z5847 u56 56) u120 120),Z2572,Z2572⟩,⟨Z3547,Z7302,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3782,Z7515,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1083,Z4931,Z1083,Z1083⟩,⟨Z1936,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1936,Z1936⟩,⟨Z2761,Z6934,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z418 65),(R Z4087 u107 107),(R Z7683 u44 44),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R Z5044 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5651 u56 56) u120 120),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u57 Z3030 57),Z7042,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z679,(R Z4591 u107 107),(R Z7827 u44 44),Z679⟩,⟨(R u91 Z1591 91),(R Z5188 u84 84),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2414,Z5779,Z2414,Z2414⟩,⟨Z3390,Z7164,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4797 u76 76) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R (R Z5307 u56 56) u120 120),Z1765,Z1765⟩,⟨(R (R Z2612 u118 118) u122 122),Z5868,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3610,Z7347,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3654,(R Z7434 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4865 u56 56) u76 76) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1830,(R Z5351 u90 90),Z1830,Z1830⟩,⟨Z2655,(R Z6495 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z297,Z3830,Z7555,Z297⟩,⟨(R u7 Z1135 7),Z4978,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2851,Z6964,Z2851,Z2851⟩⟩,⟨⟨Z484,Z4227,(R Z7734 u28 28),Z484⟩,⟨(R u91 Z1388 91),(R (R Z5078 u84 84) u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5713,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R (R Z3123 u122 122) u128 128),Z7077,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),Z4671,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1657 u128 128),(R (R Z5232 u56 56) u120 120),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R (R Z5808 u56 56) u107 107) u120 120),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3454,Z7213,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,Z7466,(R u1 Z43 1)⟩,⟨Z971,(R Z4888 u76 76),Z971,Z971⟩,⟨(R u68 Z1860 68),(R Z5380 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2676,Z6894,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z326 71),Z3875,(R Z7592 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R (R Z5009 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,Z5586,Z2052,Z2052⟩,⟨(R u57 Z2936 57),(R Z6988 u44 44),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z547,Z4379,(R (R Z7764 u28 28) u44 44),Z547⟩,⟨Z1487,(R Z5138 u84 84),Z1487,Z1487⟩,⟨(R u110 Z2326 110),Z5737,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7107,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z775,(R Z4741 u76 76),Z775,Z775⟩,⟨Z1706,(R Z5268 u107 107),Z1706,Z1706⟩,⟨Z2530,(R (R Z5832 u56 56) u120 120),Z2530,Z2530⟩,⟨Z3510,(R Z7283 u44 44),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3757,Z7492,(R u68 Z180 68)⟩,⟨Z1064,(R Z4914 u84 84),Z1064,Z1064⟩,⟨Z1919,(R Z5397 u90 90),Z1919,Z1919⟩,⟨Z2719,Z6920,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4015 u76 76) u107 107),(R Z7633 u28 28),(R u71 (R u68 Z365 68) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5028 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),Z5631,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),Z7021,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z647,Z4523,(R Z7799 u44 44),Z647⟩,⟨(R Z1578 u27 27),(R (R (R Z5169 u56 56) u84 84) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z5757 u107 107),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3341,Z7147,Z3341,Z3341⟩⟩,⟨⟨(R Z809 u76 76),(R Z4771 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1744,(R (R Z5289 u56 56) u120 120),Z1744,Z1744⟩,⟨Z2581,Z5852,Z2581,Z2581⟩,⟨Z3564,Z7314,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z247,Z3789,Z7520,Z247⟩,⟨Z1095,(R Z4941 u90 90),Z1095,Z1095⟩,⟨(R Z1949 u46 46),(R (R (R Z5416 u56 56) u90 90) u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6938,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4097,(R Z7695 u28 28),(R u65 Z427 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5051 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u110 Z2163 110),(R (R Z5669 u56 56) u120 120),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7055,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u110 Z685 110),(R (R (R Z4611 u56 56) u107 107) u120 120),Z7832,(R u110 Z685 110)⟩,⟨(R u91 Z1597 91),(R Z5192 u84 84),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2429,(R (R Z5783 u56 56) u120 120),Z2429,Z2429⟩,⟨Z3424,(R Z7168 u44 44),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z853 65),(R Z4828 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1787,(R (R Z5311 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2623,(R (R Z5872 u56 56) u120 120),Z2623,Z2623⟩,⟨Z3615,(R (R Z7358 u28 28) u44 44),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R Z7444 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4869 u76 76) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1846,(R (R Z5364 u90 90) u107 107),Z1846,Z1846⟩,⟨Z2659,Z6681,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z309 7),Z3854,(R Z7562 u44 44),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),Z4985,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),(R (R Z5563 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2865,(R Z6972 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4267 u90 90),(R Z7739 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R u91 Z1392 91),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2294 u76 76),(R Z5718 u107 107),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7081,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),Z4689,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),Z5243,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u110 Z2484 110),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3469,Z7239,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3718,Z7472,(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R (R Z4895 u56 56) u76 76) u120 120),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u68 Z1864 68),(R (R Z5384 u90 90) u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2686,Z6898,Z2686,Z2686⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3879,(R Z7596 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1184,Z5013,Z1184,Z1184⟩,⟨Z2057,(R Z5599 u107 107),Z2057,Z2057⟩,⟨(R u57 Z2941 57),(R Z6996 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z609,Z4391,(R Z7772 u44 44),Z609⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2334,Z5742,Z2334,Z2334⟩,⟨(R Z3263 u125 125),(R Z7128 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z780,(R Z4746 u76 76),Z780,Z780⟩,⟨Z1718,Z5273,Z1718,Z1718⟩,⟨(R u121 Z2542 121),(R (R Z5836 u56 56) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,Z7294,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3762,Z7501,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1073,(R Z4919 u84 84),Z1073,Z1073⟩,⟨Z1923,(R Z5402 u90 90),Z1923,Z1923⟩,⟨Z2735,Z6925,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4040 u56 56) u76 76) u120 120),(R Z7647 u28 28),(R u71 Z369 71)⟩,⟨Z1235,Z5032,Z1235,Z1235⟩,⟨(R u121 Z2115 121),Z5637,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7025,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z653,(R (R Z4544 u56 56) u120 120),(R Z7813 u44 44),Z653⟩,⟨Z1582,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1582,Z1582⟩,⟨Z2403,Z5764,Z2403,Z2403⟩,⟨Z3376,Z7155,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z817 1),(R Z4778 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1754,Z5294,Z1754,Z1754⟩,⟨Z2589,Z5858,Z2589,Z2589⟩,⟨Z3570,Z7332,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z270,Z3800,(R (R Z7527 u28 28) u44 44),Z270⟩,⟨(R Z1102 u30 30),(R Z4945 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1957,(R (R Z5529 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u62 Z2781 62),(R Z6942 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z436,(R (R Z4127 u84 84) u90 90),(R Z7701 u44 44),Z436⟩,⟨(R u91 Z1372 91),(R (R Z5057 u84 84) u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u110 Z2173 110),Z5686,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3071,Z7061,Z3071,Z3071⟩⟩,⟨⟨Z705,Z4627,Z7842,Z705⟩,⟨Z1614,(R (R Z5199 u90 90) u107 107),Z1614,Z1614⟩,⟨Z2441,(R (R Z5787 u56 56) u120 120),Z2441,Z2441⟩,⟨Z3430,Z7173,Z3430,Z3430⟩⟩,⟨⟨Z864,(R (R (R Z4835 u56 56) u76 76) u120 120),Z864,Z864⟩,⟨Z1792,(R Z5330 u90 90),Z1792,Z1792⟩,⟨Z2632,Z6095,Z2632,Z2632⟩,⟨Z3619,Z7386,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38553 ok38553)
