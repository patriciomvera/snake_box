import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s25291 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1106006) (lf 90117) (lf 90117)) (node (lf 8633859947400709554314) (lf 15301640244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448519) (lf 128649974726742) (lf 14027448519) (lf 14027448519)) (lf 1007675)) (node (node (lf 109960827576454) (lf 109960223211592) (lf 109960827576454) (lf 109960827576454)) (node (lf 12282388643) (lf 15704342624) (lf 12282388643) (lf 12282388643)) (node (lf 105785658228184424664121374) (lf 828744803935240200) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162407)) (node (node (lf 14161191059) (lf 15704342552) (lf 14161191059) (lf 14161191059)) (node (lf 106115691405471) (lf 139646433148980) (lf 106115691405471) (lf 106115691405471)) (node (lf 1908841) (lf 6051225691885624573972) (lf 1908841) (lf 1908841)) (lf 3473755)) (node (node (lf 14966841503) (lf 16643981340) (lf 14966841503) (lf 14966841503)) (node (lf 8486430125394151096454) (lf 102261024571450) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1144045712428351662) (lf 972878685722574886) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1138712))) (node (node (node (lf 1597573) (lf 819749693805658123) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 105565599039546) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 1053967664244621402) (lf 6107619411) (lf 6107619411)) (lf 3187075)) (node (node (lf 79174300680324) (lf 126450683002891) (lf 79174300680324) (lf 79174300680324)) (node (lf 105015777091751) (lf 819749696624312364) (lf 105015777091751) (lf 105015777091751)) (node (lf 15772459235) (lf 936856483759947784) (lf 15772459235) (lf 15772459235)) (lf 3309873)) (node (node (lf 84022336846697872777953286) (lf 105558217064472) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9371806279240076607646) (lf 837769592691966006) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 136355080077512) (lf 936859783100186644) (lf 136355080077512) (lf 136355080077512)) (lf 3539301)) (node (node (lf 2886000675) (lf 1026920777309929500) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125765) (lf 1144019866924793920) (lf 119310502125765) (lf 119310502125765)) (node (lf 1007715) (lf 891820490707484740) (lf 1007715) (lf 1007715)) (lf 9328918552))) (node (node (node (lf 4630585349) (lf 837769590141796363) (lf 4630585349) (lf 4630585349)) (node (lf 7449600047) (lf 136352327729216) (lf 7449600047) (lf 7449600047)) (node (lf 52232641470535) (lf 9150639029324633423974) (lf 52232641470535) (lf 52232641470535)) (lf 3178765)) (node (node (lf 1695883) (lf 136347495694343) (lf 1695883) (lf 1695883)) (node (lf 136902151184567) (lf 1035922479141011500) (lf 136902151184567) (lf 136902151184567)) (node (lf 127558718603428) (lf 828743704692031500) (lf 127558718603428) (lf 127558718603428)) (lf 3309887)) (node (node (lf 5972893717) (lf 128649974693912) (lf 5972893717) (lf 5972893717)) (node (lf 13624713411) (lf 1116992771199696950) (lf 13624713411) (lf 13624713411)) (node (lf 893035) (lf 7969885235038023893014) (lf 893035) (lf 893035)) (lf 3391859)) (node (node (lf 10773348923200854310916) (lf 136347495612444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035209) (lf 1144024264971337800) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023543) (lf 936859786321412164) (lf 2023543) (lf 2023543)) (lf 102263909990428))) (node (node (node (lf 188423) (lf 102260621656075) (lf 188423) (lf 188423)) (node (lf 106114751783085) (lf 17046683724) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426767385) (lf 101166210834470) (lf 66526426767385) (lf 66526426767385)) (lf 3227927)) (node (node (lf 11879456909) (lf 229400) (lf 11879456909) (lf 11879456909)) (node (lf 104466155454634) (lf 1116994970222805044) (lf 104466155454634) (lf 104466155454634)) (node (lf 131407277777063) (lf 8560027917512914272268) (lf 131407277777063) (lf 131407277777063)) (lf 3195211)) (node (node (lf 1302559) (lf 1053968763756265496) (lf 1302559) (lf 1302559)) (node (lf 15369543875) (lf 9372062982216054931510) (lf 15369543875) (lf 15369543875)) (node (lf 8523735119) (lf 936859783502839834) (lf 8523735119) (lf 8523735119)) (lf 3441021)) (node (node (lf 1035923583015338118) (lf 11543347244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128656686538890) (lf 128649974726732) (lf 128656686538890) (lf 128656686538890)) (node (lf 2039929) (lf 1044949476316086346) (lf 2039929) (lf 2039929)) (lf 136348770959388)))) (node (node (node (node (lf 155655) (lf 1106016) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 17046683700) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 128649974775894) (lf 14966972619) (lf 14966972619)) (lf 69826438225983)) (node (node (lf 614411) (lf 6443073547) (lf 614411) (lf 614411)) (node (lf 1387172460461703204) (lf 128658162139236) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14966964382) (lf 8191029983444245594120) (lf 14966964382) (lf 14966964382)) (lf 3309863)) (node (node (lf 12013756563) (lf 1035922479140667416) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117039) (lf 139646433181748) (lf 140200686117039) (lf 140200686117039)) (node (lf 7047274569) (lf 7969687075554907602964) (lf 7047274569) (lf 7047274569)) (lf 3318163)) (node (node (lf 6509797401) (lf 94564040146972) (lf 6509797401) (lf 6509797401)) (node (lf 1646665) (lf 1144016568389992506) (lf 1646665) (lf 1646665)) (node (lf 202317522370664) (lf 8191246172719034187814) (lf 202317522370664) (lf 202317522370664)) (lf 100064886702104))) (node (node (node (lf 1597575) (lf 100059182432267) (lf 1597575) (lf 1597575)) (node (lf 95119165653132) (lf 12482986042) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728659) (lf 1144050653250650202) (lf 1728659) (lf 1728659)) (lf 3293443)) (node (node (lf 647185) (lf 139646433148935) (lf 647185) (lf 647185)) (node (lf 135802102669479) (lf 9371783753541599313964) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504007363) (lf 8560181037701221892104) (lf 15504007363) (lf 15504007363)) (lf 3473717)) (node (node (lf 100615985488019) (lf 1117002666804314136) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691389105) (lf 864791190456238134) (lf 106115691389105) (lf 106115691389105)) (node (lf 109412288176133265261609002) (lf 936833394954944534) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3391851)) (node (node (lf 11476967587) (lf 102259682131996) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035271) (lf 1026926274868412480) (lf 128107132035271) (lf 128107132035271)) (node (lf 679987) (lf 972886383511928902) (lf 679987) (lf 679987)) (lf 136348502523928))) (node (node (node (lf 2483200005) (lf 100064618561590) (lf 2483200005) (lf 2483200005)) (node (lf 16040468655) (lf 13422510152) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 999873891919446024) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211535)) (node (node (lf 1433759) (lf 1035953267949748324) (lf 1433759) (lf 1433759)) (node (lf 16644571321) (lf 1026915279752085548) (lf 16644571321) (lf 16644571321)) (node (lf 1892455) (lf 7453151215494289850380) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 50029725442067) (lf 125351037190168) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161633475) (lf 1026920777310191670) (lf 14161633475) (lf 14161633475)) (node (lf 893029) (lf 972891878788366358) (lf 893029) (lf 893029)) (lf 3375481)) (node (node (lf 125355869642914) (lf 128649974726684) (lf 125355869642914) (lf 125355869642914)) (node (lf 8560226109437932765320) (lf 1144024264971386952) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8121147447) (lf 8560262135479863541828) (lf 8121147447) (lf 8121147447)) (lf 5771591691))) (node (node (node (lf 1237127) (lf 1144016568994218042) (lf 1237127) (lf 1237127)) (node (lf 97318457409680) (lf 15435874390) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909840411) (lf 999903578733396030) (lf 52232909840411) (lf 52232909840411)) (lf 3162395)) (node (node (lf 14027202705) (lf 11543085080) (lf 14027202705) (lf 14027202705)) (node (lf 855786745484361882) (lf 105559559241780) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 131407143526567) (lf 972878683977744396) (lf 131407143526567) (lf 131407143526567)) (lf 3457357)) (node (node (lf 778271) (lf 11543085084) (lf 778271) (lf 778271)) (node (lf 1026930679425286276) (lf 9371846811632964010042) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110621361574202983892762670) (lf 828753601907441700) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3359103)) (node (node (lf 1400875) (lf 125355869110316) (lf 1400875) (lf 1400875)) (node (lf 1495254455082893380) (lf 128649974775884) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1693419988130267224) (lf 1044953874765250648) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1105972)))) (node (node (node (node (lf 286739) (lf 15436177510) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 12214517814) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 1144040757645852758) (lf 16040845519) (lf 16040845519)) (lf 140204310388959)) (node (node (lf 1663115) (lf 128652189450316) (lf 1663115) (lf 1663115)) (node (lf 1499191) (lf 136354877866086) (lf 1499191) (lf 1499191)) (node (lf 139652943691934) (lf 828753600028393480) (lf 139652943691934) (lf 139652943691934)) (lf 3244331)) (node (node (lf 29138736029715) (lf 837769590141796376) (lf 29138736029715) (lf 29138736029715)) (node (lf 140200551866551) (lf 1117018059967332404) (lf 140200551866551) (lf 140200551866551)) (node (lf 13282196222757368004680) (lf 972878684514615316) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3440993)) (node (node (lf 6510092305) (lf 5100699676) (lf 6510092305) (lf 6510092305)) (node (lf 57730333745223) (lf 9372062984415078187066) (lf 57730333745223) (lf 57730333745223)) (node (lf 202317388120112) (lf 8560081977201117233194) (lf 202317388120112) (lf 202317388120112)) (lf 109960491499544))) (node (node (node (lf 1335443) (lf 5771788295) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 136351925076026) (lf 3288719399) (lf 3288719399)) (node (lf 1777813) (lf 1144040757645852768) (lf 1777813) (lf 1777813)) (lf 3547567)) (node (node (lf 81605370723245044590002182) (lf 125351037190155) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802505322647) (lf 900814488574951468) (lf 135802505322647) (lf 135802505322647)) (node (lf 1876069) (lf 1044949471886901256) (lf 1876069) (lf 1876069)) (lf 3424567)) (node (node (lf 819742003734659206) (lf 126450682920984) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953518256) (lf 8486403093894271664182) (lf 12953518256) (lf 12953518256)) (node (lf 131407411962027) (lf 8191102048734865047574) (lf 131407411962027) (lf 131407411962027)) (lf 3285391)) (node (node (lf 12013854883) (lf 5771984924) (lf 12013854883) (lf 12013854883)) (node (lf 128106595147913) (lf 1035937872303718472) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023603) (lf 118761215950936) (lf 2023603) (lf 2023603)) (lf 1138716))) (node (node (node (lf 11074084997) (lf 1035927978913873974) (lf 11074084997) (lf 11074084997)) (node (lf 12819226791) (lf 128656283091016) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 114358605537292) (lf 66526963769431) (lf 66526963769431)) (lf 3326223)) (node (node (lf 1187857) (lf 1144039658134208523) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957909034) (lf 9150611975841031946284) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 57731273252903) (lf 8559955859918876213260) (lf 57731273252903) (lf 57731273252903)) (lf 3342661)) (node (node (lf 85232590957989897410068490) (lf 139646433181720) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505150531) (lf 1026920777310224438) (lf 55530505150531) (lf 55530505150531)) (node (lf 7315693613) (lf 8560262110191096102934) (lf 7315693613) (lf 7315693613)) (lf 3473785)) (node (node (lf 1368103) (lf 139646433230876) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 9371981927318366765128) (lf 50032947060803) (lf 50032947060803)) (node (lf 7986798679) (lf 999913479773864006) (lf 7986798679) (lf 7986798679)) (lf 6442680331))) (node (node (node (lf 9739988966106397196292) (lf 105558888153099) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3691421747) (lf 786522) (lf 3691421747) (lf 3691421747)) (node (lf 12765696389844702937114) (lf 130855843307630) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3293467)) (node (node (lf 1812111379) (lf 12885426200) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956091) (lf 125351037075508) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407143297191) (lf 999913475881549836) (lf 131407143297191) (lf 131407143297191)) (lf 3424599)) (node (node (lf 4228112407) (lf 12885426204) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 1026922976333365306) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773485263) (lf 1044949473765949476) (lf 140203773485263) (lf 140203773485263)) (lf 3473791)) (node (node (lf 90068884532267569981440010) (lf 12214255668) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 1117018059967332428) (lf 1695823) (lf 1695823)) (node (lf 136905708339416) (lf 8781695136252470034526) (lf 136905708339416) (lf 136905708339416)) (lf 12214919222)))) (node (node (node (node (lf 1106053) (lf 17046757502) (lf 1106053) (lf 1106053)) (node (lf 11068532857727317475340) (lf 126456051843126) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027440272) (lf 126450683084890) (lf 14027440272) (lf 14027440272)) (lf 140204243271870)) (node (node (lf 80999653353768227677749252) (lf 9060483158) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437512784544503578662) (lf 139654620758136) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6913040483) (lf 972878683709308936) (lf 6913040483) (lf 6913040483)) (lf 3440941)) (node (node (lf 29139004465157) (lf 1026920777309929496) (lf 29139004465157) (lf 29139004465157)) (node (lf 7084410014100092207262) (lf 7379535399074901999670) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 136904835899593) (lf 936857584076898324) (lf 136904835899593) (lf 136904835899593)) (lf 3391845)) (node (node (lf 1335331) (lf 126450682724380) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 1053947873035124800) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007735) (lf 114361558761520) (lf 1007735) (lf 1007735)) (lf 9060433944))) (node (node (node (lf 1089541) (lf 125351036878859) (lf 1089541) (lf 1089541)) (node (lf 4228243499) (lf 12885606464) (lf 4228243499) (lf 4228243499)) (node (lf 48934106587207) (lf 9150621013826612281444) (lf 48934106587207) (lf 48934106587207)) (lf 3227913)) (node (node (lf 1433745) (lf 136348770959450) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651925142) (lf 1035922479140929580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 107598678076773038304034852) (lf 6051198665889813790732) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3506491)) (node (node (lf 1677910025) (lf 6040502296) (lf 1677910025) (lf 1677910025)) (node (lf 5033746499) (lf 100062001201206) (lf 5033746499) (lf 5033746499)) (node (lf 130857656139946) (lf 1044936278686892054) (lf 130857656139946) (lf 130857656139946)) (lf 3441009)) (node (node (lf 8338730055520019054755) (lf 136347495530524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502109321) (lf 109957605933128) (lf 119310502109321) (lf 119310502109321)) (node (lf 135255098540210) (lf 1044953873154637912) (lf 135255098540210) (lf 135255098540210)) (lf 100064618266652))) (node (node (node (lf 13221601413) (lf 1144014369970962486) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622125) (lf 786508) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426882073) (lf 114359545012250) (lf 66526426882073) (lf 66526426882073)) (lf 3227925)) (node (node (lf 139273) (lf 1117021359777448042) (lf 139273) (lf 139273)) (node (lf 105015911276715) (lf 1035927976698888244) (lf 105015911276715) (lf 105015911276715)) (node (lf 108203214782563847118798918) (lf 828747003226963980) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260743)) (node (node (lf 1946378261) (lf 136347495694360) (lf 1946378261) (lf 1946378261)) (node (lf 97926681079912863791333380) (lf 1144014369366736950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523735147) (lf 1044936278955327514) (lf 8523735147) (lf 8523735147)) (lf 3219847)) (node (node (lf 88859811120685952352403462) (lf 100067101294636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 136347495612492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130743) (lf 8560289158177139441734) (lf 16712130743) (lf 16712130743)) (lf 126450682527755))) (node (node (node (lf 79174032212100) (lf 1035933474257109003) (lf 79174032212100) (lf 79174032212100)) (node (lf 3959873587) (lf 16643981402) (lf 3959873587) (lf 3959873587)) (node (lf 53332690034775) (lf 828743704423596040) (lf 53332690034775) (lf 53332690034775)) (lf 3211553)) (node (node (lf 82814444134824463330082835) (lf 737304) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 96111964126363120197550110) (lf 6443155508) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8781695141208057757862) (lf 828744804740546580) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277145)) (node (node (lf 12819095707) (lf 737308) (lf 12819095707) (lf 12819095707)) (node (lf 113812943986883) (lf 1144016568389828666) (lf 113812943986883) (lf 113812943986883)) (node (lf 1144045712696983758) (lf 882806693175001126) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 1879244811)) (node (node (lf 129204227498147) (lf 622644) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989319) (lf 1144050653250650188) (lf 6375989319) (lf 6375989319)) (lf 136904768684216) (lf 12885426187))))) (node (node (node (node (node (lf 155653) (lf 704523) (lf 155653) (lf 155653)) (node (lf 8633913991695816810634) (lf 15435874356) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966989007) (lf 139646433181782) (lf 14966989007) (lf 14966989007)) (lf 1007725)) (node (node (lf 106507) (lf 109960491696200) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 16643981408) (lf 12282388627) (lf 12282388627)) (node (lf 105785658228184424395685918) (lf 7305586267904576503816) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211559)) (node (node (lf 10403111059) (lf 16643981336) (lf 10403111059) (lf 10403111059)) (node (lf 140200686117051) (lf 6443188276) (lf 140200686117051) (lf 140200686117051)) (node (lf 7047274597) (lf 6125012668180596998164) (lf 7047274597) (lf 7047274597)) (lf 3490139)) (node (node (lf 4362330141) (lf 17046683676) (lf 4362330141) (lf 4362330141)) (node (lf 1035937878814244998) (lf 1026922976333479994) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9372022478413690945710) (lf 999900283486847014) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 9060122648))) (node (node (node (lf 1138823) (lf 94564040146955) (lf 1138823) (lf 1138823)) (node (lf 96768634470564) (lf 109963645616186) (lf 96768634470564) (lf 96768634470564)) (node (lf 5839151171) (lf 1053968763756265562) (lf 5839151171) (lf 5839151171)) (lf 3195139)) (node (node (lf 94567664820362) (lf 136348502523990) (lf 94567664820362) (lf 94567664820362)) (node (lf 105015777091735) (lf 9150404810258172526636) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789635) (lf 936857583271591944) (lf 15369789635) (lf 15369789635)) (lf 3375413)) (node (node (lf 84023517438318590189256710) (lf 1116998268757737496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1581121) (lf 9150422830154240180278) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 972891878654148628) (lf 1925227) (lf 1925227)) (lf 3408231)) (node (node (lf 3422871587) (lf 1035927976698888220) (lf 3422871587) (lf 3422871587)) (node (lf 128106595147973) (lf 1026926274868363328) (lf 128106595147973) (lf 128106595147973)) (node (lf 1007667) (lf 114362364133444) (lf 1007667) (lf 1007667)) (lf 125353654517784))) (node (node (node (lf 1409392645) (lf 100064618528822) (lf 1409392645) (lf 1409392645)) (node (lf 11879702699) (lf 139650862661696) (lf 11879702699) (lf 11879702699)) (node (lf 47834326425623) (lf 9372063008604333998182) (lf 47834326425623) (lf 47834326425623)) (lf 3195149)) (node (node (lf 1302663) (lf 136347495694347) (lf 1302663) (lf 1302663)) (node (lf 136352328261814) (lf 1116987273641639980) (lf 136352328261814) (lf 136352328261814)) (node (lf 1044961022799544484) (lf 7010429357724455305228) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3350935)) (node (node (lf 48929945329673) (lf 136347495612440) (lf 48929945329673) (lf 48929945329673)) (node (lf 13624729795) (lf 1144014369366573110) (lf 13624729795) (lf 13624729795)) (node (lf 7315742821) (lf 8191246163922941165590) (lf 7315742821) (lf 7315742821)) (lf 3424627)) (node (node (lf 125905692565667) (lf 139646433148956) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107668906121) (lf 1026930672914923592) (lf 128107668906121) (lf 128107668906121)) (node (lf 8523817079) (lf 972891881875374148) (lf 8523817079) (lf 8523817079)) (lf 105557411463179))) (node (node (node (lf 319495) (lf 1026922976333217803) (lf 319495) (lf 319495)) (node (lf 106114751766673) (lf 737366) (lf 106114751766673) (lf 106114751766673)) (node (lf 12691792317210438467608) (lf 101166881923120) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3277079)) (node (node (lf 14026940557) (lf 3489890328) (lf 14026940557) (lf 14026940557)) (node (lf 104466155454618) (lf 105558217064500) (lf 104466155454618) (lf 104466155454618)) (node (lf 135805324288199) (lf 828753600296828940) (lf 135805324288199) (lf 135805324288199)) (lf 3260747)) (node (node (lf 253979) (lf 1144040757645852696) (lf 253979) (lf 253979)) (node (lf 15369576645) (lf 7379562422871689527354) (lf 15369576645) (lf 15369576645)) (node (lf 8523735087) (lf 999913476821073946) (lf 8523735087) (lf 8523735087)) (lf 3473789)) (node (node (lf 1035927981061849222) (lf 11543429164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128656485138570) (lf 136347495645260) (lf 128656485138570) (lf 128656485138570)) (node (lf 13872496543863466164312) (lf 8781650089261079969866) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 139647037456412)))) (node (node (node (node (lf 155659) (lf 786443) (lf 155659) (lf 155659)) (node (lf 26941055131685) (lf 105565330604086) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 136347495694422) (lf 16040714443) (lf 16040714443)) (lf 14093884496544902529118)) (node (node (lf 1155211) (lf 125353654517836) (lf 1155211) (lf 1155211)) (node (lf 1387172460461703188) (lf 136354743648356) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 17047478430) (lf 936833394015420424) (lf 17047478430) (lf 17047478430)) (lf 3326247)) (node (node (lf 14161240211) (lf 1144008871808172056) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117023) (lf 125351037239348) (lf 140200686117023) (lf 140200686117023)) (node (lf 8121032805) (lf 8781343814799604269076) (lf 8121032805) (lf 8121032805)) (lf 3342687)) (node (node (lf 6509797393) (lf 94564442800156) (lf 6509797393) (lf 6509797393)) (node (lf 48933166964805) (lf 9371972912422530613306) (lf 48933166964805) (lf 48933166964805)) (node (lf 1657385143260479536) (lf 8191327237512327004198) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 102263641554968))) (node (node (node (lf 1204363) (lf 105562176487476) (lf 1204363) (lf 1204363)) (node (lf 96768634421388) (lf 12483035194) (lf 96768634421388) (lf 96768634421388)) (node (lf 1777875) (lf 1035953265466703968) (lf 1777875) (lf 1777875)) (lf 3318163)) (node (node (lf 253963) (lf 139647037456470) (lf 253963) (lf 253963)) (node (lf 105015642841255) (lf 864785692227010604) (lf 105015642841255) (lf 105015642841255)) (node (lf 15504007331) (lf 936859782294880264) (lf 15504007331) (lf 15504007331)) (lf 3522869)) (node (node (lf 86871553228934) (lf 1144024264971190296) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115624272048) (lf 8412580088802280210486) (lf 106115624272048) (lf 106115624272048)) (node (lf 109412288176133265261412394) (lf 828752501456273430) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3441003)) (node (node (lf 12013838499) (lf 1026922976333217820) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614601) (lf 1116998268757999680) (lf 114912455614601) (lf 114912455614601)) (node (lf 111830139851395718072385586) (lf 999907981276201030) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 139647037456408))) (node (node (node (lf 4630683653) (lf 100062001020939) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 13422559304) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038389123694614) (lf 666609718516678668) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3244303)) (node (node (lf 1695903) (lf 1053967664244621323) (lf 1695903) (lf 1695903)) (node (lf 1531963) (lf 1035922479141044268) (lf 1531963) (lf 1531963)) (node (lf 57731273482279) (lf 936830095748923404) (lf 57731273482279) (lf 57731273482279)) (lf 3178821)) (node (node (lf 50031738724379) (lf 126450683035672) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 1116992771199778870) (lf 15235375299) (lf 15235375299)) (node (lf 893005) (lf 999913476552638486) (lf 893005) (lf 893005)) (lf 3408249)) (node (node (lf 1026915284114751620) (lf 139646433181724) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 8486529204579442917448) (lf 1663051) (lf 1663051)) (node (lf 8523800679) (lf 8781695121958818873412) (lf 8523800679) (lf 8523800679)) (lf 9328836636))) (node (node (node (lf 1368199) (lf 1144016568389681163) (lf 1368199) (lf 1368199)) (node (lf 105564995960976) (lf 15704342614) (lf 105564995960976) (lf 105564995960976)) (node (lf 50033349713947) (lf 999907976779907142) (lf 50033349713947) (lf 50033349713947)) (lf 3195163)) (node (node (lf 936845489248239752) (lf 426008) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1564735) (lf 1026926274868150324) (lf 1564735) (lf 1564735)) (node (lf 127008828350631) (lf 1044936278015803404) (lf 127008828350631) (lf 127008828350631)) (lf 3490125)) (node (node (lf 2080595991) (lf 426012) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 102260353368122) (lf 1630279) (lf 1630279)) (node (lf 140203773485287) (lf 8560054952304818077732) (lf 140203773485287) (lf 140203773485287)) (lf 3383707)) (node (node (lf 58827831877675) (lf 126455380754476) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495254455082893324) (lf 136347495694412) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 136905775456441) (lf 1044957173300133982) (lf 136905775456441) (lf 136905775456441)) (lf 425995)))) (node (node (node (node (lf 548883) (lf 15704612970) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 12214550582) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027440328) (lf 1144042956669141078) (lf 14027440328) (lf 14027440328)) (lf 140204310388927)) (node (node (lf 1155085) (lf 136347495530507) (lf 1155085) (lf 1155085)) (node (lf 34638307680295) (lf 139653412798566) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510338137) (lf 882806691161735176) (lf 6510338137) (lf 6510338137)) (lf 3309867)) (node (node (lf 29139004465171) (lf 100060658843672) (lf 29139004465171) (lf 29139004465171)) (node (lf 140200551866543) (lf 1144039658134208564) (lf 140200551866543) (lf 140200551866543)) (node (lf 136904835916005) (lf 999900282278887444) (lf 136904835916005) (lf 136904835916005)) (lf 3490145)) (node (node (lf 10625612833327407104016) (lf 5771788316) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 48933166964745) (lf 900825483691229248) (lf 48933166964745) (lf 48933166964745)) (node (lf 958563) (lf 972878685991010346) (lf 958563) (lf 958563)) (lf 9328754712))) (node (node (node (lf 1597587) (lf 9060401204) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 139650460008506) (lf 4228259887) (lf 4228259887)) (node (lf 14564237461) (lf 1117021358502264928) (lf 14564237461) (lf 14564237461)) (lf 3383707)) (node (node (lf 1187979) (lf 126450683035659) (lf 1187979) (lf 1187979)) (node (lf 135801968320663) (lf 94563771973676) (lf 135801968320663) (lf 135801968320663)) (node (lf 57731139018789) (lf 8191327221019652587528) (lf 57731139018789) (lf 57731139018789)) (lf 3522871)) (node (node (lf 1677910037) (lf 128649974611992) (lf 1677910037) (lf 1677910037)) (node (lf 1597507) (lf 9371846809433940754486) (lf 1597507) (lf 1597507)) (node (lf 131407411765419) (lf 891813891356016662) (lf 131407411765419) (lf 131407411765419)) (lf 3309935)) (node (node (lf 15235080355) (lf 125351037075484) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013061) (lf 1117002666804346952) (lf 119311039013061) (lf 119311039013061)) (node (lf 1859795) (lf 122059750834270) (lf 1859795) (lf 1859795)) (lf 94560953008139))) (node (node (node (lf 13221568645) (lf 1053942377423388726) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 136352864600136) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348761) (lf 999876090942701580) (lf 53332287348761) (lf 53332287348761)) (lf 3424531)) (node (node (lf 1140957193) (lf 1117019159478976523) (lf 1140957193) (lf 1140957193)) (node (lf 11585104751532957909018) (lf 9150638997438796218412) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 61029808365639) (lf 8781316788803793485836) (lf 61029808365639) (lf 61029808365639)) (lf 3162439)) (node (node (lf 86871821664394) (lf 125351037239320) (lf 86871821664394) (lf 86871821664394)) (node (lf 55530505183301) (lf 1144014369366687798) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315497005) (lf 8560289131788860375062) (lf 7315497005) (lf 7315497005)) (lf 3506553)) (node (node (lf 10846928735012479320070) (lf 1144042956669141020) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829040083011) (lf 9371999941716876279880) (lf 58829040083011) (lf 58829040083011)) (node (lf 7986667575) (lf 1044949476047650886) (lf 7986667575) (lf 7986667575)) (lf 9328918556))) (node (node (node (lf 79791760533807327459983364) (lf 105559156588551) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3959857203) (lf 15301640282) (lf 3959857203) (lf 3959857203)) (node (lf 12765696388194831515674) (lf 1071978764957499486) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3490077)) (node (node (lf 1812127763) (lf 13422362648) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956087) (lf 126450682921012) (lf 69823350956087) (lf 69823350956087)) (node (lf 135805189808295) (lf 8781695091172493295628) (lf 135805189808295) (lf 135805189808295)) (lf 3490135)) (node (node (lf 6375596055) (lf 13422362652) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821732469624815622) (lf 1035930175722324026) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203773485231) (lf 828755801064947750) (lf 140203773485231) (lf 140203773485231)) (lf 3506559)) (node (node (lf 102816082665643) (lf 12482723892) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 1144039658134208588) (lf 5302214727) (lf 5302214727)) (lf 136905708339384) (lf 12214255627)))) (node (node (node (node (lf 1138821) (lf 17046683659) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786243596) (lf 128655075131446) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912791167120) (lf 128649974775898) (lf 114912791167120) (lf 114912791167120)) (lf 140204243140798)) (node (node (lf 81000833945388945089052676) (lf 6443155467) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512784544503578646) (lf 94563100688428) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181475939) (lf 999900281473581064) (lf 7181475939) (lf 7181475939)) (lf 3457325)) (node (node (lf 10182728842672787832836) (lf 1026922976333217816) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9371810785588751548590) (lf 837769591349788726) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 136355080093924) (lf 7969885233938512265236) (lf 136355080093924) (lf 136355080093924)) (lf 3424613)) (node (node (lf 2617548835) (lf 136347495333916) (lf 2617548835) (lf 2617548835)) (node (lf 57729259970569) (lf 1116998268757835840) (lf 57729259970569) (lf 57729259970569)) (node (lf 974947) (lf 8781695110963702595632) (lf 974947) (lf 974947)) (lf 6039994379))) (node (node (node (lf 872488965) (lf 126452897726516) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 12885639232) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 9371981942711529554020) (lf 52232775721031) (lf 52232775721031)) (lf 3260681)) (node (node (lf 1695889) (lf 139646433181707) (lf 1695889) (lf 1695889)) (node (lf 9076626847213796245654) (lf 1053936877918847020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 128108474425509) (lf 6124985642184786214924) (lf 128108474425509) (lf 128108474425509)) (lf 3522875)) (node (node (lf 5972893719) (lf 6443155480) (lf 5972893719) (lf 5972893719)) (node (lf 6644359235) (lf 1026920777310109750) (lf 6644359235) (lf 6644359235)) (node (lf 130857655943338) (lf 1071957876451164182) (lf 130857655943338) (lf 130857655943338)) (lf 3457393)) (node (node (lf 1351717) (lf 139646433067036) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 1117002666804428872) (lf 128106595131529) (lf 128106595131529)) (node (lf 991349) (lf 1071975470918910040) (lf 991349) (lf 991349)) (lf 100059182235659))) (node (node (node (lf 11074183301) (lf 864793392096739386) (lf 11074183301) (lf 11074183301)) (node (lf 4362477615) (lf 15301640268) (lf 4362477615) (lf 4362477615)) (node (lf 66526963769417) (lf 792723702625468452) (lf 66526963769417) (lf 66526963769417)) (lf 3277077)) (node (node (lf 3288473609) (lf 1144042956669141003) (lf 3288473609) (lf 3288473609)) (node (lf 105015911276699) (lf 1144014369366392884) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108608643271) (lf 7305604284502109274124) (lf 128108608643271) (lf 128108608643271)) (lf 3293511)) (node (node (lf 1946378253) (lf 139646433230872) (lf 1946378253) (lf 1946378253)) (node (lf 11953940559313576148996) (lf 8486529194683838267446) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449960527) (lf 936856484967907354) (lf 7449960527) (lf 7449960527)) (lf 3375485)) (node (node (lf 127005875298467) (lf 102266124582956) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 139646433149004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114783975) (lf 8781650087062056714310) (lf 17114783975) (lf 17114783975)) (lf 128649974218763))) (node (node (node (lf 900799099506311300) (lf 1116998269764829248) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959840803) (lf 17046683738) (lf 3959840803) (lf 3959840803)) (node (lf 69825498701915) (lf 936830095480487944) (lf 69825498701915) (lf 69825498701915)) (lf 3244321)) (node (node (lf 10134659219) (lf 786456) (lf 10134659219) (lf 10134659219)) (node (lf 96114251527134608588390430) (lf 125351037157428) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9076843046387410583718) (lf 936831195797438484) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359067)) (node (node (lf 14966579355) (lf 786460) (lf 14966579355) (lf 14966579355)) (node (lf 127007083520195) (lf 1035930175722405946) (lf 127007083520195) (lf 127007083520195)) (node (lf 1144045712696983726) (lf 891813892429758502) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 9328361496)) (node (node (lf 129205167038635) (lf 704564) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731143) (lf 6443188310) (lf 7449731143) (lf 7449731143)) (lf 1040507) (lf 12886040640))))) (node (node (node (node (node (lf 286725) (lf 1138774) (lf 286725) (lf 286725)) (node (lf 8633913990596238000266) (lf 15704342580) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040730831) (lf 125351037239382) (lf 16040730831) (lf 16040730831)) (lf 208915397509228)) (node (node (lf 221195) (lf 1144024265575612488) (lf 221195) (lf 221195)) (node (lf 12550824099) (lf 17046683744) (lf 12550824099) (lf 12550824099)) (node (lf 105785658223678075989245982) (lf 936831194992132104) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3227943)) (node (node (lf 12013723795) (lf 17046683672) (lf 12013723795) (lf 12013723795)) (node (lf 106115691372719) (lf 126450683035700) (lf 106115691372719) (lf 106115691372719)) (node (lf 66527500755045) (lf 828747003763834900) (lf 66527500755045) (lf 66527500755045)) (lf 3539291)) (node (node (lf 6509813789) (lf 94561490010140) (lf 6509813789) (lf 6509813789)) (node (lf 1035941177416278150) (lf 1053944574500356154) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449976937) (lf 1044936279760633894) (lf 7449976937) (lf 7449976937)) (lf 9328558104))) (node (node (node (lf 1204359) (lf 1026915279751708683) (lf 1204359) (lf 1204359)) (node (lf 792728653582860428) (lf 12482871354) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151123) (lf 1144040757645852762) (lf 5839151123) (lf 5839151123)) (lf 3227907)) (node (node (lf 94567463469188) (lf 136347495612427) (lf 94567463469188) (lf 94567463469188)) (node (lf 135802505339063) (lf 837764093791649836) (lf 135802505339063) (lf 135802505339063)) (node (lf 15369789603) (lf 7969885227341442498568) (lf 15369789603) (lf 15369789603)) (lf 3391797)) (node (node (lf 84023517546408279848181766) (lf 109956934729752) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362592305) (lf 7379562420672666271798) (lf 4362592305) (lf 4362592305)) (node (lf 61030076604459) (lf 1044949472692207636) (lf 61030076604459) (lf 61030076604459)) (lf 3309929)) (node (node (lf 6644097059) (lf 1116992771199516700) (lf 6644097059) (lf 6644097059)) (node (lf 110514274869385) (lf 1053947873035239488) (lf 110514274869385) (lf 110514274869385)) (node (lf 811091) (lf 972885284000301124) (lf 811091) (lf 811091)) (lf 126452897726488))) (node (node (node (lf 2483134469) (lf 100061329932299) (lf 2483134469) (lf 2483134469)) (node (lf 11879702695) (lf 13422395464) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 9372063010803357253738) (lf 52232641372183) (lf 52232641372183)) (lf 3244301)) (node (node (lf 1433735) (lf 136348770959456) (lf 1433735) (lf 1433735)) (node (lf 16644513974) (lf 1144008871808516140) (lf 16644513974) (lf 16644513974)) (node (lf 125909249589412) (lf 7231790286609372577804) (lf 125909249589412) (lf 125909249589412)) (lf 3408193)) (node (node (lf 5972893705) (lf 139646433148952) (lf 5972893705) (lf 5972893705)) (node (lf 14161600707) (lf 100061598629942) (lf 14161600707) (lf 14161600707)) (node (lf 7315742797) (lf 8560181045397803286550) (lf 7315742797) (lf 7315742797)) (lf 3506547)) (node (node (lf 125905692565637) (lf 125351037190172) (lf 125905692565637) (lf 125905692565637)) (node (lf 8560262142083443769540) (lf 1035937872303882312) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8121147495) (lf 999913479639646276) (lf 8121147495) (lf 8121147495)) (lf 5100503051))) (node (node (node (lf 581639) (lf 1035930175722176523) (lf 581639) (lf 581639)) (node (lf 864788446912544912) (lf 786518) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885001) (lf 999895882152001584) (lf 16711885001) (lf 16711885001)) (lf 3293463)) (node (node (lf 11879456905) (lf 126450682527768) (lf 11879456905) (lf 11879456905)) (node (lf 104466155389082) (lf 105558888153140) (lf 104466155389082) (lf 104466155389082)) (node (lf 128108608413863) (lf 8560054939110678544396) (lf 128108608413863) (lf 128108608413863)) (lf 3342667)) (node (node (lf 253975) (lf 1144042956669141016) (lf 253975) (lf 253975)) (node (lf 125907571875973) (lf 864793388808405050) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438324327) (lf 1044949473094860826) (lf 69826438324327) (lf 69826438324327)) (lf 3506557)) (node (node (lf 1035927981531652230) (lf 11543461932) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053955576127045770) (lf 125351037239372) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1693419988264583272) (lf 8781695125257353756746) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 11543085067)))) (node (node (node (node (lf 286731) (lf 15301640203) (lf 286731) (lf 286731)) (node (lf 26941055131661) (lf 109963377180726) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 139646433230934) (lf 14966972615) (lf 14966972615)) (lf 14093884496544902529086)) (node (node (lf 1269899) (lf 126450682920971) (lf 1269899) (lf 1269899)) (node (lf 11363716796102272647188) (lf 139653278580836) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 139652943691934) (lf 8191047997842755108872) (lf 139652943691934) (lf 139652943691934)) (lf 3162411)) (node (node (lf 7748434236364146507923) (lf 5771788312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911309487) (lf 139646433230900) (lf 105015911309487) (lf 105015911309487)) (node (lf 7047258185) (lf 828752501322055700) (lf 7047258185) (lf 7047258185)) (lf 3375457)) (node (node (lf 6510092317) (lf 1026915279751708700) (lf 6510092317) (lf 6510092317)) (node (lf 57729259987013) (lf 9150639005135377612858) (lf 57729259987013) (lf 57729259987013)) (node (lf 202317522370608) (lf 8560289140584953397286) (lf 202317522370608) (lf 202317522370608)) (lf 102263909990424))) (node (node (node (lf 1335435) (lf 105557411659787) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (node (lf 1728709) (lf 1144039658134208608) (lf 1728709) (lf 1728709)) (lf 3449251)) (node (node (lf 647199) (lf 139646433148939) (lf 647199) (lf 647199)) (node (lf 105015642742935) (lf 864785692495446060) (lf 105015642742935) (lf 105015642742935)) (node (lf 15772442819) (lf 972891877848842248) (lf 15772442819) (lf 15772442819)) (lf 3359031)) (node (node (lf 100065692762246) (lf 5771984920) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953567416) (lf 900819986804178998) (lf 12953567416) (lf 12953567416)) (node (lf 109412288167125515646877738) (lf 828753600967917590) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3457387)) (node (node (lf 15235063971) (lf 1116998268757737500) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906183) (lf 1144019866924875840) (lf 128107668906183) (lf 128107668906183)) (node (lf 2023651) (lf 1071965575314260038) (lf 2023651) (lf 2023651)) (lf 229383))) (node (node (node (lf 9463472261) (lf 100064887046198) (lf 9463472261) (lf 9463472261)) (node (lf 12819226795) (lf 125357748158536) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 666609718919331852) (lf 1777753) (lf 1777753)) (lf 3260687)) (node (node (lf 1695919) (lf 1053967666459263076) (lf 1695919) (lf 1695919)) (node (lf 34638576115739) (lf 1144008871808548908) (lf 34638576115739) (lf 34638576115739)) (node (lf 61029942616135) (lf 7969660049559096819724) (lf 61029942616135) (lf 61029942616135)) (lf 3195205)) (node (node (lf 85231410240267290920763402) (lf 128649974726680) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8338874188302428700867) (lf 1144014369366655030) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 892973) (lf 1044949472826425366) (lf 892973) (lf 892973)) (lf 3424633)) (node (node (lf 125355399856260) (lf 126450683084828) (lf 125355399856260) (lf 125355399856260)) (node (lf 50033081294923) (lf 9150611991234194735176) (lf 50033081294923) (lf 50033081294923)) (node (lf 8523800663) (lf 936859786455629894) (lf 8523800663) (lf 8523800663)) (lf 6040027147))) (node (node (node (lf 1630343) (lf 105558217064459) (lf 1630343) (lf 1630343)) (node (lf 105564995944592) (lf 16643981398) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765696389844703002698) (lf 999910175803162698) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3244315)) (node (node (lf 1204243) (lf 12214255640) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 5771984948) (lf 35738356244535) (lf 35738356244535)) (node (lf 135805726941383) (lf 936857583540027404) (lf 135805726941383) (lf 135805726941383)) (lf 3359063)) (node (node (lf 4228112411) (lf 12214255644) (lf 4228112411) (lf 4228112411)) (node (lf 56630687899719) (lf 102260621803578) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411994831) (lf 828759099465662500) (lf 131407411994831) (lf 131407411994831)) (lf 3408255)) (node (node (lf 90067113590792198824411146) (lf 136350985551916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124496039062568972) (lf 139646433230924) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136905775325369) (lf 1071978771064406110) (lf 136905775325369) (lf 136905775325369)) (lf 1138740)))) (node (node (node (node (lf 548899) (lf 16644104312) (lf 548899) (lf 548899)) (node (lf 11068532859376786292772) (lf 12214599734) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912791167120) (lf 1144050653250650198) (lf 114912791167120) (lf 114912791167120)) (lf 140203773386943)) (node (node (lf 42333143932933) (lf 136348770959436) (lf 42333143932933) (lf 42333143932933)) (node (lf 34638307581975) (lf 136355146301546) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556818520) (lf 891813890416492552) (lf 193520556818520) (lf 193520556818520)) (lf 3375405)) (node (node (lf 29139004497941) (lf 100061329932312) (lf 29139004497941) (lf 29139004497941)) (node (lf 140200551833775) (lf 1144040757645852724) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108608659657) (lf 1044936278552674324) (lf 128108608659657) (lf 128108608659657)) (lf 3514795)) (node (node (lf 10625756948515482959888) (lf 6442876956) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 57729259986953) (lf 9371846814931498893376) (lf 57729259986953) (lf 57729259986953)) (node (lf 958547) (lf 8560262121186212380714) (lf 958547) (lf 958547)) (lf 9060401176))) (node (node (node (lf 1597603) (lf 5771788299) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 109964048269376) (lf 7449485359) (lf 7449485359)) (node (lf 1613973) (lf 1144042956669141088) (lf 1613973) (lf 1613973)) (lf 3178761)) (node (node (lf 1187975) (lf 136347495645191) (lf 1187975) (lf 1187975)) (node (lf 7010591510958326464662) (lf 94564040409132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 107598678076773038304280644) (lf 5534689831825006821388) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359035)) (node (node (lf 13745439023113) (lf 136347495530520) (lf 13745439023113) (lf 13745439023113)) (node (lf 4765294659) (lf 100061330112566) (lf 4765294659) (lf 4765294659)) (node (lf 129207851638955) (lf 972878684648833046) (lf 129207851638955) (lf 129207851638955)) (lf 3375473)) (node (node (lf 12013887651) (lf 126450682920988) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035269) (lf 1144024264971223112) (lf 128107132035269) (lf 128107132035269)) (node (lf 1859763) (lf 130855843856494) (lf 1859763) (lf 1859763)) (lf 3489890315))) (node (node (node (lf 10000375941) (lf 1053942375476805643) (lf 10000375941) (lf 10000375941)) (node (lf 16040583343) (lf 139651399532616) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882121) (lf 114359142359060) (lf 66526426882121) (lf 66526426882121)) (lf 3178773)) (node (node (lf 139277) (lf 1117019160754192486) (lf 139277) (lf 139277)) (node (lf 11585104751532957843482) (lf 9372062976718496792620) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 56631493189671) (lf 936831195260567564) (lf 56631493189671) (lf 56631493189671)) (lf 3211591)) (node (node (lf 102265185853578) (lf 126450683084824) (lf 102265185853578) (lf 102265185853578)) (node (lf 55530505150469) (lf 1026920777310273590) (lf 55530505150469) (lf 55530505150469)) (node (lf 1957999) (lf 828753601236353050) (lf 1957999) (lf 1957999)) (lf 3539321)) (node (node (lf 10847144907794593103878) (lf 1144050653250650140) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 125351037157452) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114800375) (lf 8191327255104513048646) (lf 17114800375) (lf 17114800375)) (lf 125353654517788))) (node (node (node (lf 9740205138888510980100) (lf 105559156588555) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3557187619) (lf 15435874394) (lf 3557187619) (lf 3557187619)) (node (lf 104576584825607806998102042) (lf 5460866824533992112136) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3522845)) (node (node (lf 3422740499) (lf 622616) (lf 3422740499) (lf 3422740499)) (node (lf 69823216705591) (lf 136347495530548) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394310) (lf 5682272796012252938260) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539287)) (node (node (lf 6375858207) (lf 622620) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768226848774) (lf 1053944574500241466) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140203773452495) (lf 828759099599880230) (lf 140203773452495) (lf 140203773452495)) (lf 9328361479)) (node (node (lf 129204361732267) (lf 12885426228) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989323) (lf 1053968763756265548) (lf 6375989323) (lf 6375989323)) (lf 136905708208312) (lf 12482723851)))) (node (node (node (node (lf 1204357) (lf 17046790270) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 136351656640566) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027391120) (lf 139646433230938) (lf 14027391120) (lf 14027391120)) (lf 140203706269886)) (node (node (lf 81000834017446539126980612) (lf 125351037157387) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512780695877238806) (lf 1116987273641361452) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181492323) (lf 1044936277747367944) (lf 7181492323) (lf 7181492323)) (lf 3178801)) (node (node (lf 10000416900) (lf 1035930175722176536) (lf 10000416900) (lf 10000416900)) (node (lf 9371810785588751548574) (lf 837769592020877366) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 128108541542600) (lf 8191246162823429537812) (lf 128108541542600) (lf 128108541542600)) (lf 3457381)) (node (node (lf 2885984291) (lf 100060658843676) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745161) (lf 1026926274868330560) (lf 57730333745161) (lf 57730333745161)) (node (lf 974931) (lf 114361961480254) (lf 974931) (lf 974931)) (lf 9328869400))) (node (node (node (lf 1409359877) (lf 126450682724363) (lf 1409359877) (lf 1409359877)) (node (lf 4228243495) (lf 12885688384) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 9150639028225121796196) (lf 52232775720983) (lf 52232775720983)) (lf 3293449)) (node (node (lf 1302667) (lf 125351037239307) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651826838) (lf 1116987273641558060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128108474179749) (lf 6272559594774731063308) (lf 128108474179749) (lf 128108474179749)) (lf 3244351)) (node (node (lf 48929945346057) (lf 125351037157400) (lf 48929945346057) (lf 48929945346057)) (node (lf 6644392003) (lf 1035927976699068470) (lf 6644392003) (lf 6644392003)) (node (lf 129207784521898) (lf 936856484699471894) (lf 129207784521898) (lf 129207784521898)) (lf 3482023)) (node (node (lf 55528894341157) (lf 125351037157404) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107668971721) (lf 1144024264971305032) (lf 128107668971721) (lf 128107668971721)) (node (lf 958565) (lf 8560262132181328658494) (lf 958565) (lf 958565)) (lf 100064886702108))) (node (node (node (lf 13221798021) (lf 102263910137914) (lf 13221798021) (lf 13221798021)) (node (lf 4362477613) (lf 15704342604) (lf 4362477613) (lf 4362477613)) (node (lf 53332287234073) (lf 101166076616740) (lf 53332287234073) (lf 53332287234073)) (lf 3326229)) (node (node (lf 401425) (lf 1144050653854679160) (lf 401425) (lf 401425)) (node (lf 105015911211163) (lf 102259682132020) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108608643239) (lf 936833394283855884) (lf 128108608643239) (lf 128108608643239)) (lf 3342663)) (node (node (lf 1946329101) (lf 1035953265466703896) (lf 1946329101) (lf 1946329101)) (node (lf 13490495683) (lf 9371972910223507357750) (lf 13490495683) (lf 13490495683)) (node (lf 7449960495) (lf 936857584479551514) (lf 7449960495) (lf 7449960495)) (lf 3391869)) (node (node (lf 127005875364007) (lf 105564659515436) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509461699) (lf 125351037190220) (lf 129206509461699) (lf 129206509461699)) (node (lf 17114783927) (lf 8781695123058330501190) (lf 17114783927) (lf 17114783927)) (lf 128652189450268))) (node (node (node (lf 900799099506311300) (lf 1144019866924613643) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959840787) (lf 15301640288) (lf 3959840787) (lf 3959840787)) (node (lf 69825498701911) (lf 7969660047360073564168) (lf 69825498701911) (lf 69825498701911)) (lf 3277089)) (node (node (lf 10403094675) (lf 15301640216) (lf 10403094675) (lf 10403094675)) (node (lf 96114251522628260181950494) (lf 126450683002932) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9076870068535266164902) (lf 7969669061156398088212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391835)) (node (node (lf 12819095703) (lf 15301640220) (lf 12819095703) (lf 12819095703)) (node (lf 127007486189767) (lf 1116994970223034426) (lf 127007486189767) (lf 127007486189767)) (node (lf 1076488969238724782) (lf 909828290939273254) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 196615)) (node (node (lf 129205167022243) (lf 737332) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449862223) (lf 125351037190230) (lf 7449862223) (lf 7449862223)) (lf 1007723) (lf 13422878792))))) (node (node (node (node (node (lf 548869) (lf 1106010) (lf 548869) (lf 548869)) (node (lf 8633913991695749628042) (lf 16643981364) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893198023) (lf 126450683084886) (lf 13893198023) (lf 13893198023)) (lf 2089087)) (node (node (lf 352267) (lf 6040420363) (lf 352267) (lf 352267)) (node (lf 12550824083) (lf 126459138850916) (lf 12550824083) (lf 12550824083)) (node (lf 17047478478) (lf 7969669054559328321544) (lf 17047478478) (lf 17047478478)) (lf 3260711)) (node (node (lf 14161207443) (lf 1026915279751708696) (lf 14161207443) (lf 14161207443)) (node (lf 140200686117047) (lf 128649974726708) (lf 140200686117047) (lf 140200686117047)) (node (lf 8121032807) (lf 936833394820726804) (lf 8121032807) (lf 8121032807)) (lf 3277151)) (node (node (lf 4362313753) (lf 94563771711516) (lf 4362313753) (lf 4362313753)) (node (lf 1035941177349128326) (lf 1144016568389943354) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449944113) (lf 1071957877524906022) (lf 7449944113) (lf 7449944113)) (lf 100064618266648))) (node (node (node (lf 1335431) (lf 100064618266676) (lf 1335431) (lf 1335431)) (node (lf 96768634470540) (lf 12482953274) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728707) (lf 1144042956669141082) (lf 1728707) (lf 1728707)) (lf 3252619)) (node (node (lf 385041) (lf 136348770959446) (lf 385041) (lf 385041)) (node (lf 101717107859607) (lf 837764094731173932) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772475619) (lf 8191246156226359771144) (lf 15772475619) (lf 15772475619)) (lf 3424565)) (node (node (lf 84023517546408279781031942) (lf 109957605818392) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926223028272) (lf 864791189785149494) (lf 175926223028272) (lf 175926223028272)) (node (lf 109412288176133265261609034) (lf 8191327227616722354196) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359083)) (node (node (lf 11208532131) (lf 1144014369366392860) (lf 11208532131) (lf 11208532131)) (node (lf 119311039013063) (lf 1144019866924826688) (lf 119311039013063) (lf 119311039013063)) (node (lf 811059) (lf 114362498351174) (lf 811059) (lf 811059)) (lf 128652189450264))) (node (node (node (lf 4630618117) (lf 100061598367751) (lf 4630618117) (lf 4630618117)) (node (lf 12819243183) (lf 13422477384) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151174) (lf 114358337101832) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162383)) (node (node (lf 1695879) (lf 139646433230859) (lf 1695879) (lf 1695879)) (node (lf 136352328261814) (lf 94564443177004) (lf 136352328261814) (lf 136352328261814)) (node (lf 127558718357668) (lf 7305577262904345001996) (lf 127558718357668) (lf 127558718357668)) (lf 3440961)) (node (node (lf 1269787) (lf 6443188248) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 100062001283126) (lf 15235342531) (lf 15235342531)) (node (lf 7315742765) (lf 936859783234404374) (lf 7315742765) (lf 7315742765)) (lf 3252619)) (node (node (lf 94569074278532) (lf 126450683035676) (lf 94569074278532) (lf 94569074278532)) (node (lf 7969930299079227113608) (lf 1117002666804510792) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8121147479) (lf 1044949475913433156) (lf 8121147479) (lf 8121147479)) (lf 9328754716))) (node (node (node (lf 1122439) (lf 1053944576715079738) (lf 1122439) (lf 1122439)) (node (lf 105564995961004) (lf 15301640278) (lf 105564995961004) (lf 105564995961004)) (node (lf 16644776136) (lf 13960151163) (lf 16644776136) (lf 16644776136)) (lf 3326231)) (node (node (lf 14026940553) (lf 136347495137304) (lf 14026940553) (lf 14026940553)) (node (lf 102816283967642) (lf 105559156588596) (lf 102816283967642) (lf 102816283967642)) (node (lf 131407143526599) (lf 8560081960708442816524) (lf 131407143526599) (lf 131407143526599)) (lf 3391821)) (node (node (lf 516127) (lf 1144050653250650136) (lf 516127) (lf 516127)) (node (lf 15369543813) (lf 864793389479493690) (lf 15369543813) (lf 15369543813)) (node (lf 61030076833839) (lf 8560262112390119358490) (lf 61030076833839) (lf 61030076833839)) (lf 3539325)) (node (node (lf 8486322024707295297670) (lf 11543511084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 126450683084876) (lf 42336231399437) (lf 42336231399437)) (node (lf 1693419988264583256) (lf 999917878491463768) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 425991)))) (node (node (node (node (lf 548875) (lf 15436144742) (lf 548875) (lf 548875)) (node (lf 59926672416811) (lf 12214435894) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714439) (lf 1144039658134208598) (lf 16040714439) (lf 16040714439)) (lf 14093884496544902398014)) (node (node (lf 1400971) (lf 128649974611979) (lf 1400971) (lf 1400971)) (node (lf 1387172460461588500) (lf 128658296356966) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 139652943691934) (lf 828752500516749320) (lf 139652943691934) (lf 139652943691934)) (lf 3195179)) (node (node (lf 1220629) (lf 6442876952) (lf 1220629) (lf 1220629)) (node (lf 105015911309471) (lf 1035953265466703924) (lf 105015911309471) (lf 105015911309471)) (node (lf 8121032777) (lf 828753600833699860) (lf 8121032777) (lf 8121032777)) (lf 3408225)) (node (node (lf 6510092313) (lf 105557411659804) (lf 6510092313) (lf 6510092313)) (node (lf 40136939708425) (lf 9371999934020294885434) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317522337840) (lf 8781650069469870669862) (lf 202317522337840) (lf 202317522337840)) (lf 105562176487448))) (node (node (node (lf 1597579) (lf 5100699659) (lf 1597579) (lf 1597579)) (node (lf 3288719403) (lf 126456320278586) (lf 3288719403) (lf 3288719403)) (node (lf 1777861) (lf 1053968763756265568) (lf 1777861) (lf 1777861)) (lf 3482023)) (node (node (lf 647215) (lf 6443188235) (lf 647215) (lf 647215)) (node (lf 135802505322663) (lf 864785692898099244) (lf 135802505322663) (lf 135802505322663)) (node (lf 15772442787) (lf 999913475613114376) (lf 15772442787) (lf 15772442787)) (lf 3408183)) (node (node (lf 100066162565254) (lf 125351037075480) (lf 100066162565254) (lf 100066162565254)) (node (lf 12953567408) (lf 900819987475267638) (lf 12953567408) (lf 12953567408)) (node (lf 131407411962059) (lf 7969741119849947774998) (lf 131407411962059) (lf 131407411962059)) (lf 3260783)) (node (node (lf 11476983971) (lf 109956263641116) (lf 11476983971) (lf 11476983971)) (node (lf 119310502125705) (lf 109957203198024) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023635) (lf 114362766786634) (lf 2023635) (lf 2023635)) (lf 229387))) (node (node (node (lf 10000343173) (lf 1026920777309929483) (lf 10000343173) (lf 10000343173)) (node (lf 16040452267) (lf 126457259802696) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348809) (lf 114358605488140) (lf 53332287348809) (lf 53332287348809)) (lf 3293455)) (node (node (lf 7600842271574581133446) (lf 1117018061242564708) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638576050203) (lf 1116987273641721900) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029942616103) (lf 8191020978444014092300) (lf 61029942616103) (lf 61029942616103)) (lf 3227973)) (node (node (lf 85232590831888008332066826) (lf 136347495645208) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 100062001315894) (lf 1613893) (lf 1613893)) (node (lf 7315693645) (lf 8191327228716233981974) (lf 7315693645) (lf 7315693645)) (lf 3449251)) (node (node (lf 125355869642884) (lf 136347495694364) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829174317131) (lf 9150620998433449492552) (lf 58829174317131) (lf 58829174317131)) (node (lf 8523800631) (lf 972891882009591878) (lf 8523800631) (lf 8523800631)) (lf 9328869404))) (node (node (node (lf 1122313) (lf 105562176667712) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 17046683734) (lf 1466419) (lf 1466419)) (node (lf 12765696389844703002650) (lf 122059750285406) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3277083)) (node (node (lf 1543675923) (lf 12482723864) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244527) (lf 6443073588) (lf 35738356244527) (lf 35738356244527)) (node (lf 135805726941351) (lf 972891878117277708) (lf 135805726941351) (lf 135805726941351)) (lf 3408215)) (node (node (lf 6375596059) (lf 12482723868) (lf 6375596059) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 102261024456762) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411994799) (lf 8560081973902582349860) (lf 131407411994799) (lf 131407411994799)) (lf 3441023)) (node (node (lf 90068884478223274941366282) (lf 139649520484396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495254455082844172) (lf 1053967664244621388) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 136904835801273) (lf 1071984268622545000) (lf 136904835801273) (lf 136904835801273)) (lf 12214255623)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644137080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532859376786292748) (lf 125356540198966) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912791167120) (lf 125351037239386) (lf 114912791167120) (lf 114912791167120)) (lf 140204243271902)) (node (node (lf 42334217805837) (lf 9060434006) (lf 42334217805837) (lf 42334217805837)) (node (lf 65425170161703) (lf 139653681234026) (lf 65425170161703) (lf 65425170161703)) (node (lf 1859683) (lf 114361558433800) (lf 1859683) (lf 1859683)) (lf 3391789)) (node (node (lf 29138736029701) (lf 100062001020952) (lf 29138736029701) (lf 29138736029701)) (node (lf 140200551833759) (lf 1144050653250650164) (lf 140200551833759) (lf 140200551833759)) (node (lf 136904835915977) (lf 936856484565254164) (lf 136904835915977) (lf 136904835915977)) (lf 3375461)) (node (node (lf 10625756967207314849808) (lf 125351036878876) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 57730333745221) (lf 1026926274868248640) (lf 57730333745221) (lf 57730333745221)) (node (lf 958515) (lf 8781695107665167712298) (lf 958515) (lf 958515)) (lf 9328836632))) (node (node (node (lf 7158066364012550996100) (lf 9060433972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 12885524544) (lf 3154468903) (lf 3154468903)) (node (lf 118761350267028) (lf 1144050653250650208) (lf 118761350267028) (lf 118761350267028)) (lf 3211529)) (node (node (lf 1302673) (lf 136347495645195) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925158) (lf 1026915279751970860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 107598678076773038304280612) (lf 5682263784414951669772) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391803)) (node (node (lf 48929945346069) (lf 139646433067032) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033730115) (lf 100061598548022) (lf 5033730115) (lf 5033730115)) (node (lf 130857656139978) (lf 999900282413105174) (lf 130857656139978) (lf 130857656139978)) (lf 3408241)) (node (node (lf 15235113123) (lf 128649974611996) (lf 15235113123) (lf 15235113123)) (node (lf 114912455598217) (lf 109957203279944) (lf 114912455598217) (lf 114912455598217)) (node (lf 1728691) (lf 999917876880851032) (lf 1728691) (lf 1728691)) (lf 9328558108))) (node (node (node (lf 11074117765) (lf 1116992772206690358) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 704588) (lf 1450033) (lf 1450033)) (node (lf 48934106505241) (lf 972859991139221526) (lf 48934106505241) (lf 48934106505241)) (lf 3195157)) (node (node (lf 3288473613) (lf 1144040757645852683) (lf 3288473613) (lf 3288473613)) (node (lf 11585104749883086422042) (lf 100060658843700) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 61029808136231) (lf 6051225687487578062860) (lf 61029808136231) (lf 61029808136231)) (lf 3227975)) (node (node (lf 837756402512576650) (lf 128649974775832) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11953832472922519257092) (lf 1116992771199860790) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449960551) (lf 114361558581274) (lf 7449960551) (lf 7449960551)) (lf 3187075)) (node (node (lf 10847144912193109417990) (lf 11543150636) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99739700883462732043010058) (lf 126450683002956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130791) (lf 8560262136579375169606) (lf 16712130791) (lf 16712130791)) (lf 126452897726492))) (node (node (node (lf 9740205143287027277830) (lf 105559559241739) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3557187603) (lf 15704342618) (lf 3557187603) (lf 3557187603)) (node (lf 1826911) (lf 936825697433911304) (lf 1826911) (lf 1826911)) (lf 3178785)) (node (node (lf 3422773267) (lf 704536) (lf 3422773267) (lf 3422773267)) (node (lf 69823216705567) (lf 6040502324) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076870068535266394278) (lf 6272568606372032331796) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178841)) (node (node (lf 10671579287) (lf 704540) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 1116994970222952506) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773452463) (lf 855785095410728998) (lf 140203773452463) (lf 140203773452463)) (lf 9059926040)) (node (node (lf 102815948431523) (lf 13422362676) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 1117021358502264908) (lf 7449731147) (lf 7449731147)) (lf 1121531562716496056) (lf 12886007872)))) (node (node (node (node (lf 1335429) (lf 94561490010123) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 139650191573046) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1035953265466703962) (lf 1728595) (lf 1728595)) (lf 1148553160883421374)) (node (node (lf 774698310208405636) (lf 125353654517846) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101717107957911) (lf 819749695282135084) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504023779) (lf 1071957875511640072) (lf 15504023779) (lf 15504023779)) (lf 3244337)) (node (node (lf 47832447000599) (lf 1144016568389681176) (lf 47832447000599) (lf 47832447000599)) (node (lf 9371810785588483047582) (lf 837769592289312822) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 136355080093896) (lf 8560181044298291658772) (lf 136355080093896) (lf 136355080093896)) (lf 3506533)) (node (node (lf 3422855203) (lf 100061598367772) (lf 3422855203) (lf 3422855203)) (node (lf 114912455614661) (lf 1035933474257289280) (lf 114912455614661) (lf 114912455614661)) (node (lf 974899) (lf 972881985465417790) (lf 974899) (lf 974899)) (lf 6442647563))) (node (node (node (lf 2483101701) (lf 139647037456436) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 125357211287616) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 9371999957110039068772) (lf 48934106488855) (lf 48934106488855)) (lf 3326217)) (node (node (lf 1433739) (lf 126450683084811) (lf 1433739) (lf 1433739)) (node (lf 9076653868811560468630) (lf 94564443144236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 127558718603460) (lf 6493920523659648335884) (lf 127558718603460) (lf 127558718603460)) (lf 3277119)) (node (node (lf 1677893641) (lf 126450683002904) (lf 1677893641) (lf 1677893641)) (node (lf 13356277955) (lf 1053942375476985910) (lf 13356277955) (lf 13356277955)) (node (lf 1071985919098699946) (lf 936857584211116054) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3359091)) (node (node (lf 55528894275589) (lf 126450683002908) (lf 55528894275589) (lf 55528894275589)) (node (lf 119311039013001) (lf 109957605965896) (lf 119311039013001) (lf 119311039013001)) (node (lf 958517) (lf 936857587298123844) (lf 958517) (lf 958517)) (lf 102258473926667))) (node (node (node (lf 73735) (lf 102263641784378) (lf 73735) (lf 73735)) (node (lf 11215908654132681342992) (lf 16643981388) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769369) (lf 101166210785318) (lf 66526963769369) (lf 66526963769369)) (lf 3162391)) (node (node (lf 9731940489) (lf 1144050654123114616) (lf 9731940489) (lf 9731940489)) (node (lf 102816351084699) (lf 102260353220660) (lf 102816351084699) (lf 102816351084699)) (node (lf 131407277777095) (lf 7969687071156861091852) (lf 131407277777095) (lf 131407277777095)) (lf 3162443)) (node (node (lf 1279038238836817932) (lf 1144039658134208536) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907571876035) (lf 9371981917422762115126) (lf 125907571876035) (lf 125907571876035)) (node (lf 8523735143) (lf 8191246166121964421146) (lf 8523735143) (lf 8523735143)) (lf 3416479)) (node (node (lf 819750800901554310) (lf 109962706092076) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113263322349706) (lf 126450683035724) (lf 113263322349706) (lf 113263322349706)) (node (lf 16577781943) (lf 999913480042299466) (lf 16577781943) (lf 16577781943)) (lf 136348502523932))) (node (node (node (lf 109960357789828) (lf 109960223178824) (lf 109960357789828) (lf 109960357789828)) (node (lf 12550856883) (lf 15435874400) (lf 12550856883) (lf 12550856883)) (node (lf 69825364451415) (lf 8191020976244990836744) (lf 69825364451415) (lf 69825364451415)) (lf 3195173)) (node (node (lf 12013707411) (lf 15435874328) (lf 12013707411) (lf 12013707411)) (node (lf 106115691405495) (lf 136347495612468) (lf 106115691405495) (lf 106115691405495)) (node (lf 9076870067985174806694) (lf 8191029990041315360788) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440987)) (node (node (lf 14966579351) (lf 15704342556) (lf 14966579351) (lf 14966579351)) (node (lf 927851487757353094) (lf 1144016568389910586) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1144045712696787118) (lf 114361558679590) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 1105944)) (node (node (lf 6862972516324592599178) (lf 786484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 126450683035734) (lf 14027448523) (lf 14027448523)) (lf 1007707) (lf 622603))))))
set_option maxRecDepth 524288 in
private def p25291 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x192c3a386611e4204827a0c32503253cfe36986349e7b19ac36a4f3b80d60ea427283849e470ce47914eb19d6202c279cc2371d1d3cde0748eb28dc31d643704eb3811e090c06743e181220f82323c05f0162191c3ab863500ea001474846d781623acc09140078162191c32587570e8e18d436b8073000e0dba1f2c09107c93cd60358245019d3cb60b680851e593cce05d8f31819a09a2797c2950d113cb607982951db13cae06d83f31e3d3ca6058864b0c7201d2328c65101613c9e02f813902453c9605b80c904d13c8e29283da9e430a440ef4f1f872a189e02f86269e3b191c0584e919d22075278dc0c90afd1d063af87410b553c661d3841a9e2f017c01f80709e2b0b3c17c469f8c721a7a789c13901b208c43444f1180be01041cd80729d3b058405b80c90c120bec191826a8d13017c75e87090d12074c00880051d393af602f863d0cca3af2758ceb103ad1afe39886be9d3f005c0588e9f0c451a4e38486929e1f03ec786412d80d204b2786c06902fe04aa338c16d010a19c2367c7470d9d1b7636186dc9e170ca4135467185f2053436087090ce11a0634080b09e1306a40e346498c9202c2752c1a71d493c1e31c86449e0b03cc09041ed859e07b2781c42108f211ba39dc06b0e753c0604381ec9de316ec7784eff85e20c9a77ec363097d3bee3b686b78ebe1ada32fc65f0eae195408d4ecf81c23bea1bfc06d08020cfc1bf4221811603841108ece9df708841344ef9848a077a77bc5e51deb18143a5875f0eb93bce03480fb02591cee122873a9de3170c2f24eef8eda1bf63af86fc9ddb0ea420b474d8e9e1d32327c64f01613bae37987150ee5394e2df827305151a363468e5304bd183e2e6847d0c1d3ba613982889cfb10142bf47698ed61da473e4ee7880a033a771cee3064118ae06f862a9dcb02ec2bf4ee3819615fa770c1ef0d1f02c474f868e9dbf1d5c3464edd8e8e1a1233dc67b0c731d1c31c4edb8272064a76cc06101623acc09346b58ed61ad276bc0cb06413b562df82891cf61792321c7590c8538562d586051c2a1cfa769c6330c1d3b4670087169d9f015c04f4ecd8eb21a3a758ceb10d093b0e0318ec29d5b058c0ad80b101361a0632387570c8118ae045804d013d188634086890c4218ac31a86db1d593b2e32580b08c4f02c4323864b0c42189c31a86d71d5b3ab403a4ec981620dc43258ec78e8e1b5a762c6890e121b6a761c1a103a93b0619c844506ed3afe0798eae9d7b01c400181209d7701447184079809e01e275cc09107fe033a75bceb301613abe75780b09d6b1d1c3304eb38cc23ac63a3864a9d5f193472481208d4318ac3504ead800e0dc2755c7570cbd3aa6030803f01b204e4753c0711d1702c474586349d4b094403582a103bd19be398866e9d333a643404ea382d60482750c7570d0119ae3ac866a8da71d5c3694e9f8eb219220aac08d02a9198e33187310d0d3a7609080711d37197c74cc7570c693a5e3ac8656839f023c0e74e37812238da74ac62b0d113a4e3b687298ebe1ca2748c689016218ac32741cf849a080a0e4c1c9003e073a0abc08d02ad3a3e0d081d282af040c0ab4e8d84be02c434e8e8b8eae191a744c06b04a21cee0d381de80ff019c03f462f8c5e1cea562c5c715893a1e70185e29d0b01b419f83829d07008401a81c680f7014c03d4e818c1a18ce3b486330eb71d6c302431d811a055a18dc31d01920c6a359c45b0a1e1c42318c6310d6539c673886b4836306c40d985b89cff119428b85f09cfb170c7394e7b8e961a963af86a49cf3095c19344478ba20db42234e778bb20b042fa4e758b9e183a356c76b0d5939ce2fd860e9ce31dac3514e3d85161a9e3028e3d0d4d179e2dd85e69cdf047c14d47438e8616aa37dc76b0df51ac637d876b0e9118b631686b105351bb63b586ec9cdb1d3c3534e6b836e093c1004e698ba6114c733c11f0891399612681fe9cc7092c1004e618bf6182c2c487690ed61cd2388c5e3083b12543a6874f0e21104e20980bb0839397e03380e500f1397607f811c9c4b0d0c7124e5b8122101c1a183e49cb303ec08e4e57995a32c41c88ca29cab047401881cc9ca71d5c34e4e51816e02ec2444e4f82fe1222726c06d06fd392e36c8e498e62198a723c3811c8b136c27185b89c87030406380369c8315242de84b91c7f181438d8e3d8e9e1d8271dc1ab035a16e271cc06d080e0dfa71bc40907c938d620880ce9a3b349c67f843f1a3938ce03380789c63019c1e0807c9c5f17542fa4e2d8806106a715c5210a3a38a62eb85f49c4f019c072807c8777019c1dd807c9c4b024420383de9c4302441a08e2089171004036839f067e0e02243c48b0196121a70ec4011c39388e033840107560e0203dc06701ce0edc03d4e2187fe0f7a70fc40107560dfa70ec3ab0835386e30283270eba1d7c3624e198bfe0f542a28e1788da181437d8e158ed61d6a709c24f040538460d781fe9c1f17fc2a283d50a5538362dd85e5096e382e3a587198ebe1c62704c2150d37181434d873d0ec5381e2ff83d508e538162788df69c071d24700c76b0ed137fe08581529bfb16ec2e485e69bf7109c21480369bf3153412e85909bef06bc12581e69beb17fc23c842108d92cbe5978b2d08b62d1a597c45108aa2cba6f9c25d0a9a08522f1c5bb0bc5) (q (ReplayFast.packedGroup 6 0x22cc7edcf030dfe1d342f34fd9893614b27ebc0630db63b1c74a8ecb001a07527eac01d038d3f4e19f83a11c9919e60c9867901313f4602c80a09f9f0b3c17e4fcd8c861b527e5c339072a3f261b88f3f00e93f1e03084450eae392c0934fc582ba02627e1c233064a0be27e0c04101b60e6c03a4fbf894e14da7dec233064a193c36082f89f77035c1f3804701391a0606b83e7008e1a027dcc041071e0dc47dbcf3f00e5055e0bb81568777039402983ba9f6b05c414a81209f670efc0404fb182fa04aa748c3bd1d213ebe07482689f5b100c24444e789ce13b42dc4fab870e0f221a3c347068a16e2347c08704720b3c3474e999d3207527d4c38908253e9e12383291f3d3e9620083809f470e9c7264fa18e5a1bfc2364f9f81d209aa7cec3a307013e6e0ad81929f3301a40be80ce9e0f01cc783809a9f2f05fc0984f958ae2185a7c9c0e51e253e4625084be84cb09241324f8f849209a27c6c23b1d953e2e02a80a09f1309fc1734f87848e06047a14f85830238d27c1c4a70a793e0619a836e9ebf05f40348f5e8cf3190c33c4f7788223dda7bfc40d070d38d612a8e349efb10341c24f7b894214f27bcc33f081a39327bbc6151ed517ae02d85ea9eeb0ee403f4e3181ce38c27b9c4011c993dc633181d89edf100420a4f6d888a049a7b5c2550b013da60c084889bbf12246ef4f6785960c627b2c05701413d8e31486a29ea701447194f4f89a20cd41b84f47881e033a0d6c1c7035a14f2796c5490e293cae30a848e9d47185412a831e8de70ed420a45ab8de616aa32bc65700e539760be812e8e8f3aac75145eb8e8e397408e84bb020216e415285eb05891a36043820b033a1a32322c6450cb2046a793c2a3025d3c8e0388e9b1d453c76319860a9e27013c7194ed38eba3b1638984949d830fa4375875c9d6303ec0954ead82723a8a04fc0e3013d3aa61c484669d2317bc28f42bd80ae027a15ac2b50b620af273acec506e1192e035864a8d1b08bc346468181061a0272bc0631d2139560318eb09c8f17ec769476b81aa3ab23b3c06d1c8d1d960448f2a8c430194310476382ca3aa23b0c0631ea507b604381ec8ebf02247914759847a3cb23abc3f51d811d3e2808e568e8f016c72a474582ca3d3a3a1c06d1e8d1cf60b28f268e67059478947318bf639d203ac05f00e901c602f807080e7017c039407780be01da295c5fd0a5514b62fe852c8a5317f429445278bfa149a23ac5ff08e911c62ff847088db17fc236414d810a05320e9c06303a50276041809c83df021c0f7414f810a053a0a8c08502a10dce032837286e301941b84099810602621ecc08907b10dbe032836e86ef01941bb437580ca0dd20ecc06303b1075603181d483af018c0eb412780c2049a091c0610245049603081248243018409043d781120f5a04dc08301350a362df828c851716fc145428f8b7e0a3a144c5bf051107c604381f087b702241ed45e58b761792305c5fb0c150b4630082d088e717fc239446f8bfe11ba16bc60105ad0b5630082d485a7180416945e98b7617a2306c5fb0c1912e62de84b8896b16f425a44b78b7a12da03cc06900f11cb63a7874281f31d3c07c46f18e9e1bc238dc74f0e351c563af87448dcf1d7c37346978ebe1a5a312c7470c4919663a386588dbf1d5c78e46c98eae1b7a35dc6c90d751aae36486aa8ceb1b2433a47138e2a1c4a381c7150e051bce38a86f28dd71c5437546738e2a19ca393c73d0e591ba639e86e88e3b1cf438e46298ed618a2385c76b0e4d1b0e361870a8da31b0c36847098e121cca392c7090e491c1e39887068df31cc437c467d8e6219f2311c7590c451b363ac86cc8cff1d6433f46058ece18123aec7650c091d163ae86048e7f1d8c30246538ec218122d5c7450b5518a639f85aa81f3194c07c40178c52005a312c625002d188e31180169e73018c79c4ea381e601847514f5b82c63d6a7b0c04d1c653cee2008f3a9df301ac77c4ee98b7e3ba2781c5ff1e05183e2fd860e9cff175c73f4e6b811e39aa731c08f1cc539960478e649cbb016c72e4e1f80da387a70ec0e71c390f7e04883de814b022c0524e0580d638120efc06b03bd0f8e04883e283cf01ac0f341e380d6078a0f0c06b03c1079603581e4840f023c10341ff811e07fa100c08f0401080e04782029c23023c7084205811e08121c0c06d070104c603481308103019c040409f8116027a051c08b014504ae034812a80fb019c03e4dff811a37fa0a9c08d02a50e0e0368382870b01b41c24e39868638e2713c0511c4d3aee0738eba9bef01ac6fb4f5f84aa3b9a346c68d03dd195e31b87590cae046a7aec4a306993d6e04280f102b20532097c069025d3d6611980dd064a097a782c16d00c60a547824f57809a037c050c08b01413d56303848c9e2b0e2420d438780da0e1a35eceb50d793a3e75e86c18e121b02342c23d00c605b478a86851d1d3d4e11e816d059e3a3c17e86858d0a1d1c35e46e58d861b9272fc0511cbd19a63ab86689ea3020c06b8213008a02627a7c0ef026604827a6c0b701761242347c68f03e1384e0478e129e97019c028807c9e9311ac70a4f1b881a13fa326c0cb1e3502c632680b09e8f03a420080ce9e8b108470c4f4381d23c8620180ce8d031a0404e4661849209aa32dc7310cb5192e02f80b100be) (ReplayFast.packedGroup 6 0x176416085f29bb70cd47dc4ca7889e2002426c84d05111fc63f880c7018612223f8c7f1194e01a46a78801190204e43bf4ca780d2376c6538d4a9bb701b4400843f1ba2329e06380b508313206036806900ce32cc644843f194d1ff664c813b19011fc606380c30fe2123c3fe4d8f8266320267cc139027e33e2093c1d90cc6049a6a9cc85026631ea3fec77f08ca354c2f780670ffa42fc65747fd82721ff26a9c465218131fe034806718fe32223fec06d00d2354c6a183950ff931fe0998c7e9937326c69b81351a2536366ec8d8d1b1213346c74dd99be237642678dda9be3134426b8df0a19b3b1473950cb8abe182a762cec50ee51c363868e68a18704e409f8cfa8fe3430c2f7806d00d2119486582c10ffa433486787f11a7e0e546a650cf80d2019c3f88c84a19b119485f50cb8efe1fde404818f0fed4326181832ea18f122430d50c580d601a4188827f057d430e2ea80c7018617cc86283bd2185431606380c3016a106c861c4891b651fc63bf8801023e1fc2386c6ed0e1943066d990bf818e02d420d50bd878602027e1c1671f8542ee1188e568c4318840ea50b9840e09fc17150b7866a0e2c1b750b5847e0752859c04d213d3dd60298f7480530084014802f006a37ec21b4e439c860e02858c40f070114fe253853ea15f139482450ad817602e430a8582a1570d041ef50a98bba1862853c23501ae3b2a852c46902a1428e0b580f3024d428611b81d8a13f037c03e509d86ce016c262509b83d20f2c29f50998e4e1c0284bc06b03c200b406750958bb6185a849c5c50bc54246027807ea11f169c146508d893612d2845c5dd060e186a136c54108f609b42d2859d0a4e3a4c305426d88f615041368364a113170c2f15079893e41e20fac4a103ea14e2843c553012e421639f86e907dd0d9623d846c86bf0d7c1b28036a10701640524f838122023c7c150818656095c2c546a78b7e1a9a83fcc911af20e3c6bd47398e361ce283ec5d70be53a6674c8074a0f716ec22d88d2a0f3145425f5077893216f470a507599aa0f9c69e507386723a7a838c79d08f21e82837c02d03bd41b6700860ca0cf160429f500789121872682cd0502b63302737c28b19ef1aac3aa85e699eb022c0478226909b1c7435447c184e2045414547bd84e20a2a3dbc15b19710f461e683d11d3d1e3680386048d4f1a9c77447898e961a94774478587aa11b23bdc77b0f621e0408a87ec8ef700ac00d811d20ce023c04687850f7a1f043bd87b704f20a2c35186ad0f9609e467b47858056006c08e80bf005a077c8338789109a1e143c6484d8f1200ac00d811d20ce022c0468cf5023e20123c4c7890312213267bc5d3023e33dc14d4cf599ea056c65a4cf799ee0b3c67a4d038ba639ba3c2c279011a1e143ce828b02961a8c67a8d030d6a0a54169506b803600b40e350698116023c1145067817a00ac0985065807601c2831c73f0c5e1622830c73f0e3a12d27e5c3f31f953fa600d802d039922467f485289117024404785410a9615244488f7b1115417e3008714919b15242a088cca0b7172482d462d8c5a1dba82ec54b0eb9414e3559052a0b70a6c2f386310ea941661398e3c99bb05740ac8cdca0af02fc0598268a0ab1c6438a85a1096d414e3aa85e4a0a3092c0d781e0a09f3c44826ce9b0241412e1229048836f06d40db85b8a093069c0f05047891e411605b8418a08703a420c4f9d867e3e72820c0f30dad40fe04483f50dbd40f611e81751d9540ee2498cae827b04f4092503982f240de16e831ca06b172c3065033881e0e12818c243043a40be0d481fe9167152445947698ed21d2270dc25d1c3540b62c5902b8c5e1d427dbcfb706dd40a6666813d19693bbe777846e87af11a41eb414d82d603cc0a650278096046a812c08f049a033a811ce211991195e1cc8656a04303bc0798cb6a03f042418e46d780c21b5a80ec05d097a073280dc4a92033177c2dc5017845e067410581eea02b0fec2668370a027033405d81e1003e01f2808c177020604c2804c40720113ade0b28eb702490c660bc82dd049a0c62732c2dd1cc9403e17581e905c109b638187730e021c9c2ac85270b36182a133c26d0172099a806c2ff04fe0b8246bca07117f142c50048b3893212da446c7130ee520f62ac860c8b2f20f445f80850e06165c45988d6907b22342cb88d70bf620f2805c5490eb540261a18380a00f19d40af50058b7e1cfa801c73f0c5e1642800c2710d560a227efc5431fbd11d623f84748a5715042954fff8a96194a459c0891fea22ca7fec73f0e4e14b27fdc1fb05cd14ae2ac852a9ff3128429b4ff78e1e12527fac47b08e13fce2e185e69fe3152c1f54fef894a128c01b45978b2e22fa7f6c089010e15042954feb84ba085a7f4c7270e7d165e2cb888d8a9622327f3c1fb0a71228630285990bcd21e63ad82730d6a0b5a432cef50bc520f63ae85bf10791f660fd82e08b2f1f642cb818d10f1165e450859710ca0c0c30d84771166021404484710e021ba47f0888c8d731ba438045978c0222840428089010e1ae416a82d705d6165c30d875b08ee1bec23888b28d73021404486b90d761c0c302859508e622ca7f2c27305ad3f8e0d482009fc3022404183ea9fbf02240438fd89fbb1d3439548d39dea179a450c8a10baa234c22885c1010a))) (q (q (ReplayFast.packedGroup 6 0x164c2ca852d2293426423951198eb63ff437d9118a28f176c27f512fa25e1dba8a2c5072125450e28785e2a2830ae489fc1770206054a895c5fb225544f63a585e4a1cb1c54329874b1cda43942f250dd8a26127c86e513b8932140c2a49060a1df144c87750cb8b96432a86ec5d709e9427e86e874a8e9f1d3c84f513988fe301a89bc021039944d62858e0c9ce33f947388ee88ed31da42f351338b8e2c02898c1c5098944be3a68ef0a25b39b414550358abe40d2895c7150e963bc275bc0611d6d3a1e2688e869ffb17f47fe4fdd8bf61c543a590888a573f7429548e3831e238a894c1af0496081a893c5d50c353bee77d860c90f3180443c51258bf6170c4694c3d8a9230f2891cef50bd1429e22888d28d1f05b43474c7b81ba31ea823c083214d40f6031903c9f9f100c8234fc782e63f1a06fc2391f9d027604580de808b011404e462380c6188a86fc39521bd09b62ac826ca14b05bc852512181d23dba7e2c0431f8911d621084749fc3152c7f041ed847207b23afc3f30ebd1d5e0328756a23f05ec0a94da180863682459c50311653a8e0c08ea28e8b01843a24e1589ba385288ec17b1bfd39ae2988e6a9c23092c708511b89ae188288cc5a508e5445e04280871fc94456208824f019d3f4e2068fd2917717ec2ff88baa22716fc300873ea22316c4170510f8e9a1792886c1a703bd085e34d8216a21709fc15b510986061862854c30721513ede12281e4800f001c000800f1f6d441e0d381e2a20b16d427d510389421302880c1391bad43fe2c8902b0bd143f606d8620a1f73a6c03950f9866a0dca87ac0e3014543c61058f58a183102c12785330af918868608620a1d3060479550a1834242825f7c5410a9615245f750e38ba2171c2e68c42979f14345e74c398a1a14242878c38a1c3177c24f84f4a1b7294c6f4c507149d1d3e6f4874ea13f32c46f4cde921c538d65268bcf8a1e2a2a5e6c5030a1a142c5e74bcb979a141c5e540df80ce037c71a404d809a0f0484f50bd877e42ca0e9c19b047a074a0e5c1a903953a1e2e18e870c1542d617383209cc7137c8584969835e398a2bdc96912fa06f44b542b389f213d415981308af315e4066857a9d5307ec1114e158b5a16cc0d88cdf848a078266dc0e5217932162a784b4913309c470a466d89ae42d227ec069071219b427e8899190a0e4c85f8d48990b01a403390e11909226627e866d21c210bc44c4c7b82ba31ea44cc06921ea0e3c69e44fd89fa226409a90da9133337c44c8cdb0cda3aa41c480670bde42fc87850db8cda436c7548898a1b743a43f850bb8a921622701c60b1c06179a81dc19b2175337e217889886330a4418c467982ba035433c4ca782ba056466f48998712031c05a841b0cda22641c980c70186329c22284891bcd329e27e8899026a1e5244cc66d21b610fc653889899b7019c66d90e1192d336e66d90e1085e40ea87bc1731b4711140914cdb8cda0e3c8708da298f7084c04c47779b7e0e6c6e9466d8cda31ec27e813f0eed19b627e866d00da02d400c80a119b536860ae8da08c47021c0d086229b43035404d466d818600940a946598cb219b2322c04301aa191263dc389018e02d420d806700da328a27ec389018e02d420d84fd00ce325c6d084fd18f601b40338ca321e3437c6584c7ba1e231ea87ac06900ce321268cd02b0b1113f687084fd18f601b42188d18a1e70a54399409d84260272878c5ef1d5143be24f84bea1d311143ca44fd871236841c780c7016a01a427e84171a7913f687484fc9b4331ec1c484331b4213f406380b5082a01a48748cfa9b4301b48708d19086631ea147c6ab051d324e6498c9507323682649c3930716324a641c5c70bcd31ee87084fd00da31ec8778c831b9e01b41cc84351b7d43be03390ef07260e2c21a8ca0a1df01a48748d489cf7179473d828a9a47036c11886df0dae18d4001807098f701b463d8d190726348a63dc06718f543a62228800a07701b48748da7072636c26f4c3931bd1320e23b806d00d2019c652903b190610f444c4de9872a37a2876c1a11cad3b0e11b8ec2a1d71da477850e980ce325a873c5d50be1431682987bc98ef32ac1f38c769ca717748624cf799ee394a872c59f0515438e6e7839d1ba543861c490be89fb13f440441a3834a068c31450d38db23b1c7248ecb0016048a27ec7f121a613f286fc38d194113f63f884fd0712031c05a80670836119c65650db80ce031c05a8389083632b286cc49f09813496290851f093e13123b5c0850ed513f627e83890fe2119a27ec4fd0a0234941c990d89baf08f47974dc98fe22052692c7f121a60e2406380b500da436a27ec4fd0712031c05a806d1a4a37241ce839b1bae436e20d8dce9baf031c05a806d0866106c6df4dc987121fc4869806d0fe2119c6eb4d2587121fc41c78395072634942338dc89a4b0e4c1ca84fd0712031c05a8433083637a227ec389018e02d486d84fd072a106c69250dd8d4a0a3a27ec389018e02d403690dc89f313f42d684f8a1b70e2406380b500da436c86ec41b1a31436e1c9850121b31fc440a841d0bd1435e1c78da28c8b05743224cdb82ba056466d50d58b86182a869c45b089e228a820c16b208143463a590cf8d4a0a22322c6450135430600a80051f913ee62ea85f286b30d6436686369be3) (ReplayFast.packedGroup 6 0x3f12910c5fb24412e3e2fd8b8e962316fc5885243876a104a44cc5bf11310f4604483d09e9317fc7a44e9d84823a72757c0611d5d3ef60b38fbca1a701848694e7589ae39d4336524182ca486291fc6870c7601c400281d4a0ab16f482a523d84c60984067523b809e01f291cc5db0aee186291bc619049e46cc172810902a548d61398e6f822a39ba919c30b0612033a918c5410a962fda917c22b04520984103522d88f61cc2915c05300fd3b9605c8ee4a45314e470884fe854b0a942dc48838b5e16c408647a189460d8425f47918f42116c22f87908f431e842308882a44f19ac31b522589de16e227dc5df09f52c662ef8dfb1631488e2a290a6a3fb12940e184c0a1c70a0c18e4d8fa1c647f267cc9f708b627fa63cccf91b1e31e25c7c6010bfa2e3a910c5ff0c022e1a173c08d011e0b9a7eec0911fb9487e1218202a43b090c1248538a3c302dc8f0521b82ee04aa905c4a10982482c8f1c05d097d06ae2da81ab23c53f560188fd49fbb0d0401b4c878b763f7263ecc8718fa04e467e521981de048a643c133027e321a90bc24d040d485629281eea4270d241ef4fb185763ec415b5041888a4102908cd9f1b6e18246dd520f8bbe2c6690285b8924b0bc458c4287924a0a1a906c2bb020e16e2905c4a10a7a3c24260520585024812904c059013d481e05c80bb0b05481614180369df7094c0f04e039b2a36f41678d669a47170c7014b1d80c6348a16ac2f11df60b5243cc5bf10f1251e17882f3163924e649c894708fe24ea901c951020311e44a2400780ca001a07fc0ff020216e28fbc5c323ed48063c48ef0a3ff068434751fd8b8a3042897d12f21a947ee2a58e60a3f315647304bd397a6115460945278936149a733c47f1ccd0c9e1798326a113156481690889ccf108473351d7a3ae1d6a8fbc5cd0b9e2d2a8f3c42123cd3bbe2e6847f08423bbc30551b3862646cc170495392a6116460251c988a2117c49e50a78b76429a84cc527213211c28d6c5fd2359213642684b69dd73bac224446f8b5211ba3b4c5c30ed13f6e23b91c89d2711447ed45298ab2472c74985288c831b2432051f588ee155430f51e78ba6047c8f3846e8d731ae41f4506da0da1cd28cac28b232a11228c4c27f2312442a8f9c5cd084211fc7778e72a3e31c6c45951cd8ab247328f7c1bd13dd47b62ce846e927311ec23e8938a3d715642944e3f8bfa38fa8f4c25d042d30862ff85fd18410d361bc834ca3cf464422451e5881212227a3c06d1e8d454e2de9152a327108423c91931e05478e25f805d038d3f6e2e38fdaa3c3032c20a5007819a093c80351df882212228eec10702591c363868494a3b746446fa51258b7644928ecc25d14753a5e74b86d4a3af1bec2374be18bfe17f45f04e6988fa432a392c42108f239a2288c7250a2147561af84bea2bf09bc8af51d392d2474615082e0a39f09742c551cd8aae30c28e5c5590b9e182a8cfc5fb0bfa31128a2d19f205645128e4c5550c2d1a461388e3c8c4b067431286911e01471e0d491b4a38b127c26151c384e20a6a8e0c5fd232d107620e85e6a03317fc2fe8c1a984f127c80c48d38bfa309a450c8a10d560a242d1859f11a546fe2d18288a37b141c53f514b9e0611e48a54b078bfe17f4583490f921e2c2423c8b00921f11f423d8af6921b2434487845915f1243622f8451121946ee28789f6a24716ec8914927811a023c172492588be114422d8924850f0a1c22c846117710a1e493845512750a161428287006d38f62df8e3ca3730c0c19651b787aa469a450c755114146d61218200a367093c30c51b1819a1222735c2e11cd616e28d7c3030c3546b63ad86fb1c0d46ae1a083e4a3530f54136428d83760a328d3c479229637d275fc0611d7d469623e85cd0ab2182a68ccd1921112aee2a08abaa34711f42288ec521a945662e3845522b146861378288a2f30bfc13f9178a33f157c2838588a33b13ec27b840f1c9938ee71d81c6984f17ec2ff8c26a33709fc18882e2a33309fc18882e0a32f17248ac43eb812e0faa8b7d00d05fe45ba8cac6a50ddd464e37f86f11cd12aee2a5854d1575464637886fea31f08d4746512da25a16642d18e6ea19f38343a585a7219d21362cf884ca13f427c2f4446d884211b28a6c47b2299279e0de89e6a11f39b4847518d8bbe12ac2dc518b88fe11ec605518992d20b828c1c5b30b5e460a896c5bb2259461e2dd88d2a30b06f44f2518383b613fa432c5bb10c946062da82e0a2ff043c3de512da2b2194c2cf912ca2fb1154602517b8b7e40028bcc12b057d45de2df8714a11b107484442e984fe0ba271fce3f211945d6355859f0511454e0de9152a2e71114667517188fa182a868c5c515b139e61758e789bfb43446fe516f92d2442a8b6c18d030e243a8b5c5d50c2d45762e2915ca2d3155488c516784e20a22147c28f0c0940068008604a2cb09fc17f82e2a2c71a6c10c43ed812e1d7437583eca2c309c48afc1bb0511342e685815b19a5457628285e4a2b70c442ee861aa2b316fc4695111a222186a8abc2e722ab0b840bc8152a2a717f424d854322a338fc25b50d184e243428a7c4511801453623e8bfc962316ec2de8b109a4b349426350a78b8e429a8a5c6fd1fed0a36138828c9fb3150c7ec51198b9e0bcc30650598c0216fc82c4593a232)) (q (ReplayFast.packedGroup 6 0x15ac27b427584ea0a2a34fc69f1e2d1c462e384790e2132ce2e68eeb1ce50b460ae804301aa02642a98da0813f015c04f427985ea09e4168478588421e12642c1fb05ca0b84084911e9903140c2af85cb1cc121fe0ae887e98ff0fec88d435980820cdc1f3835901a601d263ec5790afa104430d4c57849e081a596c4010709182e23d8e010df647b430548dda466186a455c3531909228e7b98897804201f2442cccd02b63422440ccc51976331c1fd819b066a0e2c73a487f82b2336243dc85f1516140c548486f9516281c0de89ec90d3492c2c8485f8a16141c543485b80a238ea42cd06f019d1ff63fe8145027234d2154c1e503c20aa40d848578076026207fc0ff0239214e0db81fe8cf7059409c867a8d3f1a7c12f484d8bc21482424c39f06fd210e19c83f306e120fe01d8072907717242e38b2c906f09e4169483382fe04ba346ccbf19721a3465e482b82663302413c19b03a920660738fb29013014425f81cc900f06bc12581de9003443402880b91c651fde0278e588fe304bc09680b7003a01f2203c40706860e1a3f4cfd706e21f8e00787df802a395a3ebce15209613123dcc3fd09291eae1fe85688f53094c0f247a58f4a166c42647a5a19e17923ccc55921aa472c5ab478f85d61cdc840478b85d6491a3c3c5bb22551e0e2348d548ed308c487e474580be3ca23a0c03d01e2056406c814f244e01ca32dc173087a486232bc3f9216d1956073806703023c8227ec08f0496033a269c3f306720dba224c39f1ef1110e0788163029d11061cc83e71e0d068e081911e832300f432b411b82d6048a061c1731ed9012625085388033200400c88071012012406187e90b7e09c408d87f121ce11dc30d84930322047c3bf419185d61fc42e9806d00d601a46a08d2f18ae0a6c6a484410d5e42fc3a0851709aa203a08dc8090092068c0c8811f02361ea20d1c45108a61ea20c8c0c300920a4403482c51a69030e06187f1101211e427e84651101030e061877e823701244048c830ea61c4c92984948187046c40480c7018610c4244883708f2225a08dc7df009209c400c811f089a201c06380c320b60bac8634049818e030c24480191012012423c811b2116212208dc7f71012012423c8798809313f400c880900d2019c3f881a30f521e0c3c384510b8e320c8458e530e961d243c7878b0d4a1bb40c88cf71dd2063422480490236195432d8eab0c7601cc3a28c8883471fc400c81a310ae422c43d41a38346202422985c703121ee4404908b1ca6225c0878cf7031e216a0d1c809104e422c0c7882a8033201c404806d00d601a40d1844d00321da464187491c02110c41f847d0c1e348c175855509a6209c15f85b509fe432c41d44d38886202406380c3091e068c00c8769107e113464187491c02214c41944438886201c0d180190ed2210c226880919061d2470085e100da01ac03482c5103211f43078d2305d6155415f85b509fe1e940c487d68887201c0d180190ed2210c40485c70bc2031c061848f00d6009423382c9058a45e422187ab10d209cc3f14443889a320c3a48e010b8e16ec036806b00d217ec23e860f1a460bac2aa82bf04de110c26b8dd9077a3742221c06d00d601a46c48d3109a6110c314485380320a44428c5e10589210e226880919061d2470080c70186123c034884310661eac08f88851a6d210e22688090b8e031c061848f00d601a44218859057609bc3d587e3a4a21f8a421cc830e923804036806b00d211f43078d231b56360c17585551d0e0ad442884ff094e1564429483380d611f4927860e8ed300640d1844d100e20cc437810f0ed222ac2e180c300d600947f98cf70e96217c35291790f7a210a3cac4a71fcd1da640487690f2921be06380c3091e221444b87948ed3063c437401980321da40d180c70186123c404887f11ba225e0348c7f027e04e467f487b9012063c43d487f90121fc4232887e8c5b1734316860e8ed320243d488970fe1068e00c80c70186123c404806d00d601a463e85fb114616ec2e18dc91fe61d24700876908fa183c6408dd51b16353c68e925b047a110c74380ef02e204d409081a31ee11da64518c7d1b92006406380c3091e221427e806d00d601a40338dd51b16353c6598d271a461da474383fb06ea03bc0b881350db239240914dc9a4ba228e4048c7d114611f46e448a3a4aa228a63ec01918f9495644287f098fb22ac404806900ce1eac2298c7c9d83152c760524fa49e360a00cc02500320472224c0ef084a11227f2c53903d23f9240ac3cb0a6d201e92f8807102a4954404525f902a497640484511001496e03580691b160a546a752598a660f9292bc14b1e0549562e0841ca2ff45fc21b525388f2047c3cc525188be39ba403c801101211e44034e8789ae3a1a927c069052a34da33dc0d9032619ec039524d871e371a442c885101121fe27e887e912f1eac23e8794902b202440a87f10baa221644288ab08f6225a442c47d103121fe43f847d11091f7e3d4880903121f7a46ec8dd08fa228a925d02b0bc9325664884d719290a6613c82ed05314926036806b00d2177c27d85b5057d491e12b832aa3033f9c0fd9180a48b0d8c83c524189e23bea63dc04318f5037e0b680de8a4f04cc92040d78a86149a04ec1810139011606b8044a2430ea48904fc581aa) (ReplayFast.packedGroup 6 0x3241ca844507f2001c1198239197e32f4279c21d04d106ce8f6816118ea02140d98cc7099a0fec78f41b3810a47b4065855518ea192c01a81b3034e06bc65c838709e61d8c0d883f722f23322325c0f323da032463a864b07ee332c66491cb0686058406580c918ea4434148904f198a0e7c726464b81e602140b080c90c9547b60648c75014e08ec1208235197a330c65f81af02fa05e465a8cb7027246b48e5ccb9007e3c8c8dfc29103bd46b639d830f20611f760c087dd199d46ae00f8e32a2f314e41a44d018806332a013c1af197a069c65c802d004e45e427881c11a02331a8bcc035005a009c3f68cc7088a333c7c2818120de3bac075517389e21fb28a4c22f226341bc65f4b7f80464414661911b16fe32f2896c1af100e2e14876510584660904882511b845e08ec882ccbf19a603a42028f34a1fb201c65e50ed81ca09140f08e33196a332c0298cc5099203946688291103233341cb813b01020eac663843f103a392c87c50e783be00c409650d584a6103c2be48978756225c71150cf8802332a863c587197d42fe14a8f390d161b7421f90f8a16f348404050a39032332a84cc38907360e0419f8cc4a1031324665824b197a091465f825319a6018406680b91e5e3b1c2c38cd109ca331c78a8374824f123c667400d8016003409341d983b2198c8515079844a082c4ef507381da0c7233fc16502ce0ab665a82ad198507060e08fb318e907060ce81bb09e2331c2708cd10992034405d803f072a01d47e586350c6e332476f906f0cfe32fc10590170382148c8d58f3ea0e33cac667506f81d2332a833ccc9080e331a82dc1391a09414e2228d049e4f3c9c66050158712034466580e7074e31d4666814500ed3a966608ea519713ece0738cca9f13148c1034e1f9c3e332a7c1c06701ca033a7b6c489199d3cde0b382330dbd3cbe04382391d953c1e1188237197e3cdc65e4eeb880a3caa76dc1711d33330470dc2a71969377e65a913f196d370e1058cbc9a0b04c465a407d834e32e4682801f00fa34861d58cca9a1732f465c8cbf044a082c4f44d05836606bc65e81bb0176039465f8225041634141d883a519a2130c79f89e89a0b00d47264d019f0a45ca32ac3f90caa333a656cccb194f0f040404b85854e33025bfc807169b0a846604b2980c6194472b86e5002a0f6a590c08721d928f60b081691f5a333a4b8c087011232f466483ff2049249675d88f18b0e334232ac3f31992332c04886548ff7133c3fd88e18002003474c48df996a40a479748d982c204ba46ac0230b0e332c65f82470e85233e1d18e62919b370c1c78cac917317f445c487f90fe3412464cb2905ea2d9a462c0d91db522e62ff86011709229e69083e71995227e16781f0912b04e40924885866a405242cc40f248213c401a8386903b059421f8124902303bc75747fb847e191a3f6c40f070d1f86828904b04511f761fe87628027004c1b747cf81c638b23e5c7cf0f951f560dd8ea88fa70bc41798b208f9f1f3c0c7818912e11f3e51e818712f51f2e47d88f1031a23823e3c0e724751e9e17989248f472dfc5a682ed17411e762a982188f2f039404047938a8a46b23c8c39f097d0f1630085fd10cd008e01187ec817b329c4424023804602f41e2888b1cb216ec3c885ff0f3a1e8c08a875b0f4e1bec3cb879320e21e123d1ce590fba1f1c3e983d5234e1f2a3cec88b22591e463e7879d091b045489643c5817a008c283850b0f4623241e2912d022a1f521e2cf83119902f6011850b0a0202f43d18459113d02f6226879106c60304059802f083241e41c383c48047008c45c88c51022008c7758895117202f424683d511be1fec46c40bd818202f40488dde891b030405e808b011a181c2468cf11ac6056c3f0481788f23b4a408c479114d1fee0118e59119e140c46a856b0a7d008e01180c1005e0e1c060802f004639fc726453f8122023c29f47b78b6216d427a47b18a9a386a3c0c09707dd1dde28083950eed008e01188168acb1edc680402380461e043fd81870f61008e2808df10ef6008c05e80c1016602fc2808df110b2022c015801b011e02344938303216a16d47b68f070b060474409881d10221fb43c087b10aca04546854f7187e641ca7b6c5b122093cfe65c84b319893cf6047808d06220ba2794c08f011a3e22790c2f51c8d3c1e06080bf0122023c8334eeb818202cc20c4e878eae3cf48524d238bb6129c691426b84d608926a7c49f1a9d39d62fe85450e2939ce250803303f63f9c7bd8e6b88160f7a72cc08f01223dea729c3672261382e0fd8ea905bf08a4050c0e101410a2e16f85b884ef09dc089828a8c57087c31548b39c1622ca587c50b0a0e2c3a720c5c920a6459a4f3c9e714f91c862d382888def1b4c37b44b98a9212e439086ab237e390271fc5490f4938ee79f84d29c2b3bd48ae4d2f8aa234ba707c1fb201937663218da09bab18d40384dd18a92126483045438a8638fa4aec50b0a0e257249cc9392406256a6e4c5df057d16966e483d51c1e16948a44dc98a8a0f5484c4dab894e14e26c5c2df223a39aa6c4c4a70ad614e2155c2ab0b71353e40384fe9a6f0c5c095434986920f92698c2b7057605f4906812a9a5f06f43d24d238ad613d268ec555215134262b590a899ff0e241434cf7882210247df4cd98bb6)))) (q (q (ReplayFast.packedGroup 6 0x9c6618179196e021406c8181199e05f465a9021035e001c65d816101920fe422290f7163a41047248cbf046e18ec65e8f17023632e206dc389076a0ea46628cc7008243ec87b402780a633440038cbb02c2032c05b80c9047a036c65a817702fe32dc667808501b204940138cbf06921cf433b81968e7b001c65d806302c240fc36f8cc907fa0fe46698cc707521b661a18e6286930c8c7cf4027824a036c65a80d902fe333c0298cd102c2032c05b8325004e065e0cb849303a7106c1de8ccc804f049406d8cb501b205dc65b808502fe333c0038cbb047a018c0b086770cfa1b7c91f83f90992009c663412580a6334406580b70249036e0298cd1019602dc06d81258d1a225206dc00719760a540b080cb016e036c7828125196e05ec667843d088a333478c8cc681b7199474a800719760a540b080c91bae074c79c80db197232f465f811b843a3eba029c0d900a6001c65d81610236331c26883950fd208f466181af003e3a6c03b41af82fa04e465a411ba3c206bc6648089000e32ec1a48ccf00a60e241d38ccd112a01dc31a86391d5640f4661817d02f232d465b843d2042046a0d7c0071976014c0b08e3907120e9c1cf8cc500821b6466981af046e32f42998e5a835f22540038cbb00c605847538085196e05dc0bc81ae8db308fc3fd44ef836e081a0d9c4a70a6613da029c0cb016e3c540d98cd301520d2466783f9198e014c31a83f5199201dc44f88948693001c65d816102fe060465a9101198506ce05480af000e32ec0b083fd1d1e333c0bf8181035f237c6614199815e001c65d84d107f2075c667817f030232d403ec2951985014e7508eab015e001c65d805309923b0c0ea81d7197a004403e8cb5052a330c0c08ccf0e7a0fd421e8cc91c720e9c666407d819605fc66783f519920d0c92c40538152001c65d816100a6330c0138ccf02fe440465a40538302333c013c3f5080e332200fc16102fa05e40c08cb52042368c6674007800e032475b8cc0800f32d400f8cd3004e31d4003876309dd009e656807d198e009c029407d99a2392c00f8cd300fa3af2029ccad1c960a4400f8cd3196a014c8768cbf01ba06cc09ecb4d1985014e05b91aa800f007c6698cb502c2032463a876301b2001c6668859027a392431d807700e20e741c9803f19a2331c8578cb8803f32d400f8053004e04e463a4027996a04ec8518ccc803f02dc00f8e3318ea32d409c800706923332003cc7501b204e40cc8cd300a6069c0d78cb9197a00fc03886350c7a3aac35080271986001c87886d8804f05840bc80272042048a0cccc75027203640b08e8f09de3c7c0008003007e3abc65c82350476066465f91ad19793c7e09c84ef01b2058478f80710016413278fc76300be058406c84ef1e463a9c65b824102f2330a42ccc750192333444a843d087e333c663817b1e3e216465b8cd119a6036485784ef1e4600fc65c4ebda1da431a725c0b7019246ac0ef4cad816e32b2029c0c903c213846689241198e077c14884c902c202dc0298ebd18ea0e5478f8ccf07f22e1465a84450fba392c0924f1f82fe060478f4ebd99a238cc7ba8051238a3cfc47e4053a482331c06481e109c23344666839103be0a4426480b71d7a413c667817f196a001c21f881d1c66199c02986dd21f23312827d241198e10ec47b4ebd999a05f40c08cb5199e10f447b434998ea05840d38cb9007e0d24661817d02f2060465a9021199e036421e80711d36048a1a4c1af197a08e41758c75034e021c65c803f00be058406c80711d4e18f435090f1197e3af41a48ccf19a205fc78fc00719693af61fc8859198d1b666688349197d120e21d865709061c1c36c47638ec622560a28ccc8ec71d8c0a28cc1199a3a3c0648895197604e465a8eb7854e439a747c3fb07ee331c6658cc9113f0e9c71c4895847e058406c87fb07120e541cd8cc7198a0dfc66547dd888a0dd23b1ccd1019602dc665868d877a106a277c291016e03240ef8807034e32f465c8087047613bc3ee91ab18e913be1488807197a08ec04380c903be069c65c801f03ca02dc7198c75000e1d8c66883fb09ca331a1a4c0b709c23e3c82882288367058412083fb03661114667817b196e40840428eae8367434c75b80870363003c65e8377099241420ccc00719a231d406c80c9034e42bc8248cc70992138466983fb1bb6407466240078d1a06cc6698c7501b2330c0b080cb0192017c00382910e7632e401f87a903be201c03884c909de13c40cc8cbd0c6a18e40d88cc704723cbc76f8fcb07f23324667834902f6148c44f8cb6800f06cc6698c7501b205840038cb9007e3c8c0388cb70c6a05ec7558ccf112a111421e8cc7199a13c4819864b874e332a003c1b319a631d406c8cc30c96331c1ca800700ee333c31a817b1d563ab465b468d8366334c63a80d91986058406580c9197e08cc192820105220bec75e86070d821a847e18f590596082470885810afe32f42788523059e331c3468cb7000e05ec667420198ea330c192823301b2443465c803f0d3e08241058cbd035e38146fb8201198e13242998fcb199106ce8638c7501b206cc65b817b23da333c1fe8e8f05221cec65c87631d3b201c0438cbc9d1f330c66780d902c23af43608e9c85f703641928e8f05f5192e06484f12091001e06c8161016e) (q (ReplayFast.packedGroup 6 0x31d2149ccb719960ffc6648403199e11a42008cd301ba32fc149834909f10a4e65d8ccb0802331c26b8a7482a3037c661815119820a8c46c415182a20ffc6654151820632dc042813d07e21d8c65d8063016219bc32886e5029e037c66180ed006233240a8820705964294149415199920fc4042813d00c619443728ecb0c72148c7fc815108d20a4e6808cce82a30fc4019801d07b60ce419b8cc7198a0da41c483a5074231d43458076829f0fc40768031081e10442058cc7199e332423490a5067215b206fc7631976018c0818cb7010a041409e80ed00620bac0b6814f0e0e1cbc33780df07e2103c208840b0ca2331c6678cc90dca11a48528339059e12041ed40df829e1c1c0818cb702da0bac3b18cbb010a041c082813d0062001c06f84c909ce331c0f68cbd0ff605442918533199e33241fc8469165107b60b6813d006606841678b211d860fcc3418cc91d9a0f9429181f082a31fec2988e9b0b71037e0a78707020632dc3b18cbb020e0414019875f1c46037c6648b851c6d037e019814f1c461c1c0818cb7010a04f40b687631976018c08281070ebe193c349872f0d7e19bc17580ed0062312c40e87fb0b0632f4303861103420b3c06f81ed0b721a3c0a882970526125c2a38f48903b018c00385231d3616e4298881c9d3718442484e23829e1c1c0818cb7010a04f40b687631976018c0198105020e1d7c32886e50e5e19bc17580ed0062333c7118cc908d242941678cbd0ff6148c72dc3db06721eaa711ccb707ca2e1603185230a6620768ff8cbc8ebf1d7c66783f90f571fb4663475f8fda331c3d583f319911cbe0198105020e053c31d8103196e05b4042813d0ec632ec0318707016200ac012800707e2033c3af8ccf0d0e0bac018872f198e0fcc66487ab09923b0c65e85330ff51eae2be85810a5e18442dc475f87f2331c397c4e7202a42c2383c0250056001c06886e385d2033a0a7c103196e05b417587631976041409e80ed004a00ac018800719a6207406880cf1996100420183ff198e333c66484d70c1211a40a7872f0dc61eac3af84818a461fec65e414f9996100c66783ff199211a4054866f0e0e053c0c58480903b334c5c28103196e021409e816d0ec632ec0318da30c9e1c240198e23199e207426b84cf198e3344725c3b719952076304813d0f56148c40e4e239b4600cc7bf8cc710661d8c65d84d7020632dc042813d02da0a4472a4da387f60fdc8334b8599a61d8c65d80630206001c2648b850bb620746d183f107fa049a6d1c5230992334c65b816d010a04f432787090ad218246678cf7195b001c248481d820632dc0b682eb0ec632ec0318105027a00c440e4b858992334c0818cb702da0bac3b18cbb00c6041c082813d006216e4253881d8ff632f40d082cf103a07c42928cc91642225601983f107c92076042813d1d9a19241fd83f7198e396c66447fb85c6081a3b1cb850ff515b61ed82cb1f1108de003812e827b08b40188763027a077a0e0cccb01ce31d409c839500ed04f640e8cd3027a331c0e0876301da00ac003829105062254264856b0ada1f840838cb50922333c7e38cc90a6632f411b8cca912b1d8c11688598062078240ec763045a00c40ef824110b2330a09ec763103a04f43b18033048245cc6694859969a1d8a40ec763045a1fee01881de83831d8c11680310382077a3f4d0a5199107063b181c119a6090409e41c183820ba62028cca83831d8c1168025005600c400380cf05d2081c65e8239198607840e08ea485d300ac11680250ec600cc00e8031050a0ba40f087e189d24892174c0330056009400e828505961d8c11680ed0062001c083810b196a0f9465b8cc905d213242788cc705c63a1c83842e983ce160c18890b905d11d8e0128cbb0e7b332c36cc23f19a6001c2028f06846f446c11b8cba8d17001c79390288c4705cc0b78dde8773001c09543b787523dca17dc281230646320ecc23f088a135c0ec42a18c0e059414880b3197e001c037813901d633041508cc3220a0bea08dc6350da618dc1c48fa707520ed46618cc7198a08f419a811b197a068431180ed076e092466983fb09ae0dc21dbc11b197a3e9c66186351dbe001c7d782091e0207b41bfc2cb063a32da08dc24302350dce12a80e51e150d261e080e9010106be1248ee6833303640a28072832f08ec90a4161848a1f8413440db997e33442c38cd280fb001c11682351f0632fa003c0071995009e09d8ccc803f0e241e183b919a23d3c6624007804e31d41a48ccd01b6199c0b08cb5000e331c1d591e0800f04ec0038cbb103a007c03e416182c232fc0138c750332065c6688007197602dc0be8e5f198632e4719823d033600840d781d48693058465f802718ea0efc3cb41998d16036e36e91e1032e33440138c75000e32ec1c483bf07560edc6668cc7198a134487c843b087e036c6674161832e33440138c75000e32ec0b0823101ba47841c483bf07560edc6668cc7198a134419a87e903320fe43458ccf0dba05fc1b9843f196906be26484d11c46331a0cbc02718ea04961e091e081b705fc65a405387f2065c6634027800e32ec031816100a633440138cc302fa05e40c081af196a32dc8108ccf01b2021406d8125198e065c6608fa706fe32fc662823100823a9a0cbc3fd07ea334c36c8cc8824b) (ReplayFast.packedGroup 6 0x37408682950526330a083c015019a009c66380ad1976037c65a80070486091c65e8cc303420a540ec8f6c802b009c66380ad1976135c06f8cb501da00940158007020e005406880dd0162033c6658cbf052a100c1ff8cc31982333c66483291ece3a1a00ac027198e0fec0568cbb09ae037c65a816b010a018409e864f0ca23a5436e810d024632fc151866d18ea00540028377023e3a9a091c0df196a02b465d810d19820a5466183291f3e332a086c027198e0fec06f8cb502d604f404280ad1976135c72a4107804e331c1fd80ad1976135c06f8cb502d6021409e82911caa02c60138cc701be32d407680250056001c06880cf1996100c1ff8ccf1f8e3322056c031015a02c406e8cdf197d02c605680b10062041c1258251048a32f46618cbf02a2036a083c0ad10b102c60138cc701be32d4012802b0062001c1f883fb07f2334c6678ccb04a63d0c0f380cf01ce31d41508f4c815b00c40568251169a077a056c0ad19a202c406e8ccb197e0d2414b40b1815a334426e8033003a00940158031016232fc58c8ef88163037c65a84c9198602b466884e119a613740588061004e331c1fd816b027a021432780ed1db21114667870901b632f408382cb2252148c67b8569000e3d52083c0df196a02140308fbc81b7037c65a808500c20b3c7de40b1804e331c66983fb01be32d40b5808500c204f407680330062001c14881ed197e03740ef88070c92193c0668cbd0cd61c24167853907ca332429290a50ad23d5466740ad828e009c66380df196a009401580070a0202b4129870701620fc40678ccb038203a40738635197e31d47558ead02720a4410040b181be009c0a38501015a094c3838cb502d602146638061027a03b4012802b000e1b7c05886351c9205bc0618ccf0822070406740ad91061edc27a85b30219009e06f8cb502ca036c65d802b01be32d40138295198604f408384c9015a0a4c003812303e232fa091c12318ea02b408384c9027a00cc06e82b1081e39341c488e10c8d0ac6669858719a200cc7254293848e093465f8cbd01ba2c8206dc107004e0a4401884f109ca3be406d40ad815a31d4091c0331c3d02b606f8cb5027202b405483f100660a4a056cccb00660fc407680ad01be32d431a8eab0246393400383a7199a10f47b641078066433c1c34027a19e00cc72680df0712009c724863b1a4231d41588cbf090240a41d083ad020e3312240c0dd00ed0ebe1d383a9073e40a46688f111989009e06f8cb502ca037c65a80ed0242009c63a864b20510e964708e54804f0ebc01342b181be32d407680330562092412282470486334c65d8cc3197a332c72683a70752334426790a11d2a0eac3328c7520523ed21b4c66321410ac60158237800e07c63a18cca83db09140b7c031237d054614881e2820f3f0466840df806605bc66981070f56037c0b78cd304a632ec0a8824f197a3ce4148823682a3037c0b78cd304a632ec0318103196e0954661824f197a0b3c0d08249197e03740a880cd010a04f401986831dba3b3476581f107e6148c158410781be05bc66982531976093c65e8249197e037412a8cc3019a040c65b8107020a132427381ed198d05be06f816f197e090c1228cbd19760da434183a509923b0a1d2c3690d06037c0b78cbf048a32ec1218cbd03420e943368cc6874b037c0668033070d0da60818cb701be05bc65f82471986090c65e82cf048a32ec0d080cd027a00cc76681f10a461494158c3e5199105be0b78cbb19820a9c11b42a381ba135c81d8cb9124a332a149c077071239320b7c03302de0fec6658cc7076e23c20b7c0dd003a05bc63a858719a238c4665416f82a2040c65b8085027a037c0668033000e05bc66384d71caa0a44097416f870e393426483890c8d0546081812782c632da06fc16f198e049c664829319a61d8c01980df07fa368c44a8ccf1996129c1db8cd91f9d037e0818cb702c605bc66381271992037c264840681bf1d8c65d813d005600940038151019e03440b78cc7024e33241498cd301be330c083810500662c8465e83e50a6a16e446a8cd109c60e1a0b7c29319a600ac012800702a2033c06880df19861d8c65d8103196e04f426b83fb0561049e1498cd3005600940038151019e034406f8cc30ec632ec0818cb7027a0fdc0938cc709ae0ac2093c1270526334c003815101be330c083810500660e1c2ed85b909b6235466841278546331c1498cd307ee00ac012800702a2033c06880df19861d8c65d8103196e04f40768033070e13240b7812685470a4c66987631976135c1b44293854605442c080070206041408380df19860e941498cc90992139c1b48cc6852714bc29982930b710e9615181510afd0da60158025000e054406780d101be330c3b18cbb020632dc09e83f30563058c0428e55052239720b7c063010a05bc72a80b1052219bc19082cb21490a8e0158025000e054406780d101be330c3b18cbb00c6040c65b8085020e041409e80ed006600c430986150b72333c0b782a319920fd423480b10ca219bc37290a505960ac41038cbd164213242be42b18a46129c72d42a38a5e0f92149c613056242d20a8cccb0526054465e83f10176037c66187631976040c65b813d005610047af8403198e334c66784d702de2c82149c76302061c1c149829781b2))) (q (q (ReplayFast.packedGroup 6 0x33040838cbb0462037400680070216132426f8cc701be33341de85ef0a42014c310838f198a12f465c819b03aa3a8431a8f17027204360958cb480a700340298ccf002a3c3465a40df99a2137c66384c900c6039c63a80c3197e10146608107197608c406e8555189631340a280df00ee1da431a863d00a63a84350810d199e075c191832505223a8c661410b80c6039c63a80c3197e33442028cc1017203742aa8c4b189a1604303810b1d2233340a280770c7a1a8447983a9076a331c662811b19863ddc667805302d2124c241410b8712037c28f85ef1999041e05c84e103ca160415382a11969018e2028cd1000e041c668840503a633440618cbf194e31d4118806301ba10142aa8007189631340a280df00ee18f43508109076a3314020810b0236330c3bf80cf024602340934123880a001c0678971003e3a9a086c10d04bd046e7ac810d8a9a418a085c5551896313412a824f198632f47ac820f20c50426202841a820f32ec12984e1212d037e1cc8393198a331c26f8f9c81b70cfc46740c399a2101407480c3082e138465d834918ea13241c483bd076a3334662804119823e9c6618199047a18d408d8ea1104e32e2061c24901d233442028007212e32ec6608fa7198609a40b3823d0186333420b838907820ed463a8cc501b205140208073023608a4759806911bd030e202868c81630ecc20a40af801a0ee2056c17102da377a054c169207d02461d48cd10046001c3a190c680a70fe466383a900a500ae00a8ccf07f2331c1fa8cc906860fc47d18c750272333424988fa804f03a40d74015802a02d41f88418802b007c003801504923d0a00fc00d005a006c01780910046332466883f3198e137c1d48e42802b31d465f801507e2001c067801f1976009c01582a107e232b2015ccc3064a31d400a8139015202bc100910d19a232e4270869f1bee370a013c3f1000e3caa00fc00721e6330c30a83f1091d00561298255197643cc661400d8066009c663800d07e20fcc0b7400f9e020824133400d801a333c0038fad19950036018800d1976007c12891bf001a32ec00f825101be32d40b98027198e111400a8cb70216042409e80ed0062030c33386dd00563b640438089001e32f4664837705ba132489481e70a6a0abc2dc402b806202b200fc00d197600c4661801f0056037465f8245015b02c426481e08057330c0158027198e03b406f8cb5003e030c33386dd1d6a003465d8173088a005465b810900c204f40188ed91e5e003c65e83770496132405681e719a60ae42ee8609115900ae0138cc701da037c65a801f0186199c36e8eb5001a32ec0b9844500c204f40158ed91e5e06c2015c015196e042c06e8cbf048a0aa426480b0803f003465d81ed197e037414880df196a05cc0138cc7088a00c40f1908103bd003606f8cb5001a0a540838cc2801b007c65f8027198e00ac66984d701b6037c65a8173088a04f407680b1001a3b62083c01f197e009c663802b19a6135c06d8477000e0a446608329063e45ac16340db804e331c06f8cb501da090c1238cbd19860a541b480c2805700ac056c033015900ae00f8cbf04921c1c06f8cb502e6009c6638445027a03b436b8ed9027220ac14a8c7506e6330a00fc0df196a05cc0138cc7088a018409e80ed003a03740158c75020e334c06d86d70ca204ec36e8ccd003e01fa06dc031010e022465e8cc901b614cc62b410781ba037c65a8173004e331c222813d004b135c01240db802a32dc0138cc701be32d407682cb05ba330c14a80c30d7a3f0a015c0dd01be32d40b98027198e111409e8033004a135c669802b015b021c0448cbd1992102c92c402b81be32d409e8173004e331c22280ed02721b5a012cfd70fc60dda00ac027198e037c65a8061027a02140b580ad1976053c65f810d01ba132400a8ccf088a0fe432886dd0fbe0dda00ac01519a6036c66186150056053c65f8107004a001c0918f4d019d036e0a78cbf015a32ec06f8cb5052a036a0a7c01519a6009401580070492048c83780ce824700541748cd2821b005466982e9197e037406f8cb502d604f40428061029e194436180ad1976043414a8cc30522041c00a8cd3028e00cc00e80250056001c8748ccf02a2048c0138cc701be32d4222816b0066181c242846902df0f7c6644151804e331c06f8cb5000e00546698cbf020e043414880ad19760a5466190e9199e11140158025019e03740b5813d010a01840a786510d86192433580ed00660544303848508d249646644151800e481c190853305961fa20a7c0df196a02b465d810d052a330c1488cbf020e00546698147004e331c019801d004a00ac00383f107f20fcc0678ccf19921854856853302470c8414290b4821b32fc08380ad1976009c66380df196a036c661810d0caa1ccc63a410d997e036c66180dd002a334c06f8cb502d602140138cc7027a03b476c84451eee333a06dc10701ba005466980ad1976037c65a816b010a009c6638061027a001c08686490eb2036c33586e1088a32f4667814f0911043606f8cb5004a00ac00383f1019e332c07390f318e9041e06e801519a602b465d80df196a009c6638033000e033412a824f198632f414a80db07f20fcc6678cc907ca15cc2484015815a32ec06f8cb502d6009c663813d09ae0fec00a8107197e) (ReplayFast.packedGroup 6 0x330c0128cc700da007c7c2406b80ce018c65d823101ba003c63a80af00d2037c6618025198e01b400383fd07ea332c6698cc904aa3ae2034c3f1004a331c78c8cca804b332c51e800d000e04ac665806700c632ec118800f18ea037465a806909920094669805302a20fe400ac015199d00960078c7500ce018c65d8cb5199608c406e8c7f07f600941c484451c5a333a034ccb500ce018c65d8231001e31d406e805f00d2334c26b83fb004a165c72b8e550dbe001408f8dd480d3332c0338063197608c40078c7501ba014c20284d1072a1d9466490c1197a3b0c750863500ee3f0481480b11989018e665806900ce018c1c4824b197a021c1288cc304a6334c11680dd001e31d42c38cd107520ed46638cc507f601040b3874480c701a41298cd300ce23c40318f3b198d018e035902300d2092c65e825319a6149403580cd00ce003c63a80c719723c5403140c7834e4072035c00f18ea33141c7806b00d2092c65e806704ae031c88390791971031e0078c75198a0e3c020806904a6334c1fd824b197a021c1288cc3045a019c06e800f18ea3b6c3a2406b80d2094c66983fb019a019c06e800f18ea13243798cc500820cd41c78fc880d301ac0038ccb1d7233240638069198d031e665806b000e1004067802f0046334427283a91f4901a6665806b00ce003c63a800700d2333c20184fd019e32f4011805319a61494716838900c632e4824853f102501a66658fa907e60224665806b00ce03740078c7500d2014c6698235018e189c3a284c9007e412465c40c7801a001c09181731a0901a6033800f18ea001c01180cf080a334c26682350c461d92033cccb197e019c668806900eb1004776406980d2019c6688cc700ea332c0298cd3082e0ed46628335001e31d41da8cc500820ef4666838907f60dc436e863f033101d6663806900ea32ec665800f18ea03641f880cd018e030402f800d000e3d0c1ff86d9199e33240b480891d963b1c3ab810c80eb3cc4033806907e233446658075100e1cec1144075801e31d406c81071bb6490c662406980d232ec0338cd100ea198408d41278962147203ac0691976019c66880751f1e046e66984d7198e4484665407580d232ec033826100ea332a062c557152d01d62648cd1000e014c66984d7198e10043a183a9005e0e02034c4c902c1019e0078c75001a001c0118067099201a465d811b2096049c65c803f219e331c266839519a601d420584110c6a332466786d309a633042228e1b20a501a60338023000e133c2688cd3198e09247a3406780ce203c660806700d203147854069801e31d40358cbb00d2036465a8501001a001c661924902e2416c6eb406780ce334c0118501001e31d4003816d02ea32ec27c823f02de3acc0678cbd052e091c0438ec319863b747508635032e01dc0578cb5205205c414a8e8f0749065e0078c7507360e746628ccd1fa63a3c81e8cce82eb008c0078c75000e3cd41f88175198e332c1ff840316fe3324667819b0e7632e406c81968337003c63a8089072a048c06c862682eb0914011823682db008c00381751976046c122904b1972049c0b68197801e31d41ca803f07e200340038fcb00ea332431a84090da6333c1ba87dd1d32414a0bac06719a6003c63a8007047e05bc7598cbd052e3b0c750863502ea331c1fd815082eb003c63a9099001e31d403b8075008202bc6629029067e0e841c0416f847e008c0078c75000e03341f8812702a205b60f88cc682a30e543104127801e0a5a033c02302dd003e7d98151198e049c668816d197613440078cd30046019c00680071996101403d80cf198a093c12a838d197a330c40c8ccd217e04320b7c007004e332a0b6c00f19a6049c668802300ce001c1298fb30dc505467d990b680fb0144784400f824e334400784c9099a331c66580e7112d003e0078ccb00f62064666807d02a2220465c41519996003c66383fb024e334403d8cc5071a0cd41b886db1d2a01f465d80e7124a32fc0a78ec31979053e12184f280fb053c2cb800f198e0fec0938cd1199601ec662838d066a0dc436e80e700ca414465e823b02a219fc32880dd197e091482581e100fa47f41344151a0a232f47db9107197e089465c820b13d5053e0078cc707f6049c6688ccb00f633141c6833506e23b1c03285550046019c006800709f2053c02881a7006e12a427a82b30bbe32d439d88071d12059465f8cbd19860374797414f8aaa049c00784f919a2332c03d91c500fa44b4863407d824e3344665807b1e7e32e40078cc707f633141c6833506e21b5476680e70046001c65e8d0b033a3cd412283ff199209a41048196801f433c0938cd10046001c0078cbb00fa32fc0728f3480fb049c478400f824e3344003800f02ce2354661400f824e3344863812719a2008c03e8067000e03947598f83197a091c661800f052a02bc65a400f9d861a1c35f800d000e053c007876106fe0bf2007c3231d861a0c76681a105e2003a0a7c00d000e1a141bf82f88217042c18e4127824e332a09ec3b109ca404c1c241278782039c040412382e605d4156411b800e41bc79a410b85963f0a083c1391d31037e65a817111bd030e25084c480c700fc11a80dd18fe01d465d863500d63b7c0038235202e31fc65e84fd1975014e03180e718ea030c65f8cd1080a)) (q (ReplayFast.packedGroup 6 0x265c0c68aea874713141d184c0875b08f411c8d72874b16c42db84ee87430bd43984381a3ee174c5b0437f8a9a473a06fc28301bd074e0b181d286ef060477543758b9a45c21b9c54123d50dc62a48c8085a70324169436f81d204221b4c4f121a9099607482648693129c66c434781a620fa09bc1370cb50cfe21d86568643056422142cf8bc20b3a18fc3bf0f8d0c760718fd086270c4c91b43198bfe164a17ec5bf11410be62a0852885d3173473342d38612401a167c5c31b1d0b1e5db8bc108fa2efa15dc39f1edd0ae6106885682e301840b8864e856f093c2998fe285670e3444242b1856223341c9838b19410ac66e78dbf0732328a0b7c5ad0b6a05ba0fec1fd05ad0abe23e90cc855b157c83142a98b761c52153c47d1e410a8e7168403016e123a150c54b0b1106e60ed81b88537052c8eb4297a05a179214ac5131be10a4e2a09088850b457482f874a84a315642af8c408497310c2ab8c44847f34ec09c8c9e8437025c34d821a846f15ac7df42318bba0adc69b82ba844b129c2558206841f14f429b820b849e1602100d06d0b11019e2af806683fb021c77041f183fa06e20f6cd2d027232420f5c5c903cf16ec77b41e58b7e1cfc302871d0d561c8425b41e388a2320a0efc2f10c1d07661de841283af050481341d3827e1d020e0c44f102d06c627087a8835f1db435b86fd08de0b4a0d0c3471c9901f610e807c833b0fe4249843b06de1bdc231419b8bb6186a0cbc2ed05ea2e520c8c3ff07bd05d6078819082e70fd41eb416d819641120b0c0891ee1054632985a1096904ae0fd8e7322ad048e2a78545187d048607e815280c7018c090894503123032031c121024604ac090806302a230dc0c4896682a311945e481891255018e0a88121089a018c0b0816d031230720b6c16d08f22a120b7c347070505b621087850dfe1bc422381891861058622689511272258c21087852322111a031c15102560484217844d02c2256c0b690ef12a224e44af835300c505b68db8c2882c30624542415182a20482095c1210256054661a818912c904ae09081230a8a1134095895b091a2c32095c8d3024204ac09185bb127225447a289448257048c2a2844d24461234580412397da062449b412193a626ec4e583d513a211348d389c28237251c593410d8a7a042e20590aa800b30e4002410780a201fa075c1fb0451037e8b2900d05fe040c82882be818f168470640b58b8e2fea058c9691b9102be2e385c517fd02b60198021023902ae1ff83e0800f001c6738ce104163392048cbff08fa306203bc17b23c901b613f90e280d73bec29c40698bb24502033c5490a0612642c487390969018e2a283d50d721e12029c2711cdd00fe2a983ec8057154c04b9162804b16b477e401f8aaa012200ac29b087a1cc2007c1eb04f100360fd853c801716d42d682b6800f001c6c882111add001e109820d1ad500165e68bca800715e42c0840b0a7900060018291000a32ec000801f229243f2001c0af196a003c63a81390002007c068800d004a32fc0758235045e08cc0018cd3197a330c6638053072a01dc81c86350e8e32da002c01f000202d439e4003800208cc661822f197a08d4669823119762d3470240018002003c012801f01d6000c6648005198e02bc65a80b91c7202440158cd2800702bc65a800f07ee0fd40014005815e32d400783fb07f2332c001c01519a500060578cb5001e31d409c8063000e000465d8005015e32d400f80d1001e31d402f8ea7000600fc7578cb9052201a2002c00d010e02140024001815e32d40078c7502720002002ccb7207232f2000c0af196a007c068800f18ea017c6258c4d004a32fc0058323000218d431d863d0cfa1a8412f8165118a153436f80850f19000600f80d1001e31d4038806300020012005c007015e32d400581650009018e0578165196900160128cbf015e32d400f80d10176003c63a805f0dbe3b2c7538b1d0c6a3b74002807703aa0e241b684c9070a331a005c0af196a007c068800f18ea021c04280ab197a32dc18c8688800f007c068800f18ea017c0578cb5198605c40338ecb1d6a001c65d829500c5001e005800f18ea001c01f8cb900d3069c00f80b903bd001e00580af196a330c0b8800f18ea017c00f80d100ce0034003905b1d4d019e00580af196a330c0338cbb052a1fca033ce9d0017330c00f913100ce021465b800b052202bc65a8171001e31d400680070272048433286c10215019e14880af196a05c400f80d1001e31d402f8ecb1d6a018e0578cb5003e03440078c7500be00340038ccb01d232fc756837f1f790096837801f9996007c0128cc700da019c0318cbb0462003c63a80dd00be001c200806900a6008c067824f197a021c0358ecb164218e42648fc109163312035c069004a331c0368401000e014c01180cf04aa02b46614069804a331c200841719a600946638067075223c200fc025198e01b40338063197608c40078c7501ba001c1f880af00d2037c8148cc3204a32f4665801f00d6334c24583f7198a3324020900900e20ea431a8cd11d42133c761406b800e0094663806d003e334c1fb8cc907e2019c0318cbb046203740078c75015e01a406f8cc3204a32f42648ec31c723a8431a83ae803f01ac667806700c632ec11880dd001e31d4057806901be) (ReplayFast.packedGroup 6 0xc4e06483128883011c22041758a9244d2063c603018d014e2e480528287050c0ba483781ba3cda353c6010d4d0fae2a983ea901f238c4ca48098b5e138a3efcb8f22451ede0f58b548f570c0c39847a78faa39f23c8d1c912a513de2ed84f68f1b3974196429b884211fc14d47778b92284227bc57709ed14862908a050a8217f44ff90a713f5148628381ab025214043c687770fd214823c6c777248a06aa3bbc50b17de2a2453e85fd0ead066e181819a8a430d8c3bb852114311dde2ff85fd184514862dd860504e21aac40782888a0b171c2e48b48891b17242e28b5a86fb141449e43158b924342048c09108f644e2141c37d0911094e0a38792835706ac3e341c78f1a088a0d5c50f0356140424f84c1037646ec0e387911bf908c63bb90df194507861798a54838f04a450641ab8bc21852094c501091a1f7c2ee81291f220d8c3d541298fbe12340118501038e0d8c0d591fd248a131c25f8283038a1bcc09483070f9504a62ee82530e62186c09491b0835712343ef81c706c6178440487b703560c1c18a90491faa0b2411885b50f4d06ae4048fd506c6177428081ab097e16cc42d861b03c21482404c36310111eae3e3849f004614043d087aa838f123401185010f8e127c0e347a990120d8c3d487c6905701247bd88278ae20f7a122d051048920762ee85212115204e0bf82be84a71774398861904a60afa323c3610c8d203e0dd84c68c6718cc1ba48098a02131a400c54d0a962ae23f4c5410a962fd23efc7b70fd21f7c22f91bc86bf00d41af47df8f6e123428087c706c63e443ef854111a60b3c8c347e38a0e280a0f0c501034e0d7c3f181e08ff70d8c26347e98a0e23fa3f1c0cd0faa3eaa3efc507151d0d7e019802106bd1f7605c8fd0848b078412282228fab02e406684188f8f143c6f447b7891a4914246849f004614040e3c1c723fa12fc3d086468f5746740ed8647097d1ea624f850109811e9e28084be8c8f127c1b3830e838f123428090d9093e12fc02e85df038e3a0c323919c80d7414403540bda27e02f21afc0230a020d7c37984be8f23291c2288a4a8f1b3d94113441d88fa10723c4d18513f902c613f82ff22ca403489f80b08eff052c3c9430f8d861bda186c30d061e033a3b4c5c308f61072246c50b09191d9684584112151086e2a9821a8ec7152c3314761867213a23a3c5770aea033a2c2c47d0b761612246ca7d12fa1ce42f088d70ebe4034246854d0e8e07ec4f4475f831a28fa246c8fd08be12322c2cff70b0a1c523acc5fb1d011d5e8538a66817b03ec05e45858b0a468a39cca7d12fa28b4533873914e51d1e2a08a888e8b0b146dc41af85ea48b423d814b035d1d06163847b08fe2ee2316c11f0c591cf623d8e46890b15243c34197890a2c94242819716c5121624282ed0f4e2cca360c6c11f7d08160db82048e7744fc15f42858b760a1239cc14b1d251cce47989730312292a398cc7d0c311cbe0f385c7148d1c86346883b03cd1c462ed856b0c3d1c2663b8ca08ccb174c33244e38b6616dc2714533860646bc8ef861881c303840514019803214ca152c01905490a0e00c82828e0f006475c40278032009a37bc019241d1bce00c8fee8de3006446e46e3803248f2370c01924651b6e00c8fdc86bf00641af46d98032409236bc0191f091b5600c8f86819f00640674037803200da361c0191bf51b0671c84fe8d7f1a3489146bd894e48a235ccd231c4a08da052c5af2426150c7ca4057814a420c02b80c28d3f1044247469b8a3e1302347c56b0f291a362ff8a4889e70944279468b83d2007a344c56b21291a1e2ff8e168d0b450c287902b05411a0e1b180c28cff1504891466f892a3f6c150466d88a21c42335c5ff03cd199608f82712329198e2ff86528cc31514891465b8ad6451a25ac4990a0612d232bc5bd22751956658924d1ba50e962e285c91431093612683a48c9f38e47fc464b8a3211942f84647894a069c260462393ce27fa2b2c6230ac900060ad81590001189e0a588788c4705740ac8cd68a63243c2988b028c43278c22a89de8c2b18542858e348c2b2f3c529413d827a041a308cced1b9a0f9c6df4609810a3afa2bfc5b90a87102490944eb829647ca19ac33509d301941fd8ec886b7012c1ad44e1a0ea351a09ec0511c6602e4824857f034e04f427084e9101104f62a1813d09d5150e40080511c6602e482481a70a860732275c0511c6602e4824857f034e13ac40445d9885216e22d0c5871b31164e4f6825d148115fe02881a706c6073220dc4a10836083a2b7c5ff1ba115b62fe8714881700342058fe68ad3095c3ea45478bf618045c845438a2a4382299c08f22290b6e0bc82db203d14c6586847f15f114be23d8479177914a63c485e28a4b0c0c17045219e1a0afa289d1ef14110a9690282a489fb10fc2694071807a036409f807084a30a1c5e384531251092e128824a89f307ec02444f3850e250c5dd845d181513c62788bf10aa62b42278c5510a9e2af2273c54b0eb5138e0d084fe89bb152483b44a98b7a150a248c2350f723a32245c5bb21c912163d38b688907145486c446f8a9615245f944478a822812221c5490a962dc220dc56f1f7d0fb61d4879087c3034c83243d785da20da1dcc50b0f490ed60ae9084850716d414191d48763152452d43af9616))))) (q (q (q (ReplayFast.packedGroup 6 0x45fa390c54b0b21014e07583630cb6030c3d485e90e961d44317868500a606c650788571435014e3d480eb06c6030c32d85e90e961d4431786850d4a06c48e0897f00a62402342c9f9140a203c501465b8a2a4712248c5ff023717f453b40eb8cb61244075820902360c8c3d4872108b617a434287510ea6283c3f9896d0fde18bc389854b092a0a842c8818503160ff48c747218d1a29142a587208d0b1ea42e485e50ea218bc32d849101d6046c342825704c616443d485c90bca1d2c3528271082615043de854b12ea29749288277018619147e8842f19dd1a163d485c90bca1d4c38987510c5e1d2c352849104e2104c32d80eb0456088c04990b303d21a143e089750ffe16442c492510f7a04648cb80dd0f7208d4623818510751f063d485c90bca1d2c373874d0b76215c33187c1069e0fba342c74b0d6e1a9413885410f7a152c52e89751d5228940ac82d681d71ea42dd8a1514b217242f2874b10ae2a0406180eb1456152c82f44918cb6082408d83230f5233e44ff87e70fd627dc4b589f113f217240c2818b0bd21d4c389854b21fe124434247d38a96153454d47c1818629da390d12303d62cba32dc7a913a61784162865b12521c8232dc9d30826319c89141b18a82152c0d8456d8a962c6a18dc56d0e9506c650289b7167e1f04499419790ca321c2ff85a313962c2460e925112a104360fd810c8237216c32d811b018606c4075885b0bc20b0c0618363032e0c6c2098d9c8237216c06181b10bc2196c075831b164a121c1618d9f1b6e046c3e9847908fa2e9c4ca8b86964b216c21780c281d7382c02c80ea8cb7216c59281b3956e06ca0d8cb2510b6440c0d885e10586030c1a784a10f522a9c32d85bb13a61e1c1338a6113de260c84385ff18c62c9e8ec89e49563166488746258a9a152c3128ab0964b216c51fd1030186178451f4b21879615547fc4b1f8e760b8a3eed22f0fba081a58ed05123a12c6628f84c288ab46d419482e0832f046c22a8196954b15342a58aa484d730544e08b7d035e2d2a118c23107921cca059c08f011602cc05f826a8193177406483170e612c362b5804895f339642b942279eae397c113445988b2240c53684531505262e4c08a5f012e27b2360c4a70d81217e280834910bd06ce25085db0ad606cc3604989854227824c3c98b131219b44c345738ae615c4067433b867613a22d5c5d30b552a5e2ed856b0d12186454b8f6889eb152c5f242838bb6425430c84f503020a0a568c4a70bb615ac55b82371c4a13fa55cc30924712ade2b588071b550ec62a583b0829307a41e58f7a81af052406b47778b8e1dda0d9c0491ff2145440381b2954f14543a04a97881208da525c49b093a2a1a2d5c5ab0e49292688180c3147f0d8c28f445988b2117c22888f688b3299422c88fa947b17fc3008aa693d314047c8852093cf15342a58abc92af302422c895693a715342a589e085a70b4c817457f8bb6129c344857f046d26ee2a08c3c935b47c4329494788fe24e218cc3d506310d0641583411ef5073e8618d5282f3384c0e7861882ab05540bc817b0c35248e2cc9002904f0b7c29e85390042209a15ac2b505c523262cd8970914f141c5ad47d3928e1f4c464470993761c240c789ce8e13248c4dd89ac842f025c10b44e1914e1c2409a84e0932b0bb45a948e7932a239a483c54d0a92241a4a3cb89175a0bb45ac47a3817202ec2c0411b8f46046c17a894716c924e62fd8f1c8123024449c49d18bf617fc5a9437986860de410742df85be088a4ddc189030e2eaa4cbc54b0a922fc24cac959031a248a4b8c5bd22a1259e2ff8601170507fe0ff800292cb327409c8d3892a715342a58549156d02460488c2508f2304249cc091186124de2048616925742ac10748a7914e345a494c9291206116c47d48e191c22402494c46108ba2a0a492c40f0c2d0ad689f82b491bf237c6d848f19c7240cc7fc41b1900e06c4024469f84aa0caa279c69f09e5238647d88f511f246a4482469f850e2382268cc930d3d133626684cf09a236b2266cd7b099a361a001c0030a711d0671c84df1ff108466b48ce3042235ca32ac21d238d14be12a8ee2858f1d04163852f179108c611886548403156410048e39b4e435c64b48e191c21174227894291c3256422b8c0a91bf325c1c98da691bb104c15848cf9efa40cc8b5469f919e3692326c64d0d3d23660668ed691ab09242be48cf99320e3c6d448cd8b8a171c5cf48c58b8e114443248a18a962cfa44bc6010ca522567748b1e91230bd481a41518bca1d2c3a6871902a122160dd8e4091070f5406b462588aa2aca06bcfdf01ae3f6411d8624849b16c462b824d0c310f5e0ac83d69103150438a485b9102220c42d894108a2255a441c85b08be116460488819102220c2fe8521122a171c2a081e69107216c440845f08b22d1a440c5210bfa15040f5485b8cfe286c33f885b120121e602d81ca90b719fc29085c90bc61d2c3528a050f8225fa42cc5bb0ca519fe29085fd0cfd203e2ab82a0888345b440740d381a6110242bc5bf1ce90e062e383808573034c15c40c78b32031a25ac5490969009628c8024849b0b6412640158b9a005241fc5bf1c290b7616e8d8a858317f4448410d821a14e2034c2c100d105462de8150838317fc0e0483b80be3a9a0b0c06502c1) (q (ReplayFast.packedGroup 6 0x2e020a8c5bb02a2166c2cc9060861f34bc3358ab4860b0fac84d802a85f717ec32942df8252229a126c54904990b766978a3d107e079c2e38ac0859f122c2cc85a31cf509362a58af0836b06d412641b9895606e2012c0250c950afe2a58ed2856b17fc7d042af8b7a15ba153c5cd054d0a1e183881c82d705ac304424f819a106a051c5cd055d0086003802101461784094852110f62adc42f40a38042001c2dd80a3049e42a42aa83b105020a1c8314281a11642a42ee83071c1e403413f916503e6447463e87e1036d093e0518021000e0ec41278281050f17fc3008a28849f0ec41818123049e286c2fe82818eee079a127c3b1092207aa091c1fb190a4442051c021000e028c12790a90aaa254c14081231a5e26244ed862f2225048e4a985bb024627ca140c0210162093e051800712a6076c69789d90b92093a0edc9f10b92076a127cd2f03ce17fc4f241db8cd627f2051c021000e16ec05190a90aaa02c44a98a2d0247180483140b1a11642a42ee900d05ba4592051c0070a0a254c0f385ff14e50086058850b000e02c40ed80070bc2028c0588521004204a453e8a2d12fa285c0d78a728043382c010887b094e08a2058c24f0162001c53088d3150a048c143424f849e02c42a48281052728cc3008a85050f23145374281848a028a127c0b10146001c616846f048a2e2c30088c5181d02c600380b1090a3bc43a586fd0f0e13d42a589b316e22f7492b8bd4848b07ec705801d004208a42da91551ff502c60518485016108a6006840b07bd02c62e185fb03ce001c27a8bef229a43ac058912e840f44cc0f341f192ae114422f894081630bac2aa91808147028c0f880b1040e04a469789ee840f02c450440c7818e23240f341f1800e2a34058c007014604a405840b38abe0a82051c007014602cc0edc50b151902ce28585fb0b76254c30286ab0eae02ca0bcc92f031226ca051c0070b76254c89580a28167188c585916716a902c64a98786814727bc5468d2f1411014e12a832e800f001c05880a30166127c26280531ca60d843e040a38162127c26280530162127c241817903e2076c05181b911722aec3d4864703ce171c40241db8162127c26280531e7a0c44058827f0bbe191c0ed82bf227e466a0f8c48322063964061856b0c8e1d0417d41798f5207c455d820702f208a2103c7a903e22aec469912283e3014c058849f0f52396406186470502076c0f89221040e1894114c1e70f0e088e2e38a6e840f02c424f805301863964323828103b607c491087a913a6448a102ce51003106de13f8b1e832f0a841f48555102905e62fd85fd17a502c651f8179036e02c43d48196836f17fc2fe914f2031065e0f385c70b8a29a20bcc0070f5217a40588a3f0b761d3418d866318362e940c689c881932f5c2288be6816328fc003854b0a822fa45cc818d136d00c62ff8acc801714dc2a1861e800f001c241800706c6014c00582ff060a1f9c01883290162131426387d70b6616d42d684ef036d02c601882570fce014c00582ff060e1ea406440318fce001c1b1805300160bfc18387a900620b3c102913c806302c4111400b800e1f9c02983630cb6131c197800b02f20cbc12b800706c600c4226865b0fce014c3d482070192131413185b3094a10dc7c5922e81932aec10287370b2100c600383630cb61f9c029803100c7422c3b280c9091100c600383630cb6014c19780310016131a018c7e7000e1ea41b1865b065e095c0298031098a098c26387d70b6616d42d684a5163e48bc7c58437059e018c0cb82cf088e080c14987b90a9648d44db40318f520cbc3f380531e4a203c13f916508aa00c40a94205971e16ec102420784fe459458e913f057e16b4262400b80161312102cabb0e29080e2a0854b126506de7d8801d05bd02c626284a5242d001e14380070fce014c102849f0162098c2628fd10452023c24f84c50bbe394c1b08203245e10b40db40b1840a127c00387e700a61784058921f0372415c1224205800e1f9c02985e1040a098c1308d250a3e3f441b384c123fa08a42d68207011e037c3794205800e1f9c02982050fce2aec02987a90d361f7c13f82ff201a25a415a400b8fae002a102c30702f31774854824918f901662ee8730800f014c003849f0fce05e4111822b098a33d47e8805906c2080c89482051ca2422a102c5df01763b9472684fe840707dc187417980a6001c24f82030bbe1f9c058817903722aec3d485e1040a09163238d24840b0f14891420380a6001c3d487e70162203a0dcc2810371028e2ef89690406384c10280cd09c5001e3f380530bc2001c11182450fb9001e003805301460c1c19540a38bc21f9c55d800700a61ea43f787fe800f1f9c02987a90bc2147c34d83070bba42a439885e90aaa02e412787510146001c31789888d37014c2f0851f0fce2aec3d484130d7e1a6c39d880f95761f7a39dc27f05fe459458e873a8d3716b458c846724563a143a742458d3609123ffcb8f059e21923f7c2ff23121a6e2d6869a8fbb147c69291fd0fb9091680681f705fe09fc1228b1e8fcf030c1b08e5900a60d9c2508a3f0f8310b437b47b98a82152c5ba46858a8222820d8c5410a9626da075c54d0a962a7a029c053089a03ac1b1865b01861ea41d285e50e961d44317868503621a941b184c50b66) (ReplayFast.packedGroup 6 0xa100c5490401173e2e782f50e790b062df85fd0582169c71e43678c3a29f44be8a6708fa3b148d283751cd22a242aa8a870f2a28b450085bf06ce29ca30eca7d14ce114c47e46098a8247e20f0c1e1141905ce23e8ec506e9026e19b83e702e6190404d44a58522047c30e85ef0c3e18242528ef3194a04fc68d461f87120e0c5968033025a352230ec3890c3a0e0c5968033025a353230ec6091de61fc468f813f195118266a285ef1a810f5e0438f8c85cf056c67540df85fe459470785b704fe0b9c05881531bfe007401983d701be16b430e8f330c11187617f832e8c130f7c10745b79e4a0cba2dac0491ff238946a745918a9616442c6801f0a4116ce302917503cd0436250810d018516762a589388aff0fe4774456f8c9e437201bc1c5038600da282c06501120fcc765418781ba084c7a8818704bd13fe2a489ac89f70c0c091431b8636432a279cffb0b6a0032277cf7b049e40ba271c1bb0d4d0a3e2df828e8957137c81943f98376001a009ceab0da611141fc801321ed1296096812f003a02dc71944918ad61b02245ca15023e2992242c6c3086d120e202858088df104478d41f79af60fe46c141b983ee06e2129c515080e094c3f68ff888bf119473b4001800233746834455894a070c26244418b66394c361442d88a24232059c5090165106e2ff8479057d000e250800287d3127416043dd88fa069a1d7c16f1d0a12fa0d3c495111a432a035c1a700d50dee2df8a0086f31084343436784e617342fd814b08423bbc92b85550dfe1c1439686bb092e3f92141c55105050b7616e88e880d309fc17f806922c90d963b2848921150d7627984671bcd0d361ee835d06990c3e2de8549061d0ad621082b486a317ec156431b9da212d2187c5fb0abe18ca142c5dd05090bce13f83110fb10a0e2fd828285bb06f447542cf82b23c0a141c1bd0b7a0a0a149c55914090896112912909f50a16188910a8507194c847897084a70dec1bc4207881a103c30e41eb806a44da0edc1c9004106fe459909282a336244038348818f12c4063411b8bf617fc53d40c78a16031c00a81bb1c7d031e4fc80150376153c1dc88bf0a9e00540dd80c681af1b6c006403187960d9200ac007002a00c44d98be5004202960c68b96802b152c0188007002a04a40a885c703ce308400380310042152c00a811b025205442e385e50ea218bc0f386010bfe035c052818d182d02964d580a51bf226320a8c0070062299a08dc129173a2ea408d88c4802b00c40038151037e076c00a85ff182e06344e24015800e00c4282885b0a9645640f390a7178614045aa8c1704e2108400a8899185a125c2838c2b0ad60a0a0edc007004200c41d741bf800e00c40a88c05031a26f20a8c021000e00c42a58b9d1752429c08dc5ff174500562dd85fb224a0bcc00a875a81930f2c0f4853c802b38043568014814b09fc05a40318062076c06480a517c20542052c1db025200c40df8d2f01920294122811a837f00840188ae31322063457740d78b761b143638ab10e2903260038bef014a001c06b40a58062076c2a480a5019218040a8c12903ce171c52b40c996ea2dbc2fe90a716d50296094878703d6081c0df8601050a054489182cf069e113408784370192029411b420796f22fb430090a717b507ae56e8aef0c02429c57641bf883617fc5b6411b9566171c18740d7848a254a05ac7d91cf23aa2018c1eb03b600c4188827f0a9e035c05a82e3028e06fc8538e93023506fe0df85ff0bfa30020dfc54f025216ec0f3875b0b3a1bec5358e0714c502d62a78129062209fc2dd901903ce0b8c2ce85c7016a094c53540d78a9e076c09480d71a5e07ac1658245130e06fc0c68abf158e171c33541bf80422aac1b3866d1559035e2a781db025205441a88355018e07ac16585bb037e28142fe81e70eb61d742ce85c70e161bac4c98af710620f543c983eb01ad06fe010854f03b604a40f58245037e081c14985ff0636079a149c18d1605081e5728ae70cda2ba20dfc5bb131e261412e8113924621a2018c1db03d604a410381db0252153c3c382cb0b7634bc3d282cf02a206fc1a88031048a234c0f3875b0b8e1c2c4e188a91826300c0898882806334bc3c3803107d1081e2a78787040e17fc58441eb83d6153c0ed81290b7622e40f3859d0b8e29ac51389770efe298a0f5c2930a9e07ac16e81db02520544167834f021e10b4300828503ce448c2e3844d086e16cc54b8827137e2ffc0f48626885b04a420d85ff1451106e167810f02a20d3c0f39123107e171c22684370b6e15fc5bd42938526076a1ebc4a70ded0a4e2a781290f0e0a4a16ec1db025207ac1eb854f152e0b721ebc1290a9e34bc1eb860107d334bc3c38ac503cd0f5e3c38aa883d711040f5431b8b8e27ea0f5c02103b6288430081290a9e1e1c0f385c7119a2a5c5d041db8a16076c50785c910b616ec2f2874b03d627e469789e1048a417c51241eb83b6283c2e48021146e17943a586b712ea216c003895313f2431412283d71449076e28581db0a9e0fa43c3841b063607ac2ff818d14e10c6e42d8a1f15a20c6c50c441b92da07ac2ff897887d300840ed885b141600842a78d2f03d6277430082451441076e2a781da86cf2d9c1228aae863734bc42d883f0bfe0c6c0c6899e863718042ff8aa1048a))) (q (q (ReplayFast.packedGroup 6 0x11c687835b096608846b44103817235f40448167048201046488337008e343c0258ecb0d9e0d5c1f3809d9eae338a020c05f0732036474580408133026c6c08d83017235f40238d0f007606046bf84030db235cc04c8d7900960cdc04e8c9100be0e6406c80410c6e18e4366835707ce338c04586d71b0e0f5c0b181651aaa34b40ab8103061a3e5a04ec0471a1e02646bc8d83017235f402a803b027e361c04e86d719c602341f3864501e2355209fc0471a1e02646bc804b1b06060401d8d7f08061b646b980b91afa08ec09f86d5011a022c6aa887f19c61dd41f3876a827f00ec09f83c1082d04fe6ba85871b0902666bf80d11afe026c6c080990726016a04cc0d9008e343c01e8d83030200ec6bf84030db235cc04d8d81033218dc321831d19c6057404c82b9041235d41238fae82433de46bd409b9b06026c01d8e2d1afd026e04d83b31afd026e1c480b91afa04846bd83f300ca02240238d0f00aa00ec6bc8d7f08060efc1de8c911b0a03646ed8f110046133431a81870dbe08b4067817b02fe355469681590135048601d8d7f081a3c6208ed0f7088a199c36e8f8081fb00ec7e840b9817235fa038c0471a1e05dc03840fb9c7601ca049c2091ad2084c6ba80930422090c01d826881d3011c68780ef02ba010c02a865f0a4d036e06e8f4081a70cfc74b9026808301040cc40d180f6324204dc403008235ec011806100aa00ec06c81650cf63c446ed8635099a19a436f8377045a35dc06782ef02f605346aa40479afe00ec04d8d79008e3dbc20a8e2d080a360c068831f20fe0b1c8b5846681a3360c6bd8d81071610ec5234047813635e405c8d7d066e015401d8389086236047c58ce3008e0f9c1ab86cb0da21b4c31f834719220eac3fb8d7b09fa34b205cc03b0171026e01d809b01730ffc20c409b88260e2401d82bb1af610cc6c08d7d0136360c201841881370ce402a819c80f324fc1be894280b721246bd405580760154648805b1a5a04cc7898d0e80b70154648805b1a1e050403bcd8100ee0efc6bf40778076020202dc055192200ec03c405580de05146c0805b1b0604fc68781ed01f6036403b8d55086635e4020811d015a0154671815b013635f40c88d7e80ef01bc89f81ec80e3074c6aa405b80e2324201dcd7f01c6039c6718c9101a60f84069805b1b0e039c64880e319c603a46ba80d1017602e431a86c900760e240c380451b02072c68780771b06036c4248d790736361426f8e63201215f41998d7d0a460f9c1fa83d881b710cc83f4077992201146c080771af60e540ec8d8480ef01146c083891fa635e4255839b1b0901161cc839d072635e46c280db1af500ee01d816902c605946c181a31aa900ee31d867d0c6e190c31a866901a6039c64880e319c603a46ba80d1017200ec687815d18f63f140c982b91ad208241928d73205e06a46bb82cb1cca3d6c6aa403b8c6e190c02d8d8701ce32440718ce3007603a46ba80d1016e011407e80991ea20ae4104807681fb056c0908d5480ef35a415b8d72808b18dc32180e71922038c67180e91aea35f403b8d7b01fa0e7c6bc83e71f760d640228209041a12c46b488791ae503f66be807701fa35ea03bc0771b0218d4369805b1b0e039c648805f01c6338c04180e91aea0fcc2698843106e10ec2648d771eee360a07ec0771b02016c6c390330956291c27685f704a101de069805b1b0e039c64880e319c603a46ba80d1089a061c0e58d0f00ee0e9c0fb8d7d01fa360c7e98d7907ce29120fbc0d101d235d40718ce301ce324402d8d8701a611340c381cb1a1e227c03b40fd80b6361c0c380d101d235d40718ce301ce3244069844d0396343c31d867d0c6a017c05b80a9046608bc6bb8d7303ee064c0ad8d5501fa40da0fbc0e904b635d20e5c63b0cfa18dc321863500be317c630815d18f63f14168819503260ae46b4820904b235cc15b8ed3015235f20c3c16902ce360c1bb8d7680ef35ec31d867d01a6016c6c380e71922017c0718ce301d235d406880b7030e0fcc0fb8d7d06ee01dc6bb8d55064a3e6a0c3c635010620dc6bb83771b06004c7588d2c81a7039c64880b701a501c60f6813f1e1e343a02dc05b1b0602dc7d6405b82d2038c67180e719220ff406880e91aea08d402d8d8100e235e402f90470c723f046c283bd016e072c83f8187076e38e46be868104123a0a0e5cc91068e034e0f6813f0c4d016e0388d7901d235d411a80e71922017c0718ce30076020c0688399033218d402d8d8307fa05a436f405b81a203a407380e319c601c46bc8c9100760e640cc825f0c7619f431b86430c72051402f8d75017602e43128d5502b6058c06982b90132064c0a190471afa35cc10483251a1e0fec2a1902f1fc635dc02d8d7b05b214d40e5834307da1d9c25f46258c6a03a46ba823501ce324402f80e319c6020c06886250dbe05940d1c1a31a5918961fd83f71af638946be425f8c7a1a8431b86430c7235d411a8c9100be35a463d8f510426343c0ad825f1aaa060c07e9047223e0ff46c14071909235ec1fd80e91aea08d40738c9100be038c671803b0106034405b8625208e18e441d807103da189e7588d0e830f020c648805f0dbe1a743248643007635d46b481871075189605b81691f5a360a30fc5bd201515be2aa856e838f48740e3461d83f6) (ReplayFast.packedGroup 6 0x176c496808f0a1601dc49e408f8bd21d443a9862f0e2619ba046c5ff2245022e226808b0cfe2502045c44d0116080c85385fd1265022e29085c70bc619b4475894d10ae1d2a01ec44d0b8600f404585e30e923804046892d234a24ca046c08d06c611342e1808b0bc61d24700803d1f2214544968e6912610236063803d125d022e01e850b125e01de1b189e8807b170c226803d00ee142c20e893c80ef152c643403d8a9611348a2836313d2423401e847d128201dc49f407d86c601da03dc40d124901de28a8f9080eb06ec00a40739cba0cba038c29f025901be8f184c080db0b9c6ac40658b8e14a202dc5cb0ba2305202ac4a30989013605f80c10b05012e180832e808f2a44536836d14a501162898a8c80870b7447e403b8ad62ae434485db007500f62a085591a3100ee24f8b0d0d7a33dc7088853205e0e8c404402f992a327a014c25d13e9009e01381c90029009e4f682670b2607244378d6d0586009c62d84f111ae2c4470486a7148207a451887b104fe0bac17040279516099c0e4859310de316c27881e5140d008e2af8559151d00666e58cf307ce3792009c1b113221a9c4d440099afe00240b480b91afa011c6878055003235e402580130046104c1c483bf074e32446bd80d900e618e42824023802602e46be80191af200241fa81690112011c6878d81008232440118d55005201140138a47071638746bd4029817235f404480191af200241fa816900260104648833700aa0e241d5819d1af5009e0bb843b202235ec2008f73070a0d14036901a804703c40ac846903ae19641904013801200ec01780131922008c01388a31af5009e004843b00ed008e1d583bf1af610ec6c04013805e029c11680471a1e00646bc804b017235f400483f500aa00a4026838900e618d402d8d7b1bb610ec0098d811a5a0ef4021803d1b0a35d401180270999016e1c480471a1e00ec1d38401075236046c28137004634b401e80ce809b01bc00c8d7900761ccc1cd907f00ea361201ec0b91afa05dc3c18070805f029c0238d0f003235e402580b91afa015401e8d2d009a324402d802f1af641fc07d402f845a00ec2008f73070a291c017839b1f3236146bb84df0482361a02dc0471a1e00646bc804b017235f400483f500aa0e2403986350c761b4c37c8f811af60e9c6c0849308c5013605c8d7d003235e419b800900aa01341c483ab077e35ec0ce8d80809b00f469680471a1e013407680f124363552026c03d1a5a010c6ba804d1ae608ec1b78d86809b00f469680431aea08b400c8d79001202e46be80471a1e0154047836f1b0e09046bb817d0e8635ec02680d31b0242f46718cdb07ce36146d08fcd056501360238d0f02ba18ac6714043807608cc11782351aee35cc6c3808f1ebd00f600c8d79008e343c0048527005232440748ce32166011c68780ef017235f41fa805507120eac08e8d7a8053392431d80a7008e343c00c8d790096015401d806f00e641fc1c48f6e80333ea400c80291aaa0234021817701a202e46be800907ea05a40238d0f00aa00ec02f803d01b201cc31a863b0da61b24054867d045a065406784050802361c6bd833909a6210c23c856707b5010e00480471a1e0154696807b192200f406c80730c6a004c02d4029801202e46be80471a1e11a40e980d08033011c687815d063a338a004c0b91afa360c00483f31af635fc00c84491af100666c1809b017235f400483f31af635fc1fb8d87008636040238d0f0052324401e81990c6e1b3431a8edf00760cdc1ab83e7079e0f3467181d3011635540bd8019004e35cc6ba90171eca35a2014cd83013602e46be800907e635ec0148d7e808b011c68780b91afa015469680ef2166040c67140439b020e247bc8d79072e0132004cd7f0012361c04d8d8100860114648806500f635e2032c0091b0e026c6c0804307120e2c1cb8d7b009b12ac6c240438012361c04c8d7702ce026c6c08d83017235f404480471a1e00ec0268c91007a03640cc809d0c6e18ec11983ad0c8619f46ba8019008605ec6718d55043e35fc0ac8143241235e2026c0091b0e02646bb809b1b02360c05c8d7d008e343c01d809300ca013411983ad1aea006403e817b1ad2355407881591afe049403d8d851af212cc19b81d706b61b4432e40658136360c6bf80651af600a60238449075600a47b940939b06104406e8d7f208635d2026c0091b0e02646bb8167017235f4044803b0c921b7c321867700863d84671404382ce011c687805502ba35fc7e280db032608246ba832304c9002604c8d7702ce026c6c080b91afa02240238d0f048200246bc804d19c6010c06a8d7f0126034404ec05f0139024e0048d79013636046c18389012632441c98120812701346718d7f008e343c06a80091af202646bb824102ce026c6c08d83017235f404484491af601941c886491b0a190c75d80931f8902767458198809b002407e8d78801302646bb824102ce026c6c080b91afa02240238d0f00aa0104648804d00120274081c3e70c89013605c8d7d0112026c6c080991aee059c12080411922011c687804d0206338c06a83e71bb21922081c3892165013605c8d7d0112026c6c080991aee059c12080411922360c08180d501ba35fc6718d75009a361409f86cb0da60acc6bd83ab0f9d04fe05c8d7d066e)) (q (ReplayFast.packedGroup 6 0xb2c04a80970cf2027400880e701ea03e421c816102ae323470e8d5e82c3350c70e8c8881f3112c19d862881eb17ec23e82bf089e158c2af85cd0b5209ec225833502c23b02073c42504fa03e2020c2cb0082025c0ad8d6302ae352c008c1711d5e1a4c00880f503de0b5a020c3ef19e201047ab8cae81c70b2c7e78f4d01c6123c204840d01ce056c1f7834f00820cd43088f571945039e073816702ae35843b08d5c82cf351c3b08d3e81cf10fc75790731ab9038e0bd817f01c634a403088111d5e057c00880f5012e07f2071c15902b605ac67d8f8b19a9017e3038487014a152c0a685630ac2157c23e8c6f08260e240c4818b030a017c20083ff18d631b419c808909d1017e20983890832410c07380e318ca3124629805f068e18e4823414d820611f42e6860706ea24e40b98e610ee216f4229844f0c5e16340a68c7318de1f542028581083213240738c490902144431e414d9f9e3d346388411091e05ec62c815902b631547c58c4e8283181c2918559127205047e7864d18e1050663987a718dd0296052818d029902960bb847d0bf6059c0b480a502fa0e843b6814102f105f60c489310a2e37c448940a5814a077c0c48920814b17ec3b681410149059e399847d0bf6113c24a870f0dfa050492b8bdc829b05dc0be8167029a2e4c227808f02e615bc5cc414d82ce0b2c3038295029905f6012817782fa05dc081847d1766113c24a870f0dfa495c5f1417d82062fc44cb85bd01fa2f8a081c47d0bf6040c216417782d20b2c2fd81770296495c77786ff0ab21d340be8a9100fa2fda0bbc47d0c0e05dc5f18129085905a62fd8e690eda1dbc37e874d24ae05f45f1830f1cd21db437e9257004a2f720b3c18102d2059a0c0c9b502c626ba0b4c47d0296495c77786fd0abe1c3c0b48bb0829b05dc23e8487244206044ce82f507421db435b86fd028209e46fa814d03d20f2c7bd81b1136e1c542ac8c730a5e31a20c0c1772442052c0d792571dde1bec2aa855f0ab2187c59e8b3f029a175c2da417788fa488459b8b6d07421db43b7877302821d34389814d02ee05f40128be282fb173422881030bc505de5d78169889e12520b3cbdf175e058e22783dc82bb128429c80030f46071a0a6c9b317ba2fcc59d81af16e10516229870c8287473461741418b7a3cb2089c5bb022504fe09485e48277001c07bce6d22c1037601e846681a717f4440409381ee113447a809311fa04fc06e88ff0bae034c28085f081a7024c47e88f5027e037447f854f0b7a04ec48285fb0e7e39fc47080d30e6504fe4818093018e23f209dc09311fa23d42a788eb01ba23fc73f873306a6143425484b91202010c34780d3222623ba07bc8f711ea024c47e85bd11f6106c47c4093812623ec47b80f7004a1ccc47585bf038223e207bc54b11e9024e22c890311d6001c0dd809311e9037647b84990ba2140c2a785bd0efa23ec47c85ff084211e432b900320ba418c4b884dd0d0e0d5406e82350e06067c78180f702c60f4209bc0250e650496213834c82430d7c0f5410581be45ba038c10500e1016e2e2805a823b17fc2d5410388a21612005c5af001503f62ff829a81f717ec31940f18a060aba077c5530f0103a62a68fea80431a345298a450042294429085450e5d0086529807513ee294c522868d0042152c06b403f84fe04aa010ca53025228348b38dfd0d461ab430a850114a604a40748a23004228d43d484a100de00fc0f090db01db1a3c7848b0c807f294c50685c9007d03a65298a0d0b92008451a82ed007f470c09d88f28043294c4fb8021037603a4526803f14463ba43518e010d6a03b40778129141a17240788a5505ea09e4345860c81e3140435c90da81df27dc77486ab0eaa480472085e514aa28342e28d09149d03b64fb8a53004206ec01f8a23148a29442a286a6807f294c4fb802103762914346803f14a214842a280d78b7616ca01fc03f14aa294c4fb8021037629142dd868d01be13ec50689df0aa6400201fc0e9149a294c01081bb148a16ec34680ed0a4227a4250834f00ba25cc01f89df038639cc06b40ed94a627dc01081bb1de21d2c0768e41141903b64fb8a4501be215c52840e9818e294a06dc1291de1034e2a5862f0dd21c744558353092e065a068c5e50e961d44064c6970c5e37cc345837e807715ac2ed9109007500fe01580c9007d033e2a484f4818b0c0c2ed86190ad646e413f80c1a3a606da05fd11d051502e601180c481531e5c1984099910a001a047c55902e5022e3488b5680f3476c392403d807a11944ac8943089a253c2ff847911d616fc15f8934807b23ec232844d0116023c01e8075002a01e403b84a100d617a43a586a501520b2405c809911d6390447640b991d63ba47208289122209bc2ee8d30815323ac77484a101523904144891104de17742ec828681530264053c30301370b14196409981be0b241424079813201e43a586a512ba23ac7748e3f1236390414489190b460bcc48388c480f301e449f81bf127902662f48c8300f100f601e89048127152c17e408f811601f4226808f0b8e024c2f187510c5e1d2c253803d11d602644af85491a5e242c04d891f1fce155485d409b8b76417a04cc08b00fa024c047844d018e171c2f1874b0dfa08dc1e58df51291024e285807711f9023e01e844d128a) (ReplayFast.packedGroup 6 0x25b413880a1012625e40528117022225ec08f85d30f5e1eb4392809d00f21bd419e86311a060a7411e81a5002e3a540ea84c909321354265897d094a04da052c979012625b408f8cfd1066349c23c897a80e739dc09680730179028e2e885d3143102864bb809303122992048d1dd00e216e2039c12d00e60074050404b9e4a012a033c9270ef5000e03380031cee27c2033c0031c5e28242fc80670a32000c4fd8a0101220dc4001847d13fd019e00180910bf214042fa85c10b62019c2af80a3148e02cc56f80a505d60b8c195814713fe095c2c787350c162bda052c55f014a1832059c0a3148e019c0018091112202963b8862f01662bb2051c0670e660244001816313fd019e0018e2f1411000e2fc80030146024403385010f7a1aa4351862f1c0240d4175855f248e163a001c5f91cee029428c8a170122028c2fc80030abe0d3c2808549096a1c5c38c8e010e6e40d43c5858a814b028c0488e77014a28340b18a14814b024473b8a47122a2d1c22e81a708f62d12051c003069e02442fc85010bea16b42d88e291c5e028c28c8a8d0a9212d438f871d0e321bac39b8a611306444c07782a1146627bc09380b88147028c00181410bf1028e051827100ce38bc0528e2900063a1420988de814b1a3471e854b1769028e7178e77143d000e7178e770146287c05185bf0bf239dc0788519141a046c00180a4823717e404880a30a0239dc0ab8b3482131e8c08440f19cee028c2df811b0122157c2fc85010bea1704078411b8a9203f62a58b3a814b02442af85f90a0217d42e08e7701d603c2001ce770bea028c0488163014a2d542af85bf0bf214042e085ad1c5238bc26280f10d0a000c0fa921d0d3d000e30e800320620cc2078c5fb0eb21c543c740a587120472051c5f9014a028a072c367151902962fc851900ce38bc052854902361a42052ca8d0bf60d9c4a98690814738ac04885f50b5a38a471780a50e661344596903311e202e46da40918bf217d42d68e291c5e39dc04880f10a32028c07e80a5814a039419840fd978a301c2688f7d07062cb41c2903311e200cc6d880cb028604c46d9843d1a7502967a584c48147028c73b8e2f0bf238a403380a5012203c428c80fd0bea16b45988a47028a0bac19641458c1e1db4352828d0989028e7148a691c5e17e47148067012203c428c80fd0146113c0b982eb0aaa36c4151921081fb30446188bd1089e36c46888b2d09a2013c71840a3889e028a078c0a500ce38a42fc8e2f1cee03c410481c9028a2d7c61d804504e2154407e41458a020a0c54340f1814a16fc7148e2f1cee29fc5498a19150e03c42a485cf14e903c62fc85f50b8238a453f8e2f152627ac534847d1cee286428085ad0b6228bc0938a8f149603c480782f8824f102c7f38f6b0fb10466735853c81fb317471e40919c52019c717809081e32a4c5478201150d02462438091086a344a052ce291405019e0338e291c5e043c2fa85af0122121c21b85f90a0217042d680f1162a27fc5828af3133246a42a58a051cc2155429b80a51c4231ba078c10f0bea16bc21b834f00ce38a4717809101e203f42d685bf023204544a5896312aa24c42ff81af235224744b090871256102c4844119939a271c4728421028902962fa85af021e10dc07880670b5a38a4717811910021fa42a5892b08162f9c0528b72823317ec0338e291c5e17d404885f90a02170472382eb0656095c80140f180ce17d408785af1c5238bc1918c1115fa17ec2df8437137e301c5eb834f023204542a5812680cf38a4033810f0bea16bc2fc80f1086e3a142098a4711be05061dd833080cf17e428c80f10bea043c28085af1c5e10dc1a7814114de019c0ab8bd482832c0457d85310635049e8439085030a19e2078c5f5021e17042d785f9086e0d3c078855f024e27fc52c8a710b7e152c4a341278abe140423e81631cd20c6c39987710a3218bc1508a5a81e317d42d7810f086e0d3c71784870bf22a1453d84791b6e113c39980f10a322a3208ece29024e17e207ec14d0b7e05042fd810f0bea16bc7148e77086e0d3c07e89a3023a2cf207ec5f50b5e043c73b8437029a16fc0a085c10bf203f45a38b4f167211fc2af859c81fb0d3c717850102ae2cd407e81630636283428c8b3a82af16fc2a58350829b05042fa85f90a0217047148e2f1cee2b642af8ad70a6247ea0a0ce2f0bea043c73b8adb0b7e16bc4d38437168627441a7811d8a960ed207ec47d08f22d4a07cc5bd06f5038e0718732806f10a42138037000d038e22d80e281eb07c42fe80c70a421e4400381bb0a82035c48640e78bba466c188919922b605ec102861881c745f4526409da32601e4235811c80bf142c16f404191c61cca008c47d0b9a181c2fd8103014a152c0a0814d0abe15842b1805f057e03f4723905f0eb61d741538453089e0bdc17886ef0d6a19cc375818b1fc2038c020841300220b340ad816b01f23fc421183db0dca194443988b508be211a008c47d014a152c2e6814d0ac2158c2fd805f057e391c153845305ee1d74375818b1fc2157c227867320be1bbc226801107de057c1a78335021e2044225841f086d004623e80a50a9617340a0814d0ac2158c2fd805f057e391c153845305ee1d6c35a875d0dd6062c7f086070abe113c33980e30082417c37782f10ca6)))) (q (q (ReplayFast.packedGroup 6 0x22c5648097164e2ad42a58112812f04a4290850703662b2a045c03b010e022a044c08713fa009c044800714f10226044854b0a9a2ad2044c4e3145100ee4fe808714f6022453c803b012e02e201dc5210a0e00ec53a40b98132284a04bc3070b6e0d92044ca7914e615243c483b8810f1ccc2328003147623e40c78a7080733ee42f9907d000637c42d6844d00720cc419682eb010e397c260809301ca140c04440879be21e3419682eb066200e4001844d20fa3ee404380890125021e7db8009099e024c281823f010e0392044ca19152629a453f811f0c5a11f42d48cb2809f16846da40399be21e3469c820906460cc4131816501123d5c7198ceb0072013c68a81330cf102266f8878d12ca024a043c5791ed6095430e88d880370c2c131801b0dc215cc29c853b0b5a24da042c51b0a3e12f41e340838a96030c881834f0a023b04590906280f32bd44cd8097153901d603c80750e96020c09f85c71005020e03a874b017201e404287f30b92179428085070b2e129c04387a900de03b440d80bd0fe601d40438083010a1db405c91190aaa13e43f24087810601e405e87f300ea1d2c2e485e50a0e165c28580850eda02e4412868f0f2a45a4468408380f21fcc03a874b0b921794285808900f202f43f98083010e03a434c813b0fd5021607887f500ea1d2c35780b900f202f404285c9053217940e8850110360d242838596810b01d43a58079010a02fc2f240859052021c0428e71037601e43d4850b109d03c603a874b00f203c47788085010e02f403c85c305aa01d436285871dfd03c603a874b00f202f44208ef10eda44643628587064d022645e81e3113901d607c86b7222e1fd437e86a50d2e02140448075022206ec14485a9022e03c42398886822f021404484731045044600a807880eb01e403a80b90d4a01e408d86fd0512169c2d4859f02ea02140448473116103c604180870f3902e605c80790a4203c42f481110e9503c607a8078817301e429080f10e561d3405c40f18bfa01e442d85bb0112021c2a0852d0b363bd409f40db893e1774066857703ba13dc8a38515034102f603c80c7101a01e405e80db0bca143c28385970fd614842808085010e440c0dd8e7100f21484253850100de440c39981210fea028c1148f0881b701e42e285970b86171c05e87f901b604a42f480f51a1222b206dc0790b9202fe2e38844817b02f403c80c7017e213c3a586a500f220e403a9166817f1d2c37380f1017e1d2c06d874b0d4a01e408c811710a904663a581190d4a046e08681bb234204aa08cc6b7222e1a9403c8841022f0fe48b340db8bfa15041548078817f01e406380bf104a2084003874b0d4a06ec8b3881e817f153403c80c70e961a5c0418087043206ec05f8079000e22c205fc0790e9616ec2ff8714817b1fe405e874b01b602fc3a580f98dce03c604480831fe220ba05fc74b01e21adc88b80bf01f2037c088c6e70112020c7f8888e81f31adc88b86fd010a02245158ff510c102fe3a586fd010a022405f886b211611dc2388860817f09fc806916505fe037c46d90a90bba422c8d98c7d093e02fa06dc72901b63fb42aa90a9103503c639486b71072445c43180df1196036c7f68d1d11a1036e03c8089010e14ac06d40ef8882309a05ec0c700f102e607a85e880f302e403c87f8817302e40c6880a81731f3403c87c3017202f43d940b9811203bc05c87cd0fa21ed43e485bf08f237d421086ff0e0a39b435d91170f7e039c3dd87c522ce38640dd82450fb502e603c80b9115e063443a40b980f20224078887710e202e46fa40f18bfe01e407c85bf010a02240c6889b084203c423940f9a2da20b2077c0ef118e03bc04288af011203e423a889a81f303bc4ff85bf117603c637d84e7111103be03c80ef0f86063c3bc40ef80f203bc0c6887c81df063403c8085011221d47fa80b98e021ba405c40bd8106021c07480bd0df61a5205ec5ff010a022405e859508e502f604180870a9a47a205ccfe110d901e605c8079116e022405e8df5114902f605c80790112020c38086e91fe2224a03cc0bd012603bc04480791bea06243e440798e0a1aec0c491170f92022403c87bb00d21efa077c003089a02248d38834817b1e6c0c487cc8173230c457889b0842000c2268085011211cc4ff87050d76445c5158069017a212c2ea91af08ee02e205ec8c700d2212c44d8003089a021423f80b9a3ce1e7a059ce931bea051c1e584f2814b16248fa8494811712c4013402d811627fa00dc01b005900d601a80b2805b00b472c80a480bf18140f386ab00be459c58740b3895e07e405140a5839a41a2051c1190a71028614489fe813b1c24473407380ba01441e34043a3ee0e0460a40178c46010c0c4857a80070284049800308a627fc73b80a10126000c22b87331cfe028c01280f908a6005c138897b14e229fc53e81150f7a17fc21084991ec5005e05080930006114c73b8a14800701cc08780030126028473b8017142a27c45098a0f08f216fc2ff82be802f005c13881890f7a29c435184210d5a1bb43328d0305d211dc1759127150901ce00180730142024c001809d0006024c73b89f1022a33f40c4848a813b047c67e8115002f06244ff400392f602840498e7712da000c087896b12f2108423c86648007000c4b585bf1cee) (q (ReplayFast.packedGroup 6 0x268204dc063011b02340638733002a06ec04d845b16aa06ac720409b802a06ec00280c7013637f45ae409b8bf600540dd80c70b763fcc3a580a30e2902364ff873308b6031c0028b1313fe1da401d408b8a121cca044d2450e65021e2aa855f011101b60368098810b143c04c406f817e03ba036c50f00cb01dc3994063818e018c00a8aeb172e06ec2dd91671cda1d8c5d14063818e018c0c68a7c80c7031c4be40618b7e281a02fd17b143901765c885591719014e0f4855707d100de3f1831513ea03444eb40358e2a180c2fe80271409006e6fe80eb05f9004e2d685b10fb2184c7f3400b8a96022a002c0050016017401b8263006a053c00d852106123b3c0e281bb0652095c02f805302aa03d42f487510c5e1644009806d10fe12ec07f4035800e0012005c00b0069017e00280370bc216bc2d685db000e0174131814f00be12fc28f8061089a03d429c801b15f201bc031816d078d018e226806480c3002c002803700a6176c3bd805d04c616b4003814f04c23b3c2f0805f097e147c1c4806300c101be20382071ef62352032cf93086d01860028037000e178416282270f1a364c69a832d19321ff4674806102ca184c370834701b236ec1f8863907ad018e00580050bc2176c2d6805f097e147c1e182c50f1a03742188c7880bf00141b18005006e001c25e805d04c6053c217805f068203d202fc5db0f8e002c043405d8bc2002c162833080a7002c2f080a68017039c00280530016018a029c037000a3424250800700d606ec05c87530e261d44317874b0d4a422c18385dd025217841b28e5102da01bc1978f5304de08741a08f7b097e3894042844d01ba02840c4866f00c900de0298005000e0b4c741882b11722aec01b4053a37202c442840358bc2026a010c61b08221862002c05301721d2c01a8607000a0e2401085ff002a06ec35285bb0e2a0934774844280a700540dd800500a62a5c0638607071200842ff85e10b76123443d805f049a390407e405381ea14845f78607000a0e240468020806b076c1818123006a176c0cd8533219205ec17286550029001600280c103b600d61818123006a16c429280150caa432201ac3130f55001601a90a9018e03042f0800501c6030a01ac053018200d42be8765018e103c20985e1000a2134399801500ba389c3a7844d018500d601a81db0ae2005402e8fe90dc5017606085e1000a1ccc1978307018e259c061845b019e02f201ac41303b6014c060884d016e032c2be9033002a00d47a5805d0399014e1248052818700540dd89670146448a060c84d018203141818151018e259c0618732818b1ccc2ed80c1018e18642b58c21018714845f780bc8183176c42687330bc20c8c18390a91a120304062815501ae0da46e481b519fe030a06bc84d018a0304684830715720c8c06b40c58502031206bc73319fe176c2f08155044a030e2338129052236f46a88d671c0636540798a2b012608e40c486708183422c3b28e4e817b448c22d87b680bb017411840a3849a37f407e4065935226c40328990810f17843a2406f8bba0c5c409861a809b396402640378a4203d48914029837a021a00fc4271eb9002e05e849f0bbe09fc2dc800b1e5202fc220400b803e001c0dd81290182491420985df017a127c003800b04fe16e4213906b0052028c0d48f090c8e01bc0288aa708560ac401b40c19576025a005c27f0016036c7f19198814b029408240bf838606e201bc2c7090e379a014c02901ea396405e849f0bbe09fc2dc9245006e1882014c029003d02f600f8007017a02e43a586a503763ba40948aa5012d02f600f80b90e961a9424f800703763ba405e85df038611048d085b8817b04a472c83c510ce217407a8660814b09fc06f82ff0181007e92289ff19f202e43a98713092a27fc48780b90ea218bc094801f215234242aa84470b11007e24f80070bbe02e43a987130bc2007c4ff8cf913ae070c24a8477014a111c44584910e22110415540a581721d4c38987510c5e1d3409485bb014a0c4444b89f2801715ac24f827f0622002c61340b9827e17142e38a69017202f409f85c714cd02e609485e901ea02e42b58ff9161a14fc226813f0b8e1704003807d0352291c2488e390c8e04f446e40bd802a04a409f859b0a9206ec25b871b0b32216205cc1291de2088c09f4029800e06ec2a680278252025a00fc209004e15342dd802901721d2c34b87150a9a007c0f480070376085205cc1290a9a16ec491813e803f04a42cc8b07003e0a5a04bc0d70b32168c76a407580ea3a7a045c65301ee020a044cdab1521021e2a881e4807723e4538818912f1008653d808713fa022401d808b0042001c0dd80771c82039c509408b93fa021c01080070376022c05c80bd0d561d542f3809714e102f68b38894817304fc3a586a51dd228a201dca7b007602244fe80c7182e02e45ee854b017a14846108097224502f62a582f30d1e2d4460f8507022615a472040b9982e259c5fe8bdd015f152c853409788a2298a045d245015d02260438a788077021c01d8a78809f42ac7c8403b94f600ec04589fd0112021c0108267004e025c28081290a421ea44f4812124160b0c0c8810b009d025e593854d000e06ec74180970b32035a04bc007037615342f2874b0d2e08540f4882b2332216a045ca7b0076) (ReplayFast.packedGroup 6 0x410c0bd82e5043e0002016c0130046016402785fd01e61a4401f4013804600dc009806101b1004e02785fd01e600d402785bf01e617f430286ab00261d7438187bd01ca00ec1ea8df5005900de01180ef01d600dc0c68a3881df013c07985fd0b7e1d74044870300760f542108df50f260564067406181e6008c8cc81e92336051c18c803a806b1a4407740138f7a00d2003c03b0136013c34781130b7e004c2ff80f3048a06ec0308605000a1aac00340f38a960222054c54b01ad01a600181d900d101be6478d2b026a3432034c003085e000c2f785d70a2e01a4020832d1c72136c272803b0856391416d811f08de3da2034c0030bde02a202cc0df00b245940348281007601bc80680f3004607a40a3831902410166806803b00d20bfc0f980df00b203e401181e922ca051c07385a50241049e6b28deb08d23782086ccab08d232ba041c6170aea1bc2015c73f01061ba40dd83eb029200aa003c4a1000e457c086402f812a452a004c23f001200bc26b81391a6501862ff80608243036c05e81211ddd049607380b300860ad208fc11f1b5d048e2bc820b02b904562af80c4801f03bc04280b3001e03b2068c0dd022a0342090c5590179047e6d984691aad03d604a817281e3119420940e781ea02c423c80b28053037407180bd0bf600a206ac38f0e6503261c68732816b0e6c3994095889e1cca043c4a104a5007e1b0801e80f312b409240618b7a13fa008c0a3007600444ff405f8046028c4ff8087007500c628080050062008c0329153009d00c600285bd0a3614040328105022200c404d8601094e417483186eb0aaa0c14069403181fa146c03c80c50bf6041402f811101fa037c04d804f1dd21aac30080610c09004603180310192004407440318062008c043d1a901b900c60fd8087006203a203cc56b0bb6442203ac5bf00f2313a016c5bf0c0a1aac33a87150eda1b14802872701e200b4073827f1c7a0a3c13b82750b4e167c0dd80b50046047c058919b2332051c0f4815f05823ff406a8183012a156c2ae8074823f0dcc807883c80eb0f4c03a411d8a1a1cca02fc11100be013a053c27304e2029a06cc0d901ae0634068411b818e06240694119807e031404d82a700ed00160028a8a811b00140464061800a0182043c005010d017e002805e80bb001402e4117800a09aa03cc00500f1010e0028042805b0014016409d800a0272023c005008d044e0028a9082230014437410b800a262a082c00513cd040e002899681ff00142a340fd800a164a07cc005049503de002919e81eb00148c540f3800a26ea078c005118103be0028b4a81db00145be40eb800a302a074c00515fd039e0028baa81cb00145a040e3800a2af206ec00515e9036e0028bd881b300145cd40d7800a2faa069c0051301034600289b8819f00144e740c9800a2b82063c005150503160028a988187001456740c1800a2b5205fc00516ad02f60028bf8817300145c840b3800a3052058c005186d02be0028b76814f001459140a3800a2c5a050c0051545026e0028a30812f00144ea4089800a297a042c005158501de0028a6c80db001454e4065800a27b2031c0051335013e0028a06807f001450e4037800a270201ac0051349009e00292308047001454a401b800a2b4c2ac8ad4802b00141498b16800f16e42059213001900162dd8015004e001442d80b91576001c3a581bb0069001601385bb000a006c05c874d13a60282002c023000a00dc50f85c9004e005401f89e90bca1d2c3a886e70c5e27bc53082a10aaa3fe41e583eb130500fe1b18014806f009c011800513de005400381bb012e04a405c80df0e961d440648a42800b005400381bb004e16ec03b807d13a6001405c874d0141001600a8027000a0e9404d806d006d009e00a8097014e16ec013810d037600ec2ff8085007e2844058900113f5009e29080a7004e29ac336803a804f14842dd80f50bd2034c3a54023802a009c2e18097014e00ec23d804f0146008c3598088809f00ec23d84a109f2102c0068555225e14040274027814e009c2a6810313c5009e00a80a70b8617ec3c3907b00c900560638063142e009c5468015037616ec5009167076239b417d406380c6031c52d80970172037c3a58a8910ae2802031c0c712fa1d7c0534027802a06ec06380051402018c1d88027142d025e0638739015e029c04b801b01721d2c352857f12de02cc5198005031a2882059c0af012e006c05c874b0d4a15fc3a685bb0bf63ffc5124097812e02bc0538077000e17a40dd874b213e1a9437e803b1dd225bc1678a26812f02bc053845b08a21ccc00380770376025c058c54b14ad02be4fc89f30c02029c05789fa814f27fc00a81bb014e02e43a586a50e9a16ec14485a31ffe2962053c0c713fe29f40368a14806310841ba8eef0eda051c37e803109e5028e290912e80df3ca413f806e8143198c01d409985620f1c399408d986e1e64619408583c61ac4059401b811a1ccc287801b08c2116c4758099122d006e399808d0142006c287885b037617a43a586a5010a37f417e8ee9023615b2042c8eb13fe06244b5401b80360234399846108b623ac04289168037104c05081bb0bc21ccc00d87d30a1e448c1628c668143001c046409b941603444ec408d818e023404d80631655026e04d8b55031a))) (q (q (ReplayFast.packedGroup 5 0x7240888721021600c467090f51ae100d604480d300ee0314063806501f617ec2c3821a805b001c2ef802d00b20292016c02d0076040c58880ff00ee031c22c8816805b001c92284130076039c243835c804303a405180f513fd007e0738378802704640634009817a036c06b80e5054e02ba003c00700020024009836308aa00d401087d50906007c2508e591f223fe472983bd090a02b40c8401f800200d401087d50906044c02d80f9005a00d401080070156007a01ac007000200240098363022600d407c803d0f420d8c01a8023093a009c07b836b00b6140426c80370e4500f6000800700260d8c01a80f90af2044c02d802d805a00ea01bd177002100d60438f90804300840038009000215e42508e5300261a0c1b18455009a11040ae8123043a01e419882c5054a0cba010c00700020024009836308aa00d42508e591ca60084242811b0079008600480070002004c01a86830092087401083310bd60cba01ac00101f200ec07384871bd900b6013803680430d8c08984c71f220f2401a8579027a3d346c6801981ce00ea009c51f075e0082004c0090002001c00983630a023e4407c8579008e131a004c007002600040898019005a155407c84a10d0601240438ff900d63a0c7ea8f09035201441ef8191019a01cc0ff803d01be0b140968008805b004c0038001005a15e43418e830032021c01f8f091cd606b201fc01300021e8c00385790d060af47ea8e8309420d8c84e80511cd6093c277820f0906037c065809902620224270803c805b004c082800706c600040168a4900aa00fc089402d8002001c0168047822600047418105007f016c01d803780460f8c07384871bc631cc49c83d5017900b67418ff90076039c24381911bd90066009800706c600047c8857901f200b42638e83006e366c799822107ca00640444037806e0f940448019013e37ba01bc0cd0176032c7f18d97006a027c383801919e6083407140359ea60f22016c3631f2203e42bc87fb1d060e1c2008dee80270004003851f002600840b78e850985004e741838300250086089808b0a3e04540238ddd0212374a009c1130116147c20980471ba5001e00080c5022621ec58880050bf61524156400180ee031c04980010312018a000c0930002031c22985bf000d000600080f301ba034482c4007883600ea000c0010136022400380f3013a4324181804b1e660384027806501a6042c2df8013042e07a424491108027410c628400784ae432407e4001800e026c01180f3009e16fc00990c904c200b400081130f5616c402985248003043c06980592192098c18180670bb6020c88480210e8e) (ReplayFast.packedGroup 4 0x36006800f1b8d003600680b50192328a007cdd301aa32c2006cca11a7a04e4049400b824e002c00680b5021a322a006cdc108d2356a005ccaf016a3712004cdc51bd602d46574007800e04044ad400788fe11ec49d4005800200942094001813a0004016800b0076001408b80ea800b0034002803b000e02c4017814b012d001e0068005007600b40038009017e0bd427580ce801302540478023012a03d48d3855500110036002803b0016001c51580ed0172025407a91a70aaa0174004c3cb1f7d00160168007000a01f4081800b1622004a002c03b001600b40038023004e00340089245000a126c05385bf0046039c07f871500121db41ea808d04da0492006c02301ce03fc02f85bf0c0a1d6c00486bb0df60f54236800e801700540058007094e00341e587950aaa00442df802d0086006c00c80b3003e00ea00dc0a90206152c92280db01ea02f200ac02701ee008c0058011005a00542df80430ab2006600c8938802b16fc3ad86fb016602f401d80e70f09002e082802d0086001c00585bf1622127c00a807d00ae104c03a401593fe028c074847d0046005430480210a023bf2005c0890052031400585fb0e2a1db406380d3005601dc8d28022801701b404280c30182028407d85fb0016006a014c005022200d482a87370052)) (q (ReplayFast.packedGroup 3 0x1c0028cdb0bde0cc2002c0010076001c03480030bde119400284870012010471c83850706032c0198153023d002600080f100050016000800308ca001c03485ef119e14740028040800f00040018465000e01fc04080b7212200740a981070f2e2064859822b098e005c2b28d71023a25f2003c001000637c400385ad0baa17b401c803b086212fc3c684870392024c0378c9b008a11ec31140078002000c2328413000200ec2f9800308ca37c40038009001a44fc419809100160d2c1ef40098002001c00184310be611940d08071039e024a003c001000610c401d8df108ca032c097800d00f610340e780070011) (ReplayFast.packedGroup 0 0x7cb0002000c21780010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25291 : (runProg 6 (evenMask 217) (s25291,get4 s25291 0) p25291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h30 h40 h56 h64 h76 h84 h90 h106 h107 h110 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u42 := (R u106 Z2136 106)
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
  have u109 := (R u126 (R u110 (R u106 Z2380 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2386 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2391 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2393 106) 110) 126)
  have good : Claims4 f s25291 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1072,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1072,Z1072⟩,⟨(R u71 Z2010 71),(R (R Z5792 u107 107) u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4482 u109 109),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 Z1276 121),(R (R (R Z5174 u20 20) u84 84) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2425,(R Z6754 u28 28),Z2425,Z2425⟩,Z3498⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1582,(R (R Z5389 u90 90) u107 107),Z1582,Z1582⟩,⟨Z2666,Z7054,Z2666,Z2666⟩,Z3738⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4919 u20 20) u78 78) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1814,(R (R Z5559 u109 109) u112 112),Z1814,Z1814⟩,⟨(R Z2876 u120 120),(R Z7593 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4195,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R (R Z5102 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R Z5824 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3318⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4603 u107 107),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1372,(R Z5215 u112 112),Z1372,Z1372⟩,⟨(R u121 Z2538 121),(R Z6858 u40 40),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3550⟩,⟨⟨Z514,(R (R Z4827 u76 76) u102 102),Z514,Z514⟩,⟨Z1605,(R Z5424 u112 112),Z1605,Z1605⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7158 u40 40),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3783⟩,⟨⟨(R u1 Z823 1),(R Z4960 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1846,(R Z5624 u107 107),Z1846,Z1846⟩,⟨(R u57 Z2942 57),(R Z7741 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4024 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4315,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1149 7),(R (R Z5125 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2200,Z5864,Z2200,Z2200⟩,Z3372⟩,⟨⟨(R u71 Z326 71),(R Z4665 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1427,(R Z5280 u107 107),Z1427,Z1427⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6891 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3611⟩,⟨⟨(R u16 Z559 16),(R (R Z4872 u76 76) u107 107),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u65 Z1692 65),(R Z5462 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7274,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3835⟩,⟨⟨(R Z887 u20 20),(R (R Z5027 u78 78) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1863,(R Z5686 u109 109),Z1863,Z1863⟩,⟨Z3018,(R Z7803 u40 40),Z3018,Z3018⟩,(R Z4068 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4391 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1210,(R (R (R Z5147 u20 20) u84 84) u102 102),Z1210,Z1210⟩,⟨Z2262,(R Z6411 u28 28),Z2262,Z2262⟩,Z3425⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z4733 u20 20) u76 76) u78 78) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5338 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2646,Z6957,Z2646,Z2646⟩,Z3663⟩,⟨⟨Z705,(R Z4894 u76 76),Z705,Z705⟩,⟨(R u106 Z1746 106),Z5508,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u56 Z2833 56),(R Z7383 u40 40),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3876⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5062 u20 20) u84 84) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1921 u102 102) u109 109),(R (R Z5728 u102 102) u109 109),(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨Z3071,(R Z7835 u40 40),Z3071,Z3071⟩,(R Z4116 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4162 u20 20) u84 84) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1076,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R (R Z5798 u107 107) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3231⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4527 u102 102) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5179 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),Z6761,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,Z3505⟩,⟨⟨(R u65 Z430 65),(R Z4779 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1588,(R (R Z5396 u90 90) u109 109),Z1588,Z1588⟩,⟨(R u56 Z2672 56),Z7064,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3756⟩,⟨⟨(R u16 Z771 16),(R (R Z4929 u78 78) u109 109),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1818,(R Z5571 u112 112),Z1818,Z1818⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z7615,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4255 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5107 u20 20) u84 84) u109 109),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5837 u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3325⟩,⟨⟨(R u7 Z306 7),(R Z4617 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1376,Z5234,Z1376,Z1376⟩,⟨(R u121 Z2547 121),Z6867,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3568⟩,⟨⟨Z531,(R Z4847 u76 76),Z531,Z531⟩,⟨Z1637,(R Z5436 u112 112),Z1637,Z1637⟩,⟨Z2741,(R Z7183 u40 40),Z2741,Z2741⟩,Z3803⟩,⟨⟨(R u65 Z843 65),(R (R Z4968 u78 78) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1850,(R Z5632 u112 112),Z1850,Z1850⟩,⟨(R u57 Z2947 57),(R Z7750 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4338 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1165 71),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,Z6017,Z2212,Z2212⟩,Z3384⟩,⟨⟨(R u71 Z330 71),Z4676,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5286 u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2613,Z6895,Z2613,Z2613⟩,Z3620⟩,⟨⟨Z606,(R (R Z4877 u76 76) u109 109),Z606,Z606⟩,⟨(R u65 Z1703 65),(R Z5475 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7283 u40 40),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3858⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5032 u78 78) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1867,(R Z5692 u112 112),Z1867,Z1867⟩,⟨(R u57 Z3022 57),Z7813,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4087 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4418,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2310,Z6589,Z2310,Z2310⟩,Z3441⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1499 u125 125),(R (R Z5345 u90 90) u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2652,(R Z6997 u28 28),Z2652,Z2652⟩,Z3675⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R (R Z4904 u20 20) u78 78) u84 84),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R Z1761 u102 102),Z5531,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2851,(R Z7491 u28 28),Z2851,Z2851⟩,Z3880⟩,⟨⟨Z1023,(R (R Z5067 u20 20) u84 84),Z1023,Z1023⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5734 u102 102) u112 112),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7844 u40 40),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4172 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,(R (R (R Z5093 u20 20) u84 84) u107 107),Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R Z5810 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3254⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4540 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1341,(R (R Z5185 u20 20) u84 84),Z1341,Z1341⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z6808 u28 28),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,Z3521⟩,⟨⟨Z443,(R Z4799 u76 76),Z443,Z443⟩,⟨Z1592,(R Z5406 u90 90),Z1592,Z1592⟩,⟨(R Z2690 u20 20),(R Z7133 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3760⟩,⟨⟨(R u16 Z778 16),(R (R (R Z4941 u78 78) u90 90) u102 102),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1826,Z5586,Z1826,Z1826⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z7641,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4277 u90 90) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),(R (R Z5113 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z5846 u112 112),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,Z3339⟩,⟨⟨(R u7 Z317 7),(R Z4627 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1386,(R Z5247 u102 102),Z1386,Z1386⟩,⟨Z2560,(R Z6876 u40 40),Z2560,Z2560⟩,Z3575⟩,⟨⟨(R Z545 u107 107),(R (R Z4854 u76 76) u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5449,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2758,Z7224,Z2758,Z2758⟩,Z3823⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5003 u78 78) u102 102) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1854,(R Z5658 u102 102),Z1854,Z1854⟩,⟨(R u121 Z2957 121),(R (R Z7759 u28 28) u40 40),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4052 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4350,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1172 71),(R (R Z5134 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,(R Z6083 u40 40),Z2248,Z2248⟩,Z3390⟩,⟨⟨Z334,Z4691,Z334,Z334⟩,⟨(R Z1469 u30 30),Z5301,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2623,Z6899,Z2623,Z2623⟩,Z3641⟩,⟨⟨Z625,(R (R Z4882 u76 76) u109 109),Z625,Z625⟩,⟨Z1718,(R Z5482 u109 109),Z1718,Z1718⟩,⟨(R u62 Z2790 62),Z7288,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3862⟩,⟨⟨Z917,(R (R Z5041 u78 78) u112 112),Z917,Z917⟩,⟨Z1876,Z5701,Z1876,Z1876⟩,⟨(R u57 Z3032 57),(R Z7824 u40 40),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4095 u78 78) u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4435 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5165 u20 20) u84 84) u109 109) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2319 u46 46),(R Z6685 u40 40),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3447⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1557,(R (R Z5367 u90 90) u102 102),Z1557,Z1557⟩,⟨Z2658,(R Z7028 u40 40),Z2658,Z2658⟩,Z3719⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4908 u20 20) u78 78) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,(R Z5536 u102 102),Z1788,Z1788⟩,⟨Z2865,(R Z7559 u40 40),Z2865,Z2865⟩,Z3884⟩,⟨⟨Z1049,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1049,Z1049⟩,⟨Z1977,(R Z5741 u102 102),Z1977,Z1977⟩,⟨(R (R Z3118 u122 122) u128 128),Z7852,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩,(R (R Z4130 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4186 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1101 u30 30),(R (R Z5097 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R Z5818 u109 109) u112 112),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z268,(R (R Z4594 u107 107) u112 112),Z268,Z268⟩,⟨(R Z1363 u28 28),(R (R Z5192 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2509 57),(R Z6844 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3530⟩,⟨⟨Z457,(R Z4807 u76 76),Z457,Z457⟩,⟨Z1600,Z5419,Z1600,Z1600⟩,⟨Z2706,(R Z7153 u40 40),Z2706,Z2706⟩,Z3776⟩,⟨⟨Z811,(R (R Z4947 u78 78) u90 90),Z811,Z811⟩,⟨Z1833,(R Z5604 u102 102),Z1833,Z1833⟩,⟨(R u57 Z2938 57),(R (R Z7692 u28 28) u40 40),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4018 u76 76) u109 109)⟩⟩,⟨⟨⟨Z35,(R Z4291 u90 90),Z35,Z35⟩,⟨(R u7 Z1143 7),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2191,Z5855,Z2191,Z2191⟩,Z3353⟩,⟨⟨(R u71 Z321 71),(R Z4644 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1390,(R Z5263 u102 102),Z1390,Z1390⟩,⟨Z2586,Z6887,Z2586,Z2586⟩,Z3595⟩,⟨⟨(R u16 Z551 16),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u1 Z1672 1),(R (R Z5457 u102 102) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7255 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3828⟩,⟨⟨Z859,(R (R Z5010 u78 78) u102 102),Z859,Z859⟩,⟨Z1859,(R (R Z5673 u107 107) u112 112),Z1859,Z1859⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7764 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4062 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4366,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1184,(R (R (R (R Z5141 u20 20) u84 84) u102 102) u112 112),Z1184,Z1184⟩,⟨Z2252,(R Z6273 u40 40),Z2252,Z2252⟩,Z3415⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4716,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1484,(R Z5322 u90 90),Z1484,Z1484⟩,⟨Z2634,(R Z6922 u28 28),Z2634,Z2634⟩,Z3647⟩,⟨⟨(R u16 Z653 16),(R (R Z4887 u76 76) u112 112),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1735,(R Z5493 u112 112),Z1735,Z1735⟩,⟨(R u56 Z2827 56),(R Z7360 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3868⟩,⟨⟨Z943,(R (R Z5058 u20 20) u84 84),Z943,Z943⟩,⟨Z1894,(R (R Z5723 u102 102) u107 107),Z1894,Z1894⟩,⟨(R u121 Z3048 121),Z7830,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4103 u78 78)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4451,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 Z1248 57),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2402,(R Z6738 u28 28),Z2402,Z2402⟩,Z3470⟩,⟨⟨Z410,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),Z410,Z410⟩,⟨Z1574,(R (R (R Z5383 u90 90) u107 107) u112 112),Z1574,Z1574⟩,⟨Z2662,(R Z7043 u28 28),Z2662,Z2662⟩,Z3729⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4913 u20 20) u78 78) u84 84) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1792,(R Z5541 u102 102),Z1792,Z1792⟩,⟨(R Z2872 u120 120),(R Z7589 u28 28),(R Z2872 u120 120),(R Z2872 u120 120)⟩,(R (R Z3975 u76 76) u78 78)⟩,⟨⟨Z1056,(R (R (R (R Z5077 u20 20) u84 84) u90 90) u102 102),Z1056,Z1056⟩,⟨(R u7 Z1995 7),(R Z5752 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3123 u122 122) u128 128),(R (R Z4139 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1073,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1073,Z1073⟩,⟨(R u71 Z2012 71),(R (R Z5795 u107 107) u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4488 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5176 u20 20) u84 84) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2426,Z6757,Z2426,Z2426⟩,Z3500⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1583,(R (R (R Z5390 u90 90) u109 109) u112 112),Z1583,Z1583⟩,⟨(R u56 Z2667 56),Z7055,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3739⟩,⟨⟨(R u16 Z761 16),(R (R (R Z4920 u20 20) u78 78) u84 84),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R Z1815 u107 107),(R Z5560 u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2877,(R Z7594 u28 28),Z2877,Z2877⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4223 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5103 u20 20) u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2097 57),(R Z5828 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3319⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4614 u107 107),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1373,Z5220,Z1373,Z1373⟩,⟨(R u121 Z2541 121),(R Z6864 u40 40),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3563⟩,⟨⟨Z515,(R Z4836 u76 76),Z515,Z515⟩,⟨Z1606,Z5429,Z1606,Z1606⟩,⟨Z2719,(R Z7163 u40 40),Z2719,Z2719⟩,Z3786⟩,⟨⟨(R u1 Z825 1),(R Z4961 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1847,(R Z5626 u109 109),Z1847,Z1847⟩,⟨(R u57 Z2944 57),(R (R Z7743 u28 28) u40 40),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4334 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1158 71),(R (R Z5126 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2204,Z5868,Z2204,Z2204⟩,Z3373⟩,⟨⟨(R u71 Z327 71),(R Z4667 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5283 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2610 u122 122),Z6892,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3613⟩,⟨⟨Z561,(R (R Z4874 u76 76) u107 107),Z561,Z561⟩,⟨(R u65 Z1698 65),(R Z5463 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2777 62),Z7275,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3837⟩,⟨⟨Z897,(R (R Z5028 u78 78) u107 107),Z897,Z897⟩,⟨Z1864,(R Z5687 u112 112),Z1864,Z1864⟩,⟨(R u57 Z3019 57),(R Z7808 u40 40),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4071 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4399,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1222,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),Z1222,Z1222⟩,⟨(R Z2264 u42 42),(R Z6495 u28 28),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3427⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4735 u76 76) u78 78) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5341 u90 90) u102 102),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2647,(R Z6961 u28 28),Z2647,Z2647⟩,Z3666⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4897 u76 76),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u106 Z1752 106),Z5509,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u56 Z2834 56),(R Z7389 u40 40),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3877⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1922 u102 102) u109 109),(R (R Z5730 u102 102) u109 109),(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R Z3092 u64 64),Z7841,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4118 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4163 u20 20) u84 84) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1077,(R (R Z5089 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R (R Z5800 u107 107) u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4532 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5181 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),(R Z6774 u40 40),(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,Z3506⟩,⟨⟨(R u65 Z431 65),(R Z4783 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1589,(R (R Z5397 u90 90) u112 112),Z1589,Z1589⟩,⟨(R u56 Z2677 56),Z7067,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3757⟩,⟨⟨(R u16 Z773 16),(R (R Z4930 u78 78) u112 112),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1820,Z5576,Z1820,Z1820⟩,⟨(R (R u56 Z2900 56) u64 64),Z7627,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4262 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5108 u20 20) u84 84) u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z5838 u112 112),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,Z3326⟩,⟨⟨(R u7 Z308 7),(R Z4618 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1378,(R Z5238 u107 107),Z1378,Z1378⟩,⟨(R u121 Z2548 121),(R Z6869 u40 40),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3570⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4848 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5437,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2743,(R Z7205 u28 28),Z2743,Z2743⟩,Z3805⟩,⟨⟨(R u65 Z845 65),(R Z4973 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1851,(R Z5636 u112 112),Z1851,Z1851⟩,⟨(R u57 Z2948 57),(R Z7751 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4343 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z5131 u20 20) u84 84) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2215,Z6029,Z2215,Z2215⟩,Z3385⟩,⟨⟨(R u71 Z331 71),Z4679,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1447,(R Z5287 u109 109),Z1447,Z1447⟩,⟨Z2617,(R Z6896 u40 40),Z2617,Z2617⟩,Z3632⟩,⟨⟨Z609,(R (R Z4878 u76 76) u109 109),Z609,Z609⟩,⟨(R u65 Z1704 65),(R Z5479 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7284 u40 40),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3859⟩,⟨⟨(R Z913 u84 84),(R (R Z5035 u78 78) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,Z5693,Z1871,Z1871⟩,⟨(R u57 Z3029 57),Z7817,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4088 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4419,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5161 u20 20) u84 84) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2313,Z6641,Z2313,Z2313⟩,Z3443⟩,⟨⟨(R Z386 u80 80),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1553,(R Z5346 u90 90),Z1553,Z1553⟩,⟨Z2655,(R Z6999 u28 28),Z2655,Z2655⟩,Z3677⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4905 u20 20) u78 78) u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R (R Z5533 u102 102) u107 107),Z1765,Z1765⟩,⟨Z2862,Z7510,Z2862,Z2862⟩,Z3881⟩,⟨⟨Z1032,(R (R Z5068 u20 20) u84 84),Z1032,Z1032⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z5736 u102 102) u112 112),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z3106,(R Z7846 u40 40),Z3106,Z3106⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4176 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,(R (R (R Z5094 u20 20) u84 84) u109 109),Z1088,Z1088⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R Z5813 u107 107),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,Z3255⟩,⟨⟨Z247,(R Z4547 u102 102),Z247,Z247⟩,⟨Z1352,(R (R Z5186 u20 20) u84 84),Z1352,Z1352⟩,⟨(R u16 Z2461 16),(R Z6840 u28 28),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3524⟩,⟨⟨Z446,(R (R Z4802 u76 76) u102 102),Z446,Z446⟩,⟨Z1594,(R Z5407 u90 90),Z1594,Z1594⟩,⟨Z2694,(R Z7134 u28 28),Z2694,Z2694⟩,Z3762⟩,⟨⟨(R u16 Z779 16),(R (R (R Z4943 u78 78) u90 90) u107 107),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1827,(R Z5587 u102 102),Z1827,Z1827⟩,⟨(R u57 Z2935 57),(R Z7648 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4008 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4278 u90 90) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),(R (R Z5114 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u106 Z2177 106),(R Z5848 u112 112),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3341⟩,⟨⟨(R u71 Z318 71),(R Z4631 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1387,(R (R Z5259 u102 102) u107 107),Z1387,Z1387⟩,⟨Z2576,Z6878,Z2576,Z2576⟩,Z3579⟩,⟨⟨(R u16 Z547 16),(R (R Z4855 u76 76) u102 102),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1659,Z5453,Z1659,Z1659⟩,⟨Z2761,(R Z7250 u28 28),Z2761,Z2761⟩,Z3824⟩,⟨⟨(R u65 Z853 65),(R (R Z5006 u78 78) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1855,(R Z5661 u102 102),Z1855,Z1855⟩,⟨(R u121 Z2961 121),(R (R Z7760 u28 28) u40 40),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4055 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4354,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1174 71),(R (R Z5136 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2249,Z6089,Z2249,Z2249⟩,Z3405⟩,⟨⟨(R u7 Z335 7),Z4703,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1470 u30 30),Z5308,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2625,Z6900,Z2625,Z2625⟩,Z3642⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4883 u76 76) u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1724,(R Z5487 u109 109),Z1724,Z1724⟩,⟨(R u62 Z2792 62),Z7290,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3863⟩,⟨⟨(R Z938 u20 20),(R Z5053 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1877,Z5704,Z1877,Z1877⟩,⟨(R u57 Z3034 57),(R Z7825 u40 40),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4096 u78 78) u112 112)⟩⟩,⟨⟨⟨Z163,(R Z4437 u109 109),Z163,Z163⟩,⟨(R u57 Z1242 57),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2320 u46 46),Z6705,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3456⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1560,(R (R Z5368 u90 90) u102 102),Z1560,Z1560⟩,⟨Z2659,Z7036,Z2659,Z2659⟩,Z3722⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4909 u20 20) u78 78) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1789,(R Z5537 u102 102),Z1789,Z1789⟩,⟨Z2866,(R Z7568 u28 28),Z2866,Z2866⟩,Z3885⟩,⟨⟨Z1051,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1051,Z1051⟩,⟨(R u7 Z1990 7),(R Z5742 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3119 u122 122) u128 128),(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4187 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1102 u30 30),(R (R Z5098 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z5819 u109 109) u112 112),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z269,(R (R Z4595 u107 107) u112 112),Z269,Z269⟩,⟨(R Z1364 u28 28),(R (R Z5197 u90 90) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2512 57),(R Z6845 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3531⟩,⟨⟨(R Z462 u42 42),(R Z4820 u76 76),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1601,(R Z5420 u102 102),Z1601,Z1601⟩,⟨(R (R Z2714 u84 84) u120 120),Z7154,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3778⟩,⟨⟨(R u1 Z814 1),(R (R Z4950 u78 78) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1834,(R Z5606 u102 102),Z1834,Z1834⟩,⟨(R u57 Z2939 57),Z7732,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4019 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4294 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,Z5856,Z2194,Z2194⟩,Z3355⟩,⟨⟨(R u71 Z322 71),(R Z4647 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1391,(R Z5264 u102 102),Z1391,Z1391⟩,⟨Z2590,Z6888,Z2590,Z2590⟩,Z3596⟩,⟨⟨(R u16 Z553 16),(R (R (R Z4869 u76 76) u107 107) u112 112),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u1 Z1675 1),(R Z5458 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7256 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3829⟩,⟨⟨Z864,(R (R Z5011 u78 78) u102 102),Z864,Z864⟩,⟨Z1860,(R Z5678 u107 107),Z1860,Z1860⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7765 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4063 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4370,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 Z1191 56),(R (R (R Z5142 u20 20) u84 84) u102 102),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2259,Z6359,Z2259,Z2259⟩,Z3417⟩,⟨⟨(R u7 Z340 7),Z4719,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1485,(R Z5326 u90 90),Z1485,Z1485⟩,⟨Z2642,Z6925,Z2642,Z2642⟩,Z3649⟩,⟨⟨(R u16 Z654 16),(R (R Z4888 u76 76) u112 112),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1736 u42 42),Z5494,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u56 Z2828 56),(R Z7372 u40 40),(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3873⟩,⟨⟨Z958,(R (R Z5059 u20 20) u84 84),Z958,Z958⟩,⟨Z1897,(R (R Z5724 u102 102) u107 107),Z1897,Z1897⟩,⟨(R u121 Z3055 121),Z7831,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4107 u78 78)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4462,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u57 Z1253 57),(R (R (R Z5171 u20 20) u84 84) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2404,(R Z6743 u40 40),Z2404,Z2404⟩,Z3471⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1578,(R (R Z5384 u90 90) u107 107),Z1578,Z1578⟩,⟨Z2663,(R Z7048 u40 40),Z2663,Z2663⟩,Z3733⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z4914 u20 20) u78 78) u84 84) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1794,(R Z5554 u107 107),Z1794,Z1794⟩,⟨(R Z2873 u120 120),(R Z7590 u28 28),(R Z2873 u120 120),(R Z2873 u120 120)⟩,(R (R Z3976 u76 76) u78 78)⟩,⟨⟨Z1058,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1058,Z1058⟩,⟨(R u7 Z1996 7),(R (R (R Z5789 u107 107) u109 109) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4140 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4156 u20 20) u84 84) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1074,(R (R (R Z5084 u20 20) u84 84) u90 90),Z1074,Z1074⟩,⟨(R u71 Z2013 71),(R (R Z5796 u107 107) u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4510,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5177 u20 20) u84 84) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2427,(R Z6759 u40 40),Z2427,Z2427⟩,Z3501⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1584,(R (R Z5392 u90 90) u109 109),Z1584,Z1584⟩,⟨Z2668,(R Z7058 u28 28),Z2668,Z2668⟩,Z3741⟩,⟨⟨(R u16 Z762 16),(R (R Z4921 u78 78) u90 90),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R Z1816 u107 107),(R Z5562 u109 109),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2879 56),(R Z7595 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4231,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1125 u118 118),(R (R (R Z5104 u20 20) u84 84) u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2099 57),(R Z5831 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3321⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4615 u107 107),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1374,(R Z5224 u102 102),Z1374,Z1374⟩,⟨(R u121 Z2542 121),Z6865,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3564⟩,⟨⟨Z518,(R (R Z4840 u76 76) u107 107),Z518,Z518⟩,⟨(R u16 Z1614 16),Z5431,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2735,(R Z7165 u40 40),Z2735,Z2735⟩,Z3799⟩,⟨⟨(R u1 Z827 1),(R Z4964 u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1848,(R Z5628 u109 109),Z1848,Z1848⟩,⟨(R u57 Z2945 57),(R Z7744 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4335 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1161 71),(R (R (R Z5127 u20 20) u84 84) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,Z5871,Z2207,Z2207⟩,Z3375⟩,⟨⟨(R u71 Z328 71),(R Z4668 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5284 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6893,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3615⟩,⟨⟨(R u16 Z564 16),(R (R Z4875 u76 76) u107 107),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R u65 Z1700 65),(R (R Z5473 u107 107) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2780 62),Z7276,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3840⟩,⟨⟨Z909,(R (R Z5030 u78 78) u109 109),Z909,Z909⟩,⟨Z1865,(R Z5688 u112 112),Z1865,Z1865⟩,⟨(R u57 Z3020 57),(R Z7809 u40 40),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4079 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4403,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1229 u84 84),(R (R (R (R Z5158 u20 20) u84 84) u107 107) u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u106 Z2282 106),Z6521,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3428⟩,⟨⟨(R u71 Z366 71),(R (R Z4746 u76 76) u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5343 u90 90) u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2649,Z6980,Z2649,Z2649⟩,Z3670⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4900 u76 76),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1754,(R Z5512 u107 107),Z1754,Z1754⟩,⟨Z2836,(R Z7390 u40 40),Z2836,Z2836⟩,Z3878⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5065 u20 20) u84 84) u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1923 u109 109),(R (R Z5732 u102 102) u112 112),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7842,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4167 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1079,(R (R Z5090 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u71 Z2021 71),(R (R Z5801 u107 107) u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4535 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1312 u28 28),(R (R Z5182 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6776,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3517⟩,⟨⟨Z436,(R (R (R Z4790 u76 76) u90 90) u107 107),Z436,Z436⟩,⟨Z1590,(R (R Z5402 u90 90) u112 112),Z1590,Z1590⟩,⟨(R u56 Z2678 56),(R Z7085 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3758⟩,⟨⟨(R u16 Z774 16),(R Z4931 u78 78),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1821,Z5582,Z1821,Z1821⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z7630,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4263 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,(R (R Z5109 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z5842 u112 112),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,Z3333⟩,⟨⟨(R u7 Z315 7),(R Z4619 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1384,(R Z5239 u109 109),Z1384,Z1384⟩,⟨(R u121 Z2550 121),(R Z6874 u40 40),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3572⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4850 u76 76) u102 102) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5445 u107 107),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2744,(R Z7217 u28 28),Z2744,Z2744⟩,Z3806⟩,⟨⟨(R u65 Z847 65),(R Z4989 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1852,(R Z5637 u112 112),Z1852,Z1852⟩,⟨(R u121 Z2955 121),(R Z7753 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4049 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4344 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1169 71),(R (R Z5132 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,Z6031,Z2242,Z2242⟩,Z3386⟩,⟨⟨(R u71 Z332 71),Z4680,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1459,(R Z5291 u109 109),Z1459,Z1459⟩,⟨Z2619,Z6897,Z2619,Z2619⟩,Z3633⟩,⟨⟨Z620,(R (R Z4879 u76 76) u109 109),Z620,Z620⟩,⟨Z1706,(R Z5480 u107 107),Z1706,Z1706⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7285 u40 40),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3860⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5037 u78 78) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1873,Z5696,Z1873,Z1873⟩,⟨(R u57 Z3030 57),(R Z7818 u40 40),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4091 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4427 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2316 u46 46),Z6661,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3445⟩,⟨⟨Z387,(R (R (R Z4753 u20 20) u76 76) u84 84),Z387,Z387⟩,⟨Z1554,(R (R (R Z5364 u90 90) u102 102) u107 107),Z1554,Z1554⟩,⟨Z2656,(R Z7017 u40 40),Z2656,Z2656⟩,Z3716⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4906 u20 20) u78 78) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1773,(R (R Z5534 u102 102) u109 109),Z1773,Z1773⟩,⟨Z2863,(R Z7512 u28 28),Z2863,Z2863⟩,Z3882⟩,⟨⟨Z1044,(R (R Z5071 u20 20) u84 84),Z1044,Z1044⟩,⟨(R Z1949 u46 46),(R (R Z5737 u102 102) u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3107,(R Z7847 u40 40),Z3107,Z3107⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4182 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5095 u20 20) u84 84) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5816 u107 107),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,Z3257⟩,⟨⟨Z265,(R Z4548 u102 102),Z265,Z265⟩,⟨Z1358,(R (R Z5188 u20 20) u84 84),Z1358,Z1358⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6841 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3527⟩,⟨⟨Z452,(R (R Z4804 u76 76) u107 107),Z452,Z452⟩,⟨Z1597,(R Z5411 u90 90),Z1597,Z1597⟩,⟨Z2695,(R Z7135 u28 28),Z2695,Z2695⟩,Z3763⟩,⟨⟨(R u16 Z780 16),(R (R (R Z4945 u78 78) u90 90) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1828,Z5597,Z1828,Z1828⟩,⟨(R u57 Z2936 57),Z7683,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4279 u90 90) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),(R (R Z5115 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z5849 u112 112),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,Z3351⟩,⟨⟨(R u71 Z319 71),(R Z4641 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1388,(R (R Z5260 u102 102) u109 109),Z1388,Z1388⟩,⟨Z2581,Z6884,Z2581,Z2581⟩,Z3589⟩,⟨⟨Z548,(R (R Z4857 u76 76) u102 102),Z548,Z548⟩,⟨(R u1 Z1663 1),(R (R Z5455 u102 102) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2764,(R Z7253 u28 28),Z2764,Z2764⟩,Z3826⟩,⟨⟨(R u65 Z854 65),(R (R Z5007 u78 78) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1856,(R Z5662 u102 102),Z1856,Z1856⟩,⟨(R u121 Z2962 121),(R (R Z7762 u28 28) u40 40),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4059 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4355,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1175 71),(R (R Z5137 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2250,(R Z6149 u40 40),Z2250,Z2250⟩,Z3412⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4704,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1471 u30 30),Z5312,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2629,(R Z6912 u40 40),Z2629,Z2629⟩,Z3644⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4884 u76 76) u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1731,(R Z5488 u112 112),Z1731,Z1731⟩,⟨Z2825,(R Z7322 u28 28),Z2825,Z2825⟩,Z3864⟩,⟨⟨(R Z940 u20 20),(R Z5056 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1879,(R (R Z5719 u102 102) u107 107),Z1879,Z1879⟩,⟨(R u121 Z3045 121),Z7827,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4100 u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4439 u109 109),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1244 57),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2321,Z6713,Z2321,Z2321⟩,Z3458⟩,⟨⟨(R u1 Z401 1),(R (R (R (R Z4757 u20 20) u76 76) u84 84) u102 102),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1566,(R (R Z5371 u90 90) u102 102),Z1566,Z1566⟩,⟨Z2660,Z7037,Z2660,Z2660⟩,Z3724⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z4910 u20 20) u78 78) u84 84) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1790,(R Z5538 u102 102),Z1790,Z1790⟩,⟨Z2868,(R Z7578 u28 28),Z2868,Z2868⟩,(R Z3898 u78 78)⟩,⟨⟨Z1053,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1053,Z1053⟩,⟨(R u7 Z1992 7),(R Z5743 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3120 u122 122) u128 128),(R (R Z4135 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4188 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,(R (R Z5100 u20 20) u84 84),Z1103,Z1103⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R Z5822 u109 109) u112 112),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z270,(R Z4599 u107 107),Z270,Z270⟩,⟨(R Z1365 u28 28),(R Z5206 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2518 57),(R Z6846 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3545⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4821 u76 76),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1602,(R Z5422 u107 107),Z1602,Z1602⟩,⟨(R (R Z2715 u84 84) u120 120),Z7155,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3780⟩,⟨⟨(R u1 Z817 1),(R (R Z4955 u78 78) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1838,(R Z5619 u107 107),Z1838,Z1838⟩,⟨(R u57 Z2940 57),(R (R Z7736 u28 28) u40 40),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4020 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4295 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z5120 u20 20) u84 84) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,Z5858,Z2196,Z2196⟩,Z3357⟩,⟨⟨(R u71 Z324 71),(R Z4651 u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1392,(R Z5266 u102 102),Z1392,Z1392⟩,⟨Z2602,Z6889,Z2602,Z2602⟩,Z3609⟩,⟨⟨Z555,(R (R Z4870 u76 76) u107 107),Z555,Z555⟩,⟨(R u1 Z1678 1),(R Z5459 u102 102),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7267 u40 40),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3830⟩,⟨⟨Z882,(R (R Z5023 u78 78) u107 107),Z882,Z882⟩,⟨Z1861,(R Z5679 u107 107),Z1861,Z1861⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7792,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4064 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4380 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u56 Z1197 56),(R (R (R Z5144 u20 20) u84 84) u102 102),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2260,(R Z6363 u28 28),Z2260,Z2260⟩,Z3420⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4730,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1487,(R (R Z5329 u90 90) u102 102),Z1487,Z1487⟩,⟨Z2643,(R Z6927 u40 40),Z2643,Z2643⟩,Z3651⟩,⟨⟨(R u16 Z663 16),(R Z4889 u76 76),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u106 Z1740 106),Z5498,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u56 Z2829 56),(R Z7378 u40 40),(R u56 Z2829 56),(R u56 Z2829 56)⟩,Z3874⟩,⟨⟨Z961,(R (R Z5060 u20 20) u84 84),Z961,Z961⟩,⟨Z1909,(R (R Z5726 u102 102) u109 109),Z1909,Z1909⟩,⟨(R u121 Z3057 121),Z7832,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4467,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1254 57),(R (R (R Z5172 u20 20) u84 84) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2407,Z6744,Z2407,Z2407⟩,Z3472⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1579,(R (R Z5385 u90 90) u107 107),Z1579,Z1579⟩,⟨Z2664,Z7049,Z2664,Z2664⟩,Z3735⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4915 u20 20) u78 78) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1797,(R Z5557 u107 107),Z1797,Z1797⟩,⟨(R Z2874 u120 120),(R Z7591 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R (R (R Z3977 u20 20) u76 76) u84 84)⟩,⟨⟨Z1067,(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),Z1067,Z1067⟩,⟨(R u7 Z1997 7),(R (R Z5790 u107 107) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4142 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4158 u20 20) u84 84) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1075,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1075,Z1075⟩,⟨(R u71 Z2016 71),(R (R Z5797 u107 107) u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3211⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4523 u102 102) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),(R (R Z5178 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),Z6760,(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,Z3503⟩,⟨⟨(R u65 Z428 65),(R Z4778 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1586,(R (R Z5393 u90 90) u109 109),Z1586,Z1586⟩,⟨(R u56 Z2671 56),(R Z7063 u40 40),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3754⟩,⟨⟨(R u16 Z770 16),(R (R Z4928 u78 78) u107 107),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R Z1817 u107 107),(R Z5565 u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2885 56),(R Z7596 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4254 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5106 u20 20) u84 84) u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5834 u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3322⟩,⟨⟨(R u7 Z305 7),(R Z4616 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1375,(R Z5227 u109 109),Z1375,Z1375⟩,⟨(R u121 Z2544 121),Z6866,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3566⟩,⟨⟨Z519,(R (R Z4842 u76 76) u112 112),Z519,Z519⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5434 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2740,Z7167,Z2740,Z2740⟩,Z3801⟩,⟨⟨(R u65 Z840 65),(R Z4965 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1849,(R Z5631 u109 109),Z1849,Z1849⟩,⟨(R u57 Z2946 57),(R (R Z7749 u28 28) u40 40),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4036 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4337 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1163 71),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2210,(R Z6011 u40 40),Z2210,Z2210⟩,Z3382⟩,⟨⟨(R u71 Z329 71),(R Z4671 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5285 u109 109) u112 112),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2612 u118 118) u122 122),Z6894,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3616⟩,⟨⟨Z599,(R (R (R Z4876 u76 76) u109 109) u112 112),Z599,Z599⟩,⟨(R u65 Z1701 65),(R (R Z5474 u107 107) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2781 62),(R Z7278 u40 40),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3854⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5031 u78 78) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1866,(R Z5691 u112 112),Z1866,Z1866⟩,⟨(R u57 Z3021 57),(R Z7810 u40 40),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4080 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4408,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5159 u20 20) u84 84) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R Z6551 u28 28) u40 40),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3430⟩,⟨⟨(R u71 Z367 71),(R (R Z4749 u76 76) u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5344 u90 90) u109 109),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2651,Z6990,Z2651,Z2651⟩,Z3672⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4903 u76 76),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u106 Z1758 106),(R Z5514 u112 112),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2838,Z7393,Z2838,Z2838⟩,Z3879⟩,⟨⟨Z969,(R (R (R Z5066 u20 20) u84 84) u112 112),Z969,Z969⟩,⟨Z1931,(R (R Z5733 u102 102) u112 112),Z1931,Z1931⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7843 u40 40),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R (R Z4125 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4170 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1080,(R (R (R Z5091 u20 20) u84 84) u102 102),Z1080,Z1080⟩,⟨(R u71 Z2022 71),(R Z5806 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4539 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5183 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z6796 u28 28),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3519⟩,⟨⟨Z440,(R (R (R Z4792 u76 76) u90 90) u112 112),Z440,Z440⟩,⟨Z1591,(R Z5403 u90 90),Z1591,Z1591⟩,⟨(R u56 Z2683 56),(R Z7097 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3759⟩,⟨⟨(R u16 Z777 16),(R (R Z4939 u78 78) u90 90),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1822,Z5583,Z1822,Z1822⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z7631,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4271 u90 90) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1132 7),(R (R Z5110 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z5843 u112 112),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,Z3335⟩,⟨⟨(R u7 Z316 7),(R (R Z4623 u109 109) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1385,(R Z5240 u112 112),Z1385,Z1385⟩,⟨(R u121 Z2551 121),(R Z6875 u40 40),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3574⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4853 u76 76) u102 102),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5447 u112 112),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2757,Z7223,Z2757,Z2757⟩,Z3822⟩,⟨⟨(R u65 Z849 65),(R (R Z4991 u78 78) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1853,(R (R Z5655 u102 102) u109 109),Z1853,Z1853⟩,⟨(R u121 Z2956 121),(R (R Z7754 u28 28) u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4051 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4347,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1171 71),(R (R Z5133 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2247,(R Z6081 u40 40),Z2247,Z2247⟩,Z3388⟩,⟨⟨(R u71 Z333 71),Z4688,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1461,(R Z5296 u112 112),Z1461,Z1461⟩,⟨Z2620,Z6898,Z2620,Z2620⟩,Z3635⟩,⟨⟨Z621,(R (R Z4881 u76 76) u109 109),Z621,Z621⟩,⟨Z1712,(R (R Z5481 u109 109) u112 112),Z1712,Z1712⟩,⟨(R u62 Z2789 62),Z7287,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3861⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5040 u78 78) u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1874,Z5700,Z1874,Z1874⟩,⟨(R u57 Z3031 57),(R Z7823 u40 40),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4092 u78 78) u109 109)⟩⟩,⟨⟨⟨Z141,(R Z4434 u107 107),Z141,Z141⟩,⟨Z1235,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1235,Z1235⟩,⟨(R Z2318 u46 46),(R Z6677 u40 40),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3446⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1555,(R (R (R Z5366 u90 90) u102 102) u112 112),Z1555,Z1555⟩,⟨Z2657,(R Z7027 u40 40),Z2657,Z2657⟩,Z3718⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4907 u20 20) u78 78) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1787,(R (R Z5535 u102 102) u112 112),Z1787,Z1787⟩,⟨Z2864,Z7520,Z2864,Z2864⟩,Z3883⟩,⟨⟨Z1046,(R (R Z5072 u20 20) u84 84),Z1046,Z1046⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5739 u102 102),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z3117,(R Z7848 u40 40),Z3117,Z3117⟩,(R (R Z4129 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4184 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1100 u30 30),(R (R Z5096 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z5817 u109 109) u112 112),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z267,(R (R Z4590 u107 107) u109 109),Z267,Z267⟩,⟨Z1359,(R (R Z5189 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2507,(R (R Z6843 u28 28) u40 40),Z2507,Z2507⟩,Z3528⟩,⟨⟨Z454,(R (R Z4806 u76 76) u112 112),Z454,Z454⟩,⟨Z1598,(R Z5417 u90 90),Z1598,Z1598⟩,⟨Z2700,(R Z7147 u40 40),Z2700,Z2700⟩,Z3775⟩,⟨⟨(R u16 Z783 16),(R (R Z4946 u78 78) u90 90),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1832,(R Z5602 u102 102),Z1832,Z1832⟩,⟨(R u57 Z2937 57),Z7687,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4282 u90 90) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5116 u20 20) u84 84) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5852 u112 112),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3352⟩,⟨⟨(R u71 Z320 71),(R Z4643 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1389,(R Z5262 u102 102),Z1389,Z1389⟩,⟨Z2582,Z6885,Z2582,Z2582⟩,Z3591⟩,⟨⟨Z550,(R (R Z4858 u76 76) u102 102),Z550,Z550⟩,⟨(R u1 Z1666 1),(R (R Z5456 u102 102) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7254 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3827⟩,⟨⟨(R u65 Z856 65),(R (R Z5008 u78 78) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1857,(R (R Z5672 u107 107) u109 109),Z1857,Z1857⟩,⟨(R u121 Z2963 121),(R Z7763 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4060 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4362,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R (R (R (R Z5139 u20 20) u84 84) u102 102) u107 107),Z1182,Z1182⟩,⟨Z2251,Z6219,Z2251,Z2251⟩,Z3413⟩,⟨⟨(R u7 Z337 7),Z4707,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1472 u30 30),(R (R Z5316 u90 90) u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2632,Z6918,Z2632,Z2632⟩,Z3645⟩,⟨⟨(R Z651 u109 109),(R (R Z4885 u76 76) u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1734 u42 42),(R Z5492 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u56 Z2826 56),(R (R Z7357 u28 28) u40 40),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3866⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1893,(R (R Z5720 u102 102) u107 107),Z1893,Z1893⟩,⟨(R u121 Z3046 121),Z7828,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4102 u78 78)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4443 u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u57 Z1245 57),(R (R (R Z5168 u20 20) u84 84) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2401,(R Z6726 u40 40),Z2401,Z2401⟩,Z3469⟩,⟨⟨(R u1 Z404 1),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1569,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1569,Z1569⟩,⟨Z2661,Z7041,Z2661,Z2661⟩,Z3725⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z4912 u20 20) u78 78) u84 84) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,(R Z5540 u102 102),Z1791,Z1791⟩,⟨Z2869,(R Z7588 u28 28),Z2869,Z2869⟩,(R (R Z3974 u76 76) u78 78)⟩,⟨⟨Z1054,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1054,Z1054⟩,⟨(R u7 Z1993 7),(R Z5748 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3121 u122 122),(R (R Z4138 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4191 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,(R (R Z5101 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2083,(R Z5823 u109 109),Z2083,Z2083⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z294 u78 78),(R Z4600 u107 107),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1370,(R Z5211 u102 102),Z1370,Z1370⟩,⟨(R u121 Z2535 121),(R Z6847 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3547⟩,⟨⟨Z503,(R Z4825 u76 76),Z503,Z503⟩,⟨Z1604,(R Z5423 u109 109),Z1604,Z1604⟩,⟨(R (R Z2717 u84 84) u120 120),Z7156,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3782⟩,⟨⟨(R u1 Z819 1),(R (R Z4958 u78 78) u109 109),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1845,(R Z5620 u107 107),Z1845,Z1845⟩,⟨(R u57 Z2941 57),(R Z7737 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4023 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4310 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),(R (R Z5121 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,Z5859,Z2198,Z2198⟩,Z3359⟩,⟨⟨(R u71 Z325 71),(R Z4655 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1393,(R (R Z5278 u107 107) u112 112),Z1393,Z1393⟩,⟨(R (R Z2607 u118 118) u122 122),Z6890,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3610⟩,⟨⟨(R u16 Z557 16),(R (R Z4871 u76 76) u107 107),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u65 Z1689 65),(R Z5460 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2771 u125 125),(R Z7273 u40 40),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3833⟩,⟨⟨Z884,(R (R Z5024 u78 78) u107 107),Z884,Z884⟩,⟨Z1862,(R (R Z5680 u109 109) u112 112),Z1862,Z1862⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7798 u40 40),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4067 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4386 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1203 u20 20),(R (R (R Z5146 u20 20) u84 84) u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2261,(R Z6409 u28 28),Z2261,Z2261⟩,Z3422⟩,⟨⟨(R u71 Z361 71),Z4732,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1490,(R (R Z5331 u90 90) u107 107),Z1490,Z1490⟩,⟨Z2645,Z6928,Z2645,Z2645⟩,Z3661⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4893 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1741,Z5502,Z1741,Z1741⟩,⟨(R u56 Z2830 56),Z7380,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3875⟩,⟨⟨(R Z964 u84 84),(R (R Z5061 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5727 u102 102) u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z3059 121),(R Z7834 u40 40),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4478 u107 107),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u121 Z1274 121),(R (R (R Z5173 u20 20) u84 84) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2413,Z6745,Z2413,Z2413⟩,Z3489⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1580,(R (R Z5388 u90 90) u107 107),Z1580,Z1580⟩,⟨Z2665,Z7050,Z2665,Z2665⟩,Z3737⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4917 u20 20) u78 78) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1813 u107 107),(R Z5558 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2875 u120 120),(R (R Z7592 u28 28) u40 40),(R Z2875 u120 120),(R Z2875 u120 120)⟩,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨Z1070,(R (R (R (R Z5081 u20 20) u84 84) u90 90) u112 112),Z1070,Z1070⟩,⟨(R u71 Z2007 71),(R (R Z5791 u107 107) u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4147 u20 20) u84 84) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25291 ok25291)
