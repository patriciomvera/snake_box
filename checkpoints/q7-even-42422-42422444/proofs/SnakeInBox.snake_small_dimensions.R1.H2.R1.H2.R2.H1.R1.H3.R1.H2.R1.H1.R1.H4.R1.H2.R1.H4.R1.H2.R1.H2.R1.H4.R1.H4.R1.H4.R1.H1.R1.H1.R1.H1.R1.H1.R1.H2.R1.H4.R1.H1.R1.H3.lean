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
private def s34742 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227993) (lf 7969786163542802956324) (lf 90117)) (node (lf 11476967587) (lf 1144040758518464614) (lf 11476967587) (lf 11476967587)) (node (lf 13490495621) (lf 1035953265466703924) (lf 13490495621) (lf 13490495621)) (node (lf 109412288176133265261609002) (lf 13960151163) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 900799099506311300) (lf 3408255) (lf 999903583229689918) (lf 900799099506311300)) (node (lf 11068532857727317475340) (lf 128649974726684) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 58829979623499) (lf 8486403096093294919738) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007715) (lf 8781505937789120135176) (lf 1007715) (lf 1007715))) (node (node (lf 11879587985) (lf 1138784) (lf 1044957173300133982) (lf 11879587985)) (node (lf 1499191) (lf 128655746220096) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 1117002666804346952) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204243271870) (lf 999913475881549836) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 972878684649324680) (lf 105562445135936) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 96114251527134608588390430) (lf 94564040409132) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 107598678076773038304034852) (lf 1117019159478976598) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195179) (lf 8191246163922941165590) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597573) (lf 3514795) (lf 114361558679590) (lf 1597573)) (node (lf 94569074278532) (lf 17046683676) (lf 94569074278532) (lf 94569074278532)) (node (lf 127007486189767) (lf 864791190053584950) (lf 127007486189767) (lf 127007486189767)) (node (lf 893005) (lf 6493884492663606050824) (lf 893005) (lf 893005))) (node (node (lf 42334217805837) (lf 102258473926667) (lf 127557308973160) (lf 42334217805837)) (node (lf 3154468903) (lf 11543461932) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 102261024571450) (lf 6375989323) (lf 6375989323)) (node (lf 958517) (lf 5903624713299868942348) (lf 958517) (lf 958517))) (node (node (lf 12013723795) (lf 900814492802809900) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 15704342604) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696388194831515674) (lf 8486529204579442917448) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178761) (lf 7305631310497920057364) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 125353654517836) (lf 15944730714125) (lf 15944730714125)) (node (lf 9371810785588751548590) (lf 1116987273641672748) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 108203214782563847118798918) (lf 1117021358502264922) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522869) (lf 828752501724708890) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409392645) (lf 3260783) (lf 8191327237512327004198) (lf 1409392645)) (node (lf 1035927981061849222) (lf 864791188308672540) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745161) (lf 1053942375476985910) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438291535) (lf 8781343808202534502408) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647199) (lf 136347495137287) (lf 999913479236993086) (lf 647199)) (node (lf 1450033) (lf 15704342580) (lf 1450033) (lf 1450033)) (node (lf 114912791167120) (lf 9371846814931498893376) (lf 114912791167120) (lf 114912791167120)) (node (lf 17114783927) (lf 6051225687487578062860) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256632915856606773254) (lf 9060433972) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 15301640288) (lf 136352328261814) (lf 136352328261814)) (node (lf 17047478430) (lf 126450683035724) (lf 17047478430) (lf 17047478430)) (node (lf 3326223) (lf 1044949472692207636) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 136347495612423) (lf 6375858207) (lf 6375858207)) (node (lf 106115624272048) (lf 102261024309300) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407143297191) (lf 9150639029324633423974) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408193) (lf 8191093047033168429088) (lf 3408193) (lf 3408193)))) (node (node (node (lf 73735) (lf 3424633) (lf 7305766433879904206896) (lf 73735)) (node (lf 129205167022243) (lf 109956263641116) (lf 129205167022243) (lf 129205167022243)) (node (lf 128106595131529) (lf 1053942375477149750) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976937) (lf 8781397851398063046664) (lf 7449976937) (lf 7449976937))) (node (node (lf 1695919) (lf 12483354682) (lf 972891882009591878) (lf 1695919)) (node (lf 3557187619) (lf 109963645616186) (lf 3557187619) (lf 3557187619)) (node (lf 1777813) (lf 1053947873035239488) (lf 1777813) (lf 1777813)) (node (lf 1007723) (lf 7231862344203410636812) (lf 1007723) (lf 1007723))) (node (node (lf 14563942551) (lf 1026920779927552054) (lf 14563942551) (lf 14563942551)) (node (lf 1564735) (lf 94563100688428) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 1144042956669141068) (lf 15772459235) (lf 15772459235)) (node (lf 3391773) (lf 936845489583030294) (lf 3391773) (lf 3391773))) (node (node (lf 53330676293661) (lf 136348770959450) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 136347495530548) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738633) (lf 765696606900404250) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457353) (lf 999913477223727136) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 155655) (lf 3440987) (lf 909828290805055524) (lf 155655)) (node (lf 12013854883) (lf 11543085084) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1144050653250650164) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 999907976779907142) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 352267) (lf 3539327) (lf 114362364133444) (lf 352267)) (node (lf 95119232770189) (lf 139646433230876) (lf 95119232770189) (lf 95119232770189)) (node (lf 129206509461699) (lf 102260621803578) (lf 129206509461699) (lf 129206509461699)) (node (lf 811059) (lf 7969885227341442498568) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 15436144742) (lf 8781650096957661364312) (lf 1204243)) (node (lf 11437512784544503578662) (lf 13422477384) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1549291054346977352) (lf 1026930672914841672) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3187075) (lf 936831195797438484) (lf 3187075) (lf 3187075))) (node (node (lf 50029725442067) (lf 1116998268757737483) (lf 50029725442067) (lf 50029725442067)) (node (lf 140200686117051) (lf 1053936877918847020) (lf 140200686117051) (lf 140200686117051)) (node (lf 128108474179749) (lf 1144050653250650198) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391789) (lf 999913476552638486) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597575) (lf 3457381) (lf 1071957877524906022) (lf 1597575)) (node (lf 1026915284114751620) (lf 94564442800156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177416278150) (lf 8633941017687197483062) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315497005) (lf 936830095480487944) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017453136398098442) (lf 9328754716) (lf 1071975470918910040) (lf 81000834017453136398098442)) (node (lf 7449468967) (lf 136350985551916) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 1144016568389943354) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 6493920523659648335884) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 1026915279751708683) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 786518) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034767) (lf 9371981927318366765128) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293449) (lf 7010555462912068419604) (lf 3293449) (lf 3293449))) (node (node (lf 1279038238836817932) (lf 136347495530507) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9371806279240076607646) (lf 1144008871808598060) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 128108608643271) (lf 1053967664244621408) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522871) (lf 999900282681540634) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 7010555475006696325162) (lf 4630683653)) (node (lf 32438747504683) (lf 1026920777309929500) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502125765) (lf 100062001283126) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407411994831) (lf 6272631650169745866760) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187975) (lf 139646432673803) (lf 8781695118660283990078) (lf 1187975)) (node (lf 4362477585) (lf 105565330604086) (lf 4362477585) (lf 4362477585)) (node (lf 14027391120) (lf 1053947873035124800) (lf 14027391120) (lf 14027391120)) (node (lf 13872496543863466164312) (lf 7010456379322219577356) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 84023517546408279781031942) (lf 136348502523956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11585104751532957909034) (lf 17046683744) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690018337) (lf 125351037239372) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227925) (lf 936833394954944534) (lf 3227925) (lf 3227925))) (node (node (lf 14966595743) (lf 139646433148935) (lf 14966595743) (lf 14966595743)) (node (lf 106115221553312) (lf 105558888153140) (lf 106115221553312) (lf 106115221553312)) (node (lf 8781695141208057757862) (lf 114358337101832) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522881) (lf 7010555469509138186272) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122439) (lf 3539321) (lf 936856486444302384) (lf 1122439)) (node (lf 8633913990596238000266) (lf 1117002666804314140) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668906121) (lf 9371972910223507357750) (lf 128107668906121) (lf 128107668906121)) (node (lf 1657385143260479536) (lf 8191120055436793167880) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 2214731789) (lf 12886040640) (lf 8191327255104513048646) (lf 2214731789)) (node (lf 3959840787) (lf 12483035194) (lf 3959840787) (lf 3959840787)) (node (lf 48934106587207) (lf 1035933474257371200) (lf 48934106587207) (lf 48934106587207)) (node (lf 208915397509228) (lf 7010528436916257636364) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10805747849) (lf 1116992772475125814) (lf 10805747849) (lf 10805747849)) (node (lf 69823350956091) (lf 819749696624312364) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007363) (lf 126450683035734) (lf 15504007363) (lf 15504007363)) (node (lf 3178785) (lf 891813891356016662) (lf 3178785) (lf 3178785))) (node (node (lf 10625756967207516225552) (lf 126450683084811) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1613893) (lf 125351037157428) (lf 1613893) (lf 1613893)) (node (lf 128108608659657) (lf 792723702222815268) (lf 128108608659657) (lf 128108608659657)) (node (lf 3244363) (lf 8560262115688654241824) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3244383) (lf 1044949473765949476) (lf 286739)) (node (lf 8338730055520019054755) (lf 12885426204) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 837769592289312822) (lf 56630687948871) (lf 56630687948871)) (node (lf 130857655943338) (lf 122059750285406) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1400971) (lf 1138716) (lf 972886383511928902) (lf 1400971)) (node (lf 96768634470540) (lf 1144050653250650140) (lf 96768634470540) (lf 96768634470540)) (node (lf 1053955576127045770) (lf 1053944574500241466) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023635) (lf 972891877848842248) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 16644104312) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 126457259802696) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777865) (lf 1026930672914874440) (lf 1777865) (lf 1777865)) (node (lf 3260675) (lf 828747003763834900) (lf 3260675) (lf 3260675))) (node (node (lf 85231410240267290920763402) (lf 109960223178824) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200686117023) (lf 94564443144236) (lf 140200686117023) (lf 140200686117023)) (node (lf 125909249589412) (lf 136347495694426) (lf 125909249589412) (lf 125909249589412)) (node (lf 3178801) (lf 6051252716781923729434) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3408231) (lf 936856485773213734) (lf 1335443)) (node (lf 10846928735012479320070) (lf 102258474123292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259987013) (lf 8486403093894271664182) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960527) (lf 936831194992132104) (lf 7449960527) (lf 7449960527))) (node (node (lf 94567664820362) (lf 9328869404) (lf 936856487383826494) (lf 94567664820362)) (node (lf 12819243183) (lf 12885426228) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 9150639005135377612858) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 7305577262904345001996) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182836931262867980292) (lf 100064618266676) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925142) (lf 16643981398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701855) (lf 6443155532) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244301) (lf 999900282278887444) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 9060483158) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028256) (lf 9372062976718496792620) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777063) (lf 1117021358502264928) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522875) (lf 936859783502839834) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3506545) (lf 936857585553293354) (lf 13221568645)) (node (lf 58827831861283) (lf 864793387331960860) (lf 58827831861283) (lf 58827831861283)) (node (lf 128107132035271) (lf 1144014369366655030) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773452495) (lf 6272640657369000624136) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1302667) (lf 425991) (lf 972891881875374148) (lf 1302667)) (node (lf 864788446912544912) (lf 12214550582) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151123) (lf 1026926274868330560) (lf 5839151123) (lf 5839151123)) (node (lf 136905775456441) (lf 6272613637970259607564) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 100615985488019) (lf 100064618528822) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911276715) (lf 139653278580836) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556769312) (lf 139646433230924) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277079) (lf 936836693489877014) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 6443188235) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 1116998268757737524) (lf 5033746499) (lf 5033746499)) (node (lf 1908841) (lf 720652914045222924) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 1044936279357980704) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 3391869) (lf 972891880533196848) (lf 1122313)) (node (lf 26941055131661) (lf 128649974611996) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 7379562422871689527354) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 974965) (lf 891813890416492552) (lf 974965) (lf 974965))) (node (node (lf 3288604689) (lf 1138764) (lf 8781650087062056714310) (lf 3288604689)) (node (lf 12550824099) (lf 139650460008506) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470487) (lf 9371981922920320254016) (lf 52232641470487) (lf 52232641470487)) (node (lf 14093884496544902529086) (lf 114361558466572) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14564139157) (lf 1035930175722176523) (lf 14564139157) (lf 14564139157)) (node (lf 69823350956079) (lf 837764094731173932) (lf 69823350956079) (lf 69823350956079)) (node (lf 8634112179769926238370) (lf 125351037239382) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195173) (lf 1071957876451164182) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 139646433230859) (lf 1335331) (lf 1335331)) (node (lf 11953832472922519257092) (lf 6443188276) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108541542600) (lf 101166210785318) (lf 128108541542600) (lf 128108541542600)) (node (lf 3391821) (lf 828755800930730020) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 855785095410728998) (lf 1106053)) (node (lf 55528894275589) (lf 737308) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768226848774) (lf 9150422830154240180278) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315742821) (lf 5460866824533992112136) (lf 7315742821) (lf 7315742821))) (node (node (lf 42333143965709) (lf 3489890315) (lf 114362766786634) (lf 42333143965709)) (node (lf 3288719403) (lf 105564659515436) (lf 3288719403) (lf 3288719403)) (node (lf 12249124496039062568972) (lf 1026922976333447226) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1728691) (lf 8191327221019652587528) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 17046790270) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 704588) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033349713947) (lf 1026930672914923592) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 6051252713483388846100) (lf 3449251) (lf 3449251))) (node (node (lf 102265185853578) (lf 6040420363) (lf 102265185853578) (lf 102265185853578)) (node (lf 140200551866543) (lf 1144008871808516140) (lf 140200551866543) (lf 140200551866543)) (node (lf 61029942616103) (lf 1117018059967332442) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375413) (lf 7305631313796454940698) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3391851) (lf 8560181054193896308774) (lf 872488965)) (node (lf 127005875298467) (lf 125351036878876) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259986953) (lf 100061598548022) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735119) (lf 6272586614173472079880) (lf 8523735119) (lf 8523735119))) (node (node (lf 385041) (lf 125353654517788) (lf 8560181067388035842110) (lf 385041)) (node (lf 16040452267) (lf 737332) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 900825484362317888) (lf 14966972615) (lf 14966972615)) (node (lf 17114800375) (lf 8191020978444014092300) (lf 17114800375) (lf 17114800375))) (node (node (lf 1220741) (lf 105557411659787) (lf 1220741) (lf 1220741)) (node (lf 12953526455) (lf 15435874394) (lf 12953526455) (lf 12953526455)) (node (lf 105785658228184424395685918) (lf 136347495612492) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211535) (lf 936857584076898324) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 125351037157387) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 1144014369366392884) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526567) (lf 9150621013826612281444) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277119) (lf 6493992592248802672672) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074183301) (lf 3424627) (lf 8781695107665167712298) (lf 11074183301)) (node (lf 129204361732267) (lf 1144016568389681180) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311039013061) (lf 1116992771199811638) (lf 119311039013061) (lf 119311039013061)) (node (lf 1076488969238724782) (lf 7305658325498614562824) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433735) (lf 12214255623) (lf 8191327254005001420868) (lf 1433735)) (node (lf 105564995944592) (lf 128655075131446) (lf 105564995944592) (lf 105564995944592)) (node (lf 14564352197) (lf 1144019866924793920) (lf 14564352197) (lf 14564352197)) (node (lf 136905708208312) (lf 936836692818788364) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 12416376981) (lf 100061598367755) (lf 12416376981) (lf 12416376981)) (node (lf 104466155454618) (lf 136355146301546) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181492323) (lf 1144039658134208588) (lf 7181492323) (lf 7181492323)) (node (lf 3195163) (lf 828755799991205910) (lf 3195163) (lf 3195163))) (node (node (lf 35736342749213) (lf 128649974726667) (lf 35736342749213) (lf 35736342749213)) (node (lf 14161584323) (lf 6040420404) (lf 14161584323) (lf 14161584323)) (node (lf 7047274569) (lf 114358605488140) (lf 7047274569) (lf 7047274569)) (node (lf 3227975) (lf 936857584882204704) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188989884648439812) (lf 3506557) (lf 8781695110963702595632) (lf 1188989884648439812)) (node (lf 59926403964941) (lf 126450683002908) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033081294923) (lf 8412580091001303466042) (lf 50033081294923) (lf 50033081294923)) (node (lf 1007735) (lf 7305766411889671651336) (lf 1007735) (lf 1007735))) (node (node (lf 14026940557) (lf 1106010) (lf 8781695125257353756746) (lf 14026940557)) (node (lf 1387172460461703204) (lf 12885639232) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 103367511432038939215151126) (lf 109957605851208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310388927) (lf 936856484028383244) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14564139145) (lf 105558217064459) (lf 14564139145) (lf 14564139145)) (node (lf 69823216705591) (lf 864785692898099244) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 139646433230934) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260711) (lf 8191210135125922136086) (lf 3260711) (lf 3260711))) (node (node (lf 2886000675) (lf 1053968765970890854) (lf 2886000675) (lf 2886000675)) (node (lf 13490495683) (lf 136347495645236) (lf 13490495683) (lf 13490495683)) (node (lf 61030211084363) (lf 101166881923120) (lf 61030211084363) (lf 61030211084363)) (node (lf 3408215) (lf 7231916400593078714404) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 8191147092427720228900) (lf 155653)) (node (lf 12013838499) (lf 1117021359777448042) (lf 12013838499) (lf 12013838499)) (node (lf 125907571875973) (lf 1117018059967332404) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288167125515646877738) (lf 118759604838488) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1138699) (lf 3441023) (lf 1044939579503476798) (lf 1138699)) (node (lf 11068532859376786243596) (lf 139646433181724) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 99739700883462732043010058) (lf 9150485882748046737466) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007699) (lf 936856483759947784) (lf 1007699) (lf 1007699))) (node (node (lf 14027071633) (lf 15301927012) (lf 1071978771064406110) (lf 14027071633)) (node (lf 34638307680295) (lf 136352327729216) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769431) (lf 1144024264971223112) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204243140798) (lf 1071971069919608844) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 972878685320429704) (lf 105559559241739) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 96114251522628260181950494) (lf 94564443062316) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 128108474425541) (lf 1144040757645852758) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244331) (lf 8781541974282720559126) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138823) (lf 3375461) (lf 972878685722574886) (lf 1138823)) (node (lf 125355869642914) (lf 94561490010140) (lf 125355869642914) (lf 125355869642914)) (node (lf 927851487757353094) (lf 864791190456238134) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 892973) (lf 7010393326728413020168) (lf 892973) (lf 892973))) (node (node (lf 80999653353768227677749252) (lf 105557411463179) (lf 130855843856494) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 11543511084) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 1026922976333479994) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 6051198665889813790732) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 94567328743468) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 16643981388) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825607806998102042) (lf 9150611991234194735176) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 936836693355659284) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 126450682920971) (lf 18143888187405) (lf 18143888187405)) (node (lf 9371810785588751548574) (lf 1144008871808548908) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 108203214782563847118798886) (lf 1144042956669141082) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359031) (lf 7231862351899992031258) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 8560262118987189125158) (lf 2483134469)) (node (lf 1035927981531652230) (lf 100060658843676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12101532535098123534404) (lf 1116992771199696950) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 69826438291503) (lf 7305631303900850290696) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 647215) (lf 136348502523932) (lf 8191327250706466537534) (lf 647215)) (node (lf 35737416622125) (lf 16643981364) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912791167120) (lf 105558888251456) (lf 114912791167120) (lf 114912791167120)) (node (lf 16577781943) (lf 6272586616372495335436) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777031044682629126) (lf 6040223755) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1531963) (lf 15435874400) (lf 1531963) (lf 1531963)) (node (lf 139652943691934) (lf 128649974726732) (lf 139652943691934) (lf 139652943691934)) (node (lf 3424531) (lf 1071971070456479764) (lf 3424531) (lf 3424531))) (node (node (lf 10805829787) (lf 136348502523990) (lf 10805829787) (lf 10805829787)) (node (lf 106115624272032) (lf 1116994970222805044) (lf 106115624272032) (lf 106115624272032)) (node (lf 135805189808295) (lf 9371999958209550696550) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440961) (lf 828753601639006240) (lf 3440961) (lf 3440961)))) (node (node (node (lf 188423) (lf 3449251) (lf 936853187909369904) (lf 188423)) (node (lf 6862972516324592599178) (lf 109956934729756) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128107668971721) (lf 1116992771199860790) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944113) (lf 6494019600652427411464) (lf 7449944113) (lf 7449944113))) (node (node (lf 7600842271574581133446) (lf 12482723851) (lf 999913479773864006) (lf 7600842271574581133446)) (node (lf 3557187603) (lf 12482871354) (lf 3557187603) (lf 3557187603)) (node (lf 14564237461) (lf 1116998268757950528) (lf 14564237461) (lf 14564237461)) (node (lf 1007707) (lf 8560027917512914272268) (lf 1007707) (lf 1007707))) (node (node (lf 12416376969) (lf 1035927979182309430) (lf 12416376969) (lf 12416376969)) (node (lf 35738356244535) (lf 94564040212524) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 1144050653250650188) (lf 15369789635) (lf 15369789635)) (node (lf 3440925) (lf 8191147084731138834454) (lf 3440925) (lf 3440925))) (node (node (lf 53330676293649) (lf 139646433181707) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161633475) (lf 139646433067060) (lf 14161633475) (lf 14161633475)) (node (lf 8121032777) (lf 114359545012250) (lf 8121032777) (lf 8121032777)) (node (lf 3490121) (lf 1044949473497514016) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 155659) (lf 3473755) (lf 114361558663204) (lf 155659)) (node (lf 15235080355) (lf 426012) (lf 15235080355) (lf 15235080355)) (node (lf 47834058006599) (lf 7379535399074901999670) (lf 47834058006599) (lf 47834058006599)) (node (lf 129207851638955) (lf 999910175803162698) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 614411) (lf 9328361479) (lf 972885284000301124) (lf 614411)) (node (lf 97318390243469) (lf 1144039658134208540) (lf 97318390243469) (lf 97318390243469)) (node (lf 113263322349706) (lf 102261024456762) (lf 113263322349706) (lf 113263322349706)) (node (lf 679987) (lf 8191246156226359771144) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 15436177510) (lf 8781695136252470034526) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 13422510152) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549304248486510664) (lf 1053952271081717832) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3195139) (lf 8191029990041315360788) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 1116998270033264704) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372703) (lf 1116987273641558060) (lf 106115691372703) (lf 106115691372703)) (node (lf 127558718603460) (lf 125351037239386) (lf 127558718603460) (lf 127558718603460)) (node (lf 3440941) (lf 1071971070590697494) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1204363) (lf 3506533) (lf 7305766428382346068006) (lf 1204363)) (node (lf 125355869642884) (lf 1026915279751708700) (lf 125355869642884) (lf 125355869642884)) (node (lf 1035941177349128326) (lf 900819986804178998) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 6124994647185017716744) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743109) (lf 5771591691) (lf 1044957171689521246) (lf 95117487743109)) (node (lf 7449600047) (lf 139649520484396) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 1144016568389992506) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 828743704692031500) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 1026915282369413164) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 15301640278) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701915) (lf 9371999941716876279880) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326217) (lf 7305703368091958116372) (lf 3326217) (lf 3326217))) (node (node (lf 1279039888305586188) (lf 136348770959436) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581121) (lf 9150611975841031946284) (lf 1581121) (lf 1581121)) (node (lf 128108608643239) (lf 1144039658134208608) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359035) (lf 1044936278955327514) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 909828291207708714) (lf 9463472261)) (node (lf 32438613270563) (lf 1053942375476805660) (lf 32438613270563) (lf 32438613270563)) (node (lf 128106595147973) (lf 1026920777310191670) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407411994799) (lf 6493992579054663139336) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302673) (lf 139647305891868) (lf 936857587298123844) (lf 1302673)) (node (lf 11215908654132681342992) (lf 109963377180726) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 1116998268757835840) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583272) (lf 7305604284502109274124) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10671546515) (lf 136348770959412) (lf 10671546515) (lf 10671546515)) (node (lf 11585104751532957909018) (lf 126459138850916) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 193520556818520) (lf 126450683084876) (lf 193520556818520) (lf 193520556818520)) (node (lf 3162391) (lf 6051252714582900473878) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 139647037456470) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 105559156588596) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 999873891919446024) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3547567) (lf 7305703374689027883040) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3187075) (lf 936857585955946544) (lf 1237127)) (node (lf 8633913991695749628042) (lf 5771984924) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8560262142083443769540) (lf 9150620988537844842550) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 202317522370608) (lf 7010555456314998652936) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 3288473613) (lf 13422878792) (lf 8560262136579375169606) (lf 3288473613)) (node (lf 12550856883) (lf 125356808634426) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 1116998268757999680) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089087) (lf 7453250294686092181516) (lf 2089087) (lf 2089087))) (node (node (lf 12416458901) (lf 900822189384204346) (lf 12416458901) (lf 12416458901)) (node (lf 35738356211759) (lf 8633895976193365557292) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007331) (lf 128649974726742) (lf 15504007331) (lf 15504007331)) (node (lf 3211553) (lf 114361558548502) (lf 3211553) (lf 3211553))) (node (node (lf 12953329823) (lf 136347495694343) (lf 12953329823) (lf 12953329823)) (node (lf 55530505150531) (lf 126450683002932) (lf 55530505150531) (lf 55530505150531)) (node (lf 136904835915977) (lf 792723702625468452) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260747) (lf 8781623044573571514400) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548883) (lf 3277151) (lf 8560289139485441769508) (lf 548883)) (node (lf 1351717) (lf 13422362652) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 837769592691966006) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129207784521898) (lf 127557308473448) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1663115) (lf 94560953008139) (lf 999907981276201030) (lf 1663115)) (node (lf 95119165653132) (lf 11543150636) (lf 95119165653132) (lf 95119165653132)) (node (lf 42336231399437) (lf 1116994970222952506) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 999913475613114376) (lf 2023603) (lf 2023603))) (node (node (lf 3422740499) (lf 16644137080) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091751) (lf 128656283091016) (lf 105015777091751) (lf 105015777091751)) (node (lf 2040025) (lf 1053952271081750600) (lf 2040025) (lf 2040025)) (node (lf 3293443) (lf 7010456383720266088468) (lf 3293443) (lf 3293443))) (node (node (lf 85232590831888008332066826) (lf 109960491647048) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309487) (lf 1026915279752052780) (lf 105015911309487) (lf 105015911309487)) (node (lf 127558718357668) (lf 139646433230938) (lf 127558718357668) (lf 127558718357668)) (node (lf 3244337) (lf 6272613645666841002010) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3457383) (lf 936857585284857894) (lf 1597587)) (node (lf 10847144907794593103878) (lf 105557411659804) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 9150485880549023481910) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960495) (lf 8191029983444245594120) (lf 7449960495) (lf 7449960495))) (node (node (lf 94567463469188) (lf 9060483100) (lf 936857586895470654) (lf 94567463469188)) (node (lf 16040468655) (lf 13422362676) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 9371999934020294885434) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 7453151215494289850380) (lf 7986798679) (lf 7986798679))) (node (node (lf 1243008891726479364) (lf 100059182432267) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076626847213796245654) (lf 17046683734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909938767) (lf 125351037157452) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260685) (lf 1044936278552674324) (lf 3260685) (lf 3260685))) (node (node (lf 4228128799) (lf 6443155467) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 100060658843700) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805324288199) (lf 1144042956669141088) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162431) (lf 999913476821073946) (lf 3162431) (lf 3162431)))) (node (node (node (lf 10000375941) (lf 3539313) (lf 972891880130543658) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 102259682131996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614601) (lf 100062001315894) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773452463) (lf 828753600028393480) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1433739) (lf 1105972) (lf 999913479639646276) (lf 1433739)) (node (lf 105564995961004) (lf 12214599734) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728707) (lf 1035933474257289280) (lf 1728707) (lf 1728707)) (node (lf 136904835801273) (lf 828750301761896460) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 819742003734659206) (lf 100061329932299) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911211163) (lf 128658296356966) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 1035953265466703948) (lf 1859683) (lf 1859683)) (node (lf 3293463) (lf 8191075027137100775446) (lf 3293463) (lf 3293463))) (node (node (lf 14966579351) (lf 9328918618) (lf 14966579351) (lf 14966579351)) (node (lf 6644359235) (lf 1144019866924613684) (lf 6644359235) (lf 6644359235)) (node (lf 7047274597) (lf 720652914447876108) (lf 7047274597) (lf 7047274597)) (node (lf 3342661) (lf 7305766425083811184672) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188959098322862084) (lf 3416479) (lf 999913478297468976) (lf 1188959098322862084)) (node (lf 59926672416811) (lf 136347495530524) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 864793388137316410) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 958563) (lf 114361558433800) (lf 958563) (lf 958563))) (node (node (lf 9731940489) (lf 1106006) (lf 8781695123058330501190) (lf 9731940489)) (node (lf 12550824083) (lf 109964048269376) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 9372062987713613070400) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093884496544902398014) (lf 999900281742016524) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416458889) (lf 1053944576715079738) (lf 12416458889) (lf 12416458889)) (node (lf 69823350956063) (lf 9371783753541599313964) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876069) (lf 126450683084886) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 7305766419586253045782) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 139647305891936) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 125351037190196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355080093896) (lf 101166210834470) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457357) (lf 7010528450110397169700) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 882806693175001126) (lf 1138821)) (node (lf 10773348923200854310916) (lf 786460) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768159698950) (lf 7379562420672666271798) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742797) (lf 6051162634893771505672) (lf 7315742797) (lf 7315742797))) (node (node (lf 42334217707533) (lf 9328558108) (lf 999910180299456586) (lf 42334217707533)) (node (lf 3288719399) (lf 109962706092076) (lf 3288719399) (lf 3288719399)) (node (lf 1495254455082844172) (lf 1035930175722405946) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 135255098540210) (lf 8781650052977196253192) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12013707411) (lf 94561490010123) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 737356) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696389844703002698) (lf 1035937872303882312) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3482023) (lf 6272613642368306118676) (lf 3482023) (lf 3482023))) (node (node (lf 837756402512576650) (lf 9328869452) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200551866527) (lf 94564443177004) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731273252903) (lf 1144039658134208602) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391797) (lf 936836693758312474) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3441003) (lf 999913477626380326) (lf 1409359877)) (node (lf 127005875364007) (lf 126450682724380) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745221) (lf 100062001201206) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523735087) (lf 7010456377123196321800) (lf 8523735087) (lf 8523735087))) (node (node (lf 647185) (lf 126450682527755) (lf 8781541996272953114686) (lf 647185)) (node (lf 12819226791) (lf 786484) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 900825485033406528) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 8559955859918876213260) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 5100699659) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 15704342618) (lf 136902151184567) (lf 136902151184567)) (node (lf 105785658223678075989245982) (lf 139646433149004) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244303) (lf 8191246162823429537812) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 125353654517846) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389089) (lf 102259682132020) (lf 106115691389089) (lf 106115691389089)) (node (lf 127008828350631) (lf 9371981942711529554020) (lf 127008828350631) (lf 127008828350631)) (node (lf 3309887) (lf 7305649331493499338784) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 114361558761520) (lf 13221666949)) (node (lf 102815948431523) (lf 1026926274868150300) (lf 102815948431523) (lf 102815948431523)) (node (lf 128107132035269) (lf 1144014369366687798) (lf 128107132035269) (lf 128107132035269)) (node (lf 1144045712696787118) (lf 7453232278088559411208) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1695879) (lf 12214919222) (lf 8560262135479863541828) (lf 1695879)) (node (lf 1466419) (lf 136351656640566) (lf 1466419) (lf 1466419)) (node (lf 1728709) (lf 105559559454784) (lf 1728709) (lf 1728709)) (node (lf 1121531562716496056) (lf 6493992581253686394892) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14563860629) (lf 100064886997046) (lf 14563860629) (lf 14563860629)) (node (lf 104466155389082) (lf 139653681234026) (lf 104466155389082) (lf 104466155389082)) (node (lf 7181459523) (lf 1053968763756265548) (lf 7181459523) (lf 7181459523)) (node (lf 3244315) (lf 936842191048097814) (lf 3244315) (lf 3244315))) (node (node (lf 53328528793629) (lf 128652189450330) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235326147) (lf 6443073588) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 114358605537292) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260743) (lf 8781541979780278698016) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1188989885118226438) (lf 3539325) (lf 891817192172601406) (lf 1188989885118226438)) (node (lf 26941055082509) (lf 136347495612444) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829174317131) (lf 8486367067296275890234) (lf 58829174317131) (lf 58829174317131)) (node (lf 974947) (lf 7453340364479616499720) (lf 974947) (lf 974947))) (node (node (lf 10805715081) (lf 1138778) (lf 999917878491463768) (lf 10805715081)) (node (lf 1387172460461703188) (lf 12885688384) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 103367511405016791359471638) (lf 1026930672914759752) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204310257855) (lf 936857583540027404) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 828750302433935496) (lf 105558888153099) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 69823216705567) (lf 900814488574951468) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304280644) (lf 1035953265466703958) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309863) (lf 936856484699471894) (lf 3309863) (lf 3309863))) (node (node (lf 3422871587) (lf 1117019159478976523) (lf 3422871587) (lf 3422871587)) (node (lf 125907571876035) (lf 139646433181748) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076801099) (lf 114361021407280) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424599) (lf 7305703376888051138596) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 8560081973902582349860) (lf 286725)) (node (lf 15235063971) (lf 1144050653854679160) (lf 15235063971) (lf 15235063971)) (node (lf 15369543813) (lf 1144039658134208564) (lf 15369543813) (lf 15369543813)) (node (lf 131407411962059) (lf 127555697860712) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 106507) (lf 3473791) (lf 1071961177267748926) (lf 106507)) (node (lf 97318390292645) (lf 125351037239324) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291179273090748661770) (lf 9371846811632964010042) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007667) (lf 7453376393276635529224) (lf 1007667) (lf 1007667))) (node (node (lf 14027202705) (lf 15301640203) (lf 1071984268622545000) (lf 14027202705)) (node (lf 34638307581975) (lf 139650862661696) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 109957203279944) (lf 66526426882121) (lf 66526426882121)) (node (lf 140203706269886) (lf 8560262104693537964044) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 972878685320413320) (lf 1035933474257109003) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691405495) (lf 1026915279751970860) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108474425509) (lf 1117021358502264918) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309867) (lf 936859783234404374) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204359) (lf 3391845) (lf 999900283486847014) (lf 1204359)) (node (lf 1026915284114751620) (lf 94563771711516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486430125394151096454) (lf 8412580088802280210486) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693645) (lf 7305541231908302716936) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000833945388945089052676) (lf 109960491499548) (lf 999917876880851032) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 125355869110316) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 1053944574500356154) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 6124985642184786214924) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 94564040146955) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 17046683724) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 9371972920119112007752) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 6493992585651732906004) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305635348) (lf 128649974611979) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9371810785588751483038) (lf 1053936877919010860) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 108203214755541699262988326) (lf 1144050653250650202) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408183) (lf 828753601236353050) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 8560289140584953397286) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 100061329932316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532535098123534344) (lf 1144014369366573110) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 110621361574202983892762670) (lf 936836692550352904) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 81605370723245044590002182) (lf 136347495137291) (lf 8560262132181328658494) (lf 81605370723245044590002182)) (node (lf 4362477615) (lf 17046683700) (lf 4362477615) (lf 4362477615)) (node (lf 14027440272) (lf 1026926274868248640) (lf 14027440272) (lf 14027440272)) (node (lf 1144050661371723958) (lf 6493947545257412608012) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10256777044238822162438) (lf 125351036878859) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638576115739) (lf 15704342624) (lf 34638576115739) (lf 34638576115739)) (node (lf 139652943691934) (lf 136347495645260) (lf 139652943691934) (lf 139652943691934)) (node (lf 3178773) (lf 8191327227616722354196) (lf 3178773) (lf 3178773))) (node (node (lf 10805829783) (lf 136347495612427) (lf 10805829783) (lf 10805829783)) (node (lf 106115624206496) (lf 1144016568389681204) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076870068535266394310) (lf 9372063008604333998182) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473729) (lf 7305658338692754096160) (lf 3473729) (lf 3473729)))) (node (node (node (lf 319495) (lf 3473785) (lf 7969849220534656024624) (lf 319495)) (node (lf 8633859947400709554314) (lf 109957605818396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013001) (lf 1144014369366736950) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315726385) (lf 7010528434717234380808) (lf 7315726385) (lf 7315726385))) (node (node (lf 1187857) (lf 12483387450) (lf 1044949476047650886) (lf 1187857)) (node (lf 3959873587) (lf 12482953274) (lf 3959873587) (lf 3959873587)) (node (lf 1613973) (lf 1144019866924826688) (lf 1613973) (lf 1613973)) (node (lf 1007675) (lf 828753600296828940) (lf 1007675) (lf 1007675))) (node (node (lf 14563860617) (lf 1053942375476805643) (lf 14563860617) (lf 14563860617)) (node (lf 35738356244527) (lf 1116987273641361452) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789603) (lf 6443188310) (lf 15369789603) (lf 15369789603)) (node (lf 3490077) (lf 8781442895090918227990) (lf 3490077) (lf 3490077))) (node (node (lf 10625612834976808796176) (lf 139647305891930) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 6040502324) (lf 15235375299) (lf 15235375299)) (node (lf 13282196222757368004680) (lf 999883787524096026) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162443) (lf 1071971071261786144) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286731) (lf 3490139) (lf 1044936279626416164) (lf 286731)) (node (lf 12013887651) (lf 12214255644) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 837769591349788726) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857656139978) (lf 118761215402072) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1155211) (lf 1105931) (lf 1044942878038360132) (lf 1155211)) (node (lf 96768634470564) (lf 1144040757645852700) (lf 96768634470564) (lf 96768634470564)) (node (lf 128656686538890) (lf 1026922976333365306) (lf 128656686538890) (lf 128656686538890)) (node (lf 111830139851395718072385586) (lf 8781541966586139164680) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 15704580202) (lf 1812111379) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 13422559304) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691900407449987498056) (lf 1144024264971305032) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3227907) (lf 6051225691885624573972) (lf 3227907) (lf 3227907))) (node (node (lf 50031738740763) (lf 1144019866924613643) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200686117047) (lf 1144008871808434220) (lf 140200686117047) (lf 140200686117047)) (node (lf 127558718603428) (lf 126450683084890) (lf 127558718603428) (lf 127558718603428)) (node (lf 3457325) (lf 8191327228716233981974) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3539301) (lf 8560145025396877279270) (lf 1335435)) (node (lf 1368103) (lf 1116987273641295900) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 900819987475267638) (lf 1646665) (lf 1646665)) (node (lf 7449960551) (lf 7010438362724686807048) (lf 7449960551) (lf 7449960551))) (node (node (lf 774698310208405636) (lf 9328836636) (lf 1071978769453793374) (lf 774698310208405636)) (node (lf 11879702699) (lf 12214255668) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 9371972912422530613306) (lf 14027448519) (lf 14027448519)) (node (lf 8523800679) (lf 7010429357724455305228) (lf 8523800679) (lf 8523800679))) (node (node (lf 29139004465171) (lf 1053936880133685292) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 15435874390) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701911) (lf 9372062992111659581512) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178765) (lf 114361558532116) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 9060434006) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 8634112148975479734316) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726957799) (lf 1053968763756265568) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391803) (lf 936857584479551514) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 999900283755282474) (lf 10000343173)) (node (lf 58827831877675) (lf 1116992771199516700) (lf 58827831877675) (lf 58827831877675)) (node (lf 110514274869385) (lf 1053942375477067830) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773485263) (lf 7010501413119470108680) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1433745) (lf 11543085067) (lf 8560181070686570725444) (lf 1433745)) (node (lf 106114751783085) (lf 12214435894) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 105559156768832) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264583256) (lf 936833394283855884) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12282159251) (lf 837769590141796363) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957843482) (lf 128658162139236) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585320401457315872) (lf 128649974775884) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211543) (lf 828750302432985110) (lf 3211543) (lf 3211543))) (node (node (lf 12819095707) (lf 139646433148939) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 105559559241780) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266164902) (lf 666609718516678668) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178821) (lf 891813892027105312) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 3219847) (lf 7969885249331675054128) (lf 1368199)) (node (lf 1417261) (lf 125351037075484) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 9371981917422762115126) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 202317522337840) (lf 936845488643506184) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 2214731785) (lf 13422911560) (lf 8781623065464292442182) (lf 2214731785)) (node (lf 12282388643) (lf 126456320278586) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 1144019866924875840) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826438225983) (lf 7010555458514021908492) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416360585) (lf 102263910137914) (lf 12416360585) (lf 12416360585)) (node (lf 35738356211743) (lf 9150404810258172526636) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772442819) (lf 136347495645270) (lf 15772442819) (lf 15772442819)) (node (lf 3244321) (lf 999900282413105174) (lf 3244321) (lf 3244321))) (node (node (lf 12953329809) (lf 136347495694347) (lf 12953329809) (lf 12953329809)) (node (lf 55530505183301) (lf 136347495612468) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835899593) (lf 101166076616740) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342667) (lf 828753601907441700) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 828755801064947750) (lf 548899)) (node (lf 55528894275619) (lf 622620) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 8412553067204515938358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071985919098699946) (lf 130855843307630) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1155085) (lf 94567328481308) (lf 1044943977549987910) (lf 1155085)) (node (lf 96768634421388) (lf 100067101294636) (lf 96768634421388) (lf 96768634421388)) (node (lf 1495254455082893380) (lf 1144016568389828666) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1859795) (lf 1044949471886901256) (lf 1859795) (lf 1859795))) (node (node (lf 82814444134824463330082835) (lf 17046757502) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015777091735) (lf 136352864600136) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885001) (lf 1117002666804461640) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 7305604288900155785236) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 1053952273296474184) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309471) (lf 1035922479141011500) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892455) (lf 1035953265466703962) (lf 1892455) (lf 1892455)) (node (lf 3260721) (lf 828750302701420570) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597603) (lf 3309929) (lf 7969885243834116915238) (lf 1597603)) (node (lf 10847144912193109417990) (lf 5100699676) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745223) (lf 9371846809433940754486) (lf 57730333745223) (lf 57730333745223)) (node (lf 8523735143) (lf 6051225685288554807304) (lf 8523735143) (lf 8523735143))) (node (node (lf 139275) (lf 6442680331) (lf 7969885257028256448574) (lf 139275)) (node (lf 11745452199) (lf 622644) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 9372062984415078187066) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 936830095748923404) (lf 7986798647) (lf 7986798647))) (node (node (lf 1243022085866012676) (lf 102263641554996) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9076653869361651826838) (lf 786522) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451415) (lf 126450683002956) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293453) (lf 936853186030321684) (lf 3293453) (lf 3293453))) (node (node (lf 6375612447) (lf 9328918614) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047604256) (lf 100061329932340) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108608413863) (lf 1144050653250650208) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211583) (lf 8191327230915257237530) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074117765) (lf 3359091) (lf 8560262121186212380714) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 1026922976333217820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125705) (lf 1026920777310224438) (lf 119310502125705) (lf 119310502125705)) (node (lf 1144045712696983758) (lf 7010510420318724866056) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1695883) (lf 425995) (lf 1044949475913433156) (lf 1695883)) (node (lf 97318457409680) (lf 125356540198966) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728659) (lf 1053947873035206720) (lf 1728659) (lf 1728659)) (node (lf 136905708339416) (lf 7010483400919983849484) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10805764245) (lf 100064886964278) (lf 10805764245) (lf 10805764245)) (node (lf 102816351084699) (lf 136354877866086) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913040483) (lf 1053967664244621388) (lf 6913040483) (lf 6913040483)) (node (lf 3326231) (lf 8560009908611962896406) (lf 3326231) (lf 3326231))) (node (node (lf 14966841503) (lf 125351037190155) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 1026930672914726964) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 792710508083281932) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162439) (lf 936853186835628064) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205138888510980100) (lf 3441021) (lf 8191327243009885143088) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 139646433067036) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443753096) (lf 864793388808405050) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 958547) (lf 972878683709308936) (lf 958547) (lf 958547))) (node (node (lf 10805715085) (lf 704523) (lf 999913480042299466) (lf 10805715085)) (node (lf 837769598262853778) (lf 12885524544) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232641372183) (lf 109956934762568) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544365527102) (lf 1044936278015803404) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14563942537) (lf 1116994971498381370) (lf 14563942537) (lf 14563942537)) (node (lf 34638576148527) (lf 864785692227010604) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731139264549) (lf 128649974775894) (lf 57731139264549) (lf 57731139264549)) (node (lf 3211559) (lf 936853186164539414) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 1117018061242564708) (lf 2885984291) (lf 2885984291)) (node (lf 11953940559313576148996) (lf 126450683035700) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136355080077512) (lf 114360350367782) (lf 136355080077512) (lf 136355080077512)) (node (lf 3490125) (lf 828759099465662500) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 891813892429758502) (lf 1204357)) (node (lf 125905692565667) (lf 15301640220) (lf 125905692565667) (lf 125905692565667)) (node (lf 113812943986883) (lf 864791189114060854) (lf 113812943986883) (lf 113812943986883)) (node (lf 7315742765) (lf 6124949611188743929864) (lf 7315742765) (lf 7315742765))) (node (node (lf 42333143932933) (lf 100059182235659) (lf 118761215950936) (lf 42333143932933)) (node (lf 4228259887) (lf 11543347244) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 1116994970223034426) (lf 1695823) (lf 1695823)) (node (lf 991349) (lf 5534689831825006821388) (lf 991349) (lf 991349))) (node (node (lf 14161191059) (lf 819749693805658123) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 786508) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696389844703002650) (lf 1053952271081799752) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3547567) (lf 828750302298767380) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 6443073547) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551833759) (lf 1026915279752085548) (lf 140200551833759) (lf 140200551833759)) (node (lf 65428391780423) (lf 1053968763756265562) (lf 65428391780423) (lf 65428391780423)) (node (lf 3424565) (lf 6272631660065350516762) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3457387) (lf 1044949473900167206) (lf 2483101701)) (node (lf 819750800901554310) (lf 136347495333916) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166948361) (lf 1026920777310109750) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324327) (lf 7305604282303086018568) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253963) (lf 128649974218763) (lf 936859785918758974) (lf 253963)) (node (lf 16040452263) (lf 15301640244) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 8412616123096857378880) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 8781316788803793485836) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832446984211) (lf 5771788295) (lf 47832446984211) (lf 47832446984211)) (node (lf 16711622839) (lf 16643981402) (lf 16711622839) (lf 16711622839)) (node (lf 17047478478) (lf 6443188300) (lf 17047478478) (lf 17047478478)) (node (lf 3260687) (lf 8781541973183208931348) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 126450683002891) (lf 4228112407) (lf 4228112407)) (node (lf 106115691323553) (lf 102260353220660) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941383) (lf 9150639028225121796196) (lf 135805726941383) (lf 135805726941383)) (node (lf 3350935) (lf 7453223284083444187168) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 1044936280431722544) (lf 13221798021)) (node (lf 129204227498147) (lf 1116998268757737500) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912455598217) (lf 1026920777310273590) (lf 114912455598217) (lf 114912455598217)) (node (lf 1144045712428351662) (lf 936839991085285384) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1433759) (lf 12214255627) (lf 8781695121958818873412) (lf 1433759)) (node (lf 3691421747) (lf 139650191573046) (lf 3691421747) (lf 3691421747)) (node (lf 1728661) (lf 1026926274868363328) (lf 1728661) (lf 1728661)) (node (lf 136904768684216) (lf 828752500785184780) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 10805764233) (lf 100064887046198) (lf 10805764233) (lf 10805764233)) (node (lf 102816283967642) (lf 139654620758136) (lf 102816283967642) (lf 102816283967642)) (node (lf 7181459491) (lf 1144040757645852748) (lf 7181459491) (lf 7181459491)) (node (lf 3277083) (lf 828759098526138390) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293663) (lf 136347495645191) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624729795) (lf 125351037075508) (lf 13624729795) (lf 13624729795)) (node (lf 8121032805) (lf 999876090942701580) (lf 8121032805) (lf 8121032805)) (node (lf 3293511) (lf 936859783905493024) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13490004101) (lf 3359103) (lf 114361961480254) (lf 13490004101)) (node (lf 11068532859376786292772) (lf 139646433148956) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 50032947060803) (lf 9150449853951027707962) (lf 50032947060803) (lf 50032947060803)) (node (lf 974931) (lf 936853185225015304) (lf 974931) (lf 974931))) (node (node (lf 11879456905) (lf 1106016) (lf 1044953874765250648) (lf 11879456905)) (node (lf 11363716796102272647188) (lf 125357211287616) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103367511432038389123694614) (lf 1035937872303718472) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140203773386943) (lf 8781541968785162420236) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 972865490509791368) (lf 105559156588551) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 96111964126363120197550110) (lf 8633977040986658373676) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 107598678076773038304280612) (lf 1053967664244621398) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326247) (lf 936857584211116054) (lf 3326247) (lf 3326247))) (node (node (lf 6644097059) (lf 1117019160754192486) (lf 6644097059) (lf 6644097059)) (node (lf 15369543875) (lf 125351037239348) (lf 15369543875) (lf 15369543875)) (node (lf 61030076604459) (lf 114361021456432) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490135) (lf 7453277329477995986980) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 8781442902787499622436) (lf 548869)) (node (lf 11476983971) (lf 1144050654123114616) (lf 11476983971) (lf 11476983971)) (node (lf 1026930679425286276) (lf 1144040757645852724) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411962027) (lf 999903578733396030) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 221195) (lf 3506559) (lf 891820490707484740) (lf 221195)) (node (lf 97318390292621) (lf 136347495694364) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385788735498) (lf 102260353368122) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 936857583271591944) (lf 811091) (lf 811091))) (node (node (lf 7674638256168252833928) (lf 15301959780) (lf 8560289168072744091736) (lf 7674638256168252833928)) (node (lf 65425170161703) (lf 13422395464) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769417) (lf 109957605933128) (lf 66526963769417) (lf 66526963769417)) (node (lf 1148553160883421374) (lf 8781695091172493295628) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1269787) (lf 1035933476740448320) (lf 1269787) (lf 1269787)) (node (lf 106115691405471) (lf 1035922479140929580) (lf 106115691405471) (lf 106115691405471)) (node (lf 125909316706469) (lf 1144042956669141078) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375405) (lf 972891878788366358) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335431) (lf 3424613) (lf 1044936279760633894) (lf 1335431)) (node (lf 125355399856260) (lf 94564040146972) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035937878814244998) (lf 8486367065097252634678) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693613) (lf 936825697433911304) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 5100503051) (lf 1044953873154637912) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 126455380754476) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 1116994970223067194) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 6272559594774731063308) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 94567328858156) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322663) (lf 737366) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034775) (lf 9150620998433449492552) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260681) (lf 828753600833699860) (lf 3260681) (lf 3260681))) (node (node (lf 1279039888305635340) (lf 128652189450316) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9371810785588483047582) (lf 1116987273641721900) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 131407277777123) (lf 1035953265466703968) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424567) (lf 828755800259641370) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 8781650069469870669862) (lf 2483200005)) (node (lf 1400875) (lf 100061598367772) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 100061598629942) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773485287) (lf 6125057697579801018376) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1187979) (lf 136348770959388) (lf 8781623061066245931070) (lf 1187979)) (node (lf 4362477613) (lf 102266795671606) (lf 4362477613) (lf 4362477613)) (node (lf 114912791167120) (lf 1035933474257207360) (lf 114912791167120) (lf 114912791167120)) (node (lf 2039929) (lf 828747003226963980) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044239291965446) (lf 126450682724363) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638576050203) (lf 16643981408) (lf 34638576050203) (lf 34638576050203)) (node (lf 139652943691934) (lf 139646433181772) (lf 139652943691934) (lf 139652943691934)) (node (lf 3195157) (lf 828747003898052630) (lf 3195157) (lf 3195157))) (node (node (lf 12819112095) (lf 136348770959446) (lf 12819112095) (lf 12819112095)) (node (lf 869299194036617376) (lf 105558217064500) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870068535266394278) (lf 9372063010803357253738) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506497) (lf 7305676353091263610912) (lf 3506497) (lf 3506497)))) (node (node (node (lf 581639) (lf 3506553) (lf 7305793455477668479024) (lf 581639)) (node (lf 8633913991695816810634) (lf 1026930672914726940) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 128107132035209) (lf 8486529194683838267446) (lf 128107132035209) (lf 128107132035209)) (node (lf 202317522370664) (lf 7305676339897124077576) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1140957193) (lf 12885426187) (lf 1071971073811923014) (lf 1140957193)) (node (lf 3959840803) (lf 12482986042) (lf 3959840803) (lf 3959840803)) (node (lf 118761350267028) (lf 1026926274868412480) (lf 118761350267028) (lf 118761350267028)) (node (lf 1007725) (lf 828755799320117260) (lf 1007725) (lf 1007725))) (node (node (lf 14564139159) (lf 1053942377691824182) (lf 14564139159) (lf 14564139159)) (node (lf 35738356244511) (lf 819749695282135084) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772475619) (lf 125351037190230) (lf 15772475619) (lf 15772475619)) (node (lf 3522845) (lf 855785094336987158) (lf 3522845) (lf 3522845))) (node (node (lf 10625756950164884652048) (lf 125351037239307) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 6443155508) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835916005) (lf 999887086058979360) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195211) (lf 8191327234213792120864) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548875) (lf 3539291) (lf 936857585150640164) (lf 548875)) (node (lf 15235113123) (lf 12482723868) (lf 15235113123) (lf 15235113123)) (node (lf 56630687883331) (lf 837769592020877366) (lf 56630687883331) (lf 56630687883331)) (node (lf 130857656139946) (lf 118761215451224) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1269899) (lf 136348770959367) (lf 114362498351174) (lf 1269899)) (node (lf 792728653582860428) (lf 1144042956669141020) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 128656485138570) (lf 1035930175722324026) (lf 128656485138570) (lf 128656485138570)) (node (lf 2023651) (lf 8191264170624869285896) (lf 2023651) (lf 2023651))) (node (node (lf 5570207763) (lf 15704612970) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 125357748158536) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 109957605965896) (lf 16711885001) (lf 16711885001)) (node (lf 3252619) (lf 6272586620770541846548) (lf 3252619) (lf 3252619))) (node (node (lf 50031738707987) (lf 109960491532360) (lf 50031738707987) (lf 50031738707987)) (node (lf 140200686117039) (lf 94564040491052) (lf 140200686117039) (lf 140200686117039)) (node (lf 1044961022799544484) (lf 128649974775898) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522861) (lf 8781650060673777647638) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597579) (lf 3359079) (lf 8781505954281794551846) (lf 1597579)) (node (lf 56628540137507) (lf 100059182432284) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166964805) (lf 8412616117599299239990) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523735147) (lf 7305586267904576503816) (lf 8523735147) (lf 8523735147))) (node (node (lf 79174300680324) (lf 6040027147) (lf 1071984267011932264) (lf 79174300680324)) (node (lf 11879702695) (lf 12482723892) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 9371981919621785370682) (lf 14966989007) (lf 14966989007)) (node (lf 8523800663) (lf 7231790286609372577804) (lf 8523800663) (lf 8523800663))) (node (node (lf 29139004465157) (lf 1116987274916986924) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 15704342614) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701903) (lf 6040502348) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195149) (lf 972878684514615316) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 9328869462) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028272) (lf 9150638997438796218412) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777095) (lf 1144040757645852768) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506491) (lf 8191246166121964421146) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 1044936280029069354) (lf 11074084997)) (node (lf 58827831894059) (lf 1144014369366392860) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311039013063) (lf 1116992771199778870) (lf 119311039013063) (lf 119311039013063)) (node (lf 140203773485231) (lf 7305649318299359805448) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695889) (lf 11543863340) (lf 936859786321412164) (lf 1695889)) (node (lf 106114751766673) (lf 12214517814) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151171) (lf 105559559422016) (lf 5839151171) (lf 5839151171)) (node (lf 1693419988130267224) (lf 6051252709085342334988) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12282224791) (lf 100064886882358) (lf 12282224791) (lf 12282224791)) (node (lf 11585104749883086422042) (lf 136354743648356) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 193520556818464) (lf 136347495694412) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227927) (lf 7305631311597431685142) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 139647305891926) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 1026926274868150324) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 666609718919331852) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195205) (lf 114361558630432) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3375485) (lf 8191246178216592326704) (lf 1630343)) (node (lf 26941055131685) (lf 126450682920988) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560226109437932765320) (lf 9372062982216054931510) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 202317388120112) (lf 882806691161735176) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 3288473609) (lf 622603) (lf 8560289158177139441734) (lf 3288473609)) (node (lf 12282388627) (lf 136351925076026) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 9371972915721065496640) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902529118) (lf 7305703363693911605260) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14563844233) (lf 102260621656075) (lf 14563844233) (lf 14563844233)) (node (lf 69823350956087) (lf 837764093791649836) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772442787) (lf 139646433181782) (lf 15772442787) (lf 15772442787)) (node (lf 3277089) (lf 1044936278686892054) (lf 3277089) (lf 3277089))) (node (node (lf 105563922088080) (lf 136348770959456) (lf 105563922088080) (lf 105563922088080)) (node (lf 55530505150469) (lf 139646433148980) (lf 55530505150469) (lf 55530505150469)) (node (lf 136355080093924) (lf 999889285082234916) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375437) (lf 936839992964333604) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 828759099599880230) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 704540) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 8486340043499488362550) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893035) (lf 1071978764957499486) (lf 893035) (lf 893035))) (node (node (lf 24740957921293) (lf 9060122652) (lf 1071965575314260038) (lf 24740957921293)) (node (lf 1433647) (lf 102266124582956) (lf 1433647) (lf 1433647)) (node (lf 1495254455082893324) (lf 102260621885498) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1859763) (lf 1071971069651173384) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 17046683659) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 139651399532616) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909840411) (lf 1144024264971337800) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326211) (lf 936833394820726804) (lf 3326211) (lf 3326211))) (node (node (lf 86871821664394) (lf 9060401228) (lf 86871821664394) (lf 86871821664394)) (node (lf 140200551866551) (lf 1116987273641639980) (lf 140200551866551) (lf 140200551866551)) (node (lf 61029942616135) (lf 1053967664244621402) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309873) (lf 7010483408616565243930) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 8191246172719034187814) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 5771788316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 100061330112566) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927727) (lf 6125012661583527231496) (lf 7449927727) (lf 7449927727))) (node (node (lf 253969) (lf 9328918556) (lf 8191246185913173721150) (lf 253969)) (node (lf 12819226795) (lf 704564) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 900825483691229248) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 7969660049559096819724) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220755) (lf 105562176487476) (lf 1220755) (lf 1220755)) (node (lf 9076653868811560468630) (lf 15301640282) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658228184424664121374) (lf 128649974693964) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162383) (lf 8781505944386189901844) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 125353386082390) (lf 2080595991) (lf 2080595991)) (node (lf 175926222913568) (lf 1035927976698888244) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143526599) (lf 8634112179761805312100) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244351) (lf 6125057710773940551712) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221601413) (lf 3391859) (lf 8781623050071129653290) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 1116994970222805020) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128106595147913) (lf 1053942375477100598) (lf 128106595147913) (lf 128106595147913)) (node (lf 1144045712696983726) (lf 7231871349203642138632) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1302663) (lf 1138740) (lf 1071971073677705284) (lf 1302663)) (node (lf 105564995960976) (lf 126456051843126) (lf 105564995960976) (lf 105564995960976)) (node (lf 1777875) (lf 1116998268757917760) (lf 1777875) (lf 1777875)) (node (lf 136905708339384) (lf 7305631306099873546252) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10134659209) (lf 100061598367751) (lf 10134659209) (lf 10134659209)) (node (lf 104466155454634) (lf 139653412798566) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181475939) (lf 1117018059967332428) (lf 7181475939) (lf 7181475939)) (node (lf 3162395) (lf 828753600967917590) (lf 3162395) (lf 3162395))) (node (node (lf 1318945) (lf 126450683035659) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 5771984948) (lf 13624713411) (lf 13624713411)) (node (lf 8121032807) (lf 792710508485935116) (lf 8121032807) (lf 8121032807)) (node (lf 3211591) (lf 936856485370560544) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205138888510980100) (lf 3473789) (lf 8781623053369664536624) (lf 9740205138888510980100)) (node (lf 59926403964965) (lf 125351037157404) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 864793389479493690) (lf 1663051) (lf 1663051)) (node (lf 958515) (lf 1044936277747367944) (lf 958515) (lf 958515))) (node (node (lf 11879456909) (lf 1138774) (lf 8781650089261079969866) (lf 11879456909)) (node (lf 29140480991253) (lf 12885606464) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151174) (lf 109957203198024) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310388959) (lf 936853185493450764) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14564139169) (lf 1144016568389681163) (lf 14564139169) (lf 14564139169)) (node (lf 34638576148511) (lf 864785692495446060) (lf 34638576148511) (lf 34638576148511)) (node (lf 55531981545509) (lf 136347495694422) (lf 55531981545509) (lf 55531981545509)) (node (lf 3227943) (lf 7969849206241004863510) (lf 3227943) (lf 3227943))) (node (node (lf 3422855203) (lf 1144039658134208523) (lf 3422855203) (lf 3422855203)) (node (lf 11953940561512599404548) (lf 128649974726708) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925227) (lf 114360618803242) (lf 1925227) (lf 1925227)) (node (lf 3359063) (lf 7010555471708161441828) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 909828290939273254) (lf 1335429)) (node (lf 125905692565637) (lf 16643981340) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007083520195) (lf 864791189785149494) (lf 127007083520195) (lf 127007083520195)) (node (lf 893029) (lf 6272523563778688778248) (lf 893029) (lf 893029))) (node (node (lf 42334217674757) (lf 100064886702108) (lf 122059750834270) (lf 42334217674757)) (node (lf 7449485359) (lf 11543429164) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 1144016568389910586) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 5682263784414951669772) (lf 958565) (lf 958565))) (node (node (lf 10403111059) (lf 819749699509993516) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 15301640268) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696389844702937114) (lf 1144024264971386952) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3383707) (lf 7010483405318030360596) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 125353386082380) (lf 18143888236557) (lf 18143888236557)) (node (lf 7084410014100092207262) (lf 1035922479141044268) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61029808136231) (lf 1144040757645852762) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473717) (lf 6493992588950267789338) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630585349) (lf 3162479) (lf 1071971071664439334) (lf 4630585349)) (node (lf 1035923583015338118) (lf 837769590141796380) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 1035927976699068470) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076833839) (lf 8191047997842755108872) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385055) (lf 128652189450268) (lf 972891881472720958) (lf 385055)) (node (lf 16040583343) (lf 15435874356) (lf 16040583343) (lf 16040583343)) (node (lf 14027440328) (lf 9150485886046581620800) (lf 14027440328) (lf 14027440328)) (node (lf 17114783975) (lf 936831195260567564) (lf 17114783975) (lf 17114783975))) (node (node (lf 47832447049751) (lf 5771788299) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711688377) (lf 17046683738) (lf 16711688377) (lf 16711688377)) (node (lf 14966964382) (lf 125351037190220) (lf 14966964382) (lf 14966964382)) (node (lf 3293455) (lf 972891878654148628) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 128652189450326) (lf 6375596055) (lf 6375596055)) (node (lf 106115288670369) (lf 102260621656116) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805726941351) (lf 9371999957110039068772) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375425) (lf 936838893184253984) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3408249) (lf 1071957878195994672) (lf 1105927)) (node (lf 129205167038635) (lf 1144019866924613660) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668906181) (lf 1035927976699232310) (lf 128107668906181) (lf 128107668906181)) (node (lf 9372022478413690945710) (lf 8191102041038283653128) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1695903) (lf 12214951990) (lf 936859786455629894) (lf 1695903)) (node (lf 3959857203) (lf 105565599039546) (lf 3959857203) (lf 3959857203)) (node (lf 1777861) (lf 1035933474257322048) (lf 1777861) (lf 1777861)) (node (lf 1040507) (lf 7010501415318493364236) (lf 1040507) (lf 1040507))) (node (node (lf 12416458903) (lf 1026920777309929483) (lf 12416458903) (lf 12416458903)) (node (lf 855786745484361882) (lf 837764092583641132) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504023779) (lf 1117021358502264908) (lf 15504023779) (lf 15504023779)) (node (lf 3375389) (lf 7305703369191469744150) (lf 3375389) (lf 3375389))) (node (node (lf 53328528777233) (lf 136347495645195) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161600707) (lf 126450682921012) (lf 14161600707) (lf 14161600707)) (node (lf 7047258185) (lf 114359142359060) (lf 7047258185) (lf 7047258185)) (node (lf 3342663) (lf 972891879459455008) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13490069641) (lf 3383707) (lf 972881985465417790) (lf 13490069641)) (node (lf 11068532859376786292748) (lf 125351037190172) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 58829040083011) (lf 8412616119798322495546) (lf 58829040083011) (lf 58829040083011)) (node (lf 974899) (lf 8191210127429340741640) (lf 974899) (lf 974899))) (node (node (lf 14026940553) (lf 786443) (lf 1071975472529522776) (lf 14026940553)) (node (lf 1387172460461588500) (lf 126456722931776) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1777753) (lf 1053952271081635912) (lf 1777753) (lf 1777753)) (node (lf 140204243271902) (lf 972891878117277708) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 972878685320429716) (lf 105559156588555) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 96114251527134608856825886) (lf 94563771973676) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 107598678076771388835266596) (lf 1144039658134208598) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162411) (lf 7969885235038023893014) (lf 3162411) (lf 3162411))) (node (node (lf 11208532131) (lf 1144040757645852683) (lf 11208532131) (lf 11208532131)) (node (lf 15369576645) (lf 139646433230900) (lf 15369576645) (lf 15369576645)) (node (lf 109412288176133265261609034) (lf 999895882152001584) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3178841) (lf 936845490522554404) (lf 3178841) (lf 3178841)))))))
set_option maxRecDepth 524288 in
private def p34742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x148ef520980c21ca43a99208a3fb47f411a527b8dda0e023dcc8430f71478e06291e303d149e613682d0a4ef04440db8089068e0c140c8926d24021d6a8f2c017018a47943854785902a1e128f4c09123d11f4642d87d0a4eb080414847df8f7a1f7a939c3b905ad49c610082208e731ce4062526fa4ae0eda8f8c1ff23e149b6088814084a70d1c129526b899a149c28e51cd80da473292fc0dd24bd49a60448252a4931a74924526786d20eba932c3ff0b15498e44087ad90e61eb23a5c74b10d61d140995261a4021db292fc0cb05ad494e07b9252a4bb040416b442380de12b41ea84228e6b1e1440a8734a4b70abc16b52598d4a14ac3d4521d811a03dc145921ca4af21843e15255902a1c4a929c28b05a94946157823ca49f1b2c926c6e910be21cc43851cd855e4732925c4c90a99492635286caa48f2204403c873100d49162f3858ca363114426147aba3621eaa430c86310c11cfe39f80c4a2fb1a8416f82fa8eff1dfc8be82ca8de71abc29686f2a4870b7c17c5241839a0ea291fc2e506f20d2a91ec4b10cb521f643f887d237548ee34e82df06961eac43f885d0d9548e625880e2a46748cc1d4471581e61c5291bc1ff0441489e3509226a46b033c32d523381be196a913c2df244d48c612a8781818a47943c0522f90d61dfa916c85b0eed48ae3b6872590b61c92910c065244148a603180c523fe0522913c2f9234e0d2a912c87f0f55488e35082f923721b2a910c03b00e51cbe436872ea2631a34374913110a9487e38f86f290474464411521d80aa02b2907c08900ca07e4907825524371dd490cc86d0f0147f68fe8776a3f301949074773835e067c06280a50e6e21ac3964715811a012c05647098ee61dec38487150e421f748fc52178e760312387c0c50e6e1cec384870f0e421f648fcd1f900ed485606284150e76484e42d87d8a4231dec40a87dca41f07e4119520d87a213d420d520b822247ea904c07300060502903c04f22b1481604984ab01c5480e8ff80c4a3f747ec062520190b61d3a8ffc74f23fb216c39d51fb8e7a45cc0a047978e2a1e5a8fcc007082947de435874aa3eb018c01e80ed23e701cc8e8c0c523a21c828f8c2bb00da0c4c11e475d90861d728edd1db0ee547be0db8140a3db17a411351eb90d61dca3acc86d0eb147a6100826aa3cf12d42a347d590d61f528f2c86d0e71478e8e887688333023c0cc51e181960b423a8c75110861de28efc14100e647763a591db90d61c828ecc86d0e8d08ae048822aa2c7024c8b151d78e2a1dea41cc88110e620e28eac77b018a1c5439f422b856e099a111c223003e08aa0cdc08f0335474e0fc82308337047c0cd4791859603143c891d190d61cda8e7c06d057647360ff823c909b19a438dc71b10992e663548b98a3971a9437891c9a2361b228e3c06f07aa109a8e2c021006a08828a0c0512281470e378871f90fa1c7c437c86f0dd14476047819a87471a9488e43a1874603741d047a98a0e178c8c5471d8e3a1ea28d3d1a70f554706104820b0d3546fe28791bd8bd61b528ddc6a50f3946e642f879b90e61e6a8dbc2c1075d206608181ee8fef1fdc38f88190a9546b6374854f235a21c28dac6bd06761b628d9c6b10de546c638f87bf076146be3df87a390fe1e8a8d6c873103546ae0f083b08f3b1b7c37947198f3a0ec438c87c2a35321f48d3c87f0f31469617d91698dd245a43ce46cd8d3a1b3242cc8590d192016402887f0ebd468e35c8700a343040c1e4519f90fe20128cec80510fe21728cdc87f0fed46661ac835b05e209928cbc8630f3915c601880330ae1465610782b904c9464e15b8262a3230ad4132518f8dbe1bbc333918d90fa21fc423518b8d9246262a584c990c2218c40e44bf897e033c26451878d620dbc1845185840608041ae518387120d628a1c3dd2285460604984b307ba12428bfce911d2a10d4743517d90d61e428bdc0cb019e14fa8bcc1d30a7d1ece43587b2a2ef01bc21151758fb645ce4218750a2e310948b7c5a90b661a6a8b6c0d501b600da2c0c69f0b0245ae374882722d3218c43a51678406081434d516580de12cc2115163896a12428b0c4bd01c53cee257915e9e173d1478584ef1e75457e0e4853ea2bb1aec36d515b8192035c0f7515980d2119c04051578d721b628aac4af098d454e16b915181ba07ba8a7c5f50be2453635d86d8a29701a407e8080a29301a42308080a28f04041df82d6a28b0acc32e5143812612cc245513d81260f5c89e4541895a01bc22383d5084914f62a080df0a7944e62569138a28301a407f845d010144fe03484ad08a6109289ec4ab091544ee2568453084544e622984c6a26f1ba41d7887110e61f0289ac6e30902186c899c51b0dd22014898c87f10dd44be15c8266a25b081c131512b8d3a1b2c2be912990be20964398824a24f09f43c6c6e90f1a213c43b51258d321a440e581cd0661448e37184810a4144862e0910ea23f1a7435286df0b96173c2e8862b223b1b2c378911b90ba446643f887ca22f049c0cb51158d3a1aac366511389a6135401b51118c460b1c337510f840e0ad41224ccf8dc6149c266851a9977188424a4cb99972140c2828cba997332e42838cce985b30b46158507189130b62818505185932fe66b8ceb0a0232fa886c2c70c4609f2364c69d0d91) (ReplayFast.packedGroup 6 0x4884977c03b0e8d4bb615f86fea5d703841cf52e9809602ba973c4bb01c54b9611082050c254b8e30f883ca5c31bf42a252c78dfa0afc1d3457fa2d615fa95ec45b09814aee3a38074a553015494fc0f9015d1cce08881af0e621cb439992010eae1dbc0a0819103ca0c041a183ab073d4a5e02980b28eff022413781f50efd4a4e398928d8e9204ca940c6e907b71f241d843d987b60f6434d523f80e647748f7523b8f461e62913c7830e4a01ca90fc71f0ddd4846438920f903e152a906c49523fb1fd443840ad81f202b23dac6d30be50cd690c87b4865b0cb43498334a3eb484420a473b80da1cea3bfc2990efd475603291d4a39701948fe51b38dbe487a8bfc6ab24751dce0748772a2e301bc8b8515381164a7a384c0670e1132fe0d891f48f6f01943db42538112094a65cc08b252521fe25492a890f7128490643a38dbe0e8a43cc5d122fd21de080915290eb32e465f487383624b1a436c06f257921ae03792ba90c706c494b485b83624a0242cc2a1241d21563729226909f1b9491f48458dbe472a421c6df236501ce030807280f3018403c407580c201d203dc06100f5180e37086028c031b8430045ff8dc217fa291c6e30a45147e371851e8a371b8c28d457f8d3e15fa0c8c087032108c60328230814f02140534255811209520c9c087032506560438194882f019c20b441580ce1052051c0850145121604584848827019c209441b80ce106a20cc067083108de032823684670194119423580ca08d20a4c0630291050e0318142828b018c0a2414780c6051a0a0c0630281120e0458482814b021405240a9810a02a217ec6a105f90bee35082fa85ff1a8417f42f98d420be212bc08904ad121e04584868d971a7436546ef8dbe1bba1a4c6e50691148637185208a3b1b8c28e434f8dca0d3a1a6c6e506990d2e372834a8d9f1a7436746f18dbe1bc237ac6df0de915ee34f857a8afb1a7c2be483f90c6216208ac86302291fee43187fa8f4f218c3d3482790c6209a41ec87310a91fc643987f08f1321cc3c4476190e61d82386c85b0e19200642d88008e93216c3a4482190d64a323f2c86b107d1f2e43587e48f931f2c3e447b18f961ec23d0c7cb0f411e3e3e5878e8ecf1f2c3b3481f9042207a406c82110191ff641087fc8feb20843fa47e390421f8a3b2c8210ec920de427883c9067213c41947f3909e1fca3f0c84f0fc120a642788288d1b21fc346482f90fe20da40bc87f105d1ef63de88168fa71ef43e94815902a211241ac8151069204e42188129007210c401476f90861dba385c86d0e151f3e43687ce8ee321b43b846e990f61ba2438c8790dd1215643886e88e8721dc374471790ea1ba2346c8550d1904563a18114802f1c5c00b47138e26005a388c711002d1c3638680168e171c2c00b52af80ca4aba8f7c11100c647ba96bc1af25ad4ace25692b2a4a301b492852438d42490a935c6e324d51bce36f86f2a37f1aec8df5195812246528c8c0912321464e0489192a27701bc89d513981fe44e296fc10322a9122e049848a81670234059512180da448211ec06d0479123e049848e848b01b4122424180da090211fc06d047d090e036824284d7024413542638122098a132c09104c9099e0488266a25b02448964269812209a2212c06f0849054e0358152815b023405640b1811a02c2040c0690101445e0479116832f023c0cb442780de109a214c06f085145961ee9164a5bb013c8a5520781fe481a887c06d221d4b6e15f92388eff1dfc12a47478e4621b43a38132a5b3158c1f352d7810e04340ce8190a5ab15b401b522181de4882969c29d01e20eb41655261837249b493081e4a4db06e4032830524d94b4602580f3015f023405752cf80a6023407a80aea59b1bac2a152cb885a131a215c06f08554b260e48544a50b040c26151d3a4121eee40a87ba8eef0a9c03281b9250a1ddc8e947b7854e06e41a391d307061dde3bb885b0f6d1fb63de87ec8eaf21ac3ab5255810a03ac13d804301451dee00b92550ef54b1e0858140a58b0a4c07b82d6a5870ce416b52c1838a038a95fc0cb019e151a3c0c78104ad44be048912ea51701a402780808a331464898473d81be4a2a062c73d018949de0329276a57b115c04052bb820a12b40715291820a294625780e2947f28fc1b78a508e9f0acc16b473b80c20314030873b10b61d3c9488140a5730eb40f252b78faa1c82429c8530f961f241db52b58eb21f5a959c06d08a216d4214529387a24a4a958cda31b1e14b46b551fda3fa0312957c2a123a54ab60828736a5571f5c3f3c86d0fcd1cde04882ad01c51236049848c80ef0184062873710d61c8403b800523a94aa6376853aa3ff03148ff81428fb3031439b873b10d6216c39087d900ea001c209449181261242953c06d055e038a952c0cf01c20b52951c30523bd4a8606782d6a53f03bc24f928ea53b031439d872500ed1d063a080c4a5371bb41c1529984da0b5294bc06102854a5606580dd05a94a4e2fe8486a5230c0411e528f88721c3e030870ea51b1cdc06251d5a3aa08ca945c0dd0cb5215e43988570d192b1e1b48ac6a513113c263528780c200f40395285868e0df2941c7250f254a06076829b23bd49fe030803f087e01d293ec1ad01960374376838107560b5a8efc061241220543bd82310022)) (q (ReplayFast.packedGroup 6 0x2847ce8ec504de3b0aa20d441117d3e7e240851a9f3b0234048808f1d823e741388f9ea8c7006c0168220a8c302340488292a8bf034401581528b4f169c34d530d8e861c6c3334de18dca0244047834f1bc24c32426c84d0e853e4e3a188290af53c3e0468091011e3b0c7c981a31e1d517641b8600a8b727941bc895aa8b30a44a2bc0d3018e0b5a9c3c49f270d512e00d802d044d4eae9d58600934f1d0c38d866a9343024c04886170c42187c4d39325134151060c589da9f2f1b9441e415582b205541e14f1f8dca510276ac08d011e3b26764944b1e3e068476a4ec99d923e5aa2ac62110e13c4e3d08f1292cf1ec41a549618126024430e862712c2259aa29c2df234925869928960a47748ec1854ecd83460674766545181a6031c16a544f8e361d0aa26c825107a1a042be4f1390d21b2a764cf1303463b22a25c19d033e3ab2a24c2b5040e08faa23d27f288b47740a05443855e50eaa20c61d049a21bc9128348841b0834107869aa87f1a6c107835ca87b022414c873ea87707fc11f54398a8a50de06584c4a5574aac2435435820a13129a9c3d526a550ce25183d10b3e106aa18c11123fd50be04584a1104150b615381c1242d50ae2a48e92a8530f7c2155427839a50961a9911ca8471ab43785421838e038aa0fc3bf05a55076080941b8392038aa0cc4bb0851505e1568285282b08041315413838e0ac41de839e93af187c4eb487d90fa2172867c481219d50461639136a81f19a4a06c71b10c94dc69b88412a817491c28e5409820603d475a473583f2028c39a9268832306dc0888190a80f207c4384133809204caa02c091056e038aa01d13d1d65500615d823ca57710f495d53ff8216044474f51ff80c647fa9fec27103f249a29fdc05d27f3162411353f780ba00da9fac1f504ea49a29f9c56927e31b0c34d53ef853207d41378254a7db129c2cb8414a7d70384067823f003e02029f4c1cb023e054a9ecc4b327b1480e0d89203028d4f9e0e68353056e0e7a8c9c35323254f9630093e386c2091c1ab42d9901a221c40588370c5e17fc33d86ee85a70b6406682d2a7c30e14175835693ff2b0c4f4c5dd1579275e2aa857c9347207c44349478c5e1bc23d7c94713d2021c40687af13ae27fa4a3c9a30f5e27fc36f8946a7bf187c43753dd856e0e9a9edc33f0db14f661ee8424a7af1d9c0d453d58d421d0a9e9c7430e3619ba9e8c6d50d1e16329e7c2dd0f420be29cfc619273d148e29a8522a79b0da41a653cb8c421c5a4ebc08b2776275a9e4c2dd06de0c2a9e3c743106e180a9e2c25f06b94f0e2b0860ca7830d841ac53bf8eca21c29dec81b0a954eee295851ea773219c36653b78d160d3a9dac6a50d994ece3108496a76315942b180368f5f1ebc4f453afa4ae0ec29d6c2c704fd4eae41b8742a753177436447af8f5e268e31089a2a74f097c30749bd8dd219e4366498590de0b7c912834e92e34934364494790e21a844a348bb84be0d5a3d7c8bb0f5e2614043808b27321d7c3b3919f13ae1b8c29086750dd11ebe4de87af12e20e24381852513ae021c045851f10161fcc9d089a28f5f1b944de8087011602243d7834d069e0d8433b870310de14948cf851f13ad1ebe043808b0f5e1ec440686e90cea14844eb53a585be0d3a9d1c20104c94e860458085092d4e7e045808927254e76430883aa73749343665399810e02144fdc1e1034d26f64de86b913f6140c351808713ae4e5e93593959012218436653938aae180a920c2b706a649029c8c0650fba484c8eb9217001a08ca9c7c01d044111261ea844922ed1dae0f2876b01454e3602b80aea7170d1c1c1538980b2089a9c3c3d108724dca9c2c29f05563bb29c1c06309ea21ec8ba81488e5b010403180e9270221cc8fb872ca703068c051537f853a0eb41be537d807e03bc21f8074a6f7159c3065379853a0eb439f87bb06f94dde0758493008a029a9bac03f08664dce20a9371a56e01d20cdc1cb03354dbe2b3865aa6db03f48a4c05122914dae0de8305028111a6027846901011ed623187b4a6d3041416a52d58ade4b529b3c4af0a7d16de2db85bd0d350f861f083df0d351e0604482a3068e1e029b2c4390b3601e49b1d1db04654d86182926d0ea208c29afc42d097d4d7615883b926a94d6e2568424a53f014c94f5359889e45da9abc83f1012146a9aac10505ad4d4e2258424a6a3067c0f2534f80d60744071534d87720b429a5c64d0dfd4d262b0858aa68f0acc168534585660b529a1c0e12683037429f52c180d64b0299fc10509854cf602980aea6770e9c99cc2eb06b94cde30982050ac2089a99ac2b103aa4a42999c1d522c14cc632e865b265f159c309532d879a104a995c11702a54b6e0e8806b25b51dae397876aa64312f49905329897210aa8b0c2bf22c14c9e25c8428a64b1584309532387aa12e48bb53218dfa4c1298fc2df06914c7692191a70691456607f9158a63700e40395319895a45da98bc7450ed204c40f2931585f21e6c3e083aea6271d4411b5311828645cc388530f895a1302986d22510dd4c2e1ea9176a61300d4203530789ea0522982c2bf0cb94c0e9469216a603075429f52ff8a7e43d2976d2ed073d4bf61ea842aa5f7009c11052f983f247ac917823104ae0c0497bc343073d4bd602a80aea5e712ec1ea8424a5e3) (ReplayFast.packedGroup 6 0x1bc85290931eda13bc479504781b6035c36c86b90a89411611b8751029140de8779045206e165c82350efa21643bc2cc90f0a217166c2cf910aa6df172c9b785cca91b1af436b548ba41e1e72a44c6350ddd483e9078886a90f0ebca42c7c91111520e0578294a903036406482d6a8ff0e241e2547d8a7e1c0aa3dc06d00d60e5c1758336a8f301bc036855f0b9551de00c8027044d51d606d80c9098d51ce036806b071a0cb29bfc1b326fd51c614d91d48e131c24119546f84d651961758358a8b70f342178412a88307cc9d4c2a904654d8e0108029005e00d488984e6a66f45b4212532f8976109294dc5670c2942b62da943aa09719242b385c4a013033c06686fd0cbd3fde1eb848a9fe31b043804fa7853e03ac90b4fa1a38208f27acc51703293d1e0e082ab25353c7e0db811102913c761f2869a9e370a8411b4f118246054a773c0f301013b7612384770c2937963a188370bfd378641b880a93e701b411f802d01c5279642f88250af5276e28e8805900a069a4e9c6bf0dfd273e34482fc937f155c2bd49bb8d820e3438149af8c2e14ac4d786870cfa17fc41c86ee935f14ac30b82d912b5266e35286c89153157c45449678ac2096430749618c5202844aec7430fe6126a4adc52b0a35100e31685590bfd0fee1fd8403006d25561b783b0929f015c059490181260244997424991ca025c47880d501a6034412488df1216253c48086b901360ea432f891906f218d4842494f8126023400d80910c2e0a4c99b890e920323c412486d90dae237c48586b511ca0b9404b86e5012602340158091005a24044839325121e0a4c17a88d70ab2161434d86a1099644c2480c573120124be1e082c10cd124ae3508f1a924f394c80d84332039240628785f0849309244728097011a024414982131201247e80a901f0bfa40a2480c9131fee1b2c42f879b2486235a425c8271095092647885d1123e092436b89011225092648f82491203175c4854249923e034c47880d51226242c35c809b11ee197c48c86350492240248fc8e511e2034c068891f0d761afc1d4891301aa034c04980910bba237c4838919264a0de4487865b0c5e421248fc5d1124e17742f18907123e23b2493c8f10ba21b5c489491f8abe499245fc6bb0dad22b61f484e689f30ffc2384377a6c601d213cc5250a9d092e34e85072735025e04b88e484930354068852d0a8a42b204fd19b09f1026e06a80d30126024434786bb0d72249a04bc09711e2024c0488279125e27844d5809b06ee280a04dc09704f223c44d589e1125e223c049808d0106006c048802d011e4c944fa894b0452085c7d08edd20123fc40c6818f013e026c124824b133522a62f4858a84f322fc13c88f1115a0354068808f135e14fc45448bf84f223c445f88b69197155434f9130917f1ae44d789b50a56273a45ccebf09263dea13cc27911e2035406980d1011e14fc45c86b9075222fc7d4908106f2516c0c588ca917f22fc4e9852d13c922fe293853513e522e647888b78a261b62458c3d123c922a60c58fa8913f034c44ac02d047909e64ad889f0316257448f89610dca0354068808f0a7e25549358527101a3794438409791e2225404b889f12b6062c046808f1d8e02844a74097a8be23c444a8097116e274c34e80d3011a0244016808f03160b943728fa71d8e3d1c13c86e90f620d2c182823d1f49226e88c86f086ef0934240904a812f225404b869d0dca0ddc37487a1115222e444d8217248522a6458869d0dca0ddc437919f0126024499288bf115222b42408cce86ef024c048861d0c4e22fc99288b8812f225434e86e5012e2584437919f12b6062c9358954812f517c47888950d3a1b9404b8627107a217c37487b105ca0ddc1a5818b222a140c4d74377a8be23c444a869d0dca025c313883d10be1aac1bb818b12550ddea2f88f1112a1a7437280970c4e20f442f86ab06ee24ae4d7850327510dde1bc836128be23c444a83770d3a1b9404b862710de467c06a80d10126024493589cf0a7e1c0c3478612924f197430a43778d3a1b9404b862710de467c1bb89db288249ac4df43778dca189c437882f05ca0354068824d0aae3c7c6f0860106c2062c315945b06eb14fc38240978d561a743728093011a020c048808f0c4621c441e881f10be1b342818097137e4c944dd409785ca093478f8fa71eb23b9c825837706ea025c0cf94310942153a491cf1d1e22067c7554895923e23c4a2f80d3005a08f449382e50d3a1b9404788951246062c4958f471f4a1ba4182896691e30cfc48988f111ca5194467492b81260244495546d85f624b63d088690d9924ae312861b12564c944965465811a024414982130dca1a744d0871728ca235aa35c08d01220a42a34c8290f3d519e16e82fa91e323c44725465a32e490a9ebcf19033e3a8a4cdc47908fa4792478c08d0122023c4cd889111f623c40c580a11d853e762ee89069337034c13680c705aa266a762d3d70dd1266e126802d04da024c00d809113363b147ce8225264a243a4cdc26d28c651944cd4ff78d561a9c4b14eed84ea09bc7764f1ba2d2490a4cdc8a90316266a787c85f0f36490a762c08d011e09d41378ec49dbf3b7c1388ff69da302447878ed1033e068478d4ed19e1e02340488ea7033a3b42a32c8fb11220234048808f0316))) (q (q (ReplayFast.packedGroup 6 0x43ea439c1fd081e00a421c8437025601ac03489b10d9e05f443381d71033207c2a8440f8052524c277840f136104c603481310b9a39ca098c1310b9a137c7444735837e1cce27a8142826300a421985cd211100a60378029085a51d48474029826210b406d80c900de1ccc01484c120d500a67bf8735026207f471494bf1f8a042c06b806f00da00a4a188873088240e4910872123ee4dac40c90b890e7035c439881987762062014c03b085a01bca3a949f24421c8c3b8910b201e3bec0f98029003209ec10d8573080d3f16037842d00d651d47be4f7f82ee04c27a7c27b01451cd60988e2900de17340bb87349daf0b1c1db487381de01bc036806b1efe40d485a829b29611d1e865843f21c91cd6870843d21951cce1df9480826338a40fe806f02623f343998fcb297e01bc0358f4f021600ec76b80e70e6a21cc39880a304da4bec7dd8747250d21ce39a806f00d63d3c085803b25191cd60378ed701ce01ac7a7806d1f8a00ec76587351fa61d260de94988e6b009406b911d06860364064806f0772509c7e3927900da01bc7e281f90542039c91392688e6707f4037806b02623d3c085806d1f8a38a406b802524420a6c390922f23ee4dac7e98733297e3b5c7659427223a3f1c1a193fc8e6701bc0358f4f021601b49788fc482631734a5e81311c5207f4037806d00d640cc7be906b25de4882098c2c1297a173471481fd01da04ac037806d00d601a402f817b0e6a40cc7be8fad026206441a1873307560ee493090b28e6701ac0378f7d00764bbc035806f1efa01b481980ed01b2035c0649287201e0b44145941704da3bec82880a324ee1ccc85941318362042c076803b0eb61d5c392874924024a1c098936b10e60b7498b47359c5207f401280d7223a0d0c037806d20661cd415382a12166509c828473580d601bc7be806d206603b401d8019004e4bbc943900f044209b414582851df61cd482852ef82164bbaa5ec1fd297a01bc0648019015e3b2a9dcc6a909ee1ff49dc52fb80324bea052c1a30149530604481f90e15029607480a4a97f032400c80aea97b035c0128196a9771d243ad4f99808203a47cc4e29885a036c06484c700d201bc74341fd885a036c06484c703fa01a473981fd1c5139160348e449c5f01bc0348e87293a3a52714ce2902e238baa5cc06b00d238c2a5bd40d0ccd07f62e681fd1c5e01bc2708f38a8570c1442d40a784f6029a3f1c55f0b1507f621687e30866036c064806b03fa130c7bd41fda85607f23f1ce2f085a138c3f181fd01b60324260806b28563c223f1c06f0b9a1f8c79c5087877252023f1c4e31c5d110e3f184429ce31e8417f4e6f9cde39c421e90869cdf10dc2178e6ea95b1aa43664e2f8b9a07f40378e89295a05aca5b8e2f21c201bc21e84e5219552de03494b7086e10bc2728e82a96f01aca158f86a3731b2c8dc82faa96b03bc14d882123fe1c840018072a95b01bc7148f39086e3cfa714c0691c5150ae27a88f29d1301bca56908f086e4272721c437296938be292806f00d601a47218e89285638bc27689b0a96b10e487e54b383f247529fac2a127e947e615091f8a96306f495154af90fa4922a56c0691ce552ae1cf8e78a9531ae436a54a7836207a2a52cf1328cd528e06c80c905a951ee360947a925b24b48be54a18cfe0beaa4fc06f00da40caa18d0e1088243922e6c42d28e907f62e688fc83f707f40fd868c8b9b10b406d80c900d21734a1884c71c51526e3ed921322e6485c0058142a86304f4a18949aa93b10c4741549b8b9a10b406d80c900d2526c2638e72a93705c42e6949380d2036c064842d098e3a42a48c55f0b191f8e3f18866a1b717d42f98f418abe16423b9c0870ee517362e68f4102e252427a0cf410ba2436c21b9492a9330a9c9515495827a244286dc13d286210b406d80c900de52627a0c5cd292210b406d80c900de3d0486d8441087e5254a4cc4c721c1525606d80c900de138c26390caa1b704f4a18806f02e243aa7a0c5cd292210cc21c84371e8205c486d4f41886e10e42e6842d01b6032427184c721f9173621680db019252542e68439098e3d02a4bc79b05fd173621680db019201bca4b45c98b9a1a3c2e45495885a036c064806f292a525e2638f38a92b10dc2e89493827a24448c486cea92310b406d80c92922131c7965491a92210b406d80c9292604f4a185491885a01bc27194752921524e263909ca923423ca3bc4332111442e2c494769f33068c8854ecb9d963e640d08ed69d97068c0ce8ecaa91f1a943775469860a0a9c90154318a0e14044e1537587a2120a9b9c1b728614c5642f92938f360be2885d293014943c600a800526e5436635c86d687e70fcc823c7cf0e450cee35e833b0dad3a6619e86d8911b0b7498a4411879a4dd2207c50111e508be4eb813fa8d20be209ec13d01b6035c29f413da08e0cfc289806f221643a4036904100d63e3487d88f31d32411c06c80d700be0cf444688db027e04f418290f121860e9c35c86d5290217ac22d90751212436414d80ef045e1044207803f23c943c628988f321e23a62885c06b291e442c7c4548f80de23cc27790e32217036c06484c49d3301bc03580691d3238cc2778e8aa1df17b411350478a26411c87750f180d601bc06d80c9098e43ec7c490e3086e13bc4c850ef80d6) (ReplayFast.packedGroup 6 0x13d475c554b87124dc2aa4c01f24a1551e29686ee902f205c42e554585ba1ad43464bb78d4e2eda8dbc361236d4c5629691b2a22b4c5488a55438d721bfaa93c6a72a4d55063159406aa7f085ca9ec2dd05f13c761f18f1c9ce339c437453cfa79e1ba2a9dc2eb070a0d62a9cc78d050154de05088710fea1262a9ac2dd2a5954ce0f09280aa630dbc94054f186de53c21d9c7670f9207841ae8357030e0d844fd83b3012a0b04148552f8c3618646a4552d84260be2a95c693230554a604a8294aa4f17543655525872e1b0438155238d424e6a1edc3db11114cee0cb933aa6e34dc4381552185d60e541ab551f86ba54761ab81cd032d546e37085570c3254668b5857ca62b0b7498a4de58dc2155c30c8de4aa2f217c4038cceaa2b07847f355138a0635aaa88c18b14cd543e7bf86ccaa1b14d428d550b8d5e14d48d9550981be0e9aa83c5270f5154162968d6698071a7434f8c02aa0707842a855018a0e14146ba54ffa1b6164aa7ec69d0d422522a4fc6a9293d53ee156826aa9f3201c9de54ed8c3e53b217ec2dd05f9514e16083b6a4df49bc36653938c324e4aa03c6b106de1bc26f0c6e50d42514a339d4070ce619d43018de10a41501e43793c7233e501a910c6bf0b9d0f961f283d70b15083e10782010b19100e35392210805534ea698882a9ef178c36454f5866253ce0e5811f032d53c638c9466a97b0e24a5e54ef8bba19a2a65c6df299553b62ee94a2a94320f438b885f232e528436554978bce157ca4b54eba77e06aaa74c5550ba6187c7c947e38bce1f8aa44c6ad2911525e35d85c49eff525c42f487990f23dfaa73c5351ae5539629a9080a9c7008411354e183860f12a6fd087030553762ee912aa9b71544a6cc4c90d9d469e9d291a7248521f643e86cca9af1aa45f748458c5e2112a6ac21f0b21534e4309248a9a3465c17d54cf8c6a508aa66c1c301c5532e41e885f2491480e0319202a993166c73653c78dc24f1a42ac36910a9531e36f883d10be266aa62c61f0dd1530e15682d6a98307840d254bf840e0ad413554bd8e0a1c0c35f9034a9731ae43815263a4c61bc24c2c6e5130952c636f86a5273536f630f8dbca94749343674bb98d4a1aac35183371771527e281939aa2ff0784145422f8ba608ba3c0c1b90f013bb6372917e936317544d848c381e2230a76fceed1dbd3e9e0428fa6a85b0194a16543981da079a9c5c4af28714e0e0df9382a6c30a8c9c55237854e4d8274bc101246d029e0468e968087010c053549d80ca5302a49c439293926be31789ae9eb306ec7ac42d98c2e0b62a40c105261d4e0602093808a47133429153a18c424e82129c2a304a532e624f8cb890ff070443f487b80ce21ea1d1c69d074549861049260a3cf073c8f35471839e065a052c041014951a61599146916f0cfc45b44038c2e100a4ebc5d313ad4b1e1b788429dcf0754963486d81fa21b2714c1cf1c51012e0258ee6a87b073c88b51958c0e4652896c2b5225950c62cf8708a80f1a1c29053fd810e02249d253a9897a0ae40714449897211229cec6df0dc6278a9cac6a10dca1d0a9b8c69306ad4cae43086caa62f07fc11e427f8f1a09fa981c2eb065d4bee35786eea5e31aa49ca8ccea5df0e24380528d871a3fc293cc2af048549de018801d044d1f663ec8001001e4dc2930c30f048148de1df81eea44f07fc1205221a73a1b328e4c5610b194646337940d0d9d45860778708a237477403a510b809e48da878c3cd082d421e9958184a0a303e4058503984de4b4a81ac4b70572182432c4709a1e21c22818c4bd201f07549704f1b83f23c6a6aac6170c42187c6aa4fd38d661aa43578dc49df3177c77c4db98bbe17642f18db89f9b1b0c2af85c49f8f2c54721c5d7162121e672188789f8b03f416b4f7f9d2a390e72194309e9f2c3c77cc5e3169d349e2e985df0bba349a690cd230bae348274bc06901e64582744c04b08ce3b9a73ec1f3054e08c2112c201044939b635291c90ddd39761ae83a89c8b16bc9974e2f840e4642714c1272239195e5048a1d042e282a195c5c90b8a0cac0a946558caa038432b4e2784be0a324f2c2af047d26c6353855513ca1b2a439c2dd22611736262846c8053167c9d4401980d610b4014801910e6173421b94751f0d173603580690b9a38c2439c0190052173426f88729187068c7a7487380d652e42198f7a881f1bbc88d86cc881707cca384019881e137c00c428ba80e154202fc1b101e247fa00cc5cd003201a402f94bf1c4d07f69348785287904c618093e680bf00a400c887300d20a2c736829b081e04c40bb8e4501e206c40fe810b00be021402081a3081607941d68e7d260601a406d80d7094e129474b92e11d25102e3b6876924022084205814285170064207813102ee07f421680690b9a391471781b10da6528ca4090db04da0eac1458e2700821dae0d180e90ed522ce8ba841a90e701b40348e5c803317340148131081e10cc0bb801909be3f5a00cc40f09be103c0988029086610e486a86d300da40c40d880ed09fe07f4064805f003202bc77c8085034622cc46186cf10ce207c2a584a509ea51a4a5a90b1210e41a2207c1fd005204c409580d7019201ac034840f10e613d44e1817d067e07ba439d495081f10b406d80c9098e00a4207843701b6035c43984f50a7e)) (q (ReplayFast.packedGroup 6 0x59de2b2821d0b19083e107826aac730bbc88e4fd39fa658e2b3ac52d242159c6559850715754c7e16f967099671b943708cb2a0931b8c3728ca89fe7091c98f4ee9811e02441ae4edf9dbe4124774827b1fe559a60499668a3cf150c8f3967383aa0d62b38c369069559be1568266acdb0ab4159860e8983032c26056538ac21634b29966b80ba162a8f0c0dd23c1581634b82032c094e3e018938eac6335b4b188d84acd30f5c01b54c78d3a531ab33c10b0285599615b826aacc717f412a566187c6122ab2fc6950b215976abd8d6d0a5a364238cc71905f1596e15d823eacb30afc32f53c98d624f22b2bc4f526e541d61b483b09fcf3f9c86183ad20e942a683f90a50dda42a2b2ac6c32c9a1a6a605c3691815592e56e8af106c62c12563d64b158e2b22b29c5610c2649c42c6564d85da5932b28c0570159593e06680cf0cbd59361778036ac970dbc1bc8ade91d700644755649857a08fa207c6a5081d52d603294b4a4c735442408d92869b0da4931834c930b1a844c24c0f86d20dbc60747d980ce1f6208ec11b023a1a6ab23c5150da958ae352962aac8b0b7c16e8c12ac873c3c9245619ac32501ab20c1f90f0158fe1b494ce9bf737ec9e9563d8d5234eab1dc62127a555be36592492add58e63538d82a9a7534ca4756378c5e463ab1acd2b0a0a361ab19c0cd01960e9a2ffc5570bfd58c62408d38ac5f0ac41d3562d86de0ebaafbd5f710dd58ae35786b1189d502e3578535099a502c37755e186de1c7ca6755b7873256dc1ab55b187d211c2a4fc69d293d55e637095b0827f04fc2be51bb8a6a46ea28ec68b0a3946ee42f885d100e44648dd851c90fb1a9443e409f813e21729cbc5252bc120e628193968a3711dc28d46018c5e579441c8600a6071494315870683fb0a640fe489b9136211a416c2eb2af24c0a334c82d104a1f2442483af2bf619a2b14c6af099a14d4a05879cac4f52e4b08853eac4b209c4eb55e78c5e579ab11c2171555588616e86b7107d587e19e86d6ac3b19f428e561b907a1f0476b5619a35254f25dac6af0d622ed2b0bc5570c0155de3178600a87f50fcabb516b8dc245aab0ac2c704fd214e429866eac030b1c8889601075d584e37186e11b2d51763a1855728b958468d184bd2971583e20e83e6ac1b12d429f52e780de4b9ab05c481241912562408494ac130b74117554f8d3e553ab03c3e10855546e34f951aac0b162c02e8220ac0714542f694a8ac031c6c3e253978d524e5a260c0df098157fe07082b906e957f625e853eabf718ac1b091a2a9631a74a5855f9858e2be28ecd1d90fad2136163884c934f0b1c4d355f7a33e1472afac6e30dc2350aad5c5152b5557ce296948890a3207c428483586c252e22f2c8350bc957c61fd858aabdf18bca0355ed867a1b6aa96c2db2a5957ae1898356a7bb0d749ee8358abd30b1c33455e78c5a36baaf2c62f0d621bba8ccc3892331578e36f86e11b8d578631586feabbf0af411e55dd85ba46923c1c1f50e1a1e0c93455db840256e2aecc55f0b1d575e2928702abab0b741855189a3121b32acbc6e30dc2363a9f8c55f27e14e6e3709596937b26f43d082f90d0a19fc9cd4ba5974a186c30e8b82974b35343148ba4aba7570c1ab54f9a4d6149ca7c55d18ab218b43004bf78dc61b845fb55cf8d561aa45da55cdab9a2fec2938beeab9b14b42958be4ab97178c55954a38d3a528a736c62f1cd957261ac835b0122570aae3c08f01220d6aae2c4bd22bd430686085491fa9570e17882f3006d46661ad835901221a4c8cc51a58d424692a95d52b2b6557061c483c2ab7f1b8c3708da0ab7b1b8c3708ce0ab771204ad349bd90d226f2adcc2ad04c946661c4919906b656de15c8700ab6b1aa43558c48a32b0d5c8ca869aab670e2438155b190de467c89155af87ae1242ad6c481135d56ae19f86dc85fb084c17e55a98a06141c68655a78a4e53e4667520b80c6482aa11c52d0d5e18bc37753e58ab218f49f294229713185c5c44b6b8c462daaad2c52d0a06483ca4755238d521414a9155a385b60be2ad0c5e71b19521ea4386f0a5f714d497d559f8b96171cacec4bb22ed566ea03836f290d566629a86eeaa1b1334a8655978dbe1b8c6d1559585d60e5c1ac559385d60e5c1ab515d8a2a4572ac8c6ab2a45563e41e958d8f820edaac5c0a1092d2e2631086231711552e27b87fb101152f6a5e954aab130a7c3c854d1a9a219e4342946ca52744ac42f8689252504fe33f813ea1a7434c87184331d253dfe7bf86ceab0f1bcc6b555858a06141c6855583899a146aa82c52b2a0956060408182aaff085c55149cfa32e273aabec6c30ad61a6aabdc5350a5635daabcce2f06ad55b634a86912ad955de1ae8359056e0992a68c69d29a155d634e939aaae31a94ab85573842e2a82ab8c6a91add55be35386a91b0555b611c85ce92e31a744b8556b887610d486555698d2e0d5a894d1290d91559e0959466a9a3548c38b867f29a155962828d70aac70bac1c98356aac3186c69953c183c225528ddd1bb030e4f02aafc6a1279d55761b79136aab71a8441e499ba312266aaacc2eb06bd22361b7888caaaf085c54c5517aa2e1b228b5d16b137d55463d09550aaab08f42e555538c7a1ab437755518cfe0be2a78c1e129e1553e10b951aa677065c99d835aaa9b) (q (ReplayFast.packedGroup 6 0x1c840395725837a599ab91c61f2e4315547c9516b8c3245aab8fc6ab275d03ce07c80f308e524d60248934ae3b1b0c19b571b8ace183ab8cd0271ede0c14841552b8392070ca95571786aa50f48ca57158ace191c307531d85be4c72b89c31f0d355c46af285ceae1f0f8c248570d823a00dab85c38907815c2610b813eae0b1a6c2e791c12e095c1e32385c4a613007c984570585760c7c11e57038c8e4a32a0ec4bd28395c063239542adff12f425a937aace7073cb3956fd8d7e191c2e342e185c20bea941d283250d462e3548527231551c60d1804101d2028c31480a4815b0154056507b86f20b941a44f9f899a3e7a7cac25f06b60d5c09294709d8f41ec7ca8ec6adf7174c31a86ad231d5be604882b92d2941ee0d18ec699e341ec2cd901898f70a9c11a4c2799e231ec1bc8c26a80307fc1929400a863129ca1856f7877e1d3a1f9c03f079e124c1f980e700e95bd632a8659097a1c0ab79c2b904d5587625684288ddf14ac88c919f2c3a1bbab78d6930e052556a4289549e2b3c5475856efa6323c8601080809e2b3c840cf8f149da7129c76951f59d5e3a9475884a703e63b4e1e6842f23e93b1e769819d1d8d5bb621783cd03f2129c8fa4f9583423e52b75d6e7169e174c5aa56e9969e2b0c10b8aa8ad675acc33756e78bba175c5a54895912a038a3cac76f0f295b96121823f06364702b71c03901455b860888142adbb1584b6e56dfa2ce4e22b6ed66d2521098e10682629d173a2c28b8e84adb712d47fb56b983625ae2b6cc2070b6208fa941d28305955b5e36385f4adab0a748f156d3888e108ab68c3d1093e1052b67c03900e930ae35586a918555b3625595aead8f0074b6356cb85ca0d2a114c05d006e0ff411456c99d523a8c3bf8ea6ad8f00cc20356c183e608cab3ec04f0b16089a860d0c1217d49162af9244abcb081c15a823cabaf03f492d551589660f74215550f820a114c04054c9a7221054a4ac00f28e700548ea514585664a848a2545d8952152a2eac4a90c890c360318065061916962ea85a48a5f18e429786eea5270af4121413fa52619ec09f5293a5261b2a989c5270a9908a602e8228a60f12d424552bb8c5e523caf28c62925f0d84424892e871707ac1c583c68887110c364529d8d3a532a41ac525106a0ec2906c69f28b9458628b8fa4a1d3167c2cc909489070a6c8b040a987a2127c033808b036e1d0439c87ed24321cbc2419269031602a2820c06125393ed68e082409f1b0244046828f119d3d1601d810d033a03b40c9967d00e93c2e930842b2c0e00d418d824094a306fc2769666940b1294a2d49cb81fe01a40ea8a509387024415a80e2936f127c1e88412935b111c9914997821a06bc0c94991823e51c24a4c03b257525060db8142926f06fc9834935879a10bc1f8493188ca24b607f915490fb158430744f3867251ca238c3612bad103e354892c83f70d941d7409fad7e027a09ec567274d027e04f80db01ae151447e806f00da01ac49886df027a1a743528471276a217488c840f0a5a1bcc87490411f1a3c2cb6382a709e6532408581bd028207ec989440f827a24c4238809f01b6035c2a289ad003201bc036806b21d241047c68f45081e21f4a6484a70832042c0de84c98fb645cc0a14471926204f4352869d11fa1b7c00c809f00de01ac0348503132226b40be81d708e20ffc4cb89b70c4a46b2238c4710ba21b2c264854e827b23f4498813d0a5a525209ec13d138524c604f806b00d205f40eb8931140a04f64d6813c9263272c47e8503295a219c40f89ad0a99027e04f8914912f1884906409f91e626b406d80d70a8a525444b86af11fa04ac06b806f00da01ac012850321d241047c684f3013e065c7da91ef0ea6475c43e8e7d2a1d225e357813d11fa01b44a489410a061334820809f1262225c4a088fd01ae00940cb8fb5031624d4a9d915b2a2a24dab5dd48520e94e96307824727495ad6b6496bb2d6a5b0447e56c9ad6a23f428188f2ad8f01b40359041060a3e32b62c60909215b0e0c5926aad831a8c8c456bf8a2223aaab3d56709cd5af616f834aad7723cc47e852711f153262cf94c8813f21f4182809f29595ae607681e5245601d2b5bc43321a926b64d688fcad6b23f4488813d0d7226b6b5a89cb0a5626b2b5ac52d12295acea0686caad6313d481256af85ca0d8c18456ad80de01b403596ab8d8659e434b8336aad34e9c12f9568ad5314fc38356a787fe22a2b52c5c12c911dee0f9877b1cf9230e02088c2a6c306e49b045ff8c3217fab0bc6192c2d26fe30c89be814f0754053404381d6010aa40c45129014e060749380a0931b7c8244cb38dbe32ca601c6a118055a8e22d84be90e71a8443956a18dc6146293ec2ab24f947ee03191faa6f306cc9bc52f985424be2a4dc063293547d62cf91f500515a7e0d89666ad3b1de43938073000a08ca9b9c08726e5513634f944cad370b3c16680e2ad331afc3298700ad2f219ca7b5695820648e2adbc701057256dc1ad8125032d4ebe9d786caa83b0acca0e569387220e3c071569183c21532b47c6170c42357ab46c29505260b34135568b8a56210ab44c28507720d6a91ac0cd24695a1e307912d0b9d5a16b3682d4ad071a443498128ad03158c1fe858aacff1a5c3478330acfb1d64391567b8b7e1a6ab3cc6c30b95) (ReplayFast.packedGroup 6 0x3c32172cecf1f22068478c4251867a5232011c02302e31af42e8961e80470cd406980d102e2239401183a72b8d008e19a84c900462244046808f0ba21ae4a54964702ee23b421c825082e30cd4264889111be23a406980d106860b941b1839f02e2084c2e580231da9172e47481d70e32235a0b8c0d3066a03441a1839f11d2237c1b180c705ae241c7c640238256237c474802301a2035406380d3112a174446b82dd05f605c43cc94a922321e8c48c9407230e18ac2cc85c91215132606880d3066a024404785d121b20e9c36b869306be034406a854701a60e9c47488df1232239447d88f706c6539219ac5d106760cd447888bf04910cd606880d30ba20cec048808f2b8e0e2472e8693067e1b5a054c49f1161026e372809783c2563a041c0970106026c48985d11022035406997390cb200b4069823f01aa031c262890b049e02a4730424f8b32165c81940a98b363a3204bc0830136034c06385d10abe3f34b3c809705ae0cec4894097a8d6244cb9c80d501a6196c00d802d0ba24364ba1830f04424fc426c95d88107026c2e883350106025c048808f0ba202a412495c707120d741dc85cb0d261b5c4fe40a9a8ae020a04bc0d3018e006c04082d70ba202a2041c09b0ba2020c127809684a33b2c78a424f81a60344063801b010202a41d39603122502a6ad58912812f51ac00d802d0442233c04680911c3e025c70d826f1c41025e13882751c95020e04d9739012602340418091011e025c2648963111e25a4501898b2b8e517c4ba887b06c638ec7328e231cf639ac716824f049a0944075849f07a206dc08880a9018a4794240875d013a064a4b1c09b0992025cb9c80d501a617444b189f9130e172c32c91a293f3034c016855f0d7655524b1c09b01a600b42e889630d7227e42af955493f3468cb9c80d501a619624b1c09b09925ce471589630b97034c04d973901aa197c01682450b965d1a4b1c0d301aa197c500896313f218bc1b78e809c575ce406a80d30cb6525a43dc091011e399c73c8e3c8b97166c43d44c98b961322483c08d01223b7a2e5c5d128d6031c00d802d0102145411093d08993025c264898a812f023404895c70522025a264c9692b8e25d41b183ab0046034406a80c701a622542e8833513fa0d046784335818e008c06880d501a62254b9c855f0b92172c35f865a81370cd448389130ba2132404d4e1d9d4615e4757409b81a60344063801b012200b404785d101021454ad583a705ae38ac349809b1c3a0d7c0b9816d044e392476888909c571744063801b2c8e020270ec5d10db9241e19a85d11226204635e80c70036020428a95ec899352a40bc90d8874b024404783972ab10cd61d28e310992241c48589130b2e166c375830101a6023400d8091005a023c2e890d9047e089c7238e511c6e387473081f504ea204472a9361066a094a408c6eb062a1bf471588111cbd0e96264890b1c9a38c426489070ba2166c48980d301a200b419d83a5047e24644728e851ca939367188e398122023c99c4e318992241c7188e3910f539061bc91b290f7034c06a865d01a600b412280931cb6024443d8e610b2e18444fc4e319c6238e62cd890a9c6300ac06880d3005a091471881531c5538c6069802d048a1bac06a80d1102214fc72f4811811e38dc0db80931cb60f4424f802f003613d428b853b1022484c209842d0862101c72b487b9ca217f473044c981a60344048808f1cd221ec26486930d863972264ce4d1c6221ec7348595120e034c06880930122023c2e88e8b0b8a1a5c2b38e5d0602243c2648e8f09ea23da264c08f1c7217f474d84c91c8138e6048808f1c9e38e2745ce6901aa034c04980912661393673493f49c6338c443d8e6901aa034c068802b0ba2054c361832526dd38c6718889f81aa031c262487b9cd2244c2e88e4d0d760354069889f26dd13260db811109ea132443d4e4d811e0244aac85d10676393448c88e51d0b0da44744e4d803600b41138091011a388c7328e4d04ea034c06382d71f1939a648985d11cc7144ca544e5990f64ad47ac4e4f82224e0c7344e49921e3e3412688e49c3f387c724827b1cc5389635f85672e0d241e0498091011e3a147338e3d120e38944808e59140617f47278e8d0dfa3a2c4f053f581aa03442a34e79868e39e272cc08f1c7a02447338023005e006c73c95c9068e25d2727c0911cce024c74285fd1d1a035406993309c4b174435d86d7011a034c063801b012200b42e88e590676089c7278e2524370b5c1474e25811a38940488e6704ea233a72cc6bb0b2a034c048802d011e174411e85cb0d2e39641ae88f09cb3034c016823d1cb2006cba280911cce4fd490d91f8a7eb024473381f9011e38f40468e2501a6034413a93f504a60d0ca5549079216174c48357479d1a166472c5745844e393aba1c0d501a652a432d5741806a00cc17a57118abe5c42b9fc6e10c3620f2894c5e10d5226fe89489beae7b1584019825f274e4c94b9dc4b709155ce604880932649535620294d4ae6f097c7139735852603dc05757338dc2185caba42e385c604b417d54ef8c3e53ba38ac2870e2930062ee85d7180105160858144ae631aac789953caaff55fc5a0572f8d120be23ffc7d50ffd5cb630f813eae574adc4db5729a49a549ab84c6272e11029639780a4ae4f))))) (q (q (q (ReplayFast.packedGroup 6 0x5d1e06e8e1901720a94155829f1d4e3ab4754820703a2073474e8e9f1da25d16751803d247e4d36180823c9da347341ca941693c301bc01180e30562563a22ac1c703aa3a844f08eb8804f081c0ff82bb0ad600d4016801f1d1602040138eb10b6a1154210844d1d764d3c2c78e1d02fe3b449a68eca804f007c040842d040e3a9c75e82a504720aec0188595094e009c20c97452d123a72ba2ce8b1d420aec09d81b1293603c47548eb508ca4d541dc817e804f00c4b448e9d004e13d40ea8eb8ae87183cb8740279d3a13d475c802d004e038c964c4af1d693b0e1038ea703fe3a8c01680272592170410d8ec31d614b2601a802d004e27d475884f51d7212f499986fd03aa52ac9649131020d5c9e2e089f4ae0f0a64b6cd4ab1d515a260e881529cf3008cb028ead2c3e39e47535679a5865792b02c29d05565812b0fc299054a58167548ebd020a12c49535603abca3a9a961c2af1d5603f496155ed83fe4fe2ad7d1130d3544fe15e84bb0cb1272e15d80ff1d163a840d88e9b228202044e58eaf003e3ae41e6823f09ea1654459c8b3028d3c862298f21227d56ae2568eb4ab1f198c7545557860a4abc3be87df09de43c2aaac42d087e10941ea8eaeaa9b165475a82b51d4e0abc75482bd1d7a018c07080cd256a484c3318ebb0b6a3ac49658418a08b151475c4237837a018c182800d242e48a49168011046d0036005800d20893c7e11b87511e3d5526147826f1535543e084911ca9cb06c40d987719d3a0c94756421b8436504470c421b83ea084c2e08eb10b623aec2ca80e5019e00f421c8075270e1c843918eb3245e52ac3b88ea904de4fbc10d85f72b5e3872a59d2e11d7152ae0828eb4a91b3acca8a8eb09dab13d476a545f885a039475a80ff1c75515e75591f11d45504607f8eb4802b17dc1354013802600540a1875104654fde3ed87dd22e6475c0a1801104654fd689d8eb4a7af115c2da93eb08493a6e00d80c700463aec74d8080a6df01a407e80e2a6730c0419291ef1d394cc629f8eb8a5ff06cc14e8820a56b02241519216a1b708c495190db255b057c75552a382ce3aaa118c16504614a6e14d82a11d524ab4753513189624b82118c15d1d6a08c47568321065244c475884a71c8e0afc75e513187c244ea86dc185062a3ab475a82319d423adc118810501fe3aa40c283ad06720cf45818af70a062bea118c14f00d60c0405d849d1d6e388470c818506320c741888ea504623ac4b0383e10b2a4c6422384511d5e3aec93f872123d631ea118c0bb0186127421b849f094e3acc75e809301c60ae475381f9046243668ed807aa0673aac18c8ea487b30f649fb4f9d837a3e367558f1986323a7278ace9d29e63a7a786c29705320a6c14f8ea71d4a5b6475e4eeb9d3a059475b4edf84de3a9a76ac1531d393b4600f820703fe0a3ca878eb49d8f07fc7518ec7003e0204767c4531d693b2e7538ea31d520a3c1378aa49d8f082c1038ea70426033c07e8ea9051e09bc7638457089a3aec2c78e1d15493b1e01a917688ab11548bb80cf01013b0e999954c9c8f12947238eb89d37119c75a4e8fa4ba3a361df8eaa9d1705cc7554e8586323aaa73dd549010139e6af28e6986263aaa733d4bf06a639968f78e9e9cc301943a091d50fda00542434e5f811252ca72dc1ad036a4d9c75c4e578112022c7538eb30956501272ac235239647ac00097269ca3481c727c6631d7539362cf84a7242648b420a8015005139260bc8eaa9c8f127c7598eb50126272a4fcc59913f20dde000800d06ed38f605b81bd1d3a057471dc07b1c3138de9518e9c9c63388c7554e2d9d5638ae0b181671c3210dc75b4e2382be3a840d793e91d3d38860b18eaa9c3f008c3318eb51d520ac443545ad8b3e0f34253841a8b4f16b42d34de58bd2436a657c44b1c89304e86884331d21205e3708c128b4b549c40b85a492473b1c4914c27984e32bc1b18c6c99df31a467783631959305660a8c2506f231e260ac36f06d2305260bcc2706de0da460b4ca598460de463b45a58aaa169264fc0ed03c9304e37186e51949302e1a38256940f0f349f64a0389765a942e08035085528060d884ef028d27f608591fa93f30aa403b49f5897610aa4f7d44928860a4a4f0c4a9197d261e8ff949b12d3004c209435d86ba07341ab4963ac0a088a4aac0f922a924661098e2692170da41b78c12920f0dbc60548fb993e31441b18cd891db2ac4aab8afc91d318a414048e58d42258246fc0510101227e30d95788047008c44f8f9c8aeb15d489848bf811e5a24478489f8ba222fc288889e917f22fc47648cf8dca1b844b948bf8bc6008a0d2c8710eca0692458c24d01260234048808f01423bac7618481031625ca44fc3ff01aa031c01784c5115210ac23548958d4a470a3a3c69d2b1d150e4aa92c68047008c4f089ef1162008c44f89ab13c21d1c2a18481140e2254501474781aa034404992fe8a8727bc4f086e301aa0344046808f0dd6150c3a38f011f6638448d6819f118d22c629389c6912b008cb9c89f50ba627f4323887a8047008c06a802f085603540178023237e45da448c6bb0da9223e34f8de490f7024c048929a90231a4c34b85c48e8f187c30b89f52e72280a36bc6232821172e050849a89934cc430840838ba210e43a340238106008c4894335a7ae) (ReplayFast.packedGroup 6 0xd7c759808b004e3a942df8eb904ee10b42278eb700f61c8439291f7285a3ab40e881cd1d3a3a7c27693ff12810d7e0138ea504ee06b48b2842d088e3abc01f88631d7a0d7c1508ea70c1246021afc0271d4a01940d691f3010e3a7c0e581cd06bd218e15489f88e77083413544178ace18242e3427781be032c96584171d7a02ec2df8eb9094a3ac413b87338e4201ea2dfc0271d4a06b40e981d51d3a526475644178176030c0138ea5035a12a475c81d303aa0d7e71b8eac86470c147564277a3d647dc06180271d4a09dc2ca91f9046608d4753801106463a741828ead038e07547508eb910c612842768eb322ca113c75b432381be074c75c84a11d660f74b6242778176009c75281ad04ee3ab41048eb903a6526474e427783aa3ae4104c4a12a2a3aca103c0f101de3a847458e18835706b40e881cd03aa3a749ff87331d71054603c843f08723ad475785411d61053e0e281c31cca3a72013c027029e386474296a4829f053c01381c51d4203b40e58e9f03a23ab406580dd00e61c84394922f0f2e054411e95e503e207fc7538ea32072094c94c8ea882a33a14013414f804e037406b80d1007a00fc7518eaf03fe08fc11e86c3064605441ec40279d3a053c75e82091c32081c01381aa841739a475642079d3a06b406e8e19035603b41058eb7082e051c8b9872700f601cc2208437007a3aec75890ad1d45053e0a78207041339244e54207840e3a740eb820b02f9081e0ff82071d4e08240658ea10386071c74f835f1d5a3aac1a396f71d4e3a8c754828f04de2a5a0d5cea1038e3ab40e48eb903863a7c06e81ab047a053c1808ebd23de12a415587530e761eec077927c83573a840e38ead03863a7c6e68dcf041207fc1038ea31d4e0d7c1a381eb141e2b7c0d587670eca1ba43e38277152e514c147420b9c3203b42df8ebd029e07fc1038ea31d4e00f403987210e5247dc3cb8a031d5a082c81c9446940706b40e68ec327fe050a2dfce1901da06b4ba2802714060004001803d23f63a8c14f82a50b7e3aa47688ea69407009c07681ad140601cc0059444940701840d680ed004e48fc8f98e9f0556073475644179c32037475b84ed09de3ae475881cf0392105c5018e9f1d423aec75e80ed215a009c91f803d1d45272eb528e8b02fe0c3c18d89cb1d8e0f840a793d71d7a3aec961958e93973a2c0bf8eb71d3a3a8475884ef16523ac4b52831b061e0c4c06e81cf2e96081ca24946f029e159c75e89cb0b895d2e0e78e9f1d5a5d3c75356a581ba08f4af282091d8e3a9c75896a51d3a3aac0bc8eb709de5d2c0ea81cf1d5a3a7cba7c35f068e2b92ba5d5e501ba08f41048ec71d625a9474e8eab02f23adc2778e8b1d422ca675c854916515a9675381d10396074c0b28ead1d3e0d7c75c8eb7068e13ac57251d38eaa1f7c20c49cb894e0c047458ea101ba3ad423389cb1d5a474c0788eab1d520ce49aa414f81ba08fc2d896a51d62053cba5574da2ea051a20bc1d303aa072474e820b1d41053e75d80dd047a053c74e841709ea3ae40ea81c91d423924105441781ba08f40a78e9d1d760c0411f8595035a051c3aa91730fbe1c9c7248e19087201e40038416ae97037411f85b11d765a94758823d060216540d68eb7086a053c74e84ef028e1d548b987df0e4e105c87880071d5e01e475a91411c315d268788eaea88f3aeca238ea88a7313ac50285392e8f204c3ed5745894e128c7588eb51d665c3e2279164a4fb49f475456c989ea106222ac463098d009e31583010196037411e95e5048607fc7538ea301120a94b648455004e3862b64c3012bca3a9c152808901ba08f40ff8ea3003e090c0658eab2d92020476381791d623adc2778eb52282119c75795d91d7615e459556c99c32082c65f8ebb094e16d47585447819616c49a294490525474e0d682ab094e302c27a8eb9039e3a7c9ff808723f5302ea4d920301121f660078ea708361654a2445bf84163aec70c80ed01ba07fc856943b1d6216542d88ebd094e10449fd8eae8417474c1058ebd1c3203b475681ad01be037403087d906024734751803d252608f4af280730b2a16fc2e081f11d4e1c8439291c11d620a8c95a922f270e12947598eb92e1e073c2fb8c0b1d3d1f661058ebd1c3203b40d687d91d4600f491f80731d3e1c840e791f71d72051c27a84ed1d623adc2e09419089e3ad23ecc20b1d7a38640768ead288e3ac421c87d900f63ae439081cf241347dc73251d384163af470c80ed1d5a06b406f80dd1d520a741d6826506020e0490486eb0f761e5c9bf92d3068609b4896865d0cb63a9c2e085f7068e3ac4b648e9f0fb2073c75c42659c323ab41d6829d01da4c5c751803d250609b41378ea7040e448488782651d62165430493871d65082eac78e1901da082c74f81cf2e8e3ae425491d3060247347518cbf2e8757940448ea6a3a73ab475c80ed035a48243dd927c870303b41d691d30701511e06e85c128751f6607681ad0196037421c84f5094a1f6414e82a31d523a9c947c28505a9082eba381ad1c32021c1058eb10b2e129c947420b810e5d1c06f862b1c32511c01a820b03fe081c751842b0b8632fc8e084a32e863acaa23c1112e8e037470c873b09463ad4759974507ba06b406f80dd1c324c5c18094471d5e111c8bb473b8222021c0d680dd0e75)) (q (ReplayFast.packedGroup 6 0x1d043f687eb0eba0d8408480311d723b4c75985171eb20d1c7538e850bee460624383d110813b4e74f84911d3701942fb860910ff5904753481390263ae4252884193ea3ac2409c9f51d62210424f8eb28fd700cc0908123029e1c9c08f8e9f0372021c10585c31d4a01942ea80c500560094013849d01c6204c75c877906c200c43f58eb1093e3acc420859523f23a9c3048e849083196432e86050dee1a6a409c4a51d621fae2db945f265d1756012802b004e03940c9ceeb01c5053e08f8e9f03720d842e18ea50242082c0848025005600c40138ebd029e03940718eb5095a12bc2558eb11d723acc2cf86ed0a2e21fc2758eb7032621043f585d5197214de2fb8e851d4d064e75a84af1d7212ac759851701761d7440981930a6e077c0b08ea090ff50ccba3887e829f3af4769811f1d3e021c10581b90b863a94032911b0e7e2054019814f1d723a6c2cf85991d623aec8a3ce7b1d693a6e376820b0baa17dc74d414fa23600cc9948eb11d56170c752859f00ca047c74f8087041606e490b87252426058c715814f1c31446e25384a329193b4e75e85c31d4a019408f80270b2a3b4c35f8e9b223612742549044a23717dc2ca8ebd1d3e06e4043820b0e7e205432286ed1d725bfc878c0270a8d3a6e08f8e9f03720d842e18ea500ca048410580311d353b4e2ca8ebd023e3a7c0dc83610b863a9403281230242082c018869b0ace3a6e7428ea703f20d1c74d82570bfa3acc72f8ec7806612742484e9b810e082c90c8739094e128c75891811d653a161ac826a8b873a1478f45bb8b76170c34d4015890e0d0c00a420b852e00c4763820b0479086e75a80ff1c3210e403d420ba1e23af41058eb104363b1c084802b004e0c04177911b0b2a191c3248ed302463a742a38eb927063acc3048ea71d363ad288dcec7052e00c411f50f19d8e0a5c018823d0556446c756420b9d8e43c41058ec700660aacb938ebca23739a476350f19d8e0a5c78fc0310479086e76382970062086c11e4ed19eb23aca10dcec704363af4155820a82933b440a4421b84363bae2588eb49da345d44db421b9d8e0a5c012802b0062009c0718ed104d63a9c1518ead047e086ca2b4ed180560a5c0128ec70066007401895c31da208fc769c5b92cf53b46019802b004a0074ae183431d8e0a5c0848031004e048c0938e9d09223a7c7598ed10b2a170475883591cb252ca768c2450cbe0e5ca3795589d8f00947528ec39d6a0aa475e802709624a6a74dd61f05423a92747c1bf036a3a7473ed2ad1d4139ee22893189ccb0bb4ab6957c87030aa427a859f1e3d0c4e3758ea103620c040638ea9004e01c40838eab06263ab4b02838082a31c843ea8723085a4d74228845b1d5a3ac475782a7079a054475381f9293a042473282b31d7a129c2cf84149ccb0544753935d1d5a1c84917802726d209b4934825318f70d0c594d11d1d3d05461568150898316542604a039d1e3a82436c4bb004e0acc9b7801b004621b475d477d9d4a07cc75880290efa48b43ef8a0316523ae427584f51dd5280e25382a90b3e01942d6841b1d5e003c0288a031d722ca64968eb494073a2c75081b5242e03940404a0188ce041401380691d3627e475e808100424db475792071d46280475281f314064c647584a03925a3ae476980291d6e1df40b287df1d3a13d42d64a01820a119caeb8e7b06723aaa4fcc2b32471272e0768074928318ac75285951d56451ca0f82ad04da5c6c75388592dda17f475796cd1d65001e3be91eb0fbe1c8420a800700f1218e15296628b7f0abc4f782d48983167ca248ea486473aa475d86631d7909dea4d84128357009c14b829f26de3aa2013c0271d69053e03a80070829009e0a78e191d163a842df8eb704ee1d544318e9d004e3ac422984c0804f009c7528a0103560c8a431c14f1c4238622dfc14f1c92386213bc7df098216fc75d814f1c32009c752842d08ca114c22e8eb71d623abc2cd90f109d613bc13b8eb88b7f053c70c8467098109de0e98e9c841312944318eb0829f009c7528065035a053c75d82091d5a071c0e881cd03aa3a8474e8e9f27fe3ae4076808704ee16fc75888631d564d742118ea91d5e0a6c01f91f290c712a42508ebd12823aca2dfc2091d5a073474f8087038e3a8407681d51d72074474e93ff004e3a940d680dd094a13d439a94b52cae45cc75482a10e4e3a9c94381511d4509de216845b08a23abc758803f22361cd2104c14f1d76009c75281ad01be032c06e82a704ee3a740e581d3038a3a7c75c8ea1010e03b41048ea910c6272c3b485be9397009c7528065035a50bc4108eb30952129475e8eb108a225061ee8e4490c70eac9aa420984ee3a740e28ea101da074c75c814f1d7606b406f80cb075a08242dfc1e90a920d7e26384631d6d082613b8e9d038a3a8407681cb1d3e021c0e98eb9004e3a941538065035a1da43b788212d3a12942ca82091d6109de0138ea5060a06b406f80cb04ee49b40a38e9f039e3ae427684f51d6e4a2475842778ea6475c0138ea5060a06b406e94991cfa4abc0778ea31d4e3aa40a8c28526d1053e0138ea504ee03b475081c50386071c74e8e9f1d5a0c140a792370ea645cc00291d70e4e05442ca8c7a84ef09dc0138ea5035a0d7c758859b087253241538ead0356477403d435f8982) (q (ReplayFast.packedGroup 6 0x7e411991eb0e420c0a03bc3231d4a00ac00a8e9d0b520c14756820b0b6e16540a18605004e01dc1838ea880ef170c70c81430b6e16541058033040e1d4425d9177085a0ddc03b47519d7a198c75d8033228d181615882b71d523a9c1038e5e864716dc2d48301006217042da92510645050e0a18e190b8700cc9fa4143828602ec24e80330605050e75a8033093a042406080151d3a1c848fb814322ee009c2278eb709da4cc22dbc0332b5610aa2d4d5ab006645dc21685b722e61c9c7678e190b523aa4103807a8b7711442238ebb24fe3aba2dbc0151d3a00cc01385bb1d5a170c0d881b71d423a7c0928127085616dc75a94091d7a11444f08eba8b87005474e8109028116ee00a8e9d021206f40a045a9802a3a7408480330b520acc15782b1055a3af47528ead1d4e3ad48bb84511d76166478d91d70ea64daa2d9c7511e3516a60158537804e0c1e4358eb483770abc0a7c0312699048e1808240802b00cc0dd8ebd0246210400a81bb1d7a0acc75482bd1d4a019408f8e9f057e3ab415c8ea7068e07e4103814f010e082c0848eab02c63864715815f00f63a843908727075a48bc3d9875710421dbc1bf81e904ae065424f89ae824700540dd8ebd057a3a9415c8ea705663aa410382bf1d5a038408f8e9f024604842ca85b7060e3ac20ddc01503763aa415682af1d4e3a9429b87750b5216548fc45a98a6e1dd400a81bb1d520abc75282ad1d4e07e42d480291d6116a600a80e1006610aa29bc11f1d3e00540dd8ea905623ab41568ea7068e0abc75281f901c2082c019921904ae17dc2fe84911d6506ee00a80e10246048401981bb1d4a14dc75885bb085514de0dd8ea5040e388470c84a71d56047c74f814f010e082c018831904821654715870e889b081c2cf840b1d46394475a430380f610b48bb41bb806606ec2538eb51d6239ec72741bb845a081c00a80e10246048401981bb1c32198c75d8eb5240e119c75191710ef906ee0a78065023e3a7c043820b242e0054070803303763ac47168e4c837710ac8bb8595085a01da0a7c01501c2033408f8e9f024604841058033004a00ac05b81bb035e06e475c8ea11d5a4ccc74582bb1d7a3864752814f1d6250c421684c71d69053e01389e11d7645bc215401580560094013801501c61fac29b8eb1089a3acc1818ebd0b8600cc0a784a922363b1c75c8eb50ace39ecb7e938a829f047c74f81af0a6e3ac42268eb3029e1654a8a414f8b863a94105802b004a009c00a80e301ca14dc758844d1d660c0c75e814f1d5a048c09080331cbe3a9c248860b0d36387c75d85b3085514de1818ebd00560094013801501c603942e18ea5023e3a7c105859f094e1e02226c3031d7a00ac0128027002a038c07285c31d4a047c74f820b09461134758859f0f01113622683031d7a009c00a814f1d5a048c090803308561afc34d85a91c3e3aea226c44d1d620c0c75e84a300560094013801501c603940a78ead0b863a9408f8e9f04160424019842b0b2a14dc822444d86063af42e18ea50b3e204a181c44d002a1974013811f0242048c0a78ead10fe0c0c75985950b6e204c75843038c0a1824181869a90ff113400a865a902700ac0128027002a038c07285c31d4a047c74f820b093e1e063c081af0fd7502475047819c5a532229bc065010e06ec8e580c506021d741d483431eb111360158025004e005407180e5029e3ab42e18ea500ca047c74f8087024604841058109006600c437c86fd0d363ae40dd844d1d66128428b80c50e821d743f68f59068614dc1358ea71cbe165432c45378bee159c8c0444d8c0a1242181c6f90652397200aceb506060054753849d019e053c75685c31d4a047c74f820b005612b496d84af1d623af475c859f0376397a181c5c31d4a047c74f85d51d6a3af425684af09563ac475c8eb30b3e145c1818e1901de03b47548ea102c23adc27589411ad10c0e74f8eb509563acc2578eb90a2e12b475e8e8b1d4203c4754830314021722181cea51d6a12b4758859f1671094e9ae8eaa802b053c75680151d560c547114015802a12ac75a4015823e3a7c043820b093a170c7528065018a1d743a087ed002a04240188eb304a609ac1a18f590605094e759849d010e082c03287410fda485c39285f72786094c28b8303a5923ae2129c49d0066007424383d1079e3ac47578407085a113471d4015893a042401884bb097a12dc7588eb91d66145c7ac83d10029053e2e18ea500ca047c74f80870242082c084803106c206e40a785d50fd61d74129849d097612f425b87411d623ae475987ed0a2e3d641e883470a6e121a129c14f0baa047c74f81b906c2170c7528087024604841058031004e094c2ca85b71d620c1c7538e85060617dc3048eb91d66129428b8e60860f06e4105803303f20d1c72f91f9093e1dd47599219092217dc12b43039d0a181c91b869a84a7053c2ea811f1d3e170c7528123024200cc4098ed304a63acc74d916284a700cc0a78ed30baa047c74f8087041606e42e18ea500ca048409188130e7e1e143f587b90eba0d8408480311b9a21fc742865f1d4e1bac37b81f9068e4d84129869b0f02065418383030aa61874b50487f80ca009c2fb92370d36181c43f52378dee151a769c14f0baa047c74f8087041606e42e18ea500ca00cc09081231026) (ReplayFast.packedGroup 6 0x3ac42508eb307ba12749ac813b02f9031608289f8805700ac064849d098900ae03b802700560acc9484077801a00b400d802f0126008c7598ebb093e3ac42d78451266d00ae7508e191d5200ac24e802701c601dc75280c502860c4c24e90f082873ab41d68e19005602ec0618265262e3aec75185b12506443c76f40c5893a009c9704077804e50ac75686fd093a1512015c2bd057e3a94a158eac801b00cc03b8eb1001a127424f8546804b49a413682d2802b12d48af400d801a3ae401393671d690036018800d1d4a00ac15d934d001a3a9401582bb002a3a740df80771d6213d40128e9f024e04941058109006224dc3aa87df018a48a4044808b001e3a9c759841b06a61654a5f82450c160c9c34d40c58062050a015c00d1d4a00c4756802b018a081c75482af0287050c2ca823e818b3ab40a780771d62042400a8e9d005624dc3aa87df2402003475281bf09ea009474f812500c6082c0189229256a003c753841b056a165406282451d7a0cc436086ed1399053e03b8eb10212005474e802b126e1d543ef9201001a3a940df84f500c6082c0a79229256a1f620a7c0251d3e049c1038ea9055e5b942ca81428057003475281bb1d52081c18080151d3a06fc03b8eb109ea00c4120954d0479003600a8e9d001a0c1410d8eac801b00ac75480771d62053c75e859f046e005474e81bf09ea082c0848143001a48a210dc21b1d4200ac75480771d62053c75e859f046e009474f80151d3a082c08483011d560ee49f38ea701120c0c0768fc51c310c0e0df84f523fd086e0158ea900ee3ac40a78ebd0b3e086c11bc0771d62005474e8109055a0ac47538ead060a16cc49b421b802a3a7410d81431d6a0c141298eac843701dc758814f1d7a167c0158ea9002a3a7427a820b046e3ab475583b924b9053e0158ea9002a3a740df80771d6213d41058109056617548ff80c580660312014c59f005100ae10380151d3a06fc03b8eb109ea082c01980290b3e3af401580c58112022c7538eb3096e5b12015c0151d3a082c0df80771d6213d408491fe80534e44a4a841a804b01dc75880151d3a018c1058087036e031475283811d520c0c1038595004a3ae427a84a50e821f7ca39841a804b00a475e814f1d5a1bf401583811d52086c012802706464afc071414f87023aa40628ea5002a3a74182814e870300a475e80250056009c15983232956038a191c0291dd63af2181c0291d7a3bac7548207002a3a740db820b010e018c1c087410f7a03147528303060a3ab4180821b00523af40c38033003a00940158027201e3ae4226832300ee3ac400a8e9d09ea06dc01986eb0a76145c2a3c48b1d65113603b8eb1002a3a7401380291d7a3aa410d83030602031475283051d5a403c75c84f5005600940718207036e082c043806307021d043de87390eb20424019844d0dd614ec28b96c51d651136013964f075218241a18ed08703005474e80c51d4a0c0c1828ead06023aa410d80291d7a061c03b8eb100660074012802b004e1274252849f01c63ae475986fd20121824191c3a92b863972181cea90436031475280771d62005474e80250056009c0a78ead0606127472380e32812386442d8ea086073aa40a78ead040e00a475e80151d3a06dc04380771d62082c084922909ea4c8475c414f8436081c0628ea5029e005474e80250056009c24e80e31d6a03fca048e1928563a8210dc20700523af40628ea5002a3a7403b8eb10066009c07082bf1d5a0c140a784a5093e3ae475984910c9e151a014c0c51d4a005474e81b700ee3ac4105859f094e00a41818ea9040e086c18286051d590c0e01480e100ee3ac40628ea5002a3a7401382ad05623a9c75681f9060a0e04998402980ee3ac40628ea50b3e005474e8109004a00ac013830300520394103814301c63ad47548305095e12ac7568eab1d723acc1dc92f71cb100a603b8eb1094e031475280151d3a06dc043806304161cfc8eb83231d5211340148e1906ef00148f94323802a3a740628ea504363aac1828ead07724d5475a430380ee3ac425380c51d4a167c00a8e9d036e021c10583012396050e03b8eb1002a3a7408480250056009c07280e31d6a12bc2558eb927063aca062c031018a050c10389e51d51050e06281430062048c0a7414380ee3ac400a8e9d004a00ac0188027093a129c2528ebd1d723ad415e96952522091407180ff1c320c4c95f40c58062031415d8e690479031600a81872d0600c40628ebb0286081c75a8ea924a20abc500935505de0cc470c83bf01da3a820a1c5951d5a031475d85b11d7a16ac0a1821b80ee3ac4253814f802a3a7404381b70212082c8fd414380ee3ac475e84a7002a3a740db808700c6082c08480330062009c18081bb1d52081c11e95e50e721cfc0708ea70eb220541a3860f09223acc2fe8f590c8a4b3475c40c5830e01dc75880151d3a009401580270ba2050c15e85d5018a12740718eb52812086c08280ff1d421c8475491f723de0c0413240c5802a01dc0c385d102860af42ea8e9d036e021c758806304160424012802b004e2084062872122e6053c49b8eb9097a086c0714143ad0620442e28695025101de2e18e190b6e16542d48301002a3a74105803306463a941828ead1d5601dc05b81bf036206dc75c8ea11d3e12e41dd93e71d4e)))) (q (q (ReplayFast.packedGroup 6 0x3a8c767928a804b048c75d80250b2a165c75881ab9d6a03fc7904025804a3ad48a08e491d6e06ac19591f51d450cae75a80251d62129c0918ebb22823abc21883cd082a1f748eb81ab1d4a03fc7288ea904de47e4753426f855a4a3a0d5c32b0f5e009475884a702463aec75a91411d5e10c41e684150fbe03fc0338e8b1d42512475382a504de53943a082071d520abca21823f035659dc16a426fa8923a9c93c92271d520a3c751826f154d0cae0128eb1094e048c75d8eb522823abc21883cd082a484c033862b00463a2c7508069001a009c2e483d5009e07fc01b85690b8a0cac3618e9d239a57948e781b11d523a9c756820725690f563158123004a172475d8eb5228257640d596792b1d0e0e14f92168357048c75d8eb52282387475180251d62129c7578431079a10543eb921901fe008c0138ea71d9607d495382af09563acc16a826d10c50096ad581231d76008c01380251d4a06ac75480fd254d06ae0918e4e804b048c75d8e8b1d42009c01281b31c3e3ab2012c1231d76563c0918ebb004606ac034802701fa1cdc9b78ea705623ab401283051d560df60b18e9c804b47e43bc87b9001a009c1be80250f6e31ec1c14025875647e43ba921903f20da4012437d801a009c3bb8c7b06f90c4e189911c846308c40a9412382463ad21c0c4570b6a4fac21441238246280475441238246119c07f96ee82473c3410385d100323af42338e211d3a3a2c750892d1d7212a40d88eb122b213d400f805129363abc2d683cd1d4a106c2ca812318150d7e0df81c10ee10c9e01394ab254d0c4e1a1937e84e73a740de8e36846b15842c8414f807a0a7c103943100ea3a94390806d245e053a0a8cea703664ad20a7c027053e4fbca188ea713863a9200cc27301fe38640a88ea91d7612c4755801906263a9414d8207064e16542d78eb1046a3adc23186d30bea053c38484331d5e162475181f3046647ac3909286829f053c75c802b02ce3a7211acebb0b5e3ac42ca827301fe38640a88ea909623aac00c83131d4a0a6c75082070c5637346e783d500f6120c3908729029e47ac3cb844d1d7208d41d583ad06023b9c756432784e603fc70c81511d523aec2588eab0032033475082070c5637346e7865d0dd60c9c3da8eb700f61ca43cb835f08a2116c7588eaf08aa3ab49908eb9029e06d42a4853886bf2c442f9833f02fa0cf45798ab302762b2c1d682dd05f61ad491d4327885a0f542f986d31d6d0c4e06685b10486197418c83131d3909ce2588ebb004e0c9c75d84b106be3aec75581511d520e0470c829b00ca00647508207096218ac0138dcd1b9e13fc1ea807b0e521e5c211845b1d5e00fc13984551d5a14ec07184c1011e06bc74f453b80d605f2260c4b1004e038c72b807723e5113622682ca88ab4b4c226c623261909ce3158dcd1b9e0afc15c8ead1d4e4b4c139930c884712c42634381a2b205e4233914900423adc0b18eaf1c8a3a74758842f09de2c22193cea5057a16c44f9401986063adc0818207096200642118ea70e4248bc1c08ea5057a0c9a181c1030605108e7458e19096201ec1eac43d086e3abc75885af26a50e0601391eb23f24abc2ca815f1d3a0c1475682bf077619642fb92f880333a2c70c81030962009c04882b92df24b0403780191d3a3ac41ea8eb709de01ec95b838087ab118ca3a4381936e3acc81a86090b2a5b34ba44327804e01b42d889c3287619647538ea30bee4fba191c3d5195d054675d84b1020a0c8c26185b11d4a280470c8595085a116c757803f1d5651a49ae8ea11d5a272c153872102a247acb608ea286470acc0828ebb0962009c4f98ea51d5651a49ae8ea11d5a0b540d982a7098610b4233845b1c323abc076803f00ea0544149873700d638da181c4b108a9099675683ab24f5095e0768e7c846f008c1038ea91d6a009c038800710d63ac40768ea11d3a08dc2778eb702ee3aaa11bce9d0046081c7548eb5004e01c4003886b1d6210e405d80b7017208dc75c929100da3a942cd801327ee105211bce9d0046081c7548eb5004e01c4003886b1d6210e405d8257046e5b24036859b1d49095e21c87db0fbe45cc3958735000601e2122ce8d1d41001e70c82071d5202ec15982af055a3af47528ea70b3247e41228eb10872001a122ce1901da3a849568e9d040e3aa41578ea505623ab418282b31d7a16641568ea723f247ac390877922e63ad405b8141000601e4216843f08463aba11bc02701ca3ad401182071d5227e475e886b01c63ac4255820b07a23aca10dd22f004e0aec11b8ea70bfa086c75885b5215a3a8c9f78ea9047e00b41834237a3ee18ac23b95e528920c04192937b1cce3a7210dc2bb06c20f4403387e50f961f5491784a3011632e42fe821b040e4fbc4108ea32876473c2ca83250c8a106c74e81b72c51086e25187cb07a217f42428cb906c21f943ea85d11d52086c2ca8645083614d435786210cde46343ce421b8bfa0aec8fb922f001a009c93c823f03e2095c1a1911d26723a7a0dcc3d109461f5420a859f1d4a1654033922f01160034013821b1d4e17f40dc8ea9055e08fc0f8825706860d1c59441b9840e20840de81b91e29086e1e884a30faa130420a420b88724fb2104c1b5285d06ee2288ebb0046009c435958e829f129475884510411050e0158eb9094a) (ReplayFast.packedGroup 6 0x30400c802301c60ae4753808901b2485c72f87250b2a4df42a08eae81b303040148eb100de12b401380190046038c15f8ead05723a9c00a8ea502a206cc06c842d1d424abc8ed8e3c818300a475884ad0182130a0a8cead038206cc75c92df1d41030675e80291d62001c2288e4e80ef00a4758806f000e0054752829b004a38641038027093a03041398ead280a3a9c75a807702a23af42a084a31d5e3acc01f93d900e611443908ebb23d616648fc4151804e00a4758806f00ee3af42518eb3093a001c00a8ea50536081c0128e19018209cc75694051d4e16548fc916523d61c842dd407782a23ae400380151d4a0a6c10380251c3203041398ead00523ac403780772665054600380151d4a0a6c10380251c3203041398ead00523ac403780270952128475a8ebd1d660afc90240c1801a009c0d54029801a009c0a880c1005206ae86d815282a300547528eb5029e009470c8007053605441038709086e3adc2168e5b1d42058474e81bf25be3ae20a8c0151d4a3ad40a780070536009470c8207001a009c0148153060239520a7c59f0b36006475e40299d6a001c00a8ea50536009470c82071d3a053c2ca80291d7a00640d584a51d7200ac79d8eb48053009470c8007002a3a9474e8eb50536081ca1884a7005210b427a91551d71053e00380151d4a0a6c0128e19040e01840a78ebd0b3e129c3d7837723a9053e75a8007002a3a9414d80251c32081c00c859b0872454c75990351d4e43648fc40d9837a08da00aceb501b2001c0a7842d056a3a9c04482bb1d5a0af475e8297040e009470c86631d76114422d8eb11d5e129c01f807520821c840e081b303723ae475080151d65053e06c82bd1d7a001c727814f25663ac20a7c1512806036415a8ea7057a3af42fe815101c2001c0128e1902be3a8c965814e82bf07fc9fd4151804a3864757843302a2036415a8ea7000e0b040af92272a923a8a0afc0251c323abc219803f01b20af475e84a7056a3a9c04482bb1d5a0a5c0038207004a38647ce904082a3036415e8ebd094e03840038207004a38642ca92bd08223aba06cc06d004e3ad49028eb302a2036475841519d6a01b401384ad01c600bc0118ebb0b6a11449ad40d99d6a01b400380251c32009c06c8eb9095e270c0718ea70046006475e85fd22aa10b40a78ea3287621ec48740d99d6a4d7c24f808b1d6a01b40038207004a386406c8ebb00323af414f81510e1e41042ca803d28763a8a0a8c0251c320704756821b0e65036600380251c32009c01180e309623af42cb829f1d1e454a003ceb51d52001c75d80d9024712b48d840d981b2001c75d8eb102463ad400c8ebd02a2130c22d8eaf079a009470c845b1d5e00fc21684a7082a1f7c39581f882a3082c0038ebb1d6a048c75880251c324af475784331d62001c75d81231d6a4af475783cd00323af425380d9004a386403084152426094c0af82d71d5a3a8415680ed02a1057e75880071d6a006475e84a71d76048c06c82531d563ab4263846308b6057c75b8eaf1d3a13bc1e68305037a22ca11bc3011c623a72105d25b1d49048e758800701b212740708ebb1d6a280c0128e1901da1044b518eae81b3036475280071d76048c3a7820a846315cc2f8412381b23a940038ebb02464d14105cebd0b3e3ac4a408eb483f3272c122412381b23a9400382cd02463ad20c9c62d16b5048e2ca8ebb004e006475e859f1d6212b44358451005e109206cc5950b7d001e0128e19001a009c01180070b2a036475283272886064c751803d2b563ac42cb84391d7a01d425b84bd0e423acc75c87d5136e3aac27a8f191da903660038023004e16642cd8ebd1d620acc97340079d56001c09180d924e5048e0128e1900da3a9403582371d3a1d24756400782463af401185d1004a386401381f904163a942e482310e6e038c7538007056202248fc8ead245a47ac390807b004a386421f84411d5e3adc2249745285a3ae2105c1231d7a008c0128e19004e4a9c24e82571d6210e475a84ab095e39e47598eb907a2082c3ef872b04ca4734751803d00f109960128e1907a2082c3ed87b9011610e4157830106be1c3c07682371d420c94132925c84af0abc011853683f3008c01382571d4a0c9c15794431d46064c15481f8860f470411f42a9804a386421c803d093a0034013938700ea3acc39084b50faa3ae420c96c91f1a3b5212bc1231d7a008c0128e19004e0aa4118873701c63a9c00391f923d61c8412b8eb1094e06aa12bc0251c3255540128e3a84630aa401180251c32009c070849d032606ac0fcc3071d6106ae21c87088327009470c8257046d048e011832a804b00941ea8ea8804b50440c9859503563ac40128ebd02463aec0118e8b1d4201a40068027040e3ad4258914101c63abc14b82bd05720afc2188ea51d4e3ab4724808903f206cc75b91d52aae08c474e4193a82206ac75881231d76064c752859b004a3af40118e8b1d4201a401383d51d523ad4258914101c63abc15c82bf08623a9c7568e49075a3adc57f955706fa0f1a1eac0251d7a048c75d802300d20cae01380c51d69064e0128ebd02463aec0118069004e0af4a088192835750440128ebd10da3aa425d81231d76008c7458ea100d2009c0718297057a0ae415f8ea51d4e3ab40fc81ab0b2a08cc91687932072)) (q (ReplayFast.packedGroup 6 0x54c21ccc3992b6d19ce3718672913712d48f3487f894a595a436c6a11379180630b860090c7188c4d3484b8d425882420c38f2bfd20563528fd29027341468b852d1a1d20461119275044d1ffe07a938c8fd71a743508bf88fcb111c98747dd836e5b823ecc241047e0c0414b91fa8e7f09c4b71460980c606f439f42b9857218249d147bd8862281a3dcc7b9182610dc2178e828f734384865843d1d0d1ede347869706311ed673a87b3a40e427215dc2bb048516ce2d9834e8f2f14b4a4543098f4e0c223c9c52d0ea11e362898e988f0320f440d930d272e152a3bec63526191de634e883c8eef14b47204775a49652b23b8c47525fa11ca3acd155095e032c2a2475183c2150a3a4c1390802139a39bc6210ccd084611c82108e671abc1b49267290a1e72387c6c12b2a0bac1cb94f48e13062cafb4681a81e1b2a322c6bb27b5186631187168b0b17ac8ae433b8bce0cea102c2050b0a4e22305d5270c0b3e5c42f45fd8c5e18d46e045db9b8a18b46e345d581421e3414145c38c8e4dea2dfc629107916ee309860d0b6f0ae432e45b59136199a0a1c635028516ce04492308b5b5d041f045a984c20842183c33106660aec18345698d7222da22ac4550e05151e8d783088a771aac29cc69d249d14de31582790e0d147636f95e089831a843a186e910521e84b97857c893b140ca56449786d21bca246c3390791120e23184be88af16c4949445587860f04a0e8700889b22043d688070a3a0d2a212c3e122ed106624990bc882b18bcb0b4403894a152427584130ffe14221eac6bf0e050e0e976870281771f5c3918413017601d21bec36306f233021bbc57900f2411c1fa435f8956122a197c10d12910cae06f94368153022c05443278e2e1a042bd432584be5cf4a8f431d8c4a186c6df43138232065a145c28b0626144c6c4431385160c4c2898d6286330f84213431386260a2c27f83150a2656ec6d243158a2636d2189c28b0a26371a145c28b1b4636cc2888d2b1b0e1aa4a83428b8516498c18984df1a8e13fc2888d031a76462c2f083151ab10c4e2408b3e85170c4c14583190a22347a18cc313051613fc2888d1725e23432145d39b0516185c26f84ff063235642f084ff29450c6618a963d12e10c562e885db0b16157c6ae428b8d3a4e6c27f861b16920a2c38b88611ade1aa4a7b428ba73613fc2f1861b0d3a0c5424b828b0cfa25c2145c61b0516067cabc43158c361a748fe4313951e29d45418481151213fcad38a7c8623303c60f430b8c260af625b8ff6856b59746da40059b720012154c3531c5109ce12f829284cb186490642578d4244da129d53b27c20e1408f9449066d093628a86bd0db50916340912a846f1aa46b24233a106413c1a38faa843738bcb8e420b8d521a9c6b44207895612320fcc093096a506a0e0cd690a5a36320ddcd871b06100c6c441b9839e58320d5c2eb2c7105466e88dd329d5050e30f85d30aaa199c425857a826304148aa40d98c5254da060c629014254e205ec6172ba101de3479264805718ac43e4029899a46ea012c30b09da210a00cc24d20f5005612f8612801b1a5c347832e80170afca10400781e20e0a002cd271a41000e32a865d096e184a000c0030602002c7528001000e5c1cb014003802a3a740128e190006000400380e5001a00a47548107053e0a6414e80051d7a3a9c7568eb1003210e403d942724121c82005c00700020324761400580020a7475682991d4e0a7c75e829b1d4a39a48904001800e502400080250052001c08380051d66002c75880151d3a03348b281bb02863af2002c0151d3a009425184a10009002e00a8e9d000e009425384a51d6a5024002cebd00563ae2000c0c10001000ea0480068003002c0008ea5000a005474e800701ca009470c806123e6000c01e91fb1d460c040a84005801a02240438e9f284e3a9a000c00b002a3a7400380e5004a38640308dcd1b9e00a475480770756000439087270e5202f43b787971d420b2c0d88c9f0c4620840438ec48003001c07280251c3201cc0608001000902f61dd8eaa80ef002c00a8e9d000e01dc05e80048183001c00a8e9d017b06c43f5400580523aa400a8e9d000e039406780251c320184410921723e652d4390922d000a01ec119842d081a16542148eb080ef005474e800701ca009470c8089010e02f47538e9f0262477a005c00701ca009470c8061002a3a7475681bd0182485c900800b1d4a0c1403b400b8016009470c80d9007a3a8c0a8c1ff000e053e066823c81b3005474e8ead037a009470c8061000e03948f980c18016005474e8ead01823a9418288dc81835d0c005c00b1d59009e0a091dd250d002e00396d90182021c74f800b0602005474e81bd000e003401394091d4205043a987bb0625030618080151d3a06f400380e5004a38640309217240201de00a8e9d000e03940128e1900c200340138eb5281204147508ea923de31ec9bc4015801a009c0a99033002a3ac403b814f1d6901de0148ea90536009470c80151d620034013815321b6001c0728e2d0e1100a6a558006802b4a8c006802702a6436c180800701ca033c0128e191d6a50240828ea1030a3aa418c8315063a0c447528ead2c0e0a6c0d985951ca9001e75a807700523ac40378007002a3a9414d80251c32081c0308027095a) (q (ReplayFast.packedGroup 6 0xb24421414983763cfc87090bf21f6042c0de84f5029133560f7817e8ddb07fc71b92272cb6279466a41bba1fe438485f90fb0dda13d40dd42b58d520ad2504c2c7141138f61e68e1c9c7713bc276906e90ff021c43f4e3783fe013c8f68dd29c3f387c27a84ed2169387e85b84ef218507a66dc81ff03d2387c6e881ff009e01a4913823f029a089c06993b12cf9387e0f48db903fe387c913965b1c6e05b47114e3783d2387c91381ff2cb636e471181791c6359f434a84e69c5b2154715c6350325215657f8aed157e21545ab4e23acfe59f270fc1e91ba5387603384a7242907a670f922703d20c6c71184671ed5330e54184e683d307fc70f823f268607fc0278e1f2cb6388c87781e9047e03744f2807f08d2119c66183ab03de38747b090c1075a3d4a661c1ff2c92596c3839449244e27946618cd586720f02661cf870bde21f466185db19ae33cc2968f8e9987140c66c8ccd19aa56b46614e2383fe387c11f80d3244e01fc2348db9009e388603481571c4507a60ff8e1f047e034c913807f08d236e402780691c4207a4711c14d26c600da0f4ce1f009e07fc11f82972cb627942338e23044209b47b081e91ee9388e2338f6b02e63d421fac04907e938860ff8e1f2c92596ca2489e50702119c0b4815702da3da47a680671c423e2c7b08f5b1eea129c078808903665b52710cf67075a3d7270fc04f1b9d38767c385491ea13866a5f82909ba736e40ff8dd1809e089c2af967c9b9f07fc8f648b991723e126d2c72d1e551e560ff965b2892013c3ca8220828336940a04dcd83fe3f341134dc79b8e13bc1d6906a9b8f3dd427790b29b8b198c82d4dc195520b1c5814db9809e07fc1ff82269b67129c8e94da589de474a6d1c26d2215366e02782268f2b07fc02780692b8e574c1ab82270066158c1758795029d28fe2b08a3f0b75364e37197229b1b1b8441e4d85802a12dc9d34919858224625ffc6df0dca32d20f4c3ad03d1296612f829090af02449d442cb8596215c52c400b87820f240f6800a97cf2ffc29a8be69a1b14ac2938d0c9aeb3c3c3644d6587120d5a6a3c6df2abd34be0da81bf1ea934866908fe28bf717ec764414f829e0202693c069009a5c32690c54921f9345eb118ac49a2742bc87490269a1f43fc33190708bfb13bc4db45db8bfa176a685c25f10f934169df94c087b70f6ca674cef89d613b47b94bab99de355c3148baa99df189c3128b8a998318844374cb9884a173a075c0eb23fd151e2a383b0977f1b8c3728bbe995f1a7c30f8f96993f1a7c8b54c85839e06623c8c29f28ba1e423d5c3630f5628e263dc69d294131464838c84988f03ec9454c158bd25242609c5e329b5302e1f4823496530ec492b92489603188430f8d589513185c5604a5fa3525222520c61f0c42323251fc64b26f51e56b3b95f08597215c51f41e9836603c4165879503d1215e42b8a5f06f2290253ac0e72635293e37283632501169635385a494730d8cb6549bf8bba04fa42bc36906c6293a422c1e120e90c1e34b830690872bfc582955316011ff630f8b1e8fef2ff451c81e1179d112e2c8844b0b190a9e15382a320291cee0ce90748bf7305467745e18d261a6439d444382425a2218ac37910850a2e28891652b3a1a5c306828a856b1aac3528c508517110c288851315120ad42f084ff062a0b6c204828b099a1aa434e86e30a6a13dc3fc87fd100e215c443948f0bf6560a2f0c4ff062a17846bc8d070d4a178c4df45e18bc21a9414545e18bc214ac14545e18bc21ea468645e18f5256b467a4315862a17846ba431588121aa426683151a3a21146d94315899a1aa429387f6856b13fc20482b51b0a36c46e384cd0a4e1abc3fb42b5a2ca45dc25c931909fe102418a82b522ca4c648bb84b9062a133427f84090a4e29d43fbc7f709ed29d6357828a940f58ac35b8c6e8bc3342c92c8d86862b58c46c4965d21e90ad615a83151a9e1abc2f048458a6a13dc3fe96968bc31334aa58f9e888714448bb84b9084e56744e985e10a2245dc8b284b92b3a4c642218d17108a302c68944438bc214448b2959d0a2613fc2048a071652364411b8c13278629d42f184429827363c2f18e6c9653144c28885e1140e45948bb84b92b3a4c644228b291b42302e3179102965355c43d44a079ade36946c986a90f51178628891770972567434985e10e0e2cd459f852d164d26fe30b84ff29ee219438d86670c5e0a2a422c6970c191786288959d22ca1a5c306836100de144421391770a2613fc34b8a89256226fc503828b2cba17842c585d11089178640985e114ea541429683ed1a5d29d66c583ed1a79281e1f484050bc126fe06f80e101aa570cb2683a88bc34ac440986970d26178418f959f0ba2281c53a8d6f1ada359c35289be951314448bb84b9084e56744e94a83826e04e401b45e190264ac45038a751ade311c6b68d670d6217844df4a758a5a366c8948da4940f362c15a8d652252363a177c6232bd1094e1778252940b06bc7a24a0383aa44c2500c4a52d9127e6357954693e7185cabb49e18c3e5bea4e1c0ef00f5210606e8840937b127c9ba47498a221d224d3c1050845093619e824c8b83170489f4997820a4d1a4a4c5672df9250607396ce926f13ac502492d833a265a1c5c339071520563638814921f03e49c648b38dbe) (ReplayFast.packedGroup 6 0x3f4205ac0b50bba3d3a05acef91629001e02781ff000e020406680cf287602d41c0930b1ba102fe21890e0816b01a402781ff000e053c04080c7019a50ec36180b50b7216c411395af2d02593205ac1ff009e001c0a78081019a50ec07f8c47009601a46e685ab017e57b4061814702221b0c2ca830101ca05247a88fd71db23f9427783cd085e021425380b51c3a4dcc7f088431f365c140848e2882930c0407280cf0196057c29f814909d6129468389b3085e480c7bd415f8602152429f81499f12440c78084ef094e02149014111809e001c04080c301fe033c0658c471fb204442a481488223013c003808101fe439c06780cb022212a40a4c53f21c50446027800701020334a1d81ff029e3734061814701fe3df46238fd90362012c77d808500c602fc2d586c30602039496e9203104247ec3ec876902163eb4a538f391b8e05b4088414789fe013c00381ff029e0204af680c71c41030e0618147009e001c04081ff029e0c0407f8c4700963bec8708fd902de3ce46d1872c8187051c0278007009607fc0a78081019a50ec6e6830101fe311c0af80c302f23f7c77f8f3f044209b439640c3809e001c040804b01fe3bc4027800701020334a1d81ff029e373462380e501fe0c0436185ab017e051c0af808501863c8c7f2810b094e47ec0db81bf10863e6c0a48fe0818702140038c4703fe013c0a78301010203fc072804b0376129c6d180c2837706c48fd810b1e59057e038816d02de1ed20a4d705055238a4ac992be828f013c0038081019a50ec0ff814f1b9a05240bc814701fe3daa0a4c147009e001c04080ff1f0d051e038816302ca1ed205fc04f000e07fc0a7830125ba311c02580bf221609b40a3815f029250040b290b5053a41b20afc15f053e3bf48768fdb0e5a05bc79e415fa0da3f2c777816f1b49051e00392dd017e013c04080cd287601a40ff814f1b9a16ac88586c301fe012c27f810908d2051c87382ab053e41820a4cf83053e3d7a0a3c1ff009e001c0a78081019a50ec3618c47280247c418f83e302fd042606382eb2b5d02fe885804f000e0204066943b03fe053c6e6830101fe311c025826d0292042405f80c3a1fe3f94781816f0e5a3d0a05fc0c3017e0c0427781470eaa1f7ca2d93f921ad04260a4804f000e0204066943b03fe053c6e680bf0b2a0c0407f92dd053e06ec2778109085e057c83441bb8292013c00381ff029e09b418092dd188e012c0f4804f000e020406381ff00d20334a1d814f1b9a16ac36181ba83d30a7c15593851f924194396816f1e5106ee88997048293052414f804f000e020407f92dd1ec20a7c1558007009e020407f92dd2802418a0a4c00725ba05247b2816320bd052614e81492802058c8424149809e001c04080ff1f15001e02781ff0292001c14b91ed2875044618d9704821336cc0a340b5837e13d4ba68a00801f3bec86f84932195001e0a4804f03fe47b40a4838103d206ec233810902da04440b48db9085a07fc4f292272c920c04851905b211e12a40df84f5001e051c05a80f10eaa48047ef87df000d003e4c3800f04ed210e0d881bd1fa91f66043920a87c7024c34d83e31a4d1e5634d86ed896a59820ddc14908ce04240b681ff009e06ec6e79649214511a63068e188377052402781ff23da06ea18dd125062506ee0ff92272cb608fc07080dd0c5606ec36096a8837704240b6814903fe08fc07080dd08ce06ea003c063094e13bc99680071fad06ee2a2909e829304240b681e9027636e40ff8dd3244e596c7114141831658a2088c16f021307a409d8db903fe38dc913823f2cb60334084846902f2388a084c1ff1c6e489cb2d96491fe207fc71b9227009e089c2b983012cb607a42168109029206ec27784a70636119c08883cd265a1f5c3ed87cf22e60fd40a381bd1e69044671b804f03fe089c18d8467029206ec0f481090dda5924a24887d1b7210b4913830103fe596c1099089094e1f640db81111c56050218dc14903d21bb40ff8e372c925124913804f047e089c43e80d32cb604ec6dc821300d21e520ddc1491c6e07fc4f28db90376210c18d845320ce198c866484388ce0e0486541bb82921bb471b9227009e0c040f4813b037647bc0ff96492892089c43e823f01ba0334b2d821319aa1f66a2492611c560d5c42a41bb82921bb40ff8e372c925124913804f047e089c43e80d32cb607a409d8db9042601a40dd92070f2b1e5471192612cfa1a549d88129030e38b20ddc1ff1c6e5924a24804f047e089c43e80e103760c6e71b922703fe08fc070965b03d204ec6dc8e2308d6498418d960683771d343e78573085a0e0479c83f507960f3c24890de829304240ff8e372c92489c02782270ae60c04b2d81e91b7210b40a484670702439c27787d90376435a3ecc145028e06f479b41bb879a1d343e783f51e8505260ff8db91c61042637681ff1c6e5924a249227009e08fc113887d01c20374069965b13ca07a409d8db9042601a40a487951c4605cc930967d0d2a4ec478581090252061c7169077218e415c8768feb037a022407887d9094a151488441498dda07fc71b96492892489c027822710fa0c04b2d89e503d210b42e88467070217b40a485250376592487f41bbacb651242ed88150d92217488c90e1217e129c0de8f3f20e2414c08580890fb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3476ac28d1c9a4755cc55c421b85d60e14a9d93e129e6086a68ac18b113d34464c38dcc9a131a94295918894d317745344d07937612f49464cfb85d60e14a7a953a8bab18a42ea4c838c460b1c3a34c7f8c4223e2638c3d11c393146329865101c52f56296869d17a929a65a08a1d11fa1b1c05a8c7127c229a419c8c5094d3188c534825f154931c657e81e116561dd459b4c518a222cac2818e03293d2f569de8bd5107930ce36f91c2985f527c5954bd58cc2569247ecb41143a2bac59588fd166d29a630b8b4c94cf1994330959a889b0de4b45852b03161132483c8130a5614d468345758aea24aa427c7ab0862241c6968d231866320c34f861f14d2213c68a4a638a5646ca2a1c52b0a85241e05a8a6314ce1eac6928c2f17aa0de44838eec94c7298c63f484f8316213a60dc61f2539213e4379225109d241ea888d108c97192432580e286fb241c60d890706fa31c261ac649209612cc9bd490798a20d8c4838c34922b24549bd4269841a09a265ed4f3066d2c2e34f8f9292234bd407a83c48eeb140c3ba460b8d3a182a47ec18b1071201640285208f571eac2b488fd162911561c6845491fb1eac47e861f08621a7c3a1871b14ce0ce448844558d820ce422a4a678bba298a488c38d251a0f04315891092135bd438047ab9212299ca5485f10ba207a43d5843119f62c3c34f8acb0dd21c5c3d08ab328ce54fc0958a9b09f22c4c2ab916b07d2139c7118b0894cf23f405a8b150c3e10c4532c5390d522c22531c61f086230ac29c48fd99f6348c05a843111fa14e23d5caf314c607a45098ae114ca346461781e10f56062c6884a658c3e1a7c218886f244a2b2c51c818b1615298e58a8a6714c6177430f869f086214e441e86a30d52206c68381e12a660d8429b930c94c7299453185031979299e6918d191c3e299a65ec69f086253b45344a678862348c5338d191a1232f40f086a9293e199493749098a2613fc05a8cbd162a187c4844cbd9a4632f45338d190d9e078471bc81910cd38c606691509c5b1afc323870699f7188430f8cfa820f041c6934e2b9de2426424990889c531c0cae287009c47132c4254e218a4e46b270fc5031a113866962828c9ba75d042124cb98d2a1a6465c4dd1871256ccafe870090af50f40cb82f3232903de07b80b080d301a442b414980d20522661c0691985002e034800a950701a4541445580d211520fcc06903f1373e034920487b301a41ec40c580d203126e6c0692ca9371e03493b09b7301a4b784db380d25b72114c0690451369603495d29b4701a4b4d4d2780d25a4a682c0692cd1335603495c297cf01a4ae443fb80d20fea500c069280927960349332936301a499a499f80d24a42071c06901c500de0348036930f01a48894985830e34124a8c1e11dad1dd62938774922b45942e74911858253ba484c43129450ade13596f3056e1c02481c5672d0d23f63548d0891e738948a185c291d71a44b3086ed269502ce059894f00aa08d2470c4bd0a89236e2f9858c91a71a6c45bc06925a91b4e1638a9a89f3191c09e44f383de537a218c6e31615103e123802a866b191c4e940d78dc644ca013c0ef004d027e1a9819880db0404a61406ba9ee178ca06873680d301b403496b5116d01a648880690ba223f447985030d521b2442f879b00da242409588d3013e519c27988da80d3244420796bf01ae0b04036806b00d2234c481833503065ad404f83bd09e61c0446d862b0da50cd620789032d7e035c036806b00d20ce41df88db02fa1aac16e812b0669103e27c88ea81af2444b5f80d6866b17748dc40d780da027c27996b511fa10c419a80d711a6236c479812b05ba140ca364335813e23f403683352e16234c479812b11c2140c2074909921223aa486c3ff04692426288806b00d2060404f96b501ad1ed630b94a28e5b152c9cb873681b7140c8c540d780da036c06b806b00d205f41dd947c8c0b1b8c29c43a38cb21bfa064c5d7074501be864902f0b3642ea036c72d00de01a43da833d11d601b406496bf1222240c484861f0bde56c44d843a38d4e2542064c8eb01b6032403780690a220ffc2e6406d91d61ed4361806d0bd251e2036c9030e5a1ed419e8911130a1b0c037806d0bba181448a911f074618bc2b3890c8c0b1cb43da833d122253f4a3d88e10c0a1aa447946058c3e177430286ca930b1ed436188eb0e5a0cf4037806d00d60d84b8e96ad0d2e17442f485cf0c56244448188f30c3e1aa4a5b86ca8f6b1ed447549518c2e18b434048f98dc61c5a42ace1f1ef1210e28187748f6b1ed442184f980de01a428884f890871ed439685ed06811ed68ad806900d614440be812b11b61ed446988f905ba1b8c8d247b58c3e18844cf40b7816e01d23c6c5550cd215f2396c8eb01ae032403580690a2207bc0c146d38c3e177435586808bc3186ca5145b98c2e18b433345b18c8e48822d5ce1f1eed15ee2aa85d30af511a634f94e888631aa4355895087c73a54b5b90e487031a9c3558ad6866b01a40358180863f0adc2f0431b9fea1b4c80042e5a2ca4f0a13bc5ed2c8d07a635e878c837715940ff858c82bf55fc55d4147828e0cd2000c0010342067c79140018002067476c414f831626120a4c08f2999051e17281a3033a3b02088d5cd17ce2fc2084ca9f0a0a2a6a061cef50346) (ReplayFast.packedGroup 6 0x303c4858ca49d2b1a7cb90427f814209fa676c35706ba0e9a639d3d925e6183262dc36318b5307660e837906de31ca60ecc0d06d23072655d0bf216210bc8594c7587c245b4b03459981c254222cbc5990b2e40aa1f3c6910d1e0f9a607ccab19da0d8c63248fb819a033c32e4311862223ea184c6b10de20c24441431186220de46078c749d231b7c90f44f39d2a3a4205fc0bf2ad613cc86a40bfa1fa02fc86844f3885e439220ec0cf01be13ca1eec3dd083a16ea786d73505193c2e310861f1aad3c0e34f95189dfb19343824ca38dc61b946514e9f8c5a3a7a5c2c6230c42187c5c24e958382367c2938d829d2307046d74e2b896a1bfa4c7c093011a38ac4c743a981960ea2741ce951d22110421d8e829df73fdc2dd4e959d22435421e8e949cdf39bc5864e91a1a23a4421f90fc838f071c1d44eef9dde427277cd16528324f0a737c52d162d38d6af2845710f9265615f83c0880f017420344339cde10ca43fc87f0b32166c84b487fa03a165c814429b853621fa4c9c19f1c69000e001860e92d745942d793c292430404b4248b18c1e184404988b6914b26544c7896b12422294458899282ab5a240aa4ef181d2478a13acfed1dca09d480a4305a1023db418290249d3b0ef474e4d0d9d3a0f0a483c2852bb5204e15f923287c7241c4098d0d1a3d020e04183e29d333a6485045b58c5e16d2739d08f28ee39ca777ce73086e423a73ac4bf0f71343e34c84e699eb343c87e48e1a64e5064aa144338866422a39ec73d11c1334e08184c498c30acc32c44339cea10cc8484c57990e149c6454c4d8d4e1aa46694c298d52140c4b84a4b8c42310239dd31f0e7645f2522ca4519ea30a45258c61189a07843ba8c569ddb1b9438b4c23a4863042522cd9d19ea3bb46118a451876140c61b4a458dc2186c5224c239846140c60f4eed9b3a33d437094a30c362b32522c539056a1a7438b88610d961aa435187430e3621c440f95b5186e291439b81e12a6614de1b085369dd70de4a6743278d96217c4308825064d3b46048808d28b133d67778eed0d563bac6ce86cb10be1e6c7688ac128ce04acb98821319f21aac6ce86cb10ce207c3108a711a9a33d4a814eef9dd636747688ac12e62084c35586cb10be1e6ca33812b1dda33e4433881f10c21a7447c8a811b1e07847774cf98a2233e2777d5850aa13bb67688eeb1aaa1aac6ce86cb10c21a7447c8a810d563674365853b10c21a7447c8867103e35acacb85032a053bae76886ab199218846ce95bd0a713b9e10997308fff1ffc14a4edf890217fa3c1c50516fd17fe9cf85ff27260a943c14cf987fe597c2734cf599ea141c2828d3099eb33d42818cf89db3012c9b682949dab133475a4a3986c628e40ce971e9d8f1b847634ed38c2e20f2456c4cb11593b466ce86e10c2e14ea112c05904493b3e34e87169d970a4ca7d82948f6b1b843da4ec98c5a1cda763c61d10793b16350973e909f1b1c4274a078d52281a39fc0e70e7d091633c82448af7187c2bd44438bda01da18fc351063d0c8619084429d871a847cb40258d5e0092760c6a12e513af61a997168e131b943844ebb8dc24eaa185c30b0c1d0c9e34f83268ef701848f9437780ca1dea01ec03d06ed02a603380a8873303741cc4eb98c3e5372132c6e104c9091637382449d6f03c497f4eb58d425512495c6e512553ace314958a9b675ce46d94da5ab8e36925b0ced716c13ac63488cb89d5f130c43c4ead9b3a14e2755ccb329453aa629d8c5c9d4f0e244844ea59cbe48f22e3c6bf0b8d3a8e26685350e113a760c18e9d2d1139b63558ace8b8f194c2e34d9d9b3a2b0430b86e11576527c55b4d9d8bae391c53485d11d4639b46ad8d9c9d4739b4b538e469cdb17746aa8b4d16821b8461743d587120f526cec3ff1b3a39b456b4d9d8dc61b846ce4e6d8d3a1ba416e87a11cda0be2750c6a90d56312a74fc62f1b753a760c2811703053a6e35586a718cd3a2ea978da8984f1a64b394c17982e309a5dbc6ab176d07060e0852b29cd1086210853e9d0b061c44f4e479c8e390a728c3e904263942720ce410519391e2f18e850ba2157c2c682132b96391c74540f581ea0a42723ce472229215e0e788568107020ca498e869d3339cc21c908e9d1f1a943784e8d86de2c5a745ca6915952df630b862316f93a1636380b49cb7157c01185d12d02396a724c5871c91396672883ff1cb2390a73ec6a90d4e2faa73dc87d264a39e6326848a847f512411f4e5787fa395a736c2130b251c7e38f89f89ca317442c94b878c4618845c34d5b8c2e18846ad4a699ca2390c7118a6887f700d41fd4e698bae2afa733c3ff0b250fee019802107f50abe066938c847f08fc157828c9cc30f0c08082d49cbf033407084c49c87178c7214e5194d25a9c534855f0046174472896770b165a0472b4e5bab3e08e472b858a9cb3157c2e8858c9caf157c2028d109ca329a42e894910abe162c02e86c3044247147284e55a86a46842624e518376567a727c0cf0ee10fee01185d107f6371c2c54e2387fe14447114e4d819a02ba0a6c14d1b8d392626c869a9c8f2c242818b0c9c834bd41484e238ba25a04011858b0d2a159466143338d2e1a3c1994e1f8a4e36ba199c333066206ecb2d4e03819e037c0f74d2d86d2542a238d69108e246aa692c6251079)) (q (ReplayFast.packedGroup 6 0xa4c048855f0b221b0ca6a83fd04d25a3426d820c8437094c2af822b181601ac363821b2cde0844a288c5a84a708ac605806b0d8e236c16782cd29fe17cc9c684050b1a59dc149868f04d602441298dc691b708ac605806b11b625c2659d4f30659236e1c686c1251a0accb7a42af8abe395c1338210845701ac157855f181608ac14682950b2251ac9c6805707fa09a4a5f85cf22f626ea2e7c6c3019e48d48bb85ce84d3096c688422b80d60abc2af82690d86302c10d822b04222e2472c86c711b6316e72b94fe91b7233ca51426980d60abc72c8c0b0436236a108c2ed0421099e3618e2f04ce44bc13480e119710abe605806b0d8e316c11fc28d047e0aba62dcc5b00d625c41c683c092e31b1c6058b8918b601ac72c882d12e1316e19c806a91b72e24755423f91b608fa4b8ccb3102a25c2416c385105a236e34788da855f17cca7f9677055d0cce199858c847f4f8412d838505d608fc65e48958d3a2252282c5051af1302e11a83fd2e7201ac20285611f062d9e26d8dcc8b63158479f85b09643185c3108c909497219438d885f0fe232ea46cd5cf0a71234630b8a4a8eff185c3108a708e93188c3108b6680d71d2427f806b07fe236411a8e5907021b2c42f88650e3623443bf879b07fe164434a956691df188433747b58f6a2b023bfcacd1d8a2b623a4c06b07fe1dfc2c886950ac615943a48f6d0f21234655a8ac11d922afa3bfce5900d60ffc11a877f11a123662f495d891a31a74367885f152a3b1c56c477f80d60ffc11a8e590efd1e462888cc28eff1aac5c485390b7f1b8c039c6e1167501ae039806b0f2209b462d83ab1cb216fc28386cf0efe21944338acd11ba283446c871b103e18842a8854b0e6e19bc0ed81df095256222dfc431160e18842df477f9cb21aac36588650e3601cc035879118b61dfc16082cf0cde396435586cb10ce207c42f879b097e185ca338621142a2c8417182350aa23e649c684df1dfd1dfe72c86ab0d96219c40f88650e36217c3cd806b097e01cc3c88295051a0254025824711a21dfc50a88ef0cde199ca33812f2b221544078945d053e37240ed877a8eff396435586cb10be1fc4430869d1d8a23e43bf83e909352346433881f10be1eb43cd82dd0c2e519c3108b21142a389c2a88ae3033a0d3a3c8ce590d3a2b4c58e86ab0d96217c7628b45046a3e7457486211f2d01ae039826d18b60eac72c96711576234446a8ab314162ab455a86cf0d56219c40f855103b6077c3678867103e18848c8879100d52e0e310862317051dfe11a8b3a80e701cc79684bf1cb216fc37184311c1e141c59a45bfa94614ec61640739cb213fc7008e6d02f2396436788650e36217c79684bf18b60eac363869d1c2617cc2ca85bf29a221b4a519733008e199c6e4866f01de01cc3bf87211bee47acaf294411be916fe3f88df9181616fa709ce591e5a12fc70994a28b7f2fdc2df4e019e5a38022dfca930b7e2ad2700c4bf1c02528a7bacbe5031628da6fccab51526172c5054cff8c2e188467f85071a9936366c6885e99cb1a7441e94c70dc23582654c1eb03da3da2185c25f0615316e5228f8718b608d46fc8f9d148a1b1c1a0823507fe3dd41d084bf20f90df6188837d081a305a62dca45046a37e43638f871f3a0e847d5853d068241fc8528311181e149c2968ce518b632a27d5ca4509be08d27ced73700ae09ca7c3ca451f0e105e7a884169bf33e1c52291c91c6a1b1c1a0823507d2158472c8f3f0b621a74796929d05a62c945558a211bf225827c7c185030207140a94f8d91be03ec0bf4df98dc637e47c5d5f915412dee33c932a8f07188c310878316f53e1e5228f83a39208d43638f38997732ec39b8f7b88ee18ac9e14f799e1a4cf4066826a997b32f41ac42afad1a0abc1354f77a89257aa5b5c61716d53dd6188850506f92dbe311862116dd11be6c48a7b193a11346274083810611bc3d54eaf81aa031c0408eaf11493dce048808d018e034c90d4f6d81223c321cec6c101ba0e744844f6b8c8e21f27b4d7390c9d3d9e72f93549ecb12c425787049ec306e4a5e4f5d943e2c8c0508aa8922b159c48a4f5b8ba22524b7344178ac21afc3238417122928a639b8a9c944b28a451380db1449193e327864d01c50f4e1e98e1c9b031afc32383350e0236049804f598c423522210c6bf13a61c042e281d508413d562b386bf0c8e3d442e191430b9d0ade10682b69ea70e3cb4c4f518c8e3d3eaf2971a9e9b078428385509e8b188430f8cc48ffb18843fe4f43848e11dc99245ff8d7e191c2e183350e0212d41c8853e831306242ff4e6d8d5239b220bc87d278617a4af284168beb25ac2fa4f3f8bd225aa6c0c4b50b8531ae2ab855916951ad635a8c4f0d6631aa35ac6b50d6e360279ed1c9046a3ce61ff85f296e31b8c3728b70820f041c1e24f378ba24d246ce4f358c4618845c54f2d8c46188454e4f2b908250523cac6bf0ace0cd43ca85c2909b188c42648518a9621443364dbd8c2e36f2794d6250e2d15fe34f857e9e4714d47484673890219ca1ebce7b07ae4c92115d12f04561c02790d3070dfd3c6e0cc81cd039e1c0a62bcc5719113c662448f158c9a1832787c67927a539e678686130c1e008473c4efd89165b6c77e49b58a0a141c4da43a38a7e0e8a652c67b1e05319e2eb8c66981f) (q (ReplayFast.packedGroup 6 0x8e400b8adf0dca29a4312929d0a721aa46268d8119b1005e2ee8017159a1aac11c8a450d3a1b2c42f8099156a5c2454e84fb1f2e2b8a04cc017159a1aac11c8af50d96217c3d68a15148a00345c28ab5294a13ec51c8ae2802f17740ca8625082604fc10a8219253a0c9c3ec83ed07d615dc17b84a7002e1aac29d86cb0dc61b9442e87a3061a026459a4017843208e45228add1eaa005c56b44a7941a14ec3718a18882708e40ca8a45159208e431297090a762a6437284fb15bd065631285b881331aac36588690f92219c40f88650e36217c3cd876105c607849cc91ab0e221c341b6836b0eba06544fd8099242e1cdc254854e86ef31dc27d8b78802f0854b848239148a1a9ca938ec110be219443486e30dca1d8441987c911ee291c0f0812d273246ac1bb85a50b46019c2538713002e1eec3ef8f471086104a47bc6e50dc62da427d8ca09033219c2838818864f1a74193867b0cf23e4a46dd7090c0a2e02452ceb31dba0302416c6df0e2d20565348c668f2f187c3cb47e1ae122dc476085390d522e523eccc7b0cf21a148dc47978c422f72108c56b0421110e2b68f1884ef110c13b4783ad4e396a3bbc62124211c3e37193568e0f1a7c6c946ed8d5e1dda341c1b70fb117360708a3e857f1abc3cb403d887e00f211cc00d04720afc3638a691b3a5bac7a88f5a857f08e4006869d057e4a3431587fd0b521a0c98645a99c72115215fc2bf047200343fe85a90b9a1a0e37186e515cd16a63fe8389063a16a456c86e10b9b39b429c45a98ffa16fc29d431d84be3e549b842bf8472003415f85cd251a18ac5c2831d0b525c245148a970e364e522d4cb850d3a16a4557431d84720c742e6c2bf001a2e142dc9709152a1aac2e645b9955a1aac2dc45cdae1214e43718aa08b73181455c42bf8472003434e82bf251a18ac18e8b8515d616a6372930c863b26ec94686c127c23af4a9d42bf801a3a845c285390dc62cda11cc2bf0bba003415f8337001a1b1c11c82bf1b3a0c745348b4115d6287456a844d166d0c76b9b80212dd6159c1d442bf8b520afc0068b2527362d2418e85cc8b5316a415f861f0b72173e57886e5169217366148b328b7313ec11c45a9857e08e40068dab160213ec65686e5185235fa15fc00d057e306c924885f100e4a747ac862114da323469f96c31a6513ee12f9737003a00841d486972a3a4f1215fc23918360afa1d4c0151b0a122a15fc6a50dbe14e40068f591aaa5414a5782bf29a50e96a6b8538873b03341d483c4857f0d843159568847308e41ce82bf074a29a4b848aaa874b0afc5624245848a329429c439d801a2d4415fc00d047229a415f42ed8c6a1cda11cc00d04720bb419bc5dd16a10bb62ee86df0d3a2e1437487a1185e0bb211cc00d0d3a2e14a65823885db057c5fe953d18b90afe5c2929c84732aac5a89709158901ae15f83c4804f5d0478e400d801a009c11c8f730abe164403594d507fa2d9a133ce73131d08e6013855f0b2201ac013855f182a0bb41ce823904ce084440b8b891cb2395c29c86a911ed08e6013855f0b2201ac1d28397004e0bac3618e5704720cdca799594873b30548e49739046a191c72b896b1cc90bb672c82ed171213ec1ce85b889f739641768b892736528a176c06b004e157c72c9739046a395c17682390b52412427d87830b7314e494e85058d522cca27dc0270abe01ac11a97391cae0bb411c85a92092396479694a288e318845c64445a2f601a21cec6df0dc258d2013cf83073a117c0138e590889117e37186e12a26565a222c5390d521a9c596439d801a396436780271f061a74433881f10c2363447c8d8f19c20abea818a80804f3e0c1578026860f34d42818d4a804f3e0c72c86cf00d6009c360800d0c42185c183438b8d820bac1cb8cbd1eee1c3a199c0531ef10c1e43487c910ce207c6a68cc908e229c2013ce591f06009c40a82af273614e2157c00d171233fc1ff8306804f3e0c72c86cf10be009c1578ce507fe00345c483078b223dcc34a85650ac61e42157cf83102a18849cd9574804f3e0c72c86cf10be009c67286cf10ca1c6c6ad82af0b723582157c6171a9a34246a1402780d63e0c72c86cf10be0c0434e82af2e7e188440a86cf10ba466c432871b0fc2217c3cd8ac11b0e2a3c6e18d2b294610341718683088a13ec9dc886d0cde06fc01342af8c4252c2135d5011a3909a63718ba284a7185c3108d36818f18343768706801b003460a800d00d60ce428883ff19f2164409c81370d2e1a3c2b28563047e371c8b68c7502ae031c2e6423f8d2a0c1a10dc9bb1a0e0e7429f420fa7c254eca248cb2829b164422f858c801b01ac0068d07251a302c0a68c610abe236c68389bb252a14fa0a6c06b001a0e3468389bb0672457c1e3400d829a302c03586c704360b3ca7f938d04d6083c4f785f3070a163419c800c8437086c605822b04a6396494e414d981601ac363814d051a0a5411f94910122157c6f294d507fa4e3413494bf0b9d08aead485051a3d05360358c0b04361b1c1158339029a0ccc15794fe829b1b1c03584ff0be6164c202814c866726d4452414da9fe17cc8e3858d06663abc0a64253974a141c5be422b87160ce4175953b105a445c9f8420f859a0a4c13585f3041d086e1158c0b00d6094c2af821b11b70b3c2c8938d04d7) (ReplayFast.packedGroup 6 0x19f25b8ca3924852d9e6ce973085cb0b94a4b49f593ea2bf25b1c0fb22911cee3e487a10f621cea5b0c25f26752d7e10f821d006d1cce29687329603019c045849f242d2b661498295055a3f1220cc4191ded225636f8894959b36743528538958f140ca8b4a998c3e3ca254bc389063918163029488951f4f1434b80149503084c4954a7d9ba645da523c6a11ce10e7e06680cb073d28fe2d794189473084c0064969a3ee1f5427a84a512d21cd251bce3b1ec613ac7af485599de2152518cac72c9528ae54f82c715ed2456323891494530384950428fabca49e41474a25930e139a511c2b123452856258865c941b3c4c17f4a0ba03a129481245818d3e16024fac2c71549084612d821087bb17a4a8a83dd13ea4f0a43bc50f236900060008f9b00023b3478b47ff90ee1ffa4fdc565043a16424f7c69529aa261a4f4ce171d2103d607a8e409337140c4cd420da2ce08324e7c6e31c410bb62ec82ec93931b8c2938776936b084c123912693471584001498f8ab23aea4b8c6a917d125ae23b958292b737f46fd49518d521a9c6b948f78a5a23da49ec7b7238e162a47bc54b13465222475c5d90c15236e3508abc90bb18d46df4833899a035a411c69f1a491f8612f88bb07660d8444486f28f2b0b7c35786df03161334a0596c30c562024407883f0f62154c9d2420f841e1b0c67d441f8c4e107a3aec18b2d791d1e683853f1375122624483f92c1d1c4e34f861f0b9d1c3e266870e8e231b7cb3a467d85d622ea305c6df0ef91816411857a8b9f1b7c31a871e841b083478645b985d60e5c45d4581993e1604b908ac1042e2eb22d2c4e7285211b220fc6df083d168e0ce926a883f085c34f841e8aef18bc56045379f1a0602253d51b1581107e38b89cf1e050f7620f83dc884312e425d8704882700d4a7143ef844608e21f5d0b90b3e40b21d2d7152bca252208dc11b05e90dde12f8cec848b15cc12243338dbe0c9e3718b3e861b097c1d942458bba091400b82132e59091655a8017042618944df89e90c4a005c109824485ef341400a426988ee256a00bc00d027e005c5368d49047233140f08d330eea34fa09fc621002e00341348a6906661aa429c9613001a005c11c862104d20c9c53483330d521b2c432871b0a721b9437182f7027e362c0f0830c827f295409f911114550cce006801716550c9e5348cd119ce0ccc6144269802e00341bb83a504d20c9c3718d8b14fe07842818e3709390c9e00680171d4208e452286212a4614e4a4f8d190ba231746c582dd099a0c9c4398dab0aa6175c6d38647084109a61d2800d0472005c5fe87f704d2140c71b43a5801a08e400b8377148a188434e8d7114ee312c0f08d670dc654cc3a38363058232647138c8317250dde11c800d002e18846688ce7293e0cce3718cdc804b00943cc43278d3a1b7ca58836f004a21ba183c477048e184a134cbe9093a2ff2012d1190f46009211bc85f10d21e6c3d687c90e750626986881b0a6d04fe175809880e70ccc765401780e6005c09f81892bea0c1a0c4c01714d201cc1349709027e08dc27d818884d304fc11b823900e6005c5348bc7146a2f6c0f082f7064e2b043708268864f13ec5b042f78d3a1f043e18b7b107904fe0068d55046e003409f423780e6005c30f823705ee1b94183ca690a721aa458c42f79922322c370949f190d08de534929d05ee0ddc11b86e50c160c9ca5187d907d213fc09584e7060e23ac2e14377992a3544372949f1a750bde5dd8bdb0dca09a6a4f8bd6846f15dc3718c8883132dfc35488da827f13ec5c24099917646dc71340738132005c09f839705d618940c4823706b2061c134949f107201ca134c2690dc61b846b542698c4a29a434e853910de19f48cf8b2f22462c9a11bc62514d20e5c175869d2b2e14e41ac867d0d5208dc7428b2e8313189400b8a6903125c2404c834309f6289413482f703c20ddc3ba8a9e86ef2e3c186c50329b50bde5c88b9b0d521812134c23916ea0ddc06d8b768313189400b8a69064e0fac1f7824501320d0c34e826915821b8429c886f10e219f4354882f0fea28dc5f2893d0902227c759818884d308e4312801714d2026427d8269061a0bdc37184130a710bde5f88b63058e0bda186cbc91796036c5e642698d3a28cc51182c7032b3c3cb59413f802e02645348195002e29a4312929d06861a74b84813f0fb20c9c10c83eb04d213ec9cd853910de1aa44178a7d1392361c6b7812d1dbd09a6b84929d04d2129a0cac625253a0e943718bfa81330264312801714d21a7440b85390cfa1aa45978ae5142e34545934099861a18940ca8099002e29a419387d907d204ac2d186e50c1614e4a5186a909fe139c34a8d811cf229e46b48247029d168e53485770dc62b9a2bbc7d902560c9c1f4853929463b0435484ff09ce1a643ca8c9a861b0c3400b453b8ace3732186c62514d24a742e74195802e29a40ca86250d3a0c3437285390dd219fc35487b11cfa5c541238f75069d0c365df8a690a721aa45de41958c4a0654372929d0749026600b8a6901320c343128d810fc10c3653486252e120c3437284a7ae124a745cc8538861b4a745b940998132189400b8a690d3a0c3437286e90f92282c54989511575104e3548ab6861b18945188b5f058e2f0417bc1e110a5065694e8bc48133)))) (q (q (ReplayFast.packedGroup 6 0x394c05280090322124c7cc40a5838a407c045815b2046028c80c81b30556029c72980451e4e07541588ee501d2124c0528738856310b402541d5838a407c045815b2046028c80c81b30556029c729902503aa03a407890211dca405c744902705621f343ea87bd203a114c4aa42b1838a407c1e780451e4e0fd42bc921d1fd907560e2901f011606cc15580a71ca60f3c0228f270092485c3e883f1092606469688ee4814f018421e80ed23a20642051c15b03ae01140c280451e4e028c80d9025038a407c01c81d52052029c4f28ee5011e124c7cc810d1f4907560228f270146406c024902503aa00e481084af140240540eb81c5203e0a9415889b1011e02347d289231dca222c2498772856300e4158846709850ac680b8663204d028e810816f2042056c81180a3086e06e2051c0ed008a3c9c01d902503aa00e481084af140240544e587230e5e243c77281a301461cfc136901705624da23a5d32320391b6e01c91548c6f012c772415ba04a056c01c91552041056e0ad84592041056e21681c5203e18dc80e849f00ce022c0228f270072406c81084af08ca118c729902701da104493f802310fe1c845058821052e038c0e781d31f4a3d5c0ce815a8c6f00e481084b9251117f600e819689071cd427a87550fbe4cb21f9c03927190b5696f902484f729448ba8936838b0fcc8104105808a3c9c0e281cb020a3f0a13ad72b00e902561368fed04f6405c04a8275055a00e416a44499eae0114b69817f203a24c4b584441808a3c9c08581a300821d2cb4f436581e24ae2161c93723b204ca0d8c10b0e69040e27584f50206408a0c8c03f139505be8a08e5282b712bc01f901d0046018c01c80ed03625ae493f84110e4221fc3ab882114060a5c80c80e306ca073c0c88fa480f301e47294157897a038a022d02100720b0c80d8045261e455480e902502ae05bc4938b0909ea056a0abd025203a408c21784eb16110116161901b07e6407c1e78039085a1384811933d1dca011424983f10f9a1f4c3ea872b1282394c2298157203a17f47ab43f380720fca161c03905860fce25584c4858712fc22e8e53085a00e43f2901d09c6408c80f82c30647409425784c485870f442758403044a3f0c9678ee4844b10dc11242b9886e13bc112d72b128106e6b69901c835f18dc8144105940a3e9201cc0392041040e0b28f56807303e407f8ee51ca629d43bd902901fe394c0818fc301f23b94082901701ca033c06687210f9600e42168a0b0086408c1618f27035e40940dc96d3203610fc81385af1c8a4f6432c83cb203e17dc24984a1090906e62718926835f394c0219023035e407421c8483204d06be0219023085a112480d8a3f087e409a021c43d088210dc80d90270646407201cc1031f8600e40da81af036240944c88fa480731c9c3b787230e5e1c843ab80ff1ca6040c7e180f91dca041480b80e5019a00e479381a311864e040f2873f1fda09b41d69015282a080480c834323264b5c7d240398e461cbc3bd902901fe394c07c8ee50072040c7e18105202e03940658043044a028c92a873f04da06e2112c19f06263e920dccfed05724052021c7230e5e03fc72980f91dca041480b901f0372407436d84472036124c9bb83f3008609b413885731fda089480a46dba03e06e436d901c837306e481187210faa1dec81480ff1ca6018407c8ee5010a040c7e18105202e127c4db96d11d6e13ac2ca90192642409236dc1b920461dec8149419147e2c242de86db161a140c58a41b98ef640a407f8e5302063f0c07c8ee5020a405c07284ff14160b0c79381b9089e2f7480f8bdb204a112480d8493160d2f760728105202e03e477281031f8603fc729877b205213fc50582c31e4e5c3c0dc4bdb82063f0c3bd902914160394082901701f23b9407f8e5309fe0b0c79387270ede1c8403080cb04120a7414c9019202a2f6c0f2819f1f4a0464a124bdb820a0b1480b42c38e4e1dbc391872f0e4201846f88df30346230c9c0947103ce079439f8fed04da0b0c80a82b92422082480f4a0b836a06cc8128a03203106e680e87270ede1dec81480ff1ca601840818fc301f23b94082901701ca2f6c24f8a0b203e280c0dc90191f4a0eb49a84bdb8e42021475b9019140640944b4815b82b63d5a3bdc77b204a032c9b3477b82063f0c0da80f91dca03fc25480e5020a405c14f877a932326447ab4bcd86a640523bdc0851ca600e43bd41bb8376577a5e2c69f27bd0b9631582e49783084c72c4bbf8cba3da432c4bbbacda39025d6c62122fd226e818889b0c212e8e1b087030e02149431591ad075a19aa5ccc25f134516d630f85b494c71ac41bc8a62972b1a843708ebb0d124692575c6df2ab91e565ca8b41143a2cac296920f0f29161619f85848f2b508c4fc95f3169a18ac5a5813d15d62af43508795166d2e565a08b2b09fe140c5a78b992be62e545a5864515f92e6636f88810ffa556c55e4b95a84627e43798497169a18ac1b0956915d52e46357862f2b312e3630b963690ab3a3456545ab90aa16aa238c4eb08e11436296920f13f111c621789370fb6200c28643858d96218434e85390c3211c2107c3850672083a5bed29529c12dee43e93c322865c42337c6210cde19ac0158d9c96f31ba4aa8853886171584185823496eb5aec24b4b7386c2) (ReplayFast.packedGroup 6 0x19c0e2901f01160114793810b07a2011c38581f100123f0c0e4849f0fce12142fb8039011e40640de81ef07560dfc1a18198811f0d4cb324071838a407c80e8f57005e02544db842d07a2127c02080451e4e042c033808b0072599c0a287350fba5c940d68301204a3e9480c928b1fda011c03884850fd21c340fa809f202901c601c808f13ca07142fb8070812b0114793810b038a407c1e8849f00721f5c3ed87e722e612140a287350fba5c942fb8301204a3e9480c808f13ca01c648f82a924820d4c37d82b680833d5c80e81c5203e01147938e53007601c404a8041136d025603880451e4e394c01d802f1eae042c0e2901f203a0f4424f806700123f0c045842d204210dc21c9023204e0c0c81486db204a06fc39a93110e9a1d540f887e70fbe121420d85f7123e18fc8ff80ef01ce405c77282872b7101c67ab901d09ea409481080091e763f0a021cf3b204100be0228f271eae042c0e2901f203a127c01c9021005e406c2498ee525a2249c241832280831f6c3ef91730e5602dcb33402f9eae408480e803907e63b940178e5308ba455481281bf00123f0c0178e5302ea408c277845d008a3c9c0e2901f093e019c01c96670eaa48043ef89b7086a409c9b6901709863e9c2589028805f071480f802f0572408a017c459097d00268108009036a071480f80451e4e010480d8049005e010c25f842d08ca113c729901d01da01d43928b00808700bc0e2901f0082406c00484a1036a022c0228f272046029c72980711f4a028c0218095161210bc89c901c8147071480f808b0082406c00484a1036a00bc0538e53079e10b42298403203902560e584eb27d24074256931908520f7c0d593f280e304340ce8517026652ec496402f801200e401780711ca6025405196ef2039028e0818008812b114c232901d09d6408a038c02f01720a5c0228f270082406c02481c5203e0024250809500e210b403a8721020a407420884eb12d2408c7ab8463014a028c81390170046031443f4105885a01147938039089e12b42289023204e29440118f570146038a038c0710082406c01c8105087e249c0919026820b010480d800900720414987901c820b01147938049017201d43908297038a407c2508039082225a42ca8f57014606bc2588a15177e1eaa051c1c5203e072c8b08104805f02e40228f270082406c02481c5203e028c7ab815b1ca605bc017901d124e09d2017c297007212b498c8429161200bc21f934f204e40642d782ab205105be0228f270082406c02481c5203e0024250842d00ea1c8439387d510064cb480e844f20461524284415b838a407c020901b079e00240ad842d08a6119480e84032045056e0518f57014a405c14b804120360114793815b021a3e9404781cb10d64074584842f02dd056e0518f57014a405c0ad9015054a269c814415b81463d5c0529017052e010480d8009008a3c9c04889a720520aac80c81d110d640740ad82c302df0594811415b808a3c9c0d187151dc9029601c829d05320a7c80c90152052024496d40a38082406c0228f2700125a7c04a8e5308823b9402580451e4e042c0e2901f094210b42298483203902568b987270172011479380412036012401c807100ea249c216930e811b023c01c829701c612c481482ab054a2f3480c4041a6be01040469023012a3e9404780a3039602940b28e52814b071480f8009094206d40228f270072018401d80ed00ea1c8439387d50f9608243b7829703ce038c25884ad205240741e889b72da2149c31f8486814700240228f271eae028c729803b01da01d439089690371028e046902308b2075c2248b08812b02348118009038a407c0228f27021a145c502892d1ca61d6c90081651eae1cd40dc408d808200240da80451e4e15240b7803b139648aca1c4041808a3c9c0d1890f1dc900260e2901f204a002424f901d204201044d6901a808340940ad81c5203e002424f901d2042128c8148041008a3c9c04a8e530076272c39187cf0e4248bc01c83cf07e2124c23d84791dca28140468fa5039e01a40629015202e4fbc97a8fec812b40940ad81c5203e002424f901d03aa4082021c04503ae05fa020d023085a4c8c80d843b0129002681080092052056c81180410086394c05191412035028e004902902b6408c020842d085e10ec80e8095947e409a020c0092052028c80c81b302b6408c81281c5203e022c0228f2700720254729803b01da272c0c887230e4e0a74153872f0ede405c0348041039e3b947d28287204206741979651203502560049029014640640ad902503ae011401c80a505620254153806903a605fa158c15b204a4084033901d03ab01144d6845326c64c62052d025097a03c48109435202d02560049029014640640d981c5203e022c01c873910421cbc3b4804125d23b92020c1b3008a3c9c0d1902127020d940f2826d202e0eac4cb4009814640640d981c5203e022c0228f270556002480d80a51dca01040749021012a05bc0c8c06103210256004901b02b6408c812842d012a394c21b874a812b02947729021008a3c9c07480092036028c80c82ab0366056c8119025038a407c04589ad203a019c21a8739204e1cbc9038095270106468e889ca814b00241f9901a8013028c80c82ab0366056c81181c5203e022c0228f27014e)) (q (ReplayFast.packedGroup 6 0x33dc21cc50111ed10d62b0860f134623ec5dd441b94da34fc6ac8c3d089a3232208d5e71b59103e35d91bc87f71af436a43f78d3e4b8a1fac5010f010fce2d1931287bf085c3c641958d3a06521e7ca690d950e1e8cb88612a7a2f04365437f801a0d968cb953486c71b8476943538c5a1b8430f930c851b1a8412b892b0dd20b0410987b11fe60a32197ca3904e90c8e20285f083e31b7c41e88810f821c5c3d3836f15d60ec416481f0860f074c0be9149184e139a0ddc45703750c0e3548ac6851f489c147423f89a612220aac68f047d045e08b815485ef0fec20941058d4e041216cc3810d690b5642b8c848587021477842b98a062f52063c691018d0ade2308ed885633bf424742ab8bea17ca154c6e31d450a9e3618782854b1b7c38f42a38ba61c1a14fc5b112910a7631485ca8533186c24a4283861e3dda11cc623275906fe0df86a1156506fe0df8acb161a03645798a1303c2060c58b8b0916ea2b841758e6f086246b430b862316261f8454d41bf9612284c5868183162e03645798e6f0ea103660df80250c8a2c445848ab30d42060c58b8b0d01b2173a0c1c0250d72060c9ed81bf8a2600920c1c02515661a845868a1315e6078435c8431160e188441e928110922e8a06cc621160d00962188b15160e00945898d9d0c362992012cb15028a2acc58a8b07086200943108274807b0bac1924025962a29a4565953d222a1e643cd87a30f8202d42e88b1514d20094570803d15e639642b0813301b221547e3813b89f249c47b540d9804a2b8427f8b1515961aac01e834115e657541d783b102760b040eb8183009629640df402589fe2c5456586ab007a0d04579834306c65abc42795d5076208b42b0813b03ae0094099839f2b0100f658a8ab30472084c01e8b0f01b22b84921879922324894141829914d22b2c355829d162e0de483d840f0de10a762e888f31f8d0a6655992430f4221a4b2197310d962c5c56586a72e062c42141cab3162a08e410980d915c22c1c589861b125509d634e8b7884c718a49e740d9807a2c3c58a823904262c1c34e843104c6367479b856107d2017450980d915360874b9e82f684c72c5455982390426083cb988aca807b091458a4025a10629a479b8e591b3a2b2c2c38213007a252458b8b0915660b7488a80252a7900f65888c73007908260f08b7483ef49dc0cb41f185ba501c9638d47230e12a40da840a83df317c6d7836f19d1079e16c8f9e83ab1b2c42f886503a31e2438d910d081e0bba04ac6470d7e4bbc04a40d981820c1c06c41cb8c3e3d620d1c1cb0c4e085c16382830d4245a417f81a32c35072e10b86270d421e2c3c7919705f21a1437441c58c46256a0e1c2c7160906fe3698af2832700ec0c941bd9dce00320dccee71f0506de2f38513112106be93c82bb078106b6317850c8357577463141998dc6528a0bfc3ff1e6d05be1ff85e92691056e2f38890828b084c00b413fabca473c1464135805a006ca358220826759ac2c6412385d632f2086c6a91ae9041635686b31b11040e2b1859081df034c06a865e81d718a438b40e7870e0f1205dc87f1a2502e65aa8b31081a2c5205bcaad152a085c56a40a59a2e2d42051c65702be0784476409f8c9604f204ac6471ea60cd435f855f1ed6240cb7f912d04c650542258eb0811f299c594408d842608ba03cc2c7156101c60388223002d01c655482d31b82088cb748ff5068201c46f58bab13fe300c893892b1606091c57786d705d60d841ab4071969e0b4c1118dc12dd237ac5d584c1158501a626084a68093090c35f8fa0808b34848804043a07a44142cf90e4808340fc2cd90e6807b33c4841403b8c6a18bc5a94039a1ba3c1c24990f8805f1dfc51a892b14a50026004901b005e010422390208013010421680451e4e0024729803b00721c8c03c4039808a3c9c0048e53038a407c1e7802f008200ec216902108a2409c01e8fed00721f3c1f8849325ea3b92020d021005e00e49874009a04200247e18175228200247e1804102ba3d5a020d023203600bc229803925163fb431b80451e4e042c03181c5203e0f3c02480091f86022c021870b0e9a0102021c1c5203e0f3c24980451e4e012403483f7021600247e18215026a010c3a24069808a3c9c0048fc30f9a010e8fb804194a20b52017d021008200247e1802f038a407c80e83d1008a3c9c01c815d1ca6058401d9023044a10dc77289b70176243c3ed87cf2036200c49a850b25ea04fa020c0091f864074020902309d6010c812404180123f0c0b0802fa03a00247e18f57008200bc2778175204500be020802f1eae071480f901d012a26dc038874d0fce26f403490250a2e3e940048fc3038606fc0228f270216071480f849f011606640ba902304f610d480d9021204e4db4487808d202e03ac7724069a03a071480f83d1093e3d5c0178095083601c43a687e7090a17dc3a987bb0b2a00247e180390392023c0349015013e028c80c80a51f4a065c642801d00663692052c2a3075616540db834706fe1bac32a40a3897a1bf4b2c408fa03a071480f83d1093e3d5c0178095083601c43a687e7090a15644de87530f7626dc2168041008a3c9c0858067011600e46f88df32052247c31f859d0bf218f49458fed008e1c2c0fb808f0a323e9204fc0091f86072401c81ee811f) (q (ReplayFast.packedGroup 6 0x56b43108ac1231e18ac30680d9227a38420edc6a1028645348ab81db151a29bc310824c83b71a8409586d90d22139c1f48143229a455c27983ab025e08246d78d5d1b3e188437181da84131a8406cc6d90d2204ac273820902861a3c8a69157049a2e1c6ad86211df636146a580d9191d093636f8143229a455c36c84f30dba174435191b306c20f0416093d28413050c36c812b0d2245348ab83ab1b062fac36f86a109ce29e46b98d3509e60fa4097862103b7076c8d64143a29a050c09586d90d221b7410484e7238e12fc5848eef04634db45b183c882871b742f682090db204ac2e8869122ae139c1f482311666050c0cd8d3284632fbc5f481110c09076e4b0895d03b61daa104c6d902561a8c34886dd09ce0fa4104863504622aec58e8b350d42188479142318c6a174429684392be618140df88850bda1c6c39b8b1e84131b64348812b09ce0fa48ab853d0dba2d2459f8527214a14040df82a30bda2d420efd14d04621b720cdc6a10c42182a08ac69f11b500a6122819b0a0600a46d486e10d5204547564029801a084c014819b0a062b4c5b38aba833704540148d9d0336117c19788d8822b04542818252822b00a46ce8abb15a65cc4109800d03bd00a66ce802902560454560824d028a0822126c12b1b3a094c3ec41159b3a04540a2951a822b045437080290256367430b85390fb225c208ac6e1022a367400682130c2e0932104c5030d52283455d4115805204ac6ce826b2ce2185c3ec40f981f21eaa014c1450052095455d845f1b3a077c13a402984aa2aec27f8209041e0bac22f8d9d001a084c13a8ba51c72087c10e8115144a395c13589510716186c365822b1a6200a469e425588be141c2818b090552003410982548553140c0cdc45f1b3a005c109819a8413117c6ce82090a0e140c5848017042609540cdc2a904ea066ca8d956085532b04a8d8be884ab3674129824d8a7209d4b538e7c8413117c6ce8abb15d2005c109827524861e8443486cb0d52094a0efce8b2a5e18946a6419b9afa189469b419189aa134c5af800c81f3141c07c411587fe3b4451241138d8256541cb95932a4a073c222870081f3559458740a98bba2052053c2b31445018e54e82c715e9004635085690c8a319462f86df18760bb4a2786211875003e29686af0dd61b7c15c80d90c42082412686350c7218ec07c8777055246cc7cb886f10e21bb48d6850106f60da43fc92250eca1fd40ef93a1001e018c25f8011068a067c34181132766133c24387ed0e8225f44ee887712ad004629680d90c421abc12686390c761b7c07c877723661bb48d6837b10e21fd40ef93a10c6a14043b28f970ff213fc008849b03520fa471e812b13fa13f426584e6802314b406c86210d5e082412686390c761b7c07c877723661bb48d6837b10de489443887f503be4e8437586350a021d9400780631f2e1fe41b4871706860274050876b0322004405380a9022613a408a819b1c7e44e47d741159f0244e4719411389fa0f4c34640a98dbe14b43bb85010c7618d4357868b05ce13f471e80a9112d029e26882e90229018e1a180630142067c7d9819b1f12004630491fb0f0a00440898255069d018e24d8f01014e4b44749400f86864e2c95f80630a8a12d425c82e5033e126c1f480a71c7a003c9688e8685cb0b9418a819b1f6231c47d643159f0a31c47be42e589de47eca878fac80c7073c0e982e51e92018c4fe91fb0352004408980a10b650b960ce819f0d063c2499e8ebe81f31bac29e80d90c42093431d86390c6a1abc29682091c2212fc21680f91bce153c669881b095a12ac4038e091c165b0c1e892ab2da103e625f842d03be076c07c84ad0956382470583d10116387207cc4bf085a1314a1a80ff01f237fc6e58ddd00c225043928fa6849b0ae429686af0dd627e4748850d231e2214443869f0a021c6c40f866b0a9e093470b8e111cbe12c432e84c50b2a03fc6e589c30bca1ca2126d38b257e385425e8545039e378c0ce819f1bbe4cf46ec42098dd617dc3178e9104124e2c39e8e148413385c7528e1081b3036410482e481b310fc29686df01b210f4126833b062a22041fb85851aa50cee2c28877187d093606c843d087e0d0c29686af06761e7424b8c1d198e17ac126433b8dbe220444483f70f92211466240d981b2082419d40d981b214b436f85010a96206c40383f72d8634fa19dccc5196e3d1434f85010e210b9621f844108760cec65b8501035a14341728cc8867710ec1a186eb0676106a220c277087f110421f82b90a5a3404280854b1036201cb618d4488830ae46ab8f0b0d3e0aa46a242b98a5a1b7c15c899a887f10f41a186df087e062cb61940b101218bc430844116aa05bc6af443f8a5a1bac21f8d4514d2266a21ec6df2be62204441880710c25b0c2208d450e2657cc44088072d8609dc69f443b889210f421d444994de10e4530443d8a5a062cb61940b100e18d440d843d19f9106e21f852d0a7a41242248a4306f20c5444087ad100e0fdc83d8ccf0836091c23b93250efe29c441e862f1c2e204c7034449887e41240c5844d2d86502c8cf862b0c6a18bc5e28c3f1882106c35d8b7a887f14b48248c3919120c544408883110e0fdc430881f083610fc22082771a891106357850305721b2221fccf7087b14042a5443b9a82) (ReplayFast.packedGroup 6 0x217c3d693fd060e083c18a432f8fe2022c04293b313490c563d693fd100e021c0458ae9277625ba183c85f100e021c045820f12ee26ec292851f12dd0bf64f793f085db00a436741a7834e0bb447341a785fa233418381a703c223fa0d3c2c7060e563404380850ec2069a183c8af05da228c17e833f11250bf6045831505fa22bc45a889911561a842938ccf099a202440791970f624ff44508113113a229ca9e9135042613ec45e42fd862a0bf4176833b065e27444bf939903c21d8c3af8765232e48943e393fd12de044c4ac9467076204ac1b0851329725844b1394a922f6457c183432f85da022c199898312f60cbc6674333862a1b8c17682fd06761a84043808b068a26cc26683330a410d16043808b273207843af8765233e1f1c41a851e8677021c0458085128624e455d893f03c213344024315862a27c418a808713a2022c19d852313650cee18a8abb0d424e74199d19f1982267218ac2fd05da021c0458089062a228c46488af277614ac19d880f113a1ec41a282eb06f622f412f88bb11360cca1bdc37b115d0c5617680870116021418a89e3131a078440284cd13990c569ce808701160e2c9cc875f0ece467c9dd89430d421ba418a861713b10c56043808b05da0e2c9cc875f233e4eec4a183150ec6465c3b3939d0d421ba44cc84fb0c4a084c4ea953d007a25621c5c2ed010e022c4bf93bb065f202c3f9832e86f7022c4d7434f8d3e53121a2c2ed010e022445093cd11450cfe042808904720cfc8cf878685fb2314176898913be0bf49cc89ec85fb021c045875f233e0bf219fc6e3010e022c19f86750a410cfe04280890c46585219dc36f010e022c9dd92472d150cce19e904c865f4e844bc4315810e0224912831512fe278c9e6896e862b48948cf8087011602249dd8521276e25da17ec521099a2712176c2ed05d2277c04582fd199e271217ec2e90116021440587f3276626a2176c9ed05d3144c00842e79072333c0c38477151d034e33393030a95024e2b980708123024404980d301aa13220d5c1ab157500b65398ccb03c2353a00dc01b00590aa693a8294853b0dbc860428f85fe2a2212ec03504b900b60169739051d02a637485390f4202a4a9e8c0084bb15bc12e826a851f089ca30426b84aa183a120c2f9157508c617c87b483930174027846c82af07240ab41dfac56281c6c441db8b061a6a0e3c6e31da9066e0508ab480230cfc008401f8482090c147801f1c99064e2b385af22861832073d29501cd050e43c91c71d0503f6ae388f081b30a5402788108023036400891b5155903660089157158a1b7406c85ed00222adc55e80fd13c200442968aba81b3004407e86dd0ba21b64351869301b218d40a18b0903362ef40c9836106b20f040c38abb058219b442386ef17c9064e31a81930de1066e0a18b0901b2004407e8eeb0327221438d82ed17ad050e06c81bf01fa004421c8aba81b300448ab8ac48023036435080fd0dba46d40c981430bda2b2c008843911d6188461b41438286064c06c80fd236a2b3c31a83e90d422b4c2968605187a1884152419382861b7411886dd03b617b40ef81be81b3050c1f480fd0dba174436c868f0d2645348ab80d90bda2d4430f857b105620a441287f510922c945109395053a1cdc5788aab04d6064a06cc0d9028608c436e40d983360b7406c9157038e077e8a68143238e12fc77741c7886246943108d028337455c8da8adc8287455c8da814315ba050c35086dd236a0aa42f68acb0336071c0ef419b8dba03f40a185d1236a066c61b42e591f6108a154d1b502861a8417280fd0c6a1b742e886d90d460aa2172c61f057f188461e41df81fa18d436e85d10db21a8c8da87490551071e8da86d9028603f421c81df18ba18d435086dd0ba21a8c347914d22ae164415488d1038e259cb368994838f2e644d194170792071c1e042a98dbe30cc41e892e84130f04142835683bf10b40ef41438dba08240a1424d8f2a2d42104c6dd0bda076e06c915703b6187c19995dc83b72d4436f8795170a57720a1d14f01fa1b64347914d22ae050c0ed92dd0b21076e8ab914d01fa050c36c868f0b22311c1e44143837e10ccb0e94191df2064c85140fd8dba1b64347914d22ae46d40ed82090bda050c154824d01f603f41e442a99a3635cc2199327084e587421494191df200cc84e80df0822054c84f84ed1ee109369458590828709348da91570dba453406c814303b608242f682a90db21a3c3498c3116120b941b08379057e3202172c6f311021e6c17e8590849b45341268b2c857f0d5c1e083c3020209bc2c8424da2ae1b748a680d903b608242f682a9049a140428683610c5642743ac90a88553360c6d78d290a024274797961d086601348ac424d8a020afa104c14301b2453436e9157236a08241368223055231b46dd80a505ba189c12642a98ba2107c5a5420982861a848a69157236a2d0c5ab8ad71696082430f8a631671082636e86d90d4645345a1915716ae2a9c596852d236a2b5c2e8868f0d262bb41358b5318d608249f1860084d736149d3930511750956b9d8612849b37b48d241dba29a03648ab81da84132d5c5a985b51695076e29e84f309ca3cc20a1d14d157d03660a1914d22ae04ac36c869109e614f427386dd0ba21a8c34781db180e2aec5fa8bdf1476))))) (q (q (q (ReplayFast.packedGroup 6 0x29a46ce85d7082e2e7a049cb3f02ca0584049417582c22ae40388175001a2cf20bac175030718843118b8082eb2a045734165967e2ae40b08b3f02ca2cf40d381750305069e6ce85d7012a2ce20c1c1bd15a105d64dd838d1a0e1d1c8af92950789059659e8b370c3e348c4df4161964e060c55c816104ee187c3108d3e82c31a8428794a90ba200448df827702c20b047c58b3716721acc0f48ad105ba08bc10981651c4e05d20b2c50f237e2ce413b8b370aaa52a42e88ae70dca37845858873025622b20b0c50f2952174400891bf04ee05940b08aa082cb1a8428794a90ba200448df8277166e2ce457c866913ae084c0b284fb02eb0d4c59d41658a1e52a42e886a115ce1b949e94161966e2ce41ef8af882bb14540084149804e122a09dc62303c2586a085c36f16a1030e06180ff2141030e042804b1dea020494588df009a40348468f33029242ac0b09095094a04ec398876d02ba429c0b281751ede34bc7e880c3021613d407488c3270207948ff905d04da0eac14b82d082bb0f34217827b08063dbc0ae8fd082c30204010913b2141052685084c7095e428209dd213240224dc853816503623dba080c2a91b3503ae6e290a280370e44167801b1a4e193c30786110d1e38aa024c6c10d7e0aec02440c98bde17cc2c4846c80931b0435f869124f2012494983c501c2457c38240a19aea2c84436408b9576591412040098d7e1b041e082c10d720024050824501162aec5a08ad3168603242eb81b91689022e07586c10d7e1ae40d7800901420914292870507860f0408081d7011607ac32780291b3a05242f7813b02c2429a0a4c5250e0a1afc360808b03d6368c25b8421018a1ae40a6821d214202ee34885f30b1202ea09dd6eb0bde5c6462a8775189503ae00483c10a4a1c141598e6081432cf45a385271661002635c813b15861b0456d83c307821afc0d7800915521a8c0eb80a101d62cf40a4953f169e13340808f5d0162287c77989db0316457c37b84b5030e2bbc9e1919882931ae456186c115b61334371868f0f323ad42ac892116b104ee36086a30d7e1ae41e181d7078206bc00480a110862b4c55d83c307821afc36081af00121a8c0eb86b9014209144218b4115462cd4371869d001a2c74109826281d71ae435f8b5516861dd459c40a1964e1b8c598869d048a2cac54f8ab7159e0e1c0758b1880131afc09d8245029200240508d7a80131afc59686a30d2600242e886cb001a217c10982090f362adc9218ae4829304ec0eb814910862cd20a4c13b048a075c35f8775029202846d3414983ae04ec3ba8abb0d7e1a8c349814900122d0a0a4c5d1001a084c104828515d2490c6ba87990052467c4b5932482771ae435f8b55014200242f982cd02021b04045813b029a08741428589034e0524960915f060a42048268fa9068e30620d3c6bf0d82022c3488f650842427c0fc80bb87ce1e42004c0090d7e1a3c2c5822d084202ec37b81a6845b457c97e81a7a156166c84940a18d721afcb7585ef014242ac210915e829b1ae435f868f0b223ce42c6413b859a040435c86c10d7e1a3c3498359041254ac9f483130292108405085910b1a2d8c2f9814d0301028635c86bf2dd617bc85586f70175022eae382488113188411a91c907d2174444b8f7b2619021e5f08a3d01422d92042c1a70116217c04283cf0d5223d2042c08b10be0bb40d3808711ba1aac36585d10bae1ebc2b380891cb204cc09d8917050223740458089010a021c44082ed280e18ac68588cc811302140d3828111ba022c42f86ab0d96175c3d785dd010e2204176892909f204f4aa089f6810b069c46e808b10be1aac36585dd065e069c14088dd010a022411c878b06fe2352043c33311c6022c42f87a505da069c14080870d565abc365822d0ba2245c4a485d70f5d021e045885f034e021c18386ca810f24cc0448087234e084c0d38e590bba257a199c08b10be069c1999249010e022414081a70d4a0d3404587c10cc6499a199c08b10be069c140894d24922204a0387c10cc658b2197c9e7093a26e2045c3330f5a4ff447188070f361e24043808b06760d1410982f90d160dec197852113310dee043808b0a4224921a2c017034d0cee0d3814505da1e6c0d3838b100e0be4344868b0cfe3ae4043808b0a422752197c085011223a218ac3e909310bb617681a71b3a0c54367832f10bd0c5601481a685db069c6ce83151076218417643158dc2069c14083ab148a1a7404580890c2e180c33d924d079d08ee2af86c101c2194c11d85c7244217a42124281834e091448281a705020c5436585e30bae1ebc46a8d9d0ba2021c04491c90426469c0d38d9d0ace174409991c9037e0bdc471826b075249c218ac1a70d4e1ebc35286a90502239c18a8a690d9e00a4b8189cc862b069c35583078d52254a140c307034e0914140895f10be1e6c0d38945028a54f2140c85f0fe20c54140885f0676217c3cd81a706f60d144b2437b90be0dec3cd838b8616084cad1832486f71eb49fe879b034e25341a2ca392a790cfe12f843486771b8430b8779034d0a060d38245050224a448e800d10be1e6c109953d12350a0631181a7048a217c3c4808501120a04109833b034e00344ea433b834e217c34e86e310790c1e473830710be0cce3f88315811602149d9893a860f) (ReplayFast.packedGroup 6 0x1dc35f800501761a3c006884123d2066430695150056092436380091caa0f2469380fb019103e600280950d7e003403b85890d8e00ac05d884123d20b4410e82490d2200cc3c84077800a025405d868f0d7e003442091e903321834123821304c6162c1f2913d09160ac4067836109be01dc0408143161208242818cf48177001404a86c70712571c54b8d9d005203e434986bf02ea00246b291831eca108412d8f61001a0a14a3f8177017643f207cc005071256cc7148dd122f60f140e7835b04de0032015c00501f200ac10d40f9800a5ce422a4095812a00140068f2b238a39ec40b8b89045d0256002800d01f20e2438095b32b8e1b1c16a91832332461434c82f3012a08a49a491c50f2217ca07cc161000a03e435f8f83238a3cac73d41998df2001465483c482c3001407c86bf0d260e248c18f83271e2df40cb40f98d8200a435180050b7e55d451c82bc815353642a64083877e0022035c703097a1c02002c08304ea217c03586eb000a10b401286e3002e084c3cd869d107a1e5c9218a408107005c10980050106360412286eb085a009437186c70d3a3a6cb7580a90f2e5cc415f4083805236746aa86eb000a10b40cc802480d70fbc1c4831d00d61afc1ea8dd102c2073c1ad8907002d0016002823307de01ae1c4831d00d61a4c8c18d65002e241c0b081f680d70e64753400580d64a3412282330d8e001407c830680d708ccb6b806b002e072c6238413265e101c04141cb89624a12035c06b04660acc32c8d07048a12ec25f86c7000a5b5c3d5801703964b7443c84ff060d0ace15983ef0c9a005c0e5944b1b45072e11986c7000a1eac1e2838d048a328c183850703960bda159c4bf07de01ac11996d70196037c32c9419002e097494582ed044d01ae159806a860f005c1098ca305b2528a182c1452e6108ceb6b8233060e0e241d2824519460c143d543078f561afc11982450e02191cb0983059b3a355417b4233871a4a34b8183050466170419c832c84671afcb6b85a91e361eac182827510ce207c4dd85252e060e3453496ab297e0ce484a80c3046639dc57484370a950c164dd8d0722f10bdea5185071d510bb602e808285b31e5c88a82be85a338d42f986bf122904365298a6b021a28d215eca89222a2daa127d53d24863032120c5ab165a01be120806e8083093c02040efae7203ba15dc6c705b21b2c42f879b24862b9c06d8ae4852f2adc2938ab8845f367401494a281e3501c96384a906de0b743e487a10e3a0ebc1d8953d230e03c40da822e8483165c1f541cd842e073211dcd9d005243f2099c3fd0205042626992d8818f188c13e402b852e157c36182eb0d3600ac71c821113dd00ae015800d042629a411d96a7097e1b0c14b855f001a031c175869b09a6518c084826b040249c472b8133009e3cfc26b87b9048108ee5c481f0818f0bac063823b2746564a108c21d042109061f1853d21f5042612080292e720a5c2af86c305d61a6cb53819102110906120802a852f00ac006829704ea217c3cd8213248629a45b781f0852f00ac13a885f0f36157c006821324860a5c361821d13de568c34d429794d25ce4467897312da00a42f0402bad4e00aa140cabb2b9a152a015cabb2ce209d4433881f0a962aecae6827510ca1c6c534802b251a5c0c3158a890ccd00ae2af800d0d8609d4433881f0d8e00ac55d9671152608742a5852505022a244d089151c5a27bcb89428184ea219c40f88650e362184534869d01a60e5c7768aae818f191c2af82eb072e031c9f8427d84ea217c534869d107a4a74193427b8a6a28aa13ac3cf0d4e1aa4596827504f60f3c3548b2a84eb29a4367802904ea191c9e18f6b10f613fc1e786a90d4600340b78201161224548b28e57000e39d213dc01714d20f3c33d861f042615f441386791d9d09d653492490a0a0f3a120c2410019098e10f800c8483084c311807994d207c2015c26d00e2188c34e80790482217c3c4883d0c4600ac123800d042609f2120ca690c461a7478783ce805729a433c8bf700561a020f8c2750cf21a149114085810a07c211cc085262108d604291e4845f0214205405f810a017a116c0851041082e0428cbe8387070c555420995764c7457441f98e2e0d9404441ebae362d520aec5ef02ba17c20f2c52b0a6a31220e6c627098106be3758164834f07340e794b8832b012c06c4165804a10b4289861f0bbe1a7c25f8b35004a2cfc35c8b270a02383c1fa4161aa5651fa04bcd91012e338a049c85f0f36022a012cb3f02c22ae40b28093032a0094006821302fe5cc40898ad0832b2ae40b08025001a084c0d3819503721e8443486cd035e2cd20dcd53d184506561e7885f0f36490c5734093967e024c0b28ab9048a362c0dc8d3f0c4206546ce9613035e528a0cac6210b7213e462a8d950bae065448c97308373362c6518d671a7e06c6310949e835f140c59341a7ad4e082a0a6c0c9029905d63498d6510821afc1c486590e0a59cc1ba4165967e058459e4093967e05840498b3c81d73fdc9a44093967e05940498ab902ea058401282d300e2069c2e88a691b3a396479b82f72ca60d041af82bd01d5069e7c58623001a084c8e281a70cf209d20d3c00d0426188c365885f0f1209f41238e7b2b262912049cb3f02ca024c5ce81a71f162e043108194834f)) (q (ReplayFast.packedGroup 6 0x31e064869d04ea217c06380d30b7205740a2836319c1057634e827510be031c06985b902b90516014827510ce207c42f869d06c60aba069c0c7072e1bac012827510ce207c06480d316ee2e6c7a68a2681a71bac01286c104ea219c40f88650e3629a4311814519b6141c069414584ea219438d8a692221031e13a886110be1a7459f86df018e05141fb86191739051613a885f167e1b7c063814510d21a7417580c907ee0d8c66e8d8b061a365a0a2c3f714fd031e13a885f0d3a0bac0638325028a05761b18d8e828b031c1758325167e09d442f869d05720d8c6b540c7967e031c5cd82b9171d03260a280c905d22cf413a8005167e1b7c43087eb279634f20a2c0c9041e057406482e9167a001459f8a6903220514b21419185d22cf40028b3f02c30ae464b415d85d22cf4002815d167d03261748b3d0192001459f86a50dbe05840bac5e302ad058600b82130a7218845ec97311871057615c8be48193001459f86df048a0ba43f58c5517e6005c69f82130191055e0bf81be829b09140a68017179e3314109869d2a7a465c63f8cdc819354f43d080c8829b05340ae833702ad05760ab85d1060229141d296e682af0c141228abc829b09140a6815727822d020abc2450f921b7c34e80c9163d05361228a1c82631a9452285f70bae04c433094871d1e2f3c6128c7911020b743d6830910b20d220a4c6a1158504fe0ee822c8263198c3328894823b557c56d411b85be15d208bccb50c5e32c2087c62d10b9041e74f8db681f70964b36829081f30da494040f1907a1ba444080f080bf1a7c37487a1107a22043d286ad0aaa21cca03946706de4f24963928115d6043c321864109e2017a07ac6352bd1038e36b95fb10990346b1f873b11110216350851d0109032631086e881531a8405440bb848e18b44c740a98c422a0404440a19cd22edc55881d51525025641e86e70dc201e4560409390be1e6c430869d049e31fc0dc408b800a2912041c00928fd019e347869300cd01de00495c080cf22ec37c93a6809318840fc40098712571c0f6952b0ad201243498d651082038c2108f65001205dc0b9806710f211cc0df40678d7e05340ae40498712571cad987010732055a021c6212359010637195f6805728f46f08a56803701040214005803602ec0028095001a087410f802b25ba0204623802f00ce0f148bd9665066a390a015c005012a003410e8049017600acb5383ff049227bc28887910ac6020a033c01b000a0254006821d00ce02ec01586c725ba311c01784bf07920f14b32817905a243f2033c049017600ac002809509fe00a42b0973900ce084c10e85ff00ee020e0c883ff0d36046c2734077985a59c4721973080cf00142ff8f82805f012c96e8290803700140338077012a0b3c041826f003636741c7925304260ef41dc82c1009202ec0158f1b00521b3c432871b0cde00bc49184e11a19020e006800480ef0014006800501161584015809500ee0874a358067009202ec4f780830d360524ba08321264a2a0c144817d020e144425f408b812a001410e821328d6019c1c8838f0092367404589ef074600a42af86cf0d36217c16d879b0461022e04a800500ce02ec10e9665019e3902041c64d08863c8478a4077800a0254033802b027e01dc2e88d9d129205fc72140778176019c04a8005043a01dcb3280f480ef020c05d81d7042600ac03b8049017600ac2ff83810d92217c43288670f361c6c40f808b052e1cb49218c568107019c1dd8005012a0874a358049017600ac27f80290ac227bc34d832105ea04740c040678092019c71483c480ef02a404986ce80cf019c26f8005001a001427f8f370d9e217c3cd802b00921c0c16087010c56149405d821310a2022a033c0490e0601ac714853f03a605f427280491c5200ac00280950e0601ac29f81d302fa04ac06882c10e0218ac05d8f3713f6019c0148c610d9e3d04454885f042629f499f879b051e1ee4615868080cf02541678049017600ac00285610bfe3e0c131811d04de00dc01393248093001404a86c70d221a3c35f800d00ee0b3c13780490b1617cc03384ff0052183c00d8f6902620024041832b08d9020e27f80c880cf00ac024869100ce020c08b84e6810700ac002809501761afc1248077059e1a3c006826f0d8e01242c585f3085a020c03386eb004a02841dc80f902fa03ec382813108da0cac0624131aa2a10849928c6081f73cdc367885f02561e6c371868f001a084c37b860f051e528a07cc691019305b427340a18056001405d80770d1e0034024858b0106019c3d98d0c8107504c0414067800a1b1c35f868f0092162c28885f2809300141ff8005012a1afc006858900ee0b3c1378e43238e137c0338049026243f2033c3d70051012600280950d7e003403b92dd1c860b3492982cf04de012401583ab20aa3c148759043220e0a8403384a501421c1404190c5134e01147f481b3058502861dc8e9c80ef0254002807705220034488868f00ee1be43078d9d00521ed4002868f00ee1be43078d9d005202ec00682130d46028203bc6eb0d8e001404a802b01761a3c35f800d108247a403b82d1085a009437185890ba206643068477048e0874109824904c61a8c348869d01f200dc221851109ce03240b583c506c2082415d83030d962f5c43093ca8193) (q (ReplayFast.packedGroup 6 0x293435b8a7a818736d495d8db0812712748ce82e681033f047c885171f7900d601a80f10192013c06380f925ba084c36381bf0bc6012c1108c470102296408680c301aa13fc36782d110ce024c40f828081ab03c4064804f010203e402592dd006a088452c80c7037e178c623810d01aa0e7c36380c30be6162407f8007053e064c84e8cab0a0e21d4485822a821b1b1c1a08005073903e601a80f101924b7402780c7148a0884040946b01fe03540b68179144a162411d40d5988e4b741e4403581e2032400392dd009e084c06381bf00620804101821d0bc6311c04080cd019600d40458a452736065c72e8b89078e07c40b18bb90a7100d60788201018e159401a826a8193032401480c701e203542c480c91b3a12fc26f90fc8193031c078813101aa12fc089800502461b1c2c4858707d2084c0df85e3019231ccab78e9910f213fc27184d902ee1b1434d916705ea258c5258125086a0a24000810c819306fc06380f101aa12fc2c483fd019204b407c84df10f104b62c483fd0b0e567a091d73907fa161c66a832524e209aa089c4bf018e03c406a858907fa1b1c0df8a45022604b409a80f9024504d60638a450d8e12fc07885890b0e06fc6398122825b1b1c2c483fd1c920a2c091c3411d31044e0638a45097e03c406a858907fa161c0df887918e603e461a930a8223303c10440f9a2ee16f425993c281ab12fc08984bf018e3cdc0788213037e001406a8563056a1b2c42f88610f36162c08886c70be6031c79b82b50d96219c40f885f0f36134c0788213055645bc01482db05f20a0206ac005097e031c79b813101e2084c0df82b50d96217c430879b01f208740918111084e45dc2af80d50b1627bc512828b22dd044629e80130d3a434c088812d2a7a31fc6224123826e2a0c8b6813522ee22fc13340f9818e3cdc15a86cb10be1e6c25f80f1042606fc009853d0dc60e14096812301f24402098c0f10426031c0df8405043e3cdc00984bf0dc6044c00282b50a7a0e14365885f0f36048c096934901f303e4869412d80260444a9e81e48247004c3718b891599044e06386c7037e29141a093491ce603e679f8ef881e3003406340d39592075454a40d184f6070a063c24501a2031c0a68c24818f034c0df8c5d018e2922069c14d01a3034412281bf002e084c069850718ba391cb9840d3802e084c002824501a6445463440d38dbe005c10982450d3a4ed442f82d91079034655d81bf0a0e09140028c051576342400940c983763d3a012c6df0d42009204bc5d9037d02361b4828c80cb5a9c0df405f8c5618d40f5402580be03c2009c01301922be2009cab900262cd450c86a103c201940468025012e154440d836315ce2cdc59d86e501522c6a04bc501164d02360f086a10dbe04ec04680d1012e03e2068c161194d025e310861705be0da411b87190426025c0688b291a8903462e88e592392368204bc0c91b3209d40989248811b0784046862119122dd416f836901a21c641098d67248a3502046c6a10dbe0784046406583c21a8430f8065035e0594824808d81f22b9a032c61f03c21a8403286df0dd6021407c8c1104fa329a032c61f03c22cfc01285df048a329c52780650d823162032c61f03c21b9465781892501004e59a80c915f202340098025085a059459f80650b2a025c2f88e62812f286404b808d1572078406986a106c62cec50c809700260094046816500ca2ae40f080d30f3654f410985d901920c2c7c5818310a5019659c81b7166d004e50c809701922ae457c82dd0d6207841b794f10f264f043a883db0a8e1c64097812d0f861efc298806503e61e9c88c93c9280e08e431d801281a71f0440d83b106c20dbc59f82792971025e04b8ad0811b023406487eb1432025c52295bf1b4231646718d910c2e0784459802522fe14046b6408d9432025c064808d1796338c610814d011f05d40de408d811a2b4459e87eb166a0dbc36f81e1011e54ca046c025011a314c62c80c783c2141c609408d804a2cfc06480d305ba031c0a68d991b22187c2ef81e110a60b041638ba109f2389c0468b5481a72fe455d86ab0bc61b2c0f08818818f009459e85e30379025e50c8113167e1b7c06480c705d6034c55c86a1012e338c4c08b7702460d841c98395028a33849e2832516c2445c66e801d00660fdc29d8881299e337a0a2c6a10192185c3178c330d5e3332091c2eb019219f41ab812319c2091c66e86170c5e155c75d4097812e2cd207ac21105f9025e55c86a1018e044c0698b3f0dbe032417581e101ea0514192815d06c20dcc1b8835906ae061c123812313ba368430b862f06c63aec0d28097110219ec2ad855d025e04b4164852f0469048e175835704b60d64a798e390d7a048c1988283248a4fc43f1812707b105760f086df076254cc3df86172232561a0a2c1e10dbe05141db87c1030620f20a2c0c91f1503d655081e10d422cfc36f82eb01ea2cdc30f8bc5250220bc1b0835906ae53cc12384151b421af419e833081eb38e40f08b3f0dbe0bac064867d278a097c1b08393072a0ecc99d83db222e0d3c00e80330a763652069cb3f0192034c5fc8abb1796078476b87c50e3605c488840d381921b7c35081450c4620f442480d304a22be42e886230dbe04ec07a95a11b150516671813b1b21034e06481a315f1) (ReplayFast.packedGroup 6 0xdbc0e092c7110622243d387c904320ed4030888d04164f22030c06101da01ec390813f1575086673f899f1cd5042e2e985d129520044180832b1cbe0e9c50a810b15fe501c44086df10462f7a085c61f0ba61a7c16e810b06de5864acd830921763a0410a8219058a4d92085c01119d20a9457b406f8ba252a400883010656397c1d38afd142a0c041218b4b0ba2042c037423f8ba62b52110c2490322149c0c941cd83e607dc0d186df0399079e21683f080eb10b403a407b885a01ea0ecc42d044106fe20681be835714040df41a98ac20f7204fc901013d04261fe8108834b15b411f415d8d3e2a62021c1e100850526240853503cd017e0b8801300be2aea08ec04b02e22aec0ae801281d3174400280e90096034caa7809481d3001434f85ef0ba2034c131826b01d2048c372856728aa4c343fa862b114a0792074c2510bde03a40dd86df04c604741358251041e048c04a92430f421b940a486e880bf028402f81cb001e082202fc05f00960576ad681f280bf097c02f815d041103a632386bf25dd027635080871bb1026635086e90f421d9c41e88810f824f5441b8231035607ec17591a5148e0b8c17086890cfe084c04c804b053e0644aca9593030e091c0d281a9172a4f1c07481d9013a18c43198296853f27cc9f18946852f11fc11a427b83da07ac0ee898505d65654a3293c504960d8413d428fa6f609ba146c5df037d0a2e5a88b41262a2caa144c3ed037d0a0e0af88ed2a66195a05fc46b017e06fa140cabb15d2057c4954143828606fa08ec26b023a02520bfc2df05ba05fa10bc1f3042e07da13ed2f509f509ee0f681eb2a660772012c08f012600940dd4279811e06ec09186ed01d500160028b4e8193001406440c7800a031a061c00501850526002814880bf001402f411d800a047208bc005022d09d6002846e805700140154087800a021a0efc00503bd00b6002802c835700140d540b9800a02e2137c00516a909ae00296e884d300142384267800a3d72131c0051e69096e0028f0a84b300145ff4251800a3702127c0050bb5092e00295e284930014abd4245800a36f211dc005135508e6002894a846f00144604233800a231a118c00513d508be00289c6845b00144e0422b800a262a110c0050a15087e0028c4e8437001464e4211800a35da104c00517d9080e0028c7c83f7001467541f9800a310a0fbc005171507ce0028be083e3001469c41ed800a332a0f5c0051a9d07960028a1e83bb001453941d5800a2a1a0e9c005145907460028bd0839700145e141bd800a2d1a0ddc00516b906e60028912836f00145d341b3800a2ec20d8c00518c506be0028cf2834700146b14199800a32d20c9c0051b1106460028db4831300146374183800a324a0bfc005183105d6002897482e300146044157800a2db20a6c00514b904b60028a5682470014577410f800a2a42083c005164504060028b9681d7001459840db800a2d92069c005155102860028a3c812b00145614093800a2c0a047c00515b5022e0028a7a80f300145264065800a5a3a025c00516b100ee0028baf0c5e2ec201ac0050aee3022014c10f020d009e02592dd0201005e34d8d852cc20052006c6c5004d001634e80170052001401a808b04ea2e24006885f0426025201ac029000a367401d869d27362d6c555861d1d8e14e442f86ab04ea2b72002c0290d3a001401a827510c23cb40914005807600140328add0d5600a400b80791e6e1b2c42f88650fe21c6c5558b250e6e18ac9e184771d66288203cc3ff002d0196014803b000a2aac00b800d0426060c5348275041e217c43281d11609001600b800d042600a434e817f02de3cb4002827510c2048a002c017005200141c080d3011e0282014c017030605c434e80290616084c00986e3012600f45678189279e2ada014cd9d02e200a459780db002500a66ce869d00521b3c1b1885e8077005c03c86a5030605c4009852b01d604b401d87a900c903ae009852b0ac2342c6c280150c56534c2e880ea80f305c403c862305722a7a03cc01702e21a9436f929d0496055a00bc245029a2b5403c8b51002e084c34e8abd2a7a1ff48cb882c829b05341078182829b091403c8b510d4a28740b88b1f03062bf40a681e115aa29a494e93af170a186c0ba4079802e084c1228005157a05343fe807915a9060e12288fd030605c40c88193006a09d442f88670f36207c5b88a0f03322bc4002950315bd06660c18193006a09d442f879b16e2218434e86df27962b8a0c9c191030605c40bf800d0d9e084c42f88671efe1e6c403881f0026490c50783f315c906460c181710a0e140c0df800d02fe084c0f881898c422c620c1cab5155e1b940b881b1156d05c655d8017042605c413a885f0f36218434e82f90d0a4f2c58e417596e62d320b8c24515762d040478ad282cb4fcc29d4161858a07ea0aec4cd13f2502c4408187100e09a45474145939e004a09acba3051904c6350886e825b3674a694125aac6386207ace3905d603d2091c8f90025044e3718115021a58045498a95154a2a9c54e8a9f0aaa071c660410d91da2b2457e8ab12c122bfa07fc7b908da06fa07cc6e3165a11a45c940f199ae1a9436f8bc90d3a4a7438b8a69070e307a06ac3a104820c446078c170a4e40da064cabb147a2f0cb618bec818f)))) (q (q (ReplayFast.packedGroup 6 0x9bc00286bf0abe17148b293c30096010400940678d4206f4083806710ea2bdc4e4801280cf06f400481070dca1a841638067002601ac27f8bad1392022a035c1bd0012015437282df234a04ac00986a110de4894761884909ce1a445d181350eba074a033c009020e015437286a1272a1fcc1f4889708ee004c14c804b0152001415185c304dd01062af86e50e862a043f9859107d20a6201bc4d3006d00260338041020e01ac02a80770012020c1c480e7254a03dc04a80d303ca099c350807904fe091c29f937080f350d46ed4077812a01ac03882d30d42034c04981e504ce01dc09d81bc80ef1b846eb80b3009501ae160808304a1019e03381230096015404a86a100f2020c166808f00d609bc753869301763592035c12b03ca01dc04182cf071203f400486bf01824bbc0358c51286a073c1ad82870001023e03c804b041e025437080552bba023a03cc0950d42012c3708055015601e404f827a80f3025437080550122025435080550dc21ba43d0807910e22034a3381f90026120466780988157012c05580950d421b8402a88710dd21fd43e487a1020e02bc108821f01162bdca9e81e10026084c1db8481058254a49d940af812a015437086a110e2041c40680af002612042668ccf113e06740ea40af812a015437086a110e2041c37487a10f9220340a2823103f607540d883b1076e04bc171836b06da0b2400986a1047a3e7c2ad855d0a6608d2055c107013f01540259593048e56540c3867300250246aee821e80f3519c03c40678026010404a84f904de1a8403386e300aa13ec109815d0dd200143d082608083004c02a809103961a840ba821b025a2ba426688f90a4e273c8cb8041033a1154085409183961a8400981830dc6080c10d8ae90a4e010c09640558c42041a01ec62103d500ce29f806b0a79009691a874f0529005e59685351c3d000e012809f05d64f140018273002e046402c8054802f00940018a5904be027cab182730cfa0bac9e29521007a005c18b82d7222e459c0784017804a000c52c825f013e558c7e28095002e49740bd4017804a000c1398213013e0bac33e803d000a0ca412d80170ace17bcb758e050981000e0128003015609f2001c025013e00cc17593c504be558c0488055024e047c0b281550005015617593c504be558ca908091116e000c88b81648067009404f825f2ac6024402a801d006602bc067829680ab0bac12f867d062e005c45b80550249027e01e802504be02f4179809f06b603d413e80cb032d03d634b82f104e6296407d82d701e3032c2fe8226813f097c05e86970c1e3614b199305013e09f492f8a58817b097c1bb88bb06ba0334b178e40804b06ec01e800500960914125802505d618bc2ab869f04da0d0c04a874310de20f438b888f04ca20dc88c87c1232e091c14f83570cfe1abc1b082f915ee08b437a8257076207d425082c90369009601e8245007a00140128094807b017c05e86a10dbe00f4025806501e220f443782eb01ea220441793e504dd00f619f816f007a0d04009853d044212fc84f40bd812a0acc02586170496043c0d786a127aa03c4374883705d603d413780bd048e0ecc0c840f1812a1a8414e80f103120b740c982b30096092c1b187430e2e0ac4aaf88810fe6084c0f68013043213342408553113e16440d0831485671a841c581a3232e31fc00940f1812a1a8436f8717232e0e2c35086df107a220402580f100250ac6aee8188853b043c03c8085029900c601882f1230a0804a8e415f957628cc14e8a2e814b23b40af80a5016e028c2a1428985622b0414490ce856328d45e38be30ea22eca157c62115e90aae7f08fdd0a2e3e6a060c6ff0ca236e2044c74301121fcc1098eb31e860302150c0c90a4e201c40d854e84c3158400b952d0615095605481dc842f18840c140f181e22e4410b40f1972203c201bc03704c209544584297891613220fec1ab29f10576371815c836b06d40fe423d8dc2133411e84810e2e035c4258527036108f60fc86b710e507b60d180f303da501c0fc42198dc6077c41f84cd03262bdc10bd5ef043d082e110819303be1c3a0e0d3c3009504fe32a85b70869046e31a81ba8033087c08081930032086a085c17f05f503ce31781a2816b52e4b0893411211018653b8a55150a2a2c3998a5a804701bc05a84db01d604fc037844707f2100422c806107d2004c00284c5286a096c01181c1009614ec00285d11c4a041c0ef84cd0dc603cc34f820b04b6001434f811b02162964091420b80be036c4b080a08383041c371869f2c1504fe03085d107d212b409f86c32096012c0098107053212043f7919f037a333c075413f80de139409f845d016904fe03084ad0ba212c42e480df01c204fc78f8152827f018425685d10962172425580df01c201bc002869f07d207040be8181262e096c11e95e50ad618540258013121e3a5c14a813e838301bc22c80b4827f155c371857f0e86085c3f982988217041c069809511ca079203dc1ab0a190186030826f012e01841ff96ea80df0ffc25f40618ba20184037807b0ba60fec56b407b80de174425f83ff169652a45a087fd16a2045431a82a5165501be28784be80c312fc2a085d108ba11641ff94a900de174c5ab85d30ba252a400883010656397c1d38023021618e4331863b15fe) (ReplayFast.packedGroup 6 0x340454023801621d4004800f0dd6017c35080030dbe001401e821700ca06ac12a804303e1006600c84df29fe001200cc4bf0016003c375800900be0014109821d13de011c00c816702ee05e41a0830127e20a9c16d830f00260be4124853d0f3e3e247498fe120761c6c42d800b11de00b200cc00f0dd601ac009401597224bec015950c8013002400580928013004c13180190ba2002400280150d4208240f981710292012c0599349010e008c6ec4015806a0054163801900121b8c00281a3021e17547288960806b005400c85d10dc60b1c43180050c5618bc02591c9136a21f200cc01500121b8c0058005003208240f981710a6a0b1c0a4804b010e02cc9e98dd51bba02748f08db28033005407580090442133437186a10e861c6c098919f01ae0bbc23b8009000a18ac9e1804b1f3e03ca00ac009000a040406d81f70366133435085350d5e3a4406b91350c5611dc0e0400f801206ea006c1930e76086a002c00b00120034001825b001e017c00a8123000a1a7c00482590dd21cec0dd40158016000c12c810f011a04b2007c00b0012000c57b814d035e080c00781fa801b01c4005c00900160054009800d04ea0842006c0390032004c006819103fa062c087400d80720064009800b001a00d40d883790282075201ac1ab035a012c0d5807b2b4e18ac01a40398032004c00a800d15d2086c0cc81ab00f6569c3158117006b11dc9bd40198016003400c816f04b6005460180408033004c00a800b001a012c032801900be5a9c002855702fe1a84025822104b220f401c88810902030c4d7820a8033012c1108259023a1a84374886f00721ec48cf84812b06006200ac03b006a00342b3801508ee04f4315805f0d42002c0ef804f0092064c02a8012809f00f412d86212d4e07c403d81a280770194125804b006a017c005803b0d42077c3178049809e3a4201dc6a110de467c0c981a3002608847cf403584c600d2015c4770056012a01ac00b03be003401d86a11806157c01a816f016612fc04e4035957605c4104852d009600d45c680670ba2499201dc10700ee06ec01d86df107a22040de81e5011203aca11804a8077036c08081b70366055c15286df009200ea03bc00504d601dca268849039a088c13588ef04ce03a47719051202101de08381e501d606ec0de80d3054a1b7c33185d48017004c19c800d044214f4035832b020e06e403b856700f2183432480c5001501e62558e5480ef012c2408207213501ae110853d213d019e104817100f62aea02ac2211065010613c81bc8073068c0f881eb03f21bb40c1400d8082002401c804700d6019c72f8a1500aa158448693a710fa4f0c14284ab06be334c246800c80ab002403580671cbe28541378105049e015403580670082081c084406b8082002401c804707fe09bc035824f00f25a041ff806b00961564032824b081204142e885a100ee20c203cc0090082011c1ff806b049e1954137810500ab01540094077aab6017a035c1a92691019e03380410072002432a804707fe27ec07789ef027e06943c840678082002401c804707fe27ec03385612e7253540358511144901ae01c80410012011c033890d10fa0a141ff84e101fe05a40b683c880cf00241278013044214f4881405580ca01aa027c2210025011e2f9893d00a900e601c80090082011c1ff85d12692093c32a80790b2500e60208047001200e4027862b049e243443e81a927864714938835f0a220722027c047008200240338655121a471401c81a9009e49c4b9d92e4809f011c00480410caa24348e283ff009e5cec2e68a150a2203fa033c04704c601041ff800900ce3cf4081807704dd019e004804100ce01e61378009238a098c03bc105002601ae025848f044214f487b8e171d2212040d14067a38a4f0c00982210a7a0d7c8814039808e01041ff80092692195412780670b2647140359079254a48742488039020d01ae0358491020e00e4056910480d7038406780df2746416403580ad1b9e00e4783827103ed01ae28880be80cf0ffc9a4824f0caa399c8e2842b095a4412023c009008217cc02380550f6e471c2c74047a38a109c023405584de025c2f9811b017243cc17290e4808f09bc04b85f3097e02e48724041801206ec13796eb1806001436f861f0ef900ae3158635051d00260758013099a06f4293800900820b7c350802b0dca015438480d703ba08cc24084550096031c2ff826f119602a40024041802601040eb80a1037a07cc004802b0686015429384cd00ce03240c587091016203c33b8c030e361ec41a583611c460f1416088ee808306f400483430542004a015c00906860154009802b1036201c76180c8805706f408380090dca01ac3508055002601040158af7008e07645d6808a808f08b437286a11002022c04d95330086053c16483670a524ad2015c1bd020e002437286a128aa203400985271f3e012cb618255000a05340de810700120d0c02a86a10026273c0f186e528aa2034935818d031e333c23e84792d863b0c3e08237005624ac0b08047042a08d2035c013037a074410485270a9e07840504041837a041c02082090026019e0d589c92b76149c26695a70ce2012c2a58477103a170c3fd826f037e13da020c10700121b9402a86a11d862124033963b0cd6174404b828d0c56)) (q (ReplayFast.packedGroup 6 0x1304558402384460b4c01140278006007c36880110016005413b8223170a0b4c0f4840f0ba2004c37180dd0196037c1958243016203fc8a1960708560b6c34b974107964d8c010839b025605ac0ac81a7004a3efc011802700523b840cf8fa2805303b401f80750e461f3c0f388b908323ffca158fee804f264c70d40258146195c8d2815103362a4a00fc003002a09dc005801103d2103c2e892d100fa119c0b6817309ce4d8c34a801f01ba037c2458021034e000601280010cad009611182d3028e008e7ff8a09142100861118b8505a6004c37180a50cba16ec03489f50052401a00fc00309aa1a64368801504ee002c1118b8503d217440098011032e007c29e80a527ba0a040a383a10596430200fc01309aa065c34c8695170a1b8c00e8ee9006e2f9c1b0801f022a0a0a00fc223028e01a450e401d870600cc975853e8017000c0f4801504ee103c2e880130dc60044768800b0da2001434c84d509b6137400e92d100fa05cc03f80d915b2261c16b925f042600c412e81971aaa029c160962f00d217ec030401d803205f40a980df0656169200cc0030022380c669960701fd002e00181e9002a09dc00886d90d22002c27284611f1e061493b87fe802b000c00a81e9002212fc00f800509a6136c26e80190039007e00c914e803b0074968802715b10076001801101fe45dc06f8e0300373c440be4019800600540088ed103d20064005800509ca162429b82b70ffe421c0a58f8e80331a5426a84d309b62d7c2c840158006174400880150a7a006457d800300222bdc0098527035612fc87d40198006004c00a853d0022006425f82d30036007487d9073035628aa00ec2d30a5618840e1895a8033000c00a81e915761a8400986e3170620f4424911116d202145d440158006004c3718019002a2aec35080e315450056001801105a612fc009801b0c42256c00a8a2a8037000c00882d300c6071483881ab16fd006600184bf0022004c57b8afb15ea00560d58e0d1391003e00986e30d3e21bc8cf858116163a543068687002e146a002c003000a002c009801103d2005400c87ff001d0066001801124ee089c8b3930903fe080401886b90d761b4429e80190522497c514914502a64bf406a4019a71a4aa49688e4e801f000c002800b09ca07a400a801900260fa4786801b271a4b4448780cb019e003c0be401b8006001400581e91e1a139400a801900260fa40088ad9052a05f47b3925f1452003e29f81532d8e103c3b885d10da21a6c2a985710c0e550c007401980060044349820d0daa089c15b87ff02fa04840a980cb24be520a00ac00303d2001400580111da213941fe80150d26335410686d505ea162409082b70ffe05f200ac00303d2002c0ad801f04ee471c1fe806f00223b442728013002a52a49e880090a7a4a2c5af817302c623ecb1981290482061c00c801b03dd006600194a90a7a011404b81fd1659005600186d103b5003e12686e30ffa2c2a005c00309ce0044005929f001a3d9c1549389052900360018277097d002e00180130dc6139c00280110016084c00686d90dba1aec2e8800f04ee089c209825d0402355400a842b019e28a472040158006004409580ff02d23f3c0348a470fed003e00186d90d7a1aec34991570a7a084c0088015251605a401780cb019e58cc09b8247032e10a41ac81110006455c00890c106220df40d59090801b000c005821309ce04ac009801102da03fc8a1800f001228fc36882050c1a5b7c0ad816b03d24c9c47084291452166400c801d15120034562401d80061b8c0088a4704a606ac2938fe7055d00663718abb05fe291c3cc825311a2356c0e385591689003e00184e704ee11d436896de8017000c273800b0dba1b5435d800f02da11d2007c16d0285002e001800f000a002c34786bb0d7a1b442c880152296065200ac003002203fc20e84288017000c00784e70db205b407f800b22de0c62005c003001e139c36c816d01fe28fc8b28005041a3c34009812b05b61a5c2c8860d03d205ac039831f06aa468c001853d0dc600446aa800b234a2aec15581e10fee2bdc5e985350511003e00180051e1a004c37184e70256103c13b8015267a4b4496780cd0196033c07f853f085607a4a6f86d107c216b416d973706a202d46aa865b001d0056001840f000a3c3400984e700220a541568fc524be28a403680ff0a7e10ac0018277081e1b8c095801103d2537c36883e10b5a0b6cb9b8351016a3554012800fa34a2b1455d800d8a562ed42bb89e88017000c00886e3144246940af4005800600440108005081e1004273804d00b2014c14a8293055a4d54514842b01fd001600180210022002c273804d00b2014c0028295052645dc15692a0801712fc001805d00ae0a4c14a82ad00a21394009801d00220024005925f145249740cb853f0002003c0068a20801f000ca5c970113a60c7c2d3400d943614ac87d81ab142d002e02883230013000c36a86bb0285001602d84bf01fd000e0058009001e1bac0018005001a08ac11c9739045e08ec0ba86a10096004c30d8d2c801b0014004800d07fe27ec4f796a704de003c375805f0a221e442738013026604ac124821314be0bfa006c009001e1bac02f86a10016000c36f84bf0032004c124853d21f621d4011883d10e21ba4440880d002a) (q (ReplayFast.packedGroup 4 0xb4c29a90031bde198c748400b85a6401406890128003000c0098011002a09dc0f4800b044600048ab800f08ce0294805400f8006000436c868f22ae002c0f4801504ee103c2e88011001e006ca6f80dd01be0cac00c401b8006000436c800f0d1e455c00a8277001600440f4840f0ba238c47018cd3003303fc8a18020801f000c00086d90d461a3c34980150022455c0058277170a07a420785d107d213940c08f8f030a4fa40a58e311c064f7432e800f022a28c4145400180060044005801504ee2e140f4840f00261b8c00c83e909ca118422d894f0002075c08a810d0dd21f2476b8aa3028a03e2000c003002205f49f480008033000c368801504ee002c5c2801103d2103c00986e3003e009c00c801b025604e426e813702b23ed40cb9297004602dc052802505ba007416d88d711a650fa011c2230056008c014402b8006088c00882d30ba2450c07f8e5f26ce373c072802d00560c6c7fd8ff920061524134402d9f723edc7c88f4b1f760a6c7e0401982d6343c00c402981024d9c7df401b8036139a011c0230006088c00882d30ba211449b380290057000c0088113075a0432014c0031ffa3c9418d8edb1ff6392c1128159146d008e001801104460b4c2e880231ffe000c5c286e3002227d401484c1157500a6001801103c2) (ReplayFast.packedGroup 2 0x185130006000436e8013295214f436a86bd0d761a8c34786910022001400582770b1600349e8893d00124e3ca31928b0452001c0b188fb00620352005c2d30a7a1b8c0528b850446002c00781c31bd2400c37480170f4208fca9e8ac4801f0b4c0078af7159e28ac6f48aea801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34742 : (runProg 6 (evenMask 217) (s34742,get4 s34742 0) p34742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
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
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h56 h64 h76 h84 h90 h106 h107 h110 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u12 := (R u76 Z546 76)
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
  have good : Claims4 f s34742 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3727,Z7518,(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4708,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1753 106),(R Z5403 u90 90),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2741,(R (R Z6551 u28 28) u40 40),Z2741,Z2741⟩⟩,⟨⟨(R Z190 u84 84),Z3882,(R Z7738 u28 28),(R Z190 u84 84)⟩,⟨(R Z1101 u30 30),(R (R Z5032 u78 78) u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1879,Z5527,Z1879,Z1879⟩,⟨(R u57 Z2942 57),Z6855,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4164 u20 20) u84 84) u112 112),(R Z7846 u40 40),(R u71 Z368 71)⟩,⟨Z1341,(R (R Z5123 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2247,(R Z5661 u102 102),Z2247,Z2247⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7028 u40 40),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4440 u109 109),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1578,(R (R Z5260 u102 102) u109 109),Z1578,Z1578⟩,⟨Z2586,(R Z5809 u107 107),Z2586,Z2586⟩,⟨Z3519,Z7275,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3763,(R (R Z7592 u28 28) u40 40),(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4920 u20 20) u78 78) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1797,(R Z5435 u109 109),Z1797,Z1797⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6720,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z267,(R Z4067 u78 78),(R (R Z7761 u28 28) u40 40),Z267⟩,⟨(R u7 Z1141 7),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R (R Z5559 u109 109) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6886,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4208,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,(R (R (R Z5144 u20 20) u84 84) u102 102),Z1379,Z1379⟩,⟨(R Z2320 u46 46),Z5693,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3351,Z7075,Z3351,Z3351⟩⟩,⟨⟨Z657,(R Z4532 u102 102),Z657,Z657⟩,⟨Z1601,(R Z5290 u109 109),Z1601,Z1601⟩,⟨Z2634,(R Z5833 u109 109),Z2634,Z2634⟩,⟨Z3570,(R Z7310 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3822,Z7627,(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R Z4953 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1838,(R Z5460 u102 102),Z1838,Z1838⟩,⟨Z2842,Z6778,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z315 7),(R Z4113 u78 78),(R Z7788 u40 40),(R u7 Z315 7)⟩,⟨Z1182,(R (R (R Z5084 u20 20) u84 84) u90 90),Z1182,Z1182⟩,⟨(R (R Z2078 u102 102) u112 112),Z5597,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u121 Z3057 121),Z6918,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4282 u90 90) u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5172 u20 20) u84 84) u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R Z5727 u102 102) u109 109),(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,⟨Z3390,(R Z7165 u40 40),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),(R Z4613 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5333 u90 90) u112 112),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2658,Z5864,Z2658,Z2658⟩,⟨Z3615,Z7408,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,Z7698,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,(R (R Z4991 u78 78) u102 102),Z1067,Z1067⟩,⟨Z1860,(R Z5490 u112 112),Z1860,Z1860⟩,⟨(R u56 Z2879 56),Z6817,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4134 u20 20) u84 84),(R Z7823 u40 40),(R u71 Z332 71)⟩,⟨(R u57 Z1244 57),(R (R Z5103 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z5628 u109 109),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6951,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z579 76),Z4348,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1553,(R (R Z5197 u90 90) u102 102),Z1553,Z1553⟩,⟨(R u121 Z2538 121),(R Z5749 u102 102),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3452,(R Z7243 u40 40),Z3452,Z3452⟩⟩,⟨⟨Z774,(R Z4644 u109 109),Z774,Z774⟩,⟨(R u65 Z1701 65),(R (R Z5371 u90 90) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2680,Z6245,Z2680,Z2680⟩,⟨Z3656,(R Z7480 u40 40),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3737,(R Z7525 u28 28),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4904 u20 20) u78 78) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5417 u90 90),Z1765,Z1765⟩,⟨Z2761,Z6641,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3886,(R (R Z7743 u28 28) u40 40),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R (R Z5041 u78 78) u112 112),Z1108,Z1108⟩,⟨Z1909,(R (R Z5534 u102 102) u109 109),Z1909,Z1909⟩,⟨(R u57 Z2946 57),Z6865,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z387,(R (R Z4170 u20 20) u84 84),Z7850,Z387⟩,⟨(R Z1363 u28 28),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5674 u107 107),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3318,(R Z7048 u40 40),Z3318,Z3318⟩⟩,⟨⟨Z606,Z4463,Z606,Z606⟩,⟨Z1583,(R Z5264 u102 102),Z1583,Z1583⟩,⟨Z2602,(R Z5816 u107 107),Z2602,Z2602⟩,⟨Z3528,(R Z7284 u40 40),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,(R Z7596 u28 28),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),(R (R Z4930 u78 78) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1816 u107 107),Z5439,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2792 62),(R Z6743 u40 40),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z271,(R (R Z4080 u78 78) u102 102),(R Z7765 u28 28),Z271⟩,⟨(R u7 Z1148 7),(R (R Z5071 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R Z5565 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),Z6890,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z436,Z4231,Z436,Z436⟩,⟨Z1386,(R (R (R (R Z5158 u20 20) u84 84) u107 107) u112 112),Z1386,Z1386⟩,⟨Z2403,Z5701,Z2403,Z2403⟩,⟨Z3357,Z7119,Z3357,Z3357⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4547 u102 102),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1605,(R Z5297 u112 112),Z1605,Z1605⟩,⟨Z2642,(R Z5839 u112 112),Z2642,Z2642⟩,⟨Z3579,(R Z7359 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,Z7634,(R u1 Z44 1)⟩,⟨Z1025,(R Z4960 u78 78),Z1025,Z1025⟩,⟨Z1846,(R (R Z5474 u107 107) u112 112),Z1846,Z1846⟩,⟨Z2863,Z6794,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z319 71),(R Z4119 u78 78),Z7796,(R u71 Z319 71)⟩,⟨(R u56 Z1202 56),(R (R Z5089 u20 20) u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R Z5604 u102 102),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R Z3092 u64 64),Z6923,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z519,(R Z4306 u90 90),Z519,Z519⟩,⟨(R Z1469 u30 30),(R (R (R Z5177 u20 20) u84 84) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2461,(R (R Z5732 u102 102) u112 112),Z2461,Z2461⟩,⟨Z3415,(R Z7183 u40 40),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z740 71),(R Z4617 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5343 u90 90) u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2662,(R Z6011 u40 40),Z2662,Z2662⟩,⟨Z3619,Z7435,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,(R Z7707 u40 40),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1074,(R Z5000 u78 78),Z1074,Z1074⟩,⟨Z1864,Z5498,Z1864,Z1864⟩,⟨(R (R u56 Z2900 56) u64 64),Z6826,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4140 u20 20) u84 84),Z7827,(R u7 Z336 7)⟩,⟨(R u57 Z1254 57),(R (R (R Z5108 u20 20) u84 84) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2191,(R Z5633 u112 112),Z2191,Z2191⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6973,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4364,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1557,(R Z5215 u112 112),Z1557,Z1557⟩,⟨(R u121 Z2547 121),(R (R Z5791 u107 107) u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3469,(R Z7250 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z783 u12 12),(R Z4655 u112 112),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1712,(R (R Z5384 u90 90) u107 107),Z1712,Z1712⟩,⟨Z2695,Z6357,Z2695,Z2695⟩,⟨Z3665,Z7484,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R Z7559 u40 40),(R u1 Z15 1)⟩,⟨Z859,(R (R (R Z4908 u20 20) u78 78) u84 84),Z859,Z859⟩,⟨Z1782,(R Z5423 u109 109),Z1782,Z1782⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6677 u40 40),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4052 u20 20) u78 78) u84 84),(R Z7750 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5056 u78 78),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z1923 u109 109),(R Z5538 u102 102),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z2956 121),(R Z6874 u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4182 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,(R (R Z5133 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z5681 u109 109),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3323,(R Z7058 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z620,(R Z4478 u107 107),Z620,Z620⟩,⟨Z1589,(R (R Z5278 u107 107) u112 112),Z1589,Z1589⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z5821 u109 109) u112 112),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3545,Z7293,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,(R Z7607 u40 40),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R (R Z4938 u78 78) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1821,Z5449,Z1821,Z1821⟩,⟨(R u56 Z2828 56),(R Z6759 u40 40),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4092 u78 78) u109 109),(R Z7771 u40 40),(R (R Z297 u78 78) u102 102)⟩,⟨(R u71 Z1163 71),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),Z5582,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),Z6894,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4254 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1390,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1390,Z1390⟩,⟨Z2411,(R (R (R Z5718 u102 102) u107 107) u112 112),Z2411,Z2411⟩,⟨Z3375,(R Z7134 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4594 u107 107) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5312,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2646,(R Z5848 u112 112),Z2646,Z2646⟩,⟨Z3596,(R Z7383 u40 40),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R Z7668 u40 40),(R u65 Z65 65)⟩,⟨Z1041,(R Z4966 u78 78),Z1041,Z1041⟩,⟨Z1850,(R Z5480 u107 107),Z1850,Z1850⟩,⟨Z2868,Z6806,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4125 u20 20) u84 84) u90 90),(R Z7808 u40 40),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5094 u20 20) u84 84) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2099 57),(R Z5619 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3106,Z6934,Z3106,Z3106⟩⟩,⟨⟨Z531,(R Z4334 u107 107),Z531,Z531⟩,⟨Z1484,(R (R Z5182 u20 20) u84 84),Z1484,Z1484⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z5737 u102 102) u112 112),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3427,(R Z7197 u40 40),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4623 u109 109) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z5350 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2666,Z6041,Z2666,Z2666⟩,⟨Z3635,(R Z7451 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R Z7723 u40 40),Z141⟩,⟨Z1079,(R (R Z5008 u78 78) u102 102),Z1079,Z1079⟩,⟨Z1868,Z5509,Z1868,Z1868⟩,⟨(R u57 Z2933 57),(R Z6841 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4148 u20 20) u84 84) u102 102),Z7831,(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R (R Z5114 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2202,Z5646,Z2202,Z2202⟩,⟨(R Z3233 u64 64),(R (R Z6996 u28 28) u40 40),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z588 76),Z4403,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1562,(R Z5227 u109 109),Z1562,Z1562⟩,⟨Z2556,(R (R Z5796 u107 107) u112 112),Z2556,Z2556⟩,⟨Z3489,(R Z7256 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z811,(R Z4671 u112 112),Z811,Z811⟩,⟨(R Z1734 u42 42),(R (R (R Z5390 u90 90) u109 109) u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6409 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3672,(R Z7502 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R Z7588 u28 28),(R u65 Z19 65)⟩,⟨Z884,(R (R (R (R Z4913 u20 20) u78 78) u84 84) u109 109),Z884,Z884⟩,⟨Z1790,Z5429,Z1790,Z1790⟩,⟨(R u62 Z2777 62),Z6713,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z262,(R (R Z4059 u78 78) u90 90),(R (R Z7754 u28 28) u40 40),Z262⟩,⟨(R u7 Z1132 7),(R (R Z5060 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1949 u46 46),(R Z5553 u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2963 121),Z6878,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4188 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R (R (R (R Z5139 u20 20) u84 84) u102 102) u107 107),Z1375,Z1375⟩,⟨Z2313,(R Z5687 u112 112),Z2313,Z2313⟩,⟨Z3333,Z7068,Z3333,Z3333⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4523 u102 102) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1594,(R Z5284 u107 107),Z1594,Z1594⟩,⟨Z2620,(R Z5826 u109 109),Z2620,Z2620⟩,⟨Z3563,Z7300,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,Z7616,(R u1 Z36 1)⟩,⟨Z958,(R (R Z4946 u78 78) u90 90),Z958,Z958⟩,⟨Z1828,(R (R Z5456 u102 102) u109 109),Z1828,Z1828⟩,⟨(R u56 Z2833 56),Z6767,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4100 u78 78),Z7780,(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),(R Z5589 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3045 121),Z6898,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z4263 u90 90),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u76 Z1426 76),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2426,(R (R Z5723 u102 102) u107 107),Z2426,Z2426⟩,⟨Z3384,(R Z7153 u40 40),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),(R Z4599 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,(R Z5326 u90 90),Z1637,Z1637⟩,⟨Z2652,Z5855,Z2652,Z2652⟩,⟨Z3610,Z7400,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,Z7687,(R u65 Z69 65)⟩,⟨Z1053,(R Z4978 u78 78),Z1053,Z1053⟩,⟨Z1855,(R Z5486 u109 109),Z1855,Z1855⟩,⟨(R Z2874 u120 120),Z6811,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4129 u20 20) u84 84),Z7812,(R u71 Z328 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5098 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u106 Z2164 106),(R Z5624 u107 107),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z6941 u40 40),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4339 u109 109),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5188 u20 20) u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),(R Z5742 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3443,(R Z7228 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z761,(R Z4635 u109 109),Z761,Z761⟩,⟨(R u65 Z1694 65),(R (R (R Z5365 u90 90) u102 102) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2672 56),(R Z6081 u40 40),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3645,(R Z7469 u40 40),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3878,Z7732,(R (R Z165 u12 12) u20 20)⟩,⟨Z1086,(R (R Z5024 u78 78) u107 107),Z1086,Z1086⟩,⟨Z1873,Z5515,Z1873,Z1873⟩,⟨(R u57 Z2938 57),Z6849,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4158 u20 20) u84 84) u109 109),Z7842,(R u71 Z364 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5119 u20 20) u84 84) u109 109),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2212,(R (R Z5656 u102 102) u112 112),Z2212,Z2212⟩,⟨Z3255,(R Z7011 u40 40),Z3255,Z3255⟩⟩,⟨⟨(R u76 Z592 76),(R Z4427 u102 102),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1566,(R Z5240 u112 112),Z1566,Z1566⟩,⟨Z2576,(R (R Z5801 u107 107) u112 112),Z2576,Z2576⟩,⟨Z3503,Z7262,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z823 1),Z4696,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1740 106),(R (R Z5395 u90 90) u109 109),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2722,(R Z6495 u28 28),Z2722,Z2722⟩,⟨Z3718,Z7514,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,Z7519,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4716,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1754,(R Z5406 u90 90),Z1754,Z1754⟩,⟨Z2744,(R Z6555 u28 28),Z2744,Z2744⟩⟩,⟨⟨Z194,Z3883,(R Z7739 u28 28),Z194⟩,⟨(R Z1102 u30 30),(R (R Z5035 u78 78) u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1893,Z5530,Z1893,Z1893⟩,⟨(R u57 Z2943 57),(R Z6858 u40 40),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4166 u20 20) u84 84),(R Z7847 u40 40),(R u71 Z369 71)⟩,⟨Z1352,(R (R Z5125 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2248,(R Z5662 u102 102),Z2248,Z2248⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7030 u40 40),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4443 u112 112),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1579,(R (R Z5261 u102 102) u112 112),Z1579,Z1579⟩,⟨Z2589,(R Z5810 u107 107),Z2589,Z2589⟩,⟨Z3521,Z7277,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3775,(R Z7593 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4921 u78 78) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1813 u107 107),(R Z5436 u112 112),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6722,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z268,(R Z4071 u78 78),(R (R Z7762 u28 28) u40 40),Z268⟩,⟨(R u7 Z1143 7),(R (R (R Z5066 u20 20) u84 84) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R Z5560 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z6887,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),(R Z4212 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,(R (R (R Z5146 u20 20) u84 84) u102 102),Z1381,Z1381⟩,⟨Z2321,Z5696,Z2321,Z2321⟩,⟨Z3352,(R Z7077 u40 40),Z3352,Z3352⟩⟩,⟨⟨Z663,(R Z4535 u102 102),Z663,Z663⟩,⟨Z1602,(R Z5291 u109 109),Z1602,Z1602⟩,⟨Z2635,(R Z5834 u109 109),Z2635,Z2635⟩,⟨Z3572,Z7312,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7628,(R u1 Z41 1)⟩,⟨(R Z968 u84 84),(R (R Z4955 u78 78) u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1839 u40 40),(R Z5462 u102 102),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2843,Z6786,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z316 7),(R Z4114 u78 78),Z7791,(R u7 Z316 7)⟩,⟨Z1184,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1184,Z1184⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z5599 u102 102) u107 107),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u121 Z3059 121),Z6920,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4283 u90 90) u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1447,(R (R (R Z5173 u20 20) u84 84) u112 112),Z1447,Z1447⟩,⟨(R (R Z2451 u109 109) u112 112),(R (R Z5728 u102 102) u109 109),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3405,(R Z7166 u40 40),Z3405,Z3405⟩⟩,⟨⟨(R u71 Z733 71),(R Z4614 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5338 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2659,Z5865,Z2659,Z2659⟩,⟨Z3616,(R Z7413 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R Z7700 u40 40),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R (R Z4993 u78 78) u107 107),Z1070,Z1070⟩,⟨Z1861,(R Z5492 u112 112),Z1861,Z1861⟩,⟨(R u56 Z2885 56),Z6818,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4135 u20 20) u84 84),(R Z7824 u40 40),(R u71 Z333 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z5104 u20 20) u84 84) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2177 106),(R Z5630 u109 109),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6957,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z580 76),Z4352,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1554,(R (R Z5200 u90 90) u109 109),Z1554,Z1554⟩,⟨(R u121 Z2541 121),(R Z5752 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3454,Z7245,Z3454,Z3454⟩⟩,⟨⟨Z778,(R Z4647 u109 109),Z778,Z778⟩,⟨(R u65 Z1703 65),(R (R Z5372 u90 90) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2683 56),(R Z6273 u40 40),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3658,(R Z7481 u40 40),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R (R Z7526 u28 28) u40 40),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R (R (R Z4905 u20 20) u78 78) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1770,Z5419,Z1770,Z1770⟩,⟨Z2764,Z6661,Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3898 u78 78),(R Z7744 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R Z5046 u78 78),Z1114,Z1114⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5535 u102 102) u112 112),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z2947 57),Z6866,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4172 u20 20) u84 84),Z7852,(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R (R (R Z5130 u20 20) u84 84) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5676 u107 107),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3319,Z7050,Z3319,Z3319⟩⟩,⟨⟨Z609,Z4464,Z609,Z609⟩,⟨Z1585,(R Z5266 u102 102),Z1585,Z1585⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z5817 u109 109) u112 112),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3530,(R Z7286 u40 40),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3782,Z7598,(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4931 u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),(R Z5445 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2825,Z6751,Z2825,Z2825⟩⟩,⟨⟨Z285,(R (R Z4087 u78 78) u107 107),(R Z7766 u28 28),Z285⟩,⟨(R u7 Z1149 7),(R (R Z5072 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),(R Z5571 u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),(R Z6891 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,Z4232,Z440,Z440⟩,⟨Z1387,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1387,Z1387⟩,⟨Z2404,Z5704,Z2404,Z2404⟩,⟨Z3359,Z7121,Z3359,Z3359⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4548 u102 102),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1606,Z5301,Z1606,Z1606⟩,⟨Z2643,(R Z5842 u112 112),Z2643,Z2643⟩,⟨Z3589,(R Z7360 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R Z7646 u28 28),(R u65 Z62 65)⟩,⟨Z1028,(R Z4962 u78 78),Z1028,Z1028⟩,⟨Z1847,(R Z5475 u107 107),Z1847,Z1847⟩,⟨Z2864,Z6795,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z320 71),(R Z4120 u78 78),(R Z7798 u40 40),(R u71 Z320 71)⟩,⟨(R Z1203 u20 20),(R (R Z5090 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,(R Z5606 u102 102),Z2083,Z2083⟩,⟨(R (R Z3093 u28 28) u64 64),Z6925,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4308 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1470 u30 30),(R (R Z5178 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z5733 u102 102) u112 112),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3422,Z7188,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),(R Z4618 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,(R (R Z5344 u90 90) u109 109),Z1659,Z1659⟩,⟨Z2663,Z6017,Z2663,Z2663⟩,⟨Z3620,Z7437,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R Z7713 u40 40),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1075,(R (R (R Z5003 u78 78) u102 102) u107 107),Z1075,Z1075⟩,⟨Z1865,Z5501,Z1865,Z1865⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z6830,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4142 u20 20) u84 84),Z7828,(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),(R (R Z5109 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,(R Z5636 u112 112),Z2194,Z2194⟩,⟨Z3211,Z6976,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z584 76),Z4376,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1558,Z5218,Z1558,Z1558⟩,⟨(R u121 Z2548 121),(R (R Z5792 u107 107) u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3470,(R (R Z7252 u28 28) u40 40),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z790 76),(R Z4665 u112 112),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1718,(R (R Z5385 u90 90) u107 107),Z1718,Z1718⟩,⟨Z2700,Z6359,Z2700,Z2700⟩,⟨Z3666,Z7485,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,Z7564,(R u1 Z16 1)⟩,⟨Z864,(R (R (R Z4909 u20 20) u78 78) u84 84),Z864,Z864⟩,⟨Z1787,(R Z5424 u112 112),Z1787,Z1787⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6683 u40 40),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4055 u78 78),(R Z7751 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5057 u20 20) u84 84) u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1931,(R Z5540 u102 102),Z1931,Z1931⟩,⟨(R u121 Z2957 121),(R Z6875 u40 40),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4184 u20 20) u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1372,(R (R Z5134 u20 20) u84 84),Z1372,Z1372⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z5683 u109 109),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3325,Z7059,Z3325,Z3325⟩⟩,⟨⟨Z621,(R Z4484 u109 109),Z621,Z621⟩,⟨Z1590,(R Z5279 u107 107),Z1590,Z1590⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z5822 u109 109) u112 112),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3547,Z7295,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R Z7613 u40 40),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R (R Z4939 u78 78) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1822,Z5452,Z1822,Z1822⟩,⟨(R u56 Z2829 56),Z6761,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4094 u78 78) u112 112),(R Z7777 u40 40),(R (R Z298 u78 78) u102 102)⟩,⟨(R u71 Z1165 71),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),Z5583,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),Z6895,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4255 u90 90),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1391,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1391,Z1391⟩,⟨Z2412,(R (R Z5719 u102 102) u107 107),Z2412,Z2412⟩,⟨Z3376,(R Z7135 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4595 u107 107) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5316 u90 90) u102 102),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2647,(R Z5849 u112 112),Z2647,Z2647⟩,⟨Z3606,(R Z7389 u40 40),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R Z7678 u40 40),(R u65 Z66 65)⟩,⟨Z1044,(R (R Z4968 u78 78) u102 102),Z1044,Z1044⟩,⟨Z1851,(R (R Z5481 u109 109) u112 112),Z1851,Z1851⟩,⟨Z2869,(R Z6808 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7809 u40 40),(R u71 Z325 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5095 u20 20) u84 84) u112 112),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5620 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3117,(R Z6936 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R Z545 u107 107),(R Z4335 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1487,(R (R Z5183 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2507,(R Z5738 u102 102),Z2507,Z2507⟩,⟨Z3428,Z7199,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4624 u109 109) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1675 1),(R Z5351 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u56 Z2667 56),Z6043,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3641,Z7454,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3875,(R Z7724 u40 40),(R (R Z162 u12 12) u20 20)⟩,⟨Z1080,(R (R Z5010 u78 78) u102 102),Z1080,Z1080⟩,⟨Z1869,(R Z5510 u102 102),Z1869,Z1869⟩,⟨(R u57 Z2935 57),(R (R Z6843 u28 28) u40 40),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7832,(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R (R Z5115 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2204,Z5652,Z2204,Z2204⟩,⟨(R Z3234 u64 64),(R Z6998 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z589 76),Z4408,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1563,Z5234,Z1563,Z1563⟩,⟨Z2560,(R (R Z5797 u107 107) u112 112),Z2560,Z2560⟩,⟨Z3498,Z7258,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),(R Z4672 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R (R Z5391 u90 90) u109 109),Z1735,Z1735⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6411 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3675,Z7503,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R Z7589 u28 28),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),(R (R (R (R Z4914 u20 20) u78 78) u84 84) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1791,Z5431,Z1791,Z1791⟩,⟨(R u62 Z2780 62),Z6717,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z263,(R (R Z4060 u78 78) u90 90),(R Z7756 u28 28),Z263⟩,⟨(R u7 Z1135 7),(R (R Z5061 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5554 u107 107),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6882,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4191 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,(R (R (R (R Z5140 u20 20) u84 84) u102 102) u109 109),Z1376,Z1376⟩,⟨(R Z2316 u46 46),(R Z5688 u112 112),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3335,Z7070,Z3335,Z3335⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4524 u102 102) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1595,(R (R Z5285 u109 109) u112 112),Z1595,Z1595⟩,⟨Z2623,(R Z5827 u109 109),Z2623,Z2623⟩,⟨Z3564,(R Z7302 u40 40),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,(R Z7624 u40 40),(R u1 Z37 1)⟩,⟨Z961,(R (R Z4947 u78 78) u90 90),Z961,Z961⟩,⟨Z1832,(R (R Z5457 u102 102) u112 112),Z1832,Z1832⟩,⟨(R u56 Z2834 56),Z6770,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4103 u78 78),Z7781,(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5081 u20 20) u84 84) u90 90) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),(R Z5591 u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),Z6899,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,(R (R Z4271 u90 90) u102 102),Z493,Z493⟩,⟨Z1427,(R (R (R Z5168 u20 20) u84 84) u109 109),Z1427,Z1427⟩,⟨Z2427,(R (R Z5724 u102 102) u107 107),Z2427,Z2427⟩,⟨Z3385,Z7155,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),(R Z4600 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1638,(R (R Z5329 u90 90) u102 102),Z1638,Z1638⟩,⟨Z2655,Z5856,Z2655,Z2655⟩,⟨Z3611,Z7404,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R (R Z7692 u28 28) u40 40),(R u65 Z70 65)⟩,⟨Z1054,(R Z4985 u78 78),Z1054,Z1054⟩,⟨Z1856,(R Z5487 u109 109),Z1856,Z1856⟩,⟨(R Z2875 u120 120),Z6812,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4130 u20 20) u84 84),Z7813,(R u71 Z329 71)⟩,⟨Z1235,(R (R Z5100 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u110 (R u106 Z2167 106) 110),(R (R Z5625 u109 109) u112 112),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R Z3121 u122 122),Z6948,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4340 u109 109),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5189 u20 20) u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2524 57),(R Z5743 u102 102),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3445,(R Z7233 u40 40),Z3445,Z3445⟩⟩,⟨⟨Z762,(R Z4636 u109 109),Z762,Z762⟩,⟨(R u65 Z1695 65),(R (R (R Z5366 u90 90) u102 102) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,(R Z6083 u40 40),Z2674,Z2674⟩,⟨Z3647,Z7473,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3879,(R Z7734 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨Z1088,(R (R Z5027 u78 78) u107 107),Z1088,Z1088⟩,⟨Z1874,Z5516,Z1874,Z1874⟩,⟨(R u57 Z2939 57),Z6850,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4160 u20 20) u84 84) u109 109),(R Z7843 u40 40),(R u71 Z365 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5120 u20 20) u84 84) u112 112),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2213,(R Z5657 u102 102),Z2213,Z2213⟩,⟨Z3256,(R Z7017 u40 40),Z3256,Z3256⟩⟩,⟨⟨(R u76 Z593 76),(R Z4435 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1569,(R Z5247 u102 102),Z1569,Z1569⟩,⟨Z2581,(R Z5802 u107 107),Z2581,Z2581⟩,⟨Z3505,(R Z7267 u40 40),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z825 1),Z4703,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1741,(R (R Z5396 u90 90) u109 109),Z1741,Z1741⟩,⟨Z2731,(R Z6513 u40 40),Z2731,Z2731⟩,⟨Z3719,Z7515,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,Z7520,(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z4730,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1758 106),(R Z5407 u90 90),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2757,(R Z6563 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3884,(R Z7740 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R (R Z5036 u78 78) u112 112),Z1103,Z1103⟩,⟨Z1894,Z5531,Z1894,Z1894⟩,⟨(R u57 Z2944 57),Z6863,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4167 u20 20) u84 84),(R Z7848 u40 40),(R u71 Z370 71)⟩,⟨Z1358,(R (R Z5126 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2250,(R (R Z5672 u107 107) u109 109),Z2250,Z2250⟩,⟨(R (R Z3261 u125 125) u128 128),Z7032,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z598 76),Z4451,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1580,(R Z5262 u102 102),Z1580,Z1580⟩,⟨Z2590,(R Z5812 u107 107),Z2590,Z2590⟩,⟨Z3524,(R Z7278 u40 40),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3776,(R Z7594 u28 28),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R (R Z4928 u78 78) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1814,Z5437,Z1814,Z1814⟩,⟨(R u62 Z2789 62),Z6724,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z269,(R Z4076 u78 78),(R Z7763 u28 28),Z269⟩,⟨(R u7 Z1145 7),(R (R Z5067 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R Z5562 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z6888,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4223 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,(R (R (R Z5147 u20 20) u84 84) u102 102),Z1384,Z1384⟩,⟨Z2401,Z5697,Z2401,Z2401⟩,⟨Z3353,Z7084,Z3353,Z3353⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4539 u102 102),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1603,(R Z5294 u112 112),Z1603,Z1603⟩,⟨Z2637,(R Z5837 u109 109),Z2637,Z2637⟩,⟨Z3574,(R Z7322 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,Z7630,(R u1 Z42 1)⟩,⟨Z969,(R (R Z4957 u78 78) u107 107),Z969,Z969⟩,⟨(R Z1843 u40 40),(R Z5463 u102 102),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2851,(R Z6788 u40 40),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z317 7),(R Z4115 u78 78),Z7792,(R u7 Z317 7)⟩,⟨(R u56 Z1191 56),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z5602 u102 102),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R Z3069 u107 107),Z6921,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4291 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1459,(R (R (R Z5174 u20 20) u84 84) u112 112),Z1459,Z1459⟩,⟨(R (R Z2452 u107 107) u112 112),(R (R Z5730 u102 102) u109 109),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3412,Z7167,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z736 71),(R Z4615 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5339 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2660,Z5868,Z2660,Z2660⟩,⟨Z3617,Z7416,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,Z7701,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,(R (R Z4995 u78 78) u112 112),Z1072,Z1072⟩,⟨Z1862,(R Z5493 u112 112),Z1862,Z1862⟩,⟨(R u56 Z2891 56),Z6820,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z334,(R (R Z4136 u20 20) u84 84),(R Z7825 u40 40),Z334⟩,⟨(R u57 Z1248 57),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z5631 u109 109),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z581 76),Z4355,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1555,(R Z5206 u90 90),Z1555,Z1555⟩,⟨(R u121 Z2542 121),(R (R (R Z5789 u107 107) u109 109) u112 112),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3456,Z7247,Z3456,Z3456⟩⟩,⟨⟨(R Z779 u12 12),(R Z4648 u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2690 u20 20),Z6281,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3661,(R Z7482 u40 40),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,(R Z7529 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4906 u20 20) u78 78) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,(R Z5420 u102 102),Z1773,Z1773⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6673 u40 40),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3903 u20 20) u84 84),(R Z7746 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5050 u78 78),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z1921 u102 102) u109 109),(R Z5536 u102 102),(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨(R u57 Z2948 57),Z6868,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4174 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),(R (R (R Z5131 u20 20) u84 84) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2267 u12 12),(R Z5679 u107 107),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3321,Z7054,Z3321,Z3321⟩⟩,⟨⟨Z615,Z4467,Z615,Z615⟩,⟨Z1586,(R Z5267 u102 102),Z1586,Z1586⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z5818 u109 109) u112 112),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3531,Z7287,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3783,Z7603,(R u65 Z29 65)⟩,⟨Z917,(R Z4935 u78 78),Z917,Z917⟩,⟨Z1818,(R Z5447 u112 112),Z1818,Z1818⟩,⟨(R u56 Z2826 56),Z6755,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4088 u78 78) u107 107),(R Z7767 u28 28),(R Z294 u78 78)⟩,⟨(R u71 Z1158 71),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),Z5576,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3029 57),Z6892,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z446,Z4240,Z446,Z446⟩,⟨Z1388,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1388,Z1388⟩,⟨Z2407,Z5707,Z2407,Z2407⟩,⟨Z3372,(R (R Z7132 u28 28) u40 40),Z3372,Z3372⟩⟩,⟨⟨Z705,(R (R Z4590 u107 107) u109 109),Z705,Z705⟩,⟨Z1614,Z5303,Z1614,Z1614⟩,⟨Z2644,(R Z5843 u112 112),Z2644,Z2644⟩,⟨Z3591,(R Z7378 u40 40),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R Z7649 u28 28),(R u65 Z63 65)⟩,⟨Z1032,(R Z4964 u78 78),Z1032,Z1032⟩,⟨Z1848,(R Z5477 u107 107),Z1848,Z1848⟩,⟨Z2865,Z6797,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4123 u20 20) u84 84),Z7801,(R u71 Z321 71)⟩,⟨Z1210,(R (R (R Z5091 u20 20) u84 84) u102 102),Z1210,Z1210⟩,⟨(R u57 Z2095 57),(R (R Z5617 u107 107) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6927 u40 40),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),Z4315,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1471 u30 30),(R (R Z5179 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5734 u102 102) u112 112),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3424,(R Z7192 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z745 71),(R Z4619 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),(R (R Z5345 u90 90) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2664,Z6029,Z2664,Z2664⟩,⟨Z3632,(R Z7446 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,Z7714,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R Z5006 u78 78) u102 102),Z1076,Z1076⟩,⟨Z1866,Z5502,Z1866,Z1866⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z6834 u40 40),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4144 u20 20) u84 84),Z7829,(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R (R Z5110 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,(R Z5637 u112 112),Z2196,Z2196⟩,⟨Z3231,Z6983,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z586 76),(R Z4380 u102 102),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1559,Z5220,Z1559,Z1559⟩,⟨(R u121 Z2550 121),(R (R Z5794 u107 107) u109 109),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3471,(R Z7254 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z801 76),(R Z4667 u112 112),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1724,(R (R Z5388 u90 90) u107 107),Z1724,Z1724⟩,⟨Z2706,(R Z6363 u28 28),Z2706,Z2706⟩,⟨Z3670,(R Z7491 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R Z7568 u28 28),(R u1 Z17 1)⟩,⟨Z873,(R (R (R (R Z4910 u20 20) u78 78) u84 84) u102 102),Z873,Z873⟩,⟨Z1788,Z5425,Z1788,Z1788⟩,⟨(R Z2771 u125 125),(R Z6685 u40 40),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z247,(R Z4056 u78 78),(R Z7752 u28 28),Z247⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5058 u20 20) u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5541 u102 102),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z2961 121),(R Z6876 u40 40),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z410,(R (R Z4186 u20 20) u84 84),Z410,Z410⟩,⟨Z1373,(R (R Z5136 u20 20) u84 84),Z1373,Z1373⟩,⟨(R u76 Z2288 76),(R Z5685 u109 109),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3326,Z7061,Z3326,Z3326⟩⟩,⟨⟨Z625,Z4500,Z625,Z625⟩,⟨Z1591,(R Z5280 u107 107),Z1591,Z1591⟩,⟨Z2613,(R Z5823 u109 109),Z2613,Z2613⟩,⟨Z3548,(R Z7297 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,Z7614,(R u65 Z33 65)⟩,⟨(R Z942 u20 20),(R (R (R Z4941 u78 78) u90 90) u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1826,Z5453,Z1826,Z1826⟩,⟨(R u56 Z2830 56),Z6765,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4095 u78 78) u112 112),Z7778,(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5077 u20 20) u84 84) u90 90) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),Z5586,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),(R Z6896 u40 40),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z4258 u90 90),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨Z1392,(R (R (R (R Z5165 u20 20) u84 84) u109 109) u112 112),Z1392,Z1392⟩,⟨Z2413,(R (R Z5720 u102 102) u107 107),Z2413,Z2413⟩,⟨Z3378,(R Z7140 u40 40),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4596 u107 107) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5318 u90 90) u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2649,(R Z5852 u112 112),Z2649,Z2649⟩,⟨Z3608,Z7392,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,Z7683,(R u65 Z67 65)⟩,⟨Z1046,(R Z4973 u78 78),Z1046,Z1046⟩,⟨Z1853,(R Z5482 u109 109),Z1853,Z1853⟩,⟨(R Z2872 u120 120),Z6809,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7810 u40 40),(R u71 Z326 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5096 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5621 u107 107),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3118 u122 122) u128 128),Z6937,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4336 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1490,(R (R Z5185 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u57 Z2509 57),(R Z5739 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3430,Z7200,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z751 71),(R Z4627 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R Z5357 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,Z6057,Z2668,Z2668⟩,⟨Z3642,(R Z7456 u40 40),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3876,Z7727,(R Z163 u12 12)⟩,⟨Z1082,(R (R Z5011 u78 78) u102 102),Z1082,Z1082⟩,⟨Z1870,(R Z5512 u107 107),Z1870,Z1870⟩,⟨(R u57 Z2936 57),(R Z6844 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7834 u40 40),(R u71 Z362 71)⟩,⟨(R Z1282 u90 90),(R (R (R Z5116 u20 20) u84 84) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2207,(R (R Z5654 u102 102) u107 107),Z2207,Z2207⟩,⟨(R Z3235 u64 64),(R Z6999 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z590 76),Z4416,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1564,(R Z5238 u107 107),Z1564,Z1564⟩,⟨Z2564,(R (R Z5798 u107 107) u112 112),Z2564,Z2564⟩,⟨Z3500,(R Z7260 u40 40),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),Z4688,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1736 u42 42),(R (R Z5392 u90 90) u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6431 u40 40),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3677,(R Z7512 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R Z7590 u28 28),(R u65 Z21 65)⟩,⟨Z897,(R (R (R Z4915 u20 20) u78 78) u84 84),Z897,Z897⟩,⟨Z1792,(R Z5432 u102 102),Z1792,Z1792⟩,⟨(R u62 Z2781 62),Z6718,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z265,(R Z4063 u78 78),(R (R Z7759 u28 28) u40 40),Z265⟩,⟨(R u7 Z1137 7),(R (R (R Z5062 u20 20) u84 84) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,(R Z5557 u107 107),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6884,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4195,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1377,(R (R (R (R Z5141 u20 20) u84 84) u102 102) u112 112),Z1377,Z1377⟩,⟨(R Z2318 u46 46),(R Z5689 u112 112),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3339,(R Z7072 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z653,(R (R Z4527 u102 102) u112 112),Z653,Z653⟩,⟨Z1598,(R Z5286 u109 109),Z1598,Z1598⟩,⟨Z2630,(R Z5828 u109 109),Z2630,Z2630⟩,⟨Z3566,Z7308,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,(R Z7625 u40 40),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R (R Z4950 u78 78) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1833,(R Z5458 u102 102),Z1833,Z1833⟩,⟨Z2836,Z6772,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z308 7),(R Z4107 u78 78),(R Z7782 u40 40),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),Z5592,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z6900,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z509,(R (R Z4277 u90 90) u107 107),Z509,Z509⟩,⟨(R u76 Z1430 76),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z5725 u102 102) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,⟨Z3386,Z7157,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),(R Z4603 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1640,(R (R Z5331 u90 90) u107 107),Z1640,Z1640⟩,⟨Z2656,Z5858,Z2656,Z2656⟩,⟨Z3613,Z7405,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R Z7695 u28 28),(R u65 Z71 65)⟩,⟨Z1056,(R Z4989 u78 78),Z1056,Z1056⟩,⟨Z1857,(R Z5488 u112 112),Z1857,Z1857⟩,⟨(R Z2876 u120 120),(R Z6813 u40 40),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4131 u20 20) u84 84),Z7817,(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),(R (R Z5101 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z5626 u109 109),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R (R Z3123 u122 122) u128 128),(R Z6949 u28 28),(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4344 u112 112),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5192 u20 20) u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2525 57),(R Z5746 u102 102),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3446,(R Z7238 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z768,(R Z4641 u109 109),Z768,Z768⟩,⟨(R u65 Z1698 65),(R (R Z5367 u90 90) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2677 56),Z6089,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3649,(R Z7474 u40 40),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3880,(R (R Z7736 u28 28) u40 40),(R u76 Z182 76)⟩,⟨(R Z1098 u30 30),(R (R Z5028 u78 78) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1876,Z5519,Z1876,Z1876⟩,⟨(R u57 Z2940 57),(R Z6851 u40 40),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4162 u20 20) u84 84) u112 112),(R Z7844 u40 40),(R u71 Z366 71)⟩,⟨(R Z1312 u28 28),(R (R Z5121 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2215,(R Z5658 u102 102),Z2215,Z2215⟩,⟨Z3257,Z7021,Z3257,Z3257⟩⟩,⟨⟨(R u76 Z594 76),(R Z4437 u109 109),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1574,Z5254,Z1574,Z1574⟩,⟨Z2582,(R Z5803 u107 107),Z2582,Z2582⟩,⟨Z3506,(R Z7273 u40 40),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z827 1),Z4704,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u106 Z1746 106),(R (R Z5397 u90 90) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2735,(R Z6515 u40 40),Z2735,Z2735⟩,⟨Z3722,Z7516,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,Z7521,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4732,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u102 102),(R Z5411 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2758,Z6589,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3885,(R Z7741 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R (R Z5040 u78 78) u112 112),Z1105,Z1105⟩,⟨Z1897,(R (R Z5533 u102 102) u107 107),Z1897,Z1897⟩,⟨(R u57 Z2945 57),(R Z6864 u40 40),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z386,(R (R Z4168 u20 20) u84 84),Z7849,Z386⟩,⟨Z1359,(R (R (R Z5127 u20 20) u84 84) u102 102),Z1359,Z1359⟩,⟨Z2259,(R (R Z5673 u107 107) u112 112),Z2259,Z2259⟩,⟨(R Z3263 u125 125),Z7036,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z599,Z4452,Z599,Z599⟩,⟨Z1582,(R Z5263 u102 102),Z1582,Z1582⟩,⟨Z2596,(R Z5813 u107 107),Z2596,Z2596⟩,⟨Z3527,(R Z7283 u40 40),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3778,(R Z7595 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4929 u78 78) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1815 u107 107),Z5438,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2790 62),(R Z6726 u40 40),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z270,(R (R Z4079 u78 78) u102 102),(R Z7764 u28 28),Z270⟩,⟨(R u7 Z1146 7),(R (R Z5068 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R Z5564 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z6889,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4224 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1385,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),Z1385,Z1385⟩,⟨Z2402,Z5700,Z2402,Z2402⟩,⟨Z3355,(R Z7097 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4540 u102 102),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1604,(R Z5296 u112 112),Z1604,Z1604⟩,⟨Z2640,(R Z5838 u112 112),Z2640,Z2640⟩,⟨Z3575,(R Z7333 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,Z7631,(R u1 Z43 1)⟩,⟨Z1023,(R (R Z4958 u78 78) u109 109),Z1023,Z1023⟩,⟨Z1845,(R (R Z5473 u107 107) u109 109),Z1845,Z1845⟩,⟨Z2862,Z6793,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z318 71),(R Z4116 u78 78),Z7793,(R u71 Z318 71)⟩,⟨(R u56 Z1197 56),(R (R Z5088 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5603 u102 102),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3071,(R Z6922 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z518 u12 12),(R Z4295 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1461,(R (R (R Z5176 u20 20) u84 84) u112 112),Z1461,Z1461⟩,⟨(R (R Z2453 u107 107) u109 109),(R (R Z5731 u102 102) u109 109),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3413,(R Z7178 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z739 71),(R Z4616 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1657 u128 128),(R (R Z5341 u90 90) u102 102),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2661,Z5871,Z2661,Z2661⟩,⟨Z3618,Z7427,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,Z7705,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1073,(R Z4996 u78 78),Z1073,Z1073⟩,⟨Z1863,Z5494,Z1863,Z1863⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z6822,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4139 u20 20) u84 84),(R Z7826 u40 40),(R u7 Z335 7)⟩,⟨(R u57 Z1253 57),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5632 u112 112),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u62 Z3181 62),(R Z6972 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z582 76),Z4356,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1556,(R Z5211 u102 102),Z1556,Z1556⟩,⟨(R u121 Z2544 121),(R (R Z5790 u107 107) u109 109),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3458,(R Z7248 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z780 u12 12),(R Z4651 u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1706,(R (R (R Z5383 u90 90) u107 107) u112 112),Z1706,Z1706⟩,⟨Z2694,Z6337,Z2694,Z2694⟩,⟨Z3663,Z7483,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3741,(R Z7547 u40 40),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4907 u20 20) u78 78) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1779,(R Z5422 u107 107),Z1779,Z1779⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6675 u40 40),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3966,(R (R Z7749 u28 28) u40 40),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5053 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1922 u102 102) u109 109),(R Z5537 u102 102),(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R u121 Z2955 121),Z6871,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4176 u20 20) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1369,(R (R Z5132 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u106 Z2282 106),(R (R Z5680 u109 109) u112 112),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3322,Z7056,Z3322,Z3322⟩⟩,⟨⟨Z618,(R Z4472 u102 102),Z618,Z618⟩,⟨Z1588,(R (R Z5277 u107 107) u109 109),Z1588,Z1588⟩,⟨(R Z2610 u122 122),(R (R Z5819 u109 109) u112 112),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3534,Z7291,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,Z7604,(R u65 Z30 65)⟩,⟨Z932,(R (R Z4937 u78 78) u90 90),Z932,Z932⟩,⟨Z1820,Z5448,Z1820,Z1820⟩,⟨(R u56 Z2827 56),Z6757,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4091 u78 78) u109 109),(R Z7768 u28 28),(R (R Z295 u78 78) u102 102)⟩,⟨(R u71 Z1161 71),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),Z5580,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3030 57),Z6893,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z457,Z4248,Z457,Z457⟩,⟨Z1389,(R (R (R Z5161 u20 20) u84 84) u107 107),Z1389,Z1389⟩,⟨Z2409,(R (R (R Z5717 u102 102) u107 107) u109 109),Z2409,Z2409⟩,⟨Z3373,(R Z7133 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4592 u107 107) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5308,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2645,(R Z5846 u112 112),Z2645,Z2645⟩,⟨Z3595,Z7380,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R Z7650 u28 28),(R u65 Z64 65)⟩,⟨Z1038,(R Z4965 u78 78),Z1038,Z1038⟩,⟨Z1849,(R Z5479 u107 107),Z1849,Z1849⟩,⟨Z2866,Z6799,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4124 u20 20) u84 84),(R Z7803 u40 40),(R u71 Z322 71)⟩,⟨Z1222,(R (R (R Z5093 u20 20) u84 84) u107 107),Z1222,Z1222⟩,⟨(R u57 Z2097 57),(R (R Z5618 u107 107) u112 112),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6932,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4328 u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1472 u30 30),(R (R Z5181 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R Z5736 u102 102) u112 112),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3425,Z7195,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),(R Z4620 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),(R Z5346 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,Z6031,Z2665,Z2665⟩,⟨Z3633,(R (R Z7448 u28 28) u40 40),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,Z7715,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R (R Z5007 u78 78) u102 102),Z1077,Z1077⟩,⟨Z1867,Z5508,Z1867,Z1867⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z6840 u28 28),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4147 u20 20) u84 84) u102 102),Z7830,(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R (R Z5113 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z5642,Z2198,Z2198⟩,⟨(R Z3232 u64 64),Z6985,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4391 u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1560,(R Z5224 u102 102),Z1560,Z1560⟩,⟨(R u121 Z2551 121),(R (R Z5795 u107 107) u109 109),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3472,(R Z7255 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R Z4668 u112 112),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1731,(R (R Z5389 u90 90) u107 107),Z1731,Z1731⟩,⟨(R (R Z2714 u84 84) u120 120),Z6389,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3671,(R Z7496 u40 40),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,(R Z7578 u28 28),(R u1 Z18 1)⟩,⟨Z882,(R (R (R (R Z4912 u20 20) u78 78) u84 84) u107 107),Z882,Z882⟩,⟨Z1789,Z5426,Z1789,Z1789⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6705,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z261,(R (R Z4058 u78 78) u90 90),(R Z7753 u28 28),Z261⟩,⟨Z1129,(R (R Z5059 u20 20) u84 84),Z1129,Z1129⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z5551 u107 107) u109 109),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z2962 121),(R Z6877 u40 40),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4187 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1374,(R (R Z5137 u20 20) u84 84),Z1374,Z1374⟩,⟨Z2310,(R Z5686 u109 109),Z2310,Z2310⟩,⟨Z3327,(R Z7063 u40 40),Z3327,Z3327⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4518 u102 102) u107 107),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1592,(R Z5283 u107 107),Z1592,Z1592⟩,⟨Z2619,(R Z5824 u109 109),Z2619,Z2619⟩,⟨Z3550,Z7298,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,Z7615,(R u65 Z34 65)⟩,⟨Z943,(R (R (R Z4943 u78 78) u90 90) u107 107),Z943,Z943⟩,⟨Z1827,(R (R Z5455 u102 102) u107 107),Z1827,Z1827⟩,⟨(R u56 Z2832 56),Z6766,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4096 u78 78) u112 112),Z7779,(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),(R Z5587 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),Z6897,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z4262 u90 90),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1393,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1393,Z1393⟩,⟨Z2425,(R (R Z5721 u102 102) u107 107),Z2425,Z2425⟩,⟨Z3382,Z7144,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),(R Z4598 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5322 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2651,Z5853,Z2651,Z2651⟩,⟨Z3609,Z7398,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,Z7684,(R u65 Z68 65)⟩,⟨Z1049,(R Z4977 u78 78),Z1049,Z1049⟩,⟨Z1854,(R Z5484 u109 109),Z1854,Z1854⟩,⟨(R Z2873 u120 120),Z6810,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7811 u40 40),(R u71 Z327 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5097 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z5623 u107 107),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R (R Z3119 u122 122) u128 128),Z6939,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4337 u109 109),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5186 u20 20) u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R Z5741 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3441,(R Z7217 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z758,(R Z4631 u109 109),Z758,Z758⟩,⟨(R u65 Z1692 65),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2671 56),Z6059,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3644,(R Z7463 u40 40),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3877,Z7729,(R Z164 u20 20)⟩,⟨Z1083,(R (R Z5023 u78 78) u107 107),Z1083,Z1083⟩,⟨Z1871,(R Z5514 u112 112),Z1871,Z1871⟩,⟨(R u57 Z2937 57),(R Z6846 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4156 u20 20) u84 84) u107 107),Z7841,(R u71 Z363 71)⟩,⟨Z1296,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1296,Z1296⟩,⟨Z2210,(R (R Z5655 u102 102) u109 109),Z2210,Z2210⟩,⟨Z3254,(R Z7004 u40 40),Z3254,Z3254⟩⟩,⟨⟨(R u76 Z591 76),Z4419,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1565,(R Z5239 u109 109),Z1565,Z1565⟩,⟨Z2570,(R (R Z5800 u107 107) u112 112),Z2570,Z2570⟩,⟨Z3501,Z7261,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z819 1),Z4691,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1737 u42 42),(R (R Z5393 u90 90) u109 109),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2719,(R Z6475 u40 40),Z2719,Z2719⟩,⟨Z3716,Z7513,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R Z7591 u28 28),(R u65 Z22 65)⟩,⟨Z909,(R (R (R Z4919 u20 20) u78 78) u84 84),Z909,Z909⟩,⟨Z1794,(R Z5434 u107 107),Z1794,Z1794⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6719,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z266,(R Z4064 u78 78),(R (R Z7760 u28 28) u40 40),Z266⟩,⟨(R u7 Z1139 7),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R Z5558 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6885,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4196,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,(R (R (R Z5142 u20 20) u84 84) u102 102),Z1378,Z1378⟩,⟨(R Z2319 u46 46),(R Z5692 u112 112),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3341,Z7073,Z3341,Z3341⟩⟩,⟨⟨Z654,(R Z4530 u102 102),Z654,Z654⟩,⟨Z1600,(R Z5287 u109 109),Z1600,Z1600⟩,⟨Z2632,(R Z5831 u109 109),Z2632,Z2632⟩,⟨Z3568,Z7309,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R Z7626 u40 40),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R Z4952 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1834,(R Z5459 u102 102),Z1834,Z1834⟩,⟨Z2838,Z6776,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z314 7),(R Z4108 u78 78),(R Z7787 u40 40),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),Z5596,(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨(R u121 Z3055 121),(R Z6912 u40 40),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z512,(R (R Z4279 u90 90) u107 107),Z512,Z512⟩,⟨(R u76 Z1439 76),(R (R (R Z5171 u20 20) u84 84) u109 109),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R Z5726 u102 102) u109 109),(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,⟨Z3388,(R Z7163 u40 40),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),(R Z4608 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1649,(R (R Z5332 u90 90) u109 109),Z1649,Z1649⟩,⟨Z2657,Z5859,Z2657,Z2657⟩,⟨Z3614,(R Z7406 u40 40),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3859,(R Z7696 u28 28),Z88⟩,⟨Z1058,(R Z4990 u78 78),Z1058,Z1058⟩,⟨Z1858,(R Z5489 u112 112),Z1858,Z1858⟩,⟨Z2877,Z6815,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4132 u20 20) u84 84),(R Z7818 u40 40),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R (R Z5102 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z5627 u109 109),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6950,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 Z578 76),Z4347,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1499 u125 125),(R Z5194 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2535 121),(R Z5748 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3451,Z7241,Z3451,Z3451⟩⟩,⟨⟨Z773,(R Z4643 u109 109),Z773,Z773⟩,⟨(R u65 Z1700 65),(R (R Z5368 u90 90) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2678 56),(R Z6149 u40 40),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3651,(R Z7479 u40 40),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3881,(R Z7737 u28 28),(R u76 Z185 76)⟩,⟨(R Z1100 u30 30),(R (R Z5030 u78 78) u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1877,Z5526,Z1877,Z1877⟩,⟨(R u57 Z2941 57),Z6853,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4163 u20 20) u84 84) u112 112),(R Z7845 u40 40),(R u71 Z367 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5122 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2242,(R Z5659 u102 102),Z2242,Z2242⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7027 u40 40),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4439 u109 109),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1577,(R (R Z5259 u102 102) u107 107),Z1577,Z1577⟩,⟨Z2585,(R Z5806 u107 107),Z2585,Z2585⟩,⟨Z3517,Z7274,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z840 65),Z4707,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1752 106),(R (R Z5402 u90 90) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2740,Z6521,Z2740,Z2740⟩,⟨Z3725,(R Z7517 u40 40),Z3725,Z3725⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34742 ok34742)
