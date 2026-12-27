import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s19539 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116561118134336) (lf 286725) (lf 286725)) (node (lf 35738356162593) (lf 8560262124484747264048) (lf 35738356162593) (lf 35738356162593)) (lf 53332690034775) (lf 3547567)) (node (node (lf 3288604689) (lf 9150548947436481200212) (lf 3288604689) (lf 3288604689)) (lf 57730333745223) (lf 135805726957799) (lf 3391869)) (node (node (lf 14966595743) (lf 127551604064326) (lf 14966595743) (lf 14966595743)) (lf 14966972619) (lf 132507192058031) (lf 119858310889516)) (node (node (lf 11611226252) (lf 972865486348124192) (lf 11611226252) (lf 11611226252)) (lf 6510288983) (lf 1007723) (lf 1917034))) (node (node (node (lf 9463472261) (lf 9150503904843137646664) (lf 9463472261) (lf 9463472261)) (node (lf 14161584323) (lf 8781695121958818873412) (lf 14161584323) (lf 14161584323)) (lf 1843297) (lf 3375445)) (node (node (lf 14295474323) (lf 131955623329876) (lf 14295474323) (lf 14295474323)) (lf 127557845983428) (lf 62129454243913) (lf 128653330300956)) (node (node (lf 123708011454609) (lf 7969786148149640167432) (lf 123708011454609) (lf 123708011454609)) (lf 14430150867) (lf 141303419363561) (lf 116561118134336)) (node (node (lf 16040452267) (lf 87966299504672) (lf 16040452267) (lf 16040452267)) (lf 136903762043093) (lf 3187075) (lf 8043699245025388494892))) (node (node (node (lf 1155085) (lf 125357748158536) (lf 1155085) (lf 1155085)) (lf 125907571876035) (lf 7181475939) (lf 3514795)) (node (node (lf 2214780937) (lf 126458467762266) (lf 2214780937) (lf 2214780937)) (lf 1053955576194228418) (lf 9150666052579048063176) (lf 105563585773596)) (node (node (lf 1315075282931302404) (lf 8781623031379431981064) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 14564368595) (lf 679987) (lf 126457528238156)) (node (node (lf 1080969475564880016) (lf 1044931877552914468) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 104576584816600607743361050) (lf 3326223) (lf 8265123224305089069100))) (node (node (node (lf 918828891648401540) (lf 8265123241897275113548) (lf 918828891648401540) (lf 918828891648401540)) (lf 8412634141899923931268) (lf 107598678076771388835266596) (lf 3482023)) (node (node (lf 10478164998020239958028) (lf 9150639028225121796196) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 121509793800333) (lf 7584194667) (lf 8412697168098940895260)) (node (node (lf 15772000427) (lf 8781370837496880168982) (lf 15772000427) (lf 15772000427)) (lf 135804250415255) (lf 16712130775) (lf 126458870415456)) (node (node (lf 1556650) (lf 8781695105466144456742) (lf 1556650) (lf 1556650)) (lf 6510321693) (lf 3375405) (lf 131952938975276)))) (node (node (node (node (lf 1204357) (lf 119859653066816) (lf 1204357) (lf 1204357)) (node (lf 12953575601) (lf 8560172060188781084734) (lf 12953575601) (lf 12953575601)) (lf 123710025195727) (lf 3211591)) (node (node (lf 10805715085) (lf 8855419056655101018196) (lf 10805715085) (lf 10805715085)) (lf 57729796874309) (lf 135805726941351) (lf 3506557)) (node (node (lf 12819095703) (lf 8781325793804024987656) (lf 12819095703) (lf 12819095703)) (lf 53331750395977) (lf 1080995317913796782) (lf 136350985551916)) (node (node (lf 4228259887) (lf 8560036935707285307424) (lf 4228259887) (lf 4228259887)) (lf 53332287332425) (lf 893021) (lf 100067101294636))) (node (node (node (lf 13221601413) (lf 8412670170690432434248) (lf 13221601413) (lf 13221601413)) (node (lf 1017928978064244931) (lf 1044953867785797702) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 123710025212121) (lf 3490133)) (node (node (lf 1745053) (lf 9150593984532266614870) (lf 1745053) (lf 1745053)) (lf 127557845983368) (lf 66527500738633) (lf 7822194192156302082076)) (node (node (lf 1008911880453079184) (lf 882780298453483528) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 14698602707) (lf 140753663541480) (lf 136352327729216)) (node (node (lf 1450033) (lf 7969903254934091546656) (lf 1450033) (lf 1450033)) (lf 123709622493385) (lf 3350935) (lf 8855355984270085161004))) (node (node (node (lf 9887797121270329483268) (lf 131954818023496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 117111747322053) (lf 15369789635) (lf 3506533)) (node (node (lf 153937533730838) (lf 131956025983066) (lf 153937533730838) (lf 153937533730838)) (lf 1679437) (lf 1117024664621465800) (lf 109961632350236)) (node (node (lf 1324087980348203042) (lf 6493974566855176880140) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 14832836821) (lf 1859795) (lf 125358553464916)) (node (node (lf 34638307581975) (lf 1044953867785797668) (lf 34638307581975) (lf 34638307581975)) (lf 999920078253867210) (lf 3391773) (lf 8634085127377715462188))) (node (node (node (lf 1433745) (lf 8634085144969901506636) (lf 1433745) (lf 1433745)) (lf 56630687899719) (lf 127558718603460) (lf 3506547)) (node (node (lf 14832345243) (lf 128658296356966) (lf 14832345243) (lf 14832345243)) (lf 120960038027404) (lf 7584194661) (lf 8634085118581622439964)) (node (node (lf 1053937981860438178) (lf 792716002487304214) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 999917878962176150) (lf 1117028512710705334) (lf 1835104)) (node (node (lf 4362575901) (lf 972870983906623530) (lf 4362575901) (lf 4362575901)) (lf 15101305051) (lf 3211569) (lf 117659958689846)))) (node (node (node (node (lf 1597587) (lf 8855464081656258527296) (lf 1597587) (lf 1597587)) (node (lf 12953460897) (lf 972885277557702724) (lf 12953460897) (lf 12953460897)) (lf 122610245099727) (lf 3342663)) (node (node (lf 11879587985) (lf 9150593983432754987092) (lf 11879587985) (lf 11879587985)) (lf 57729259970569) (lf 1108013067185963174) (lf 100066027552796)) (node (node (lf 6509830175) (lf 7969714090555602108424) (lf 6509830175) (lf 6509830175)) (lf 101553310987325458780586000) (lf 1974385) (lf 116560447045686)) (node (node (lf 7449468967) (lf 7969786161343779700768) (lf 7449468967) (lf 7449468967)) (lf 5973385289) (lf 2105565) (lf 8633941012189639344172))) (node (node (node (lf 1188989885118226436) (lf 9150548940839411433544) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 46734412161093) (lf 8781695125257353756746) (lf 46734412161093) (lf 46734412161093)) (lf 1153045214564942040) (lf 3391835)) (node (node (lf 5838921751) (lf 9150639020528540401750) (lf 5838921751) (lf 5838921751)) (lf 12175256455500821782594) (lf 128108608659657) (lf 8633850931400998748188)) (node (node (lf 2885984291) (lf 74772159971336) (lf 2885984291) (lf 2885984291)) (lf 14698569875) (lf 140753663492272) (lf 125357748158536)) (node (node (lf 11216124835161333678096) (lf 1071944679627030560) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1117015867454570708) (lf 3293449) (lf 8265096202707324796972))) (node (node (node (lf 112710479126669) (lf 8412670172889455689804) (lf 112710479126669) (lf 112710479126669)) (lf 117111478853765) (lf 15504007331) (lf 3359083)) (node (node (lf 10537361555) (lf 126458870415456) (lf 10537361555) (lf 10537361555)) (lf 42336231399437) (lf 109412288176133265261609002) (lf 8043735265026314502172)) (node (node (lf 126455515504802) (lf 7969759128750899150860) (lf 126455515504802) (lf 126455515504802)) (lf 1761367) (lf 958549) (lf 1736788)) (node (node (lf 12282290327) (lf 972868784883286054) (lf 12282290327) (lf 12282290327)) (lf 999919527894007962) (lf 3195173) (lf 8634103141776224976940))) (node (node (node (lf 1695919) (lf 9150611993433217990732) (lf 1695919) (lf 1695919)) (lf 1646665) (lf 61029942616135) (lf 3424633)) (node (node (lf 2214846487) (lf 136355146301546) (lf 2214846487) (lf 2214846487)) (lf 5436465223) (lf 7315693613) (lf 128653330300956)) (node (node (lf 24741897609229) (lf 8560145016600784257046) (lf 24741897609229) (lf 24741897609229)) (lf 1108007568553951382) (lf 1693419988264583256) (lf 136354743648356)) (node (node (lf 1432179319744348190) (lf 8560172052492199690288) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 15101305045) (lf 3277119) (lf 128655075131446)))) (node (node (node (node (lf 2483101701) (lf 131954281152576) (lf 2483101701) (lf 2483101701)) (node (lf 4765294659) (lf 972885277557784644) (lf 4765294659) (lf 4765294659)) (lf 1008928926708973726) (lf 3178833)) (node (node (lf 1728659) (lf 126458065109076) (lf 1728659) (lf 1728659)) (lf 57730333745161) (lf 62129454243941) (lf 117658213859356)) (node (node (lf 6510092321) (lf 972852292208590856) (lf 6510092321) (lf 6510092321)) (lf 6107603027) (lf 62129454063665) (lf 126456051843126)) (node (node (lf 12819243183) (lf 882793492593016864) (lf 12819243183) (lf 12819243183)) (lf 8120967257) (lf 17248952545) (lf 7822320301741961707564))) (node (node (node (lf 109960827576452) (lf 8412724213885960978504) (lf 109960827576452) (lf 109960827576452)) (node (lf 55531042021381) (lf 8781695132953935151192) (lf 55531042021381) (lf 55531042021381)) (lf 1153045214564909216) (lf 3318163)) (node (node (lf 100066162565266) (lf 8412724223781565628506) (lf 100066162565266) (lf 100066162565266)) (lf 129206375243971) (lf 136905372803301) (lf 100066027552796)) (node (node (lf 15235080355) (lf 7969903241739952013320) (lf 15235080355) (lf 15235080355)) (lf 12544308438262711230546) (lf 974899) (lf 136352864600136)) (node (node (lf 132503030833297) (lf 8781695102167609573408) (lf 132503030833297) (lf 132503030833297)) (lf 1794139) (lf 3162383) (lf 9150539918246993887276))) (node (node (node (lf 112711552835717) (lf 9150539935839179931724) (lf 112711552835717) (lf 112711552835717)) (lf 125907840311429) (lf 1876069) (lf 3285391)) (node (node (lf 981871590655615122) (lf 8634112179761805312100) (lf 981871590655615122) (lf 981871590655615122)) (lf 100344827939109294114897932) (lf 130857656139978) (lf 116558702215196)) (node (node (lf 1342097980676988962) (lf 8781442889593360089100) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 103367511432038939215151126) (lf 8121147447) (lf 126458467762266)) (node (node (lf 2039991) (lf 8560262118987189125158) (lf 2039991) (lf 2039991)) (lf 6241869901) (lf 3211559) (lf 126455380754476))) (node (node (node (lf 5435957261) (lf 128656551526476) (lf 5435957261) (lf 5435957261)) (lf 40136939708425) (lf 108203214782563847118798918) (lf 3539321)) (node (node (lf 6375858207) (lf 792721503199559712) (lf 6375858207) (lf 6375858207)) (lf 7449731147) (lf 132507192090855) (lf 109962706092076)) (node (node (lf 97318390292621) (lf 8560262110191096102934) (lf 97318390292621) (lf 97318390292621)) (lf 66526426882133) (lf 17249018089) (lf 136354877866086)) (node (node (lf 12819292335) (lf 8781560002974881234992) (lf 12819292335) (lf 12819292335)) (lf 14832803997) (lf 3440961) (lf 112163071557696))))) (node (node (node (node (node (lf 548869) (lf 9150548936441364922432) (lf 548869) (lf 548869)) (node (lf 1441187619047702576) (lf 8781623053369664536624) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 53332690034767) (lf 3178821)) (node (node (lf 5436088337) (lf 117661971955796) (lf 5436088337) (lf 5436088337)) (lf 48933166964745) (lf 131407277777063) (lf 3416479)) (node (node (lf 10671579287) (lf 7969624018563054534664) (lf 10671579287) (lf 10671579287)) (lf 16040714443) (lf 131407411994831) (lf 123156845821996)) (node (node (lf 11812577420) (lf 1044923081459793952) (lf 11812577420) (lf 11812577420)) (lf 66526426882121) (lf 1007707) (lf 136355548954736))) (node (node (node (lf 1122437) (lf 112163608428616) (lf 1122437) (lf 1122437)) (node (lf 15235326147) (lf 118753162035270) (lf 15235326147) (lf 15235326147)) (lf 12986944728738600517712) (lf 3391829)) (node (node (lf 1745043) (lf 136353669906516) (lf 1745043) (lf 1745043)) (lf 118760746287240) (lf 66527500755017) (lf 1277980)) (node (node (lf 864779649745649808) (lf 8560081958509419560968) (lf 864779649745649808) (lf 864779649745649808)) (lf 14698586323) (lf 132507192074417) (lf 119859653066816)) (node (node (lf 12819226791) (lf 972865486348402720) (lf 12819226791) (lf 12819226791)) (lf 123709622509769) (lf 3195139) (lf 8265060173910305767468))) (node (node (node (lf 42334217805837) (lf 126457259802696) (lf 42334217805837) (lf 42334217805837)) (lf 117111747289283) (lf 7181492323) (lf 3391845)) (node (node (lf 5972959255) (lf 8855491117547673960538) (lf 5972959255) (lf 5972959255)) (lf 1053962173398221003) (lf 1117024664621465828) (lf 7527172387765978988572)) (node (node (lf 10773348923200854310916) (lf 8781695088973470040072) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14832804051) (lf 111830139851395718072385586) (lf 131955086458956)) (node (node (lf 1080969475564863632) (lf 972885277557686308) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 122610379350171) (lf 3277079) (lf 8634058105779951190060))) (node (node (node (lf 918828892453707908) (lf 8634058123372137234508) (lf 918828892453707908) (lf 918828892453707908)) (lf 8412670170696942895236) (lf 128108474425541) (lf 3506545)) (node (node (lf 10805813403) (lf 128658162139236) (lf 10805813403) (lf 10805813403)) (lf 120960038027460) (lf 7315742821) (lf 8855419025868775440412)) (node (node (lf 11745452195) (lf 972859988789985302) (lf 11745452195) (lf 11745452195)) (lf 122609976631447) (lf 16577781975) (lf 128657893703776)) (node (node (lf 1556634) (lf 7969786166841337839658) (lf 1556634) (lf 1556634)) (lf 6241820749) (lf 3457325) (lf 136350985551916)))) (node (node (node (node (lf 1335429) (lf 8412724209487914467392) (lf 1335429) (lf 1335429)) (node (lf 12953575585) (lf 8560262132181328658494) (lf 12953575585) (lf 12953575585)) (lf 123710025195679) (lf 3227975)) (node (node (lf 11879456909) (lf 119860995244116) (lf 11879456909) (lf 11879456909)) (lf 44535120437257) (lf 1108016365787996386) (lf 3539325)) (node (node (lf 14966579351) (lf 7231844327605877866504) (lf 14966579351) (lf 14966579351)) (lf 62127843418185) (lf 1080995317913600174) (lf 1409068)) (node (node (lf 7449485359) (lf 7231916398394055458848) (lf 7449485359) (lf 7449485359)) (lf 66526963769429) (lf 892989) (lf 7527136367765052981292))) (node (node (node (lf 1613957) (lf 9150539933640156676168) (lf 1613957) (lf 1613957)) (node (lf 1613893) (lf 1044957166320730182) (lf 1613893) (lf 1613893)) (lf 141302345490649) (lf 3539285)) (node (node (lf 1745029) (lf 123159664394326) (lf 1745029) (lf 1745029)) (lf 1044953874296242312) (lf 66528037642313) (lf 8043555121041219354652)) (node (node (lf 1008911880453062800) (lf 882780299124572168) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 14430134467) (lf 1153054011731804336) (lf 1572928)) (node (node (lf 62126769446957) (lf 972865486348484640) (lf 62126769446957) (lf 62126769446957)) (lf 136903762026697) (lf 3482023) (lf 112161729380396))) (node (node (node (lf 95117487743109) (lf 136352864600136) (lf 95117487743109) (lf 95117487743109)) (lf 125907840344261) (lf 15369789603) (lf 3539301)) (node (node (lf 153937533730824) (lf 136354072559706) (lf 153937533730824) (lf 153937533730824)) (lf 44535388921925) (lf 1117024664621449416) (lf 7822338307344378200092)) (node (node (lf 1324114368627269666) (lf 7969714092754625363980) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 14564368581) (lf 16510632146) (lf 126458065109076)) (node (node (lf 12819292327) (lf 1071975465952673828) (lf 12819292327) (lf 12819292327)) (lf 999920078253867162) (lf 3440925) (lf 9150593961442522431532))) (node (node (node (lf 1695889) (lf 123158993305676) (lf 1695889) (lf 1695889)) (lf 12027664488512367419458) (lf 15369781444) (lf 3252619)) (node (node (lf 10805813389) (lf 136354877866086) (lf 10805813389) (lf 10805813389)) (lf 990904631520952460) (lf 7584194637) (lf 123155772080156)) (node (node (lf 1417261) (lf 792716003158392854) (lf 1417261) (lf 1417261)) (lf 9076798002144061571222) (lf 2039929) (lf 126459138850916)) (node (node (lf 4094009373) (lf 8560262121186212380714) (lf 4094009373) (lf 4094009373)) (lf 14832853205) (lf 3244337) (lf 123157516910646)))) (node (node (node (node (lf 1597603) (lf 126456722931776) (lf 1597603) (lf 1597603)) (node (lf 17248559281) (lf 1044942872669372484) (lf 17248559281) (lf 17248559281)) (lf 122610245099679) (lf 3195211)) (node (node (lf 3422740499) (lf 123159530176596) (lf 3422740499) (lf 3422740499)) (lf 57730333810761) (lf 1108016365787996326) (lf 105563585773596)) (node (node (lf 4362346525) (lf 8191075019440519381000) (lf 4362346525) (lf 4362346525)) (lf 101553901283135817486237712) (lf 62129856913489) (lf 117659958689846)) (node (node (lf 7449600047) (lf 8191147090228696973344) (lf 7449600047) (lf 7449600047)) (lf 8120901717) (lf 2097372) (lf 8855301941074556616748))) (node (node (node (lf 110510650499205) (lf 117661166649416) (lf 110510650499205) (lf 110510650499205)) (node (lf 55530505183301) (lf 1044953867785797712) (lf 55530505183301) (lf 55530505183301)) (lf 1013431976714764448) (lf 3440987)) (node (node (lf 10256777044239291965458) (lf 128657222615126) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 120410416455883) (lf 136905372803303) (lf 8855211860285916020764)) (node (node (lf 3422871587) (lf 972852292208869384) (lf 3422871587) (lf 3422871587)) (lf 8043744303020015894674) (lf 1007735) (lf 126457259802696)) (node (node (lf 132503030849709) (lf 8560262115688654241824) (lf 132503030849709) (lf 132503030849709)) (lf 1117012018962530504) (lf 3178765) (lf 8412670155297269645356))) (node (node (node (lf 112711552868493) (lf 8486457149184428113996) (lf 112711552868493) (lf 112711552868493)) (lf 125907571875973) (lf 15772442819) (lf 3391851)) (node (node (lf 14698127515) (lf 128657893703776) (lf 14698127515) (lf 14698127515)) (lf 44535388872717) (lf 109412288167125515646877738) (lf 8265096193911231774748)) (node (node (lf 126456052375714) (lf 8560054939110678544396) (lf 126456052375714) (lf 126456052375714)) (lf 52232775721031) (lf 2023543) (lf 126458199326806)) (node (node (lf 16577388695) (lf 999890383050162214) (lf 16577388695) (lf 16577388695)) (lf 1810525) (lf 3227941) (lf 8855464070661142249516))) (node (node (node (lf 113261375897744) (lf 125358016593996) (lf 113261375897744) (lf 113261375897744)) (lf 44535120453701) (lf 61029942616103) (lf 3449251)) (node (node (lf 4228128799) (lf 136355548954736) (lf 4228128799) (lf 4228128799)) (lf 6376005711) (lf 7315497005) (lf 131951865233436)) (node (node (lf 26941055082509) (lf 7969876227838769135638) (lf 26941055082509) (lf 26941055082509)) (lf 1777753) (lf 1693419988130267224) (lf 1867876)) (node (node (lf 12953575607) (lf 972874282441424944) (lf 12953575607) (lf 12953575607)) (lf 15101305037) (lf 3309887) (lf 131953610063926)))) (node (node (node (node (lf 2483134469) (lf 136352327729216) (lf 2483134469) (lf 2483134469)) (node (lf 5570601027) (lf 1044942872669454404) (lf 5570601027) (lf 5570601027)) (lf 1008928926708908190) (lf 3211601)) (node (node (lf 10403111059) (lf 8855491114249139077204) (lf 10403111059) (lf 10403111059)) (lf 128107668906181) (lf 66527500755045) (lf 119857237147676)) (node (node (lf 123705863954589) (lf 747672309632122888) (lf 123705863954589) (lf 123705863954589)) (lf 5704933395) (lf 13577312605488510992464) (lf 136351656640566)) (node (node (lf 16040468655) (lf 882793493264105504) (lf 16040468655) (lf 16040468655)) (lf 8120901705) (lf 17248952513) (lf 8633977040986658373676))) (node (node (node (lf 13422895236) (lf 9150593976835685220424) (lf 13422895236) (lf 13422895236)) (node (lf 97926090784102505085681668) (lf 8781695136252470034526) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1153045214430691488) (lf 3408225)) (node (node (lf 117658348609682) (lf 8855446081551400173658) (lf 117658348609682) (lf 117658348609682)) (lf 129207314784459) (lf 132506789388489) (lf 7527136358968959959068)) (node (node (lf 15235113123) (lf 972852292208951304) (lf 15235113123) (lf 15235113123)) (lf 12544308436063486623812) (lf 1007715) (lf 1638472)) (node (node (lf 132504104607889) (lf 972870983906312228) (lf 132504104607889) (lf 132504104607889)) (lf 52232909840411) (lf 3211535) (lf 116559775957036))) (node (node (node (lf 112711552966797) (lf 116561923440716) (lf 112711552966797) (lf 112711552966797)) (lf 125908377182341) (lf 57731139018789) (lf 3375473)) (node (node (lf 1286173) (lf 8855473108646722584676) (lf 1286173) (lf 1286173)) (lf 121509793849541) (lf 130857656139946) (lf 8634040082585348653084)) (node (node (lf 11745468587) (lf 7969876222341210996748) (lf 11745468587) (lf 11745468587)) (lf 119311441748119) (lf 7986798679) (lf 131956025983066)) (node (node (lf 2040001) (lf 8781623047872106397734) (lf 2040001) (lf 2040001)) (lf 6241869853) (lf 3227943) (lf 8855491092258906521644))) (node (node (node (lf 2214731785) (lf 131955086458956) (lf 2214731785) (lf 2214731785)) (lf 48933703852103) (lf 108203214782563847118798886) (lf 3187075)) (node (node (lf 10805829787) (lf 792721503602212896) (lf 10805829787) (lf 10805829787)) (lf 6375989319) (lf 132507192090831) (lf 112161729380396)) (node (node (lf 96768634470540) (lf 8781623039076013375510) (lf 96768634470540) (lf 96768634470540)) (lf 5973401685) (lf 17249018073) (lf 1884262)) (node (node (lf 12819292319) (lf 972874282441506864) (lf 12819292319) (lf 12819292319)) (lf 14832738461) (lf 3473729) (lf 7896161332227578953792))))) (node (node (node (node (node (lf 548899) (lf 117660629778496) (lf 548899) (lf 548899)) (node (lf 1441187619047702560) (lf 8781695110963702595632) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 12913153249393488019486) (lf 3195205)) (node (node (lf 5436219409) (lf 8265123246295321624660) (lf 5436219409) (lf 5436219409)) (lf 57729259986953) (lf 135805324288167) (lf 3441021)) (node (node (lf 12819095707) (lf 6493929528659879837704) (lf 12819095707) (lf 12819095707)) (lf 16040845519) (lf 131407411994799) (lf 125355869110316)) (node (node (lf 3288719403) (lf 7969741125347505913888) (lf 3288719403) (lf 3288719403)) (lf 5973401673) (lf 1007725) (lf 1966192))) (node (node (node (lf 13221568645) (lf 7896161336625625464904) (lf 13221568645) (lf 13221568645)) (node (lf 14161633475) (lf 127550328799302) (lf 14161633475) (lf 14161633475)) (lf 12986944728738600517664) (lf 3424597)) (node (node (lf 1286277) (lf 119861129461846) (lf 1286277) (lf 1286277)) (lf 127556839309448) (lf 66528037642341) (lf 7084324429206577840156)) (node (node (lf 1008894837821505680) (lf 7969849198544423469064) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14295916739) (lf 141303419363505) (lf 125357211287616)) (node (node (lf 16040452263) (lf 999887084515278880) (lf 16040452263) (lf 16040452263)) (lf 136904298930391) (lf 3227907) (lf 8412634126500250615852))) (node (node (node (lf 9887652997286160605188) (lf 9150639012831959007304) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 125907840311491) (lf 15504023779) (lf 3424613)) (node (node (lf 5972877321) (lf 9150639022727563657306) (lf 5972877321) (lf 5972877321)) (lf 1053962173263995074) (lf 1080992019110461640) (lf 7822320292945868685340)) (node (node (lf 1315106069256880132) (lf 6493929530858903093260) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 14295916741) (lf 2023651) (lf 136353133035596)) (node (node (lf 1499191) (lf 118753161953316) (lf 1499191) (lf 1499191)) (lf 122610245066955) (lf 3490073) (lf 8855419034664868462636))) (node (node (node (lf 1216014783430770704) (lf 8855419052257054507084) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 8412670172895966150788) (lf 127558718603460) (lf 3359091)) (node (node (lf 88521223397517) (lf 131956697071716) (lf 88521223397517) (lf 88521223397517)) (lf 990904631520952460) (lf 7315742797) (lf 119857237147676)) (node (node (lf 15772016811) (lf 7969741119849947774998) (lf 15772016811) (lf 15772016811)) (lf 135804653068439) (lf 16577781943) (lf 131956428636256)) (node (node (lf 1392794) (lf 8560081977201117233194) (lf 1392794) (lf 1392794)) (lf 6241820701) (lf 3522861) (lf 112162400469046)))) (node (node (node (node (lf 1597573) (lf 8634085138372831739968) (lf 1597573) (lf 1597573)) (node (lf 17248559295) (lf 8781695118660283990078) (lf 17248559295) (lf 17248559295)) (lf 123710025162959) (lf 3260743)) (node (node (lf 10805715081) (lf 8412724220483030745172) (lf 10805715081) (lf 10805715081)) (lf 57730333745221) (lf 9076870068535266394278) (lf 3383707)) (node (node (lf 14966841503) (lf 720650711867850760) (lf 14966841503) (lf 14966841503)) (lf 62128917192781) (lf 1080995317645164718) (lf 109963377180726)) (node (node (lf 7449468971) (lf 792721500045443104) (lf 7449468971) (lf 7449468971)) (lf 6510288981) (lf 761917) (lf 8265006130714777223212))) (node (node (node (lf 1122313) (lf 116561655005256) (lf 1122313) (lf 1122313)) (node (lf 55530505150531) (lf 1071978764487606342) (lf 55530505150531) (lf 55530505150531)) (lf 123710025179297) (lf 3359063)) (node (node (lf 116558702723204) (lf 125358687682646) (lf 116558702723204) (lf 116558702723204)) (lf 1663051) (lf 132506789404901) (lf 8264916049926136627228)) (node (node (lf 1335331) (lf 7969876220142187741192) (lf 1335331) (lf 1335331)) (lf 14430134419) (lf 132507124957360) (lf 112163608428616)) (node (node (lf 11215908654132681342992) (lf 999887084515360800) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 136904298930377) (lf 3514795) (lf 7896161321232462676012))) (node (node (node (lf 112709673787525) (lf 8043735291414593568844) (lf 112709673787525) (lf 112709673787525)) (lf 112713432342661) (lf 15772475619) (lf 3359079)) (node (node (lf 1269787) (lf 9150612004428334268512) (lf 1269787) (lf 1269787)) (lf 44535388921869) (lf 1925227) (lf 8486421093999130017820)) (node (node (lf 127005875298467) (lf 972854491231846412) (lf 127005875298467) (lf 127005875298467)) (lf 14832804037) (lf 991349) (lf 131955623329876)) (node (node (lf 12819292311) (lf 1071984262045827108) (lf 12819292311) (lf 12819292311)) (lf 999920078253801626) (lf 3490077) (lf 123156845821996))) (node (node (node (lf 1433759) (lf 8634103159368411021388) (lf 1433759) (lf 1433759)) (lf 12027736546106405347394) (lf 15571132612) (lf 3375481)) (node (node (lf 14832345229) (lf 9150666053121420951658) (lf 14832345229) (lf 14832345229)) (lf 120960037978252) (lf 7584194605) (lf 125354795368476)) (node (node (lf 26941055131685) (lf 7969786155846221561878) (lf 26941055131685) (lf 26941055131685)) (lf 1108004270019068054) (lf 13872496543863466164312) (lf 128658162139236)) (node (node (lf 1423172670715166748) (lf 7969849220534656024624) (lf 1423172670715166748) (lf 1423172670715166748)) (lf 14832853197) (lf 3326257) (lf 125356540198966)))) (node (node (node (node (lf 106663500726404) (lf 9150639008433912496192) (lf 106663500726404) (lf 106663500726404)) (node (lf 17248559265) (lf 1071964470836248644) (lf 17248559265) (lf 17248559265)) (lf 1008928926708973774) (lf 3457357)) (node (node (lf 1237139) (lf 9150611997831264501844) (lf 1237139) (lf 1237139)) (lf 48933703852041) (lf 1108016365720846502) (lf 112160655638556)) (node (node (lf 6509830173) (lf 8560009900915381501960) (lf 6509830173) (lf 6509830173)) (lf 1728595) (lf 62129856913457) (lf 123157516910646)) (node (node (lf 11879702699) (lf 8560081971703559094304) (lf 11879702699) (lf 11879702699)) (lf 66526963769417) (lf 17249018097) (lf 9150449846254446313516))) (node (node (node (lf 9664798852) (lf 8265123239698251857992) (lf 9664798852) (lf 9664798852)) (node (lf 55531042054213) (lf 1071975465952673872) (lf 55531042054213) (lf 55531042054213)) (lf 9445746397716005191840) (lf 3490139)) (node (node (lf 118209782145171) (lf 131955757547606) (lf 118209782145171) (lf 118209782145171)) (lf 129206509478091) (lf 132506789404873) (lf 9150359765465805717532)) (node (node (lf 6644097059) (lf 1044909887320539144) (lf 6644097059) (lf 6644097059)) (lf 1744981) (lf 974947) (lf 128656283091016)) (node (node (lf 106114751766673) (lf 8781623044573571514400) (lf 106114751766673) (lf 106114751766673)) (lf 1117015867454570696) (lf 3244301) (lf 8634031084182186917932))) (node (node (node (lf 95118293049477) (lf 8634031101774372962380) (lf 95118293049477) (lf 95118293049477)) (lf 125908377247941) (lf 15772442787) (lf 3441003)) (node (node (lf 14698143899) (lf 131956428636256) (lf 14698143899) (lf 14698143899)) (lf 100344827939109294114947140) (lf 131407411962059) (lf 8486457122796149047324)) (node (node (lf 126456052433063) (lf 7969786150348663422988) (lf 126456052433063) (lf 126456052433063)) (lf 52232641372183) (lf 8121147495) (lf 136353804124246)) (node (node (lf 1107989974220062870) (lf 972868784883367974) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6510321755) (lf 3309861) (lf 9150611975841031946284))) (node (node (node (lf 1187857) (lf 126457528238156) (lf 1187857) (lf 1187857)) (lf 48933166964805) (lf 57731273252903) (lf 3473785)) (node (node (lf 2080595991) (lf 720652914045222924) (lf 2080595991) (lf 2080595991)) (lf 7449747535) (lf 1957999) (lf 136349911810076)) (node (node (lf 90673421238059478307651620) (lf 8560172038198548529174) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 53332287348821) (lf 17249018103) (lf 128658296356966)) (node (node (lf 12953575599) (lf 1044931877553094704) (lf 12953575599) (lf 12953575599)) (lf 15101304989) (lf 3350935) (lf 9150485886046581620800)))) (node (node (node (node (lf 4630618117) (lf 7822338331533634011208) (lf 4630618117) (lf 4630618117)) (node (lf 5033746499) (lf 1071964470836330564) (lf 5033746499) (lf 5033746499)) (lf 1008928926440472734) (lf 3244369)) (node (node (lf 14161240211) (lf 9150639019429028773972) (lf 14161240211) (lf 14161240211)) (lf 119310502109321) (lf 57731273498697) (lf 125354795368476)) (node (node (lf 123705863938193) (lf 7969741112153366380552) (lf 123705863938193) (lf 123705863938193)) (lf 6107619411) (lf 13577312605488510992432) (lf 1490998)) (node (node (lf 11745452199) (lf 7969876233336327274528) (lf 11745452199) (lf 11745452199)) (lf 123709622509781) (lf 17248821441) (lf 109962706092076))) (node (node (node (lf 13422952585) (lf 123158724870216) (lf 13422952585) (lf 13422952585)) (lf 112713432342723) (lf 1859683) (lf 3440993)) (node (node (lf 117659959222418) (lf 123159932829786) (lf 117659959222418) (lf 117659959222418)) (lf 129207314768067) (lf 136904835899593) (lf 8412580074508629049372)) (node (node (lf 124256223805603) (lf 1044909887320621064) (lf 124256223805603) (lf 124256223805603)) (lf 12544308438262509879364) (lf 1007699) (lf 116561923440716)) (node (node (lf 864788446912544912) (lf 1044928579017981988) (lf 864788446912544912) (lf 864788446912544912)) (lf 104576584825608357357961290) (lf 3260687) (lf 9150548925446248644652))) (node (node (node (lf 774704907479523460) (lf 8043744298613848326220) (lf 774704907479523460) (lf 774704907479523460)) (lf 8412670172896167502018) (lf 107598678076773038304280644) (lf 3408241)) (node (node (lf 10478020867438799962124) (lf 126459138850916) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 112713566560397) (lf 130857655943338) (lf 117658213859356)) (node (node (lf 11611234467) (lf 8560172032700990390284) (lf 11611234467) (lf 11611234467)) (lf 135804653084887) (lf 7986798647) (lf 136354072559706)) (node (node (lf 16644571318) (lf 8560289140584953397286) (lf 16644571318) (lf 16644571318)) (lf 6510321749) (lf 3309863) (lf 9150638997438796218412))) (node (node (node (lf 3288473609) (lf 136353133035596) (lf 3288473609) (lf 3288473609)) (lf 57729796874311) (lf 131407277777123) (lf 3219847)) (node (node (lf 10805829783) (lf 972865488697360416) (lf 10805829783) (lf 10805829783)) (lf 7449731143) (lf 132507192090799) (lf 116559775957036)) (node (node (lf 11812577450) (lf 8781695096670051434518) (lf 11812577450) (lf 11812577450)) (lf 53332287348809) (lf 16712016089) (lf 131957099724906)) (node (node (lf 864796144030826654) (lf 1071953475720052784) (lf 864796144030826654) (lf 864796144030826654)) (lf 8265136760400524181660) (lf 3506497) (lf 8486457142587358347328))))) (node (node (node (node (node (lf 1161964990027153412) (lf 8265123235300205346880) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1441187618913386528) (lf 7969876249829001691198) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 123710025195735) (lf 3162439)) (node (node (lf 9731940489) (lf 8634058127770183745620) (lf 9731940489) (lf 9731940489)) (lf 48933703852101) (lf 131407143526567) (lf 3473789)) (node (node (lf 14966579355) (lf 8559964864919107715080) (lf 14966579355) (lf 14966579355)) (lf 130856783569098) (lf 1080995317913796814) (lf 126455380754476)) (node (node (lf 3288719399) (lf 8191102054232423186464) (lf 3288719399) (lf 3288719399)) (lf 8120901719) (lf 1007709) (lf 2031736))) (node (node (node (lf 1155205) (lf 8265096218100487585864) (lf 1155205) (lf 1155205)) (node (lf 15235375299) (lf 130849266335814) (lf 15235375299) (lf 15235375299)) (lf 12986944727638820388896) (lf 3473749)) (node (node (lf 14295474309) (lf 8412724221582542372950) (lf 14295474309) (lf 14295474309)) (lf 1044953874296242312) (lf 62129454227529) (lf 7527046286976412385308)) (node (node (lf 1008911880453079196) (lf 8560145008904202862600) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 14295916691) (lf 141303419314353) (lf 128655746220096)) (node (node (lf 16040583343) (lf 1044923081460072480) (lf 16040583343) (lf 16040583343)) (lf 136903762043081) (lf 3318163) (lf 8633995055385167888428))) (node (node (node (lf 9887797112474236461060) (lf 128656283091016) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 125908377182403) (lf 15772459235) (lf 3457381)) (node (node (lf 5972959241) (lf 128657491050586) (lf 5972959241) (lf 5972959241)) (lf 1053962173398212802) (lf 1117020816129425608) (lf 9150485866255372320796)) (node (node (lf 1368103) (lf 7969669056758351577100) (lf 1368103) (lf 1368103)) (lf 121510599237829) (lf 2023635) (lf 1671244)) (node (node (lf 30239992635415) (lf 118753162035236) (lf 30239992635415) (lf 30239992635415)) (lf 122610245001371) (lf 3522841) (lf 119858310889516))) (node (node (node (lf 1302673) (lf 119860458373196) (lf 1302673) (lf 1302673)) (lf 8412670172896167501956) (lf 15571132642) (lf 3391859)) (node (node (lf 10537361549) (lf 136354743648356) (lf 10537361549) (lf 10537361549)) (lf 112713499443340) (lf 7315742765) (lf 8412724189696705167388)) (node (node (lf 15771984035) (lf 7231916392896497319958) (lf 15771984035) (lf 15771984035)) (lf 1108007568621101266) (lf 16577650871) (lf 136354475212896)) (node (node (lf 4362575917) (lf 972870983906541610) (lf 4362575917) (lf 4362575917)) (lf 6241755165) (lf 3178801) (lf 116560447045686)))) (node (node (node (node (lf 1335443) (lf 123158187999296) (lf 1335443) (lf 1335443)) (node (lf 106115691323553) (lf 107757508804676) (lf 106115691323553) (lf 106115691323553)) (lf 123710025162911) (lf 3293511)) (node (node (lf 11879456905) (lf 8486511196778003169364) (lf 11879456905) (lf 11879456905)) (lf 48933166948361) (lf 1071984270166999206) (lf 94568469331996)) (node (node (lf 1318945) (lf 720650712538939400) (lf 1318945) (lf 1318945)) (lf 62128917192777) (lf 1076488969238724782) (lf 112162400469046)) (node (node (lf 4228243495) (lf 792721500716531744) (lf 4228243495) (lf 4228243495)) (lf 66526426865737) (lf 14020074998952721350716) (lf 8412580083304722071596))) (node (node (node (lf 4899020805) (lf 8265105225299742343240) (lf 4899020805) (lf 4899020805)) (node (lf 55531042021443) (lf 1071984262045827142) (lf 55531042021443) (lf 55531042021443)) (lf 123709890961569) (lf 3359067)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 58829979623499) (lf 136904835916005) (lf 8412490002516081475612)) (node (node (lf 2617548835) (lf 8560172030501967134728) (lf 2617548835) (lf 2617548835)) (lf 14698569923) (lf 140753663541424) (lf 116561655005256)) (node (node (lf 11216124826914795126800) (lf 1044923081460154400) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1008925627905638600) (lf 3178761) (lf 8043735273822407524396))) (node (node (node (lf 95118293082253) (lf 8265096220299510841420) (lf 95118293082253) (lf 95118293082253)) (lf 125908377215173) (lf 15504007363) (lf 3457383)) (node (node (lf 10671595675) (lf 125359358771296) (lf 10671595675) (lf 10671595675)) (lf 59928551710789) (lf 109412288176133265261609034) (lf 112160655638556)) (node (node (lf 100067236438178) (lf 1044912086343516172) (lf 100067236438178) (lf 100067236438178)) (lf 990910679573217476) (lf 958565) (lf 136353669906516)) (node (node (lf 16577454263) (lf 7969876236634862157862) (lf 16577454263) (lf 16577454263)) (lf 990912328639266970) (lf 3522845) (lf 8486529189186280128556))) (node (node (node (lf 1695903) (lf 8855464088253328293964) (lf 1695903) (lf 1695903)) (lf 12027736550504854511682) (lf 1892455) (lf 3408249)) (node (node (lf 990879889489084556) (lf 131957099724906) (lf 990879889489084556) (lf 990879889489084556)) (lf 5436465227) (lf 7315693645) (lf 126454307012636)) (node (node (lf 26941055131661) (lf 8560081966206000955414) (lf 26941055131661) (lf 26941055131661)) (lf 1108007568621101206) (lf 1693419988264583272) (lf 131956697071716)) (node (node (lf 1564735) (lf 7969876242132420296752) (lf 1564735) (lf 1564735)) (lf 14832853149) (lf 3178813) (lf 126456051843126)))) (node (node (node (node (lf 1089541) (lf 128655746220096) (lf 1089541) (lf 1089541)) (node (lf 1153027620231053472) (lf 8560199085085080240196) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 8265145767599913156766) (lf 3490125)) (node (node (lf 1269907) (lf 125358553464916) (lf 1269907) (lf 1269907)) (lf 57729796874249) (lf 1908841) (lf 116558702215196)) (node (node (lf 53330676293661) (lf 8781370829800298774536) (lf 53330676293661) (lf 53330676293661)) (lf 5839167571) (lf 62129856716849) (lf 125356540198966)) (node (node (lf 11879702695) (lf 8781442900588476366880) (lf 11879702695) (lf 11879702695)) (lf 6510288969) (lf 17249018081) (lf 105564659515436))) (node (node (node (lf 109960827576452) (lf 119860189937736) (lf 109960827576452) (lf 109960827576452)) (node (lf 55531042086981) (lf 1071984262045827152) (lf 55531042086981) (lf 55531042086981)) (lf 1153045214564941984) (lf 3277151)) (node (node (lf 118209782210711) (lf 136353804124246) (lf 118209782210711) (lf 118209782210711)) (lf 120410282221763) (lf 136904835915977) (lf 94568469331996)) (node (node (lf 11476983971) (lf 1071931485487415304) (lf 11476983971) (lf 11476983971)) (lf 102762974726248130400632900) (lf 974931) (lf 131954818023496)) (node (node (lf 132504104607917) (lf 8781650066171335786528) (lf 132504104607917) (lf 132504104607917)) (lf 1117015867454554312) (lf 3326221) (lf 8855392013067104190508))) (node (node (node (lf 112710479093893) (lf 8855392030659290234956) (lf 112710479093893) (lf 112710479093893)) (lf 117111747289221) (lf 8634112179769926238370) (lf 3457387)) (node (node (lf 14698111123) (lf 136354475212896) (lf 14698111123) (lf 14698111123)) (lf 100344827939107644646129676) (lf 129207851638955) (lf 8855392004271011168284)) (node (node (lf 1400875) (lf 8560081960708442816524) (lf 1400875) (lf 1400875)) (lf 103367511432038939215151174) (lf 8121147479) (lf 1753174)) (node (node (lf 1581239) (lf 1071947978161913894) (lf 1581239) (lf 1581239)) (lf 6241869909) (lf 3162407) (lf 125355869110316))) (node (node (node (lf 3288473613) (lf 8855491109851092566092) (lf 3288473613) (lf 3288473613)) (lf 57729259987013) (lf 61029808136231) (lf 3506553)) (node (node (lf 4228112407) (lf 720652914447876108) (lf 4228112407) (lf 4228112407)) (lf 5302214727) (lf 62129856929895) (lf 105564659515436)) (node (node (lf 90673421238059478307651596) (lf 972859988790263830) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 48934106603593) (lf 16712130793) (lf 131956831289446)) (node (node (lf 12953575583) (lf 7969903263730184568880) (lf 12953575583) (lf 12953575583)) (lf 14832804045) (lf 3408193) (lf 109964048269376)))) (node (node (node (node (lf 4630814725) (lf 8486421118188385828936) (lf 4630814725) (lf 4630814725)) (node (lf 13624713411) (lf 8560262135479863541828) (lf 13624713411) (lf 13624713411)) (lf 1004422578034032798) (lf 3342673)) (node (node (lf 1286291) (lf 128657088397396) (lf 1286291) (lf 1286291)) (lf 128106595131529) (lf 66528037642343) (lf 126454307012636)) (node (node (lf 123708011454621) (lf 8781397851398063046664) (lf 123708011454621) (lf 123708011454621)) (lf 6107586579) (lf 13577312604388730732592) (lf 109964048269376)) (node (node (lf 12819226795) (lf 8560172043696106668064) (lf 12819226795) (lf 12819226795)) (lf 119311441764553) (lf 1157561459784024256) (lf 7822338316140471222316))) (node (node (node (lf 109960827576452) (lf 9150611991234194735176) (lf 109960827576452) (lf 109960827576452)) (lf 117111478853827) (lf 6913040483) (lf 3490145)) (node (node (lf 117659959279767) (lf 125358956118106) (lf 117659959279767) (lf 117659959279767)) (lf 981897982156300482) (lf 136905372803273) (lf 9150449837458353291292)) (node (node (lf 55528357404677) (lf 8560262102494514708488) (lf 55528357404677) (lf 55528357404677)) (lf 12544308438262711230532) (lf 811091) (lf 125358016593996)) (node (node (lf 1080969475564880044) (lf 972874282441244708) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 104576584825608357357961242) (lf 3293455) (lf 117659287601196))) (node (node (node (lf 918820095555379332) (lf 117661435084876) (lf 918820095555379332) (lf 918820095555379332)) (lf 7822338331541218279556) (lf 107598678076773038304280612) (lf 3457393)) (node (node (lf 10478164998020239958042) (lf 8855491123045232099428) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 121509793849485) (lf 129207784521898) (lf 8265123215508996046876)) (node (node (lf 129204227498147) (lf 8560009908611962896406) (lf 129204227498147) (lf 129204227498147)) (lf 122610110881943) (lf 16712130791) (lf 1785946)) (node (node (lf 12819194011) (lf 8781650069469870669862) (lf 12819194011) (lf 12819194011)) (lf 6510321741) (lf 3244331) (lf 128654404042796))) (node (node (node (lf 5435957257) (lf 8265105231896812109908) (lf 5435957257) (lf 5435957257)) (lf 44535120453641) (lf 128108608643239) (lf 3375485)) (node (node (lf 12819112095) (lf 96765278289968) (lf 12819112095) (lf 12819112095)) (lf 7449862223) (lf 132507192058063) (lf 117659287601196)) (node (node (lf 96768634470540) (lf 8560009910810986151962) (lf 96768634470540) (lf 96768634470540)) (lf 66526963769431) (lf 1153058410315186392) (lf 136355146301546)) (node (node (lf 1581121) (lf 8191327243009885143088) (lf 1581121) (lf 1581121)) (lf 1826911) (lf 3522881) (lf 9150539929242110165056))))))
set_option maxRecDepth 524288 in
private def p19539 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x147a59ac02905ba087c12f4b338afe15142334b318c521a02597c5970b252cb61ea842496570aec56e4b2981a60792593c6230c86117429f8336964b12ec2324b238ace0dc2590c59908752c7e332864f09a5178631c85e0963b09542354b1b82c2079258cc5990b252c5e22384d8962b07bc0f14b1387da0aec1e44b1187de2c322e6c5cd0d012c3e31d8422961b034c1e54b0b88960052584c6250671186e302861a960f166c2c94b058c7618f43118b038ce20ce429b8a7e960304642134aff8456117257ec44b15f7112400a4af986460f2255fc1b3157d0f061eb83c095472a8c1024af7823a046c0394af58122048a579c16109b5172e2e585cf0ce2163c2998a7e95e3111c2334a9d953a15b2577c16103c12bb6338865495d719c453f4ae98882134a573c59d0b250f0618c83c095cb0fb41e7426d84da16be2d7803095c7008402f443988220ca41e44433887216442194ae186b60f2256fc10301712b7619483e9080e0f2256dc10d08392b3e22a8ace95b30fe42c94ad78cc2097a54bc0ff152d2b56109859295a7149c2c94a99821602e2548c44708c929961ea85ee837b066c0de4a5f87ee164a52bc1f700e51a0e08686828d1b0e7c1908a888d170864135468989f601ca343c66104c51a16182867c8d07069c52b404785a6011a33fc29f007517062dc85c08cfb069c286467b82122a42339c4e90c0119ae2c785ff0409198611182210a951966340863f0845195e54c826c8b4f0bdc2d34651892e2992322c29514bd134e2c084d289a3160426844cf8b02133a1dec583077911862a784608677154419d433f8aa20cfa19ec55106790ce62a883388adf15342b743c18b060f021dfc583077d15ce2a68572866f154419b417583ce05d222ec54f08b9117e2a7845e8c8319cc32246018d0619fa2e4c6830b91001e33580068ba719ac2e945b98cf616e22ffc6010bfd179630085e48b9f18042e745c78c02171a31fc6410c7d18d632086348c53190431446178c82185a2e6c6410b99193e33086568c9b198432746158cc21852323c6610c8d169634685a48c731a34328461f8d1a19322fac5f50c3d175631c85d48c6f196431b45a38cfa168a302c67d0c09174633e85d08b1f1a2c2c746818d12163a33fc6810b1d19a633f858e8ccb1a1c2c745ef8d0a163a2a1c6690a851696332854283db17bc0f640078b4a001a2d1c5a3000d2aa62c18aa894f3165453c44b38abe12ca568c0fd15212b3e2298014959b16642984acb81fa02e2564c3a70ac215fa0f8c59d149101de03b81f08b7b16f40f84ac78202107a2f9c41b083a0ca41e740778c7217ca022c07702e6006c0224ac5802209922d9c1a10a1d01262d980489587023c039403f804a00fa2eec0210bb910b6216836c8c3313dc3c245af8c0e16ba2d3c5a70c31184e304867d0c252b060ca8072957f06e40394abd8052017a55dc06b03811866177821d04fe09b22e0c619062501962e0806495730d2c1db4ab78052017255ac24508d5199e0d5872a8b7316e403245bd8b7a01922f8c6830cce150a2dec5bd0cb217c2559c19b0a1d2ac604a85e68c2317d430845b38b660192557c19b0a512ab655182069557022c0de4aa987aa0c7420083be954f10044674aa5804610622dbc61f0bea16da551c6710bf116862d0861e9543065c0a74a9f8ade2a762c7866f0d061a0254dc067152915c62a6831907260f5c2b845ad8b5a18a2318c6830c6119c633986708b7f16fc03246238d06188a549c08f15292a3e0448a928c1f0c1420d45a9810e16a22f3c109151d176e33585da8bbb021c01a4037804600da2ebc5e7035d16ce2dc867b0b6516a6010805c8b4f18442d0c0650b521702001c5d70bba16842d385af0c1e000c018460b8cd6182a54cc5dd0c72183a54bc0eb02452a5601180348007000c1364a9381d6197a303c67b0c0d16ee2dd80649523025405c46538d06194a547c1cd01712a3614e803a951706b42f3c0650bce19ec2dc465f804e01722d5c5ab0cbd2a261248a8787ee0d3a09cc1390a9512de25b857e8ae30ce431485710b5b16b433b4a8587c204542124a8380a20bb22adc555094615b21abc55b04d20d5a259c59509652a0621186230d0618ea53fc54d0ae129f61f685928c4b19cc31245c58b5a171253dc6210c5f1a3431744b3896615fa53cc4bf0afd29de08f843a8c5b1a343164a75801e004422b4a7387f6014408e80ee94e306740b44a6f87ee09541714a6d87da0aec1714a6b8ce219cc31e4a698012004412f495b92b605cc4f74a67811e00d2532ca65127609f44994a6594be24f4140893094c7165c2cc84ca94c3019c035841a94bf0a4c13d8934806f023401b45c38c1a19642e14a5d8b1e1914339868494b70c041634a598a5214c40cd8a57860a01ca199c099066529561f982e88833023401a412b87e60bb2093c12b00ce049a1b7c091042207021b4c36f0a8e0da220ac41900de1052529c58f04061a0434185f694a315641cc8570949f0fec2c94a4d8a9a15bc22f8a4b8cde190e34186428bc7163c2f186610d0d29261f98592948f160c1ec82af078129162a68557070e15c204ec09d01b1290e2a485470922122c0d2814e948315342ac8570864f0c941938014947f13b40d5851e947b0f542c18401063a0ef20bac1ab09da05d22b6c54d0ad9) (ReplayFast.packedGroup 6 0x362332c5810882138c3324c1d983a0da263bc66f0c6228f263ac55f092931ce03582c698e3128c3b54c6f822a1af2636c06f03f92c3e3188b0e98ab13a462a4c6b871615ca634c32b00292ab65568a7e95d3138c574465b8c72196a633c5350ad931962b1836698af160422185550be2315a631c33d18c318a43244c5f8276119a60cc55518322d7262ec49f17652e4e1258b9298b708ac2324c598206026c06c4c578cde15ba62ac4a518a71804628c66f0ae5195632a8338989f2f241634c4d8b9a0382625c6530cba146a624c0350545311e1bf83951049311600a8645865a152a09ac1350c8929ee18c83c114f60cda621c32d016a2c8a620cb270cdd30fe04285c0987b166421b4c3b87160cfa0dac1b5030529ae5358572987313dc44c4c3791de0c3c4234c3597ba0cda619c24b08d530c612682ec985f06dc6024c2d84b20bb2614c389071620fa422c389071621125dfc66f0ad920c62a78b1e81bf045c06f437587120e2c1ba8830963f16042718441163d0b661f382d8976b0e645df45cb8a9a172a51dc49b176906c604281b08b4f01fc2d3446189c6118250fc28514750a6650f82989753138c5d44b6780322d9a023c079008d2a5e0448a96970f0fc45c34b9d87de30a2158c3fb05612d762708b9c95bf0fbc5ae4a5181362b7a30ec54d14a111fe23f861c9857309c6158060961b0b0c1608225161930ae005800d02d201c4160400188ee0002614c0d30799309e034806b02d2004c1604c25860a06840394c23861a108a610c3a90861307e338856e974b047c5d245e38bc605da60ecba115a1306e1cf834e98332bb453f4b3f80fa0002001c20b167d00060008002982f0c1460ac10d0835118611b846090df21bc60a84eb09d221b260ac86f11be13bc43b486f89c21394271886e982702442194ae3894e2b8a608c27f1425303e42184f7108d194639c849f0e6504d609a86509467023c0e04645826a24f4322893e826b28cc09a4c0d8e622b8e25587708e5b08dc11a872c810f021c5714c0b86460f2a604c54b0cc2301e2288014980b166c2974a71826e29c2601c091024604a40e0850987ea2c62283c50700e21422600c16102f918762a285490272065c0a84149825e052430dc1450c1717442ec4605850e0b4c00e807905e2086430d8bd70c12182c302861d04760e34188461b850e0b4c00e807906f60e0411d861b06212ffe1bd8381070e22425e9c4ef08b92ed62aa843f176a15ba2e9c47717a516d62da85d302852ff61eb8319066d2fee33783d706322fea5aacb55084d105e1dc84168b73062c2dc4bfb8c460cda5fcc54703a92fde0d581e7040d284e509828b05222892509ca0f052e284a5fac3ed05d12fce2b381d497e3242c487827312192fbe1448930947709f451d4bed888a11925f5c3150a952fa6097814897cf16b42b94be58aae29fa5f1c281051a24a214ccbe314220a645094be3851e0a445144a1f84f20a141418a1e94670a0c13f8285146517a62e885e897c324d413a892e97bf034c0f1499b87ae2e022d2c99904fe266a09ac135052a0a5c514413594460a645124133826a04cc2d24bdd8b5a15b251dc2771255117e22084e308bd28b62a4854506d928ae26584c9088a11aa249c2791435123e2498545091d277e15d84d88563016c176426d843a0ac2002c3eb0b250006002800104d9277618b833692c7258c48c80c11301274e51589dd13a611c44ef4a2b947628ac2398a2c947711d423b8a3a97b7111424840038006052a5ecc54902792f5e10c827504d52f560978bd38322052a5e0c3f9069d00860108bc0951b00945464bd180de01ac0944bcf80d601a42874bcd85ba2f2e10f82be97930cac5e3c2270a952f16015826104ca0d2c1544bc387da0acc21c4bc1810e00e25dfc11915472a8c2b94bbd8c4a17e25ddc30309aa089c1604bb995ee2e92332c6650c9e133a5dbc34b05d92ed6337864308b92ece2aa856c97630c845d7c5670a952e8e2778ba2975b008c01d4bab87562a225d4c235174f110422e4ba587ea10da5d1c2330952117216cc1eb05b12e4e2228b9285b313cc02186650c2a0b625d0c56706cd2e7e2c882b505d12e7627b8443099d2e6e120825300292b160048ac4973315341ca83e117092e5e3168358972b0f945bf4b93896211925c8cb550849150e2a18b8f8c520cda5c6c2af14792e2e1fd82e8971311142334b8787520d3a5c2caeb0bdd2e0e220845e96070f742a6838b0d0217bc3148b0297030c6419c4b7f862e0dec19c4b7d855e134a23ec47d0a952dee33285ab0a352de63328b778c8e11725bac5ad06712dce58485ee96e32cc419b4b6f833a04dc0a847498e921cf4119872e96db04ec2a54b6b8a9604ec0f24b698c6218ec2124b67825e05025b2c091020201ca5b1c19509b205a25b0ca4b0add2d7e0f3820496bb0ca45864461888211825adcaed09a12d6628e85ab0ce919563128654967f2cfc07f812301c607925abc19903f92d5631f868096a7067c0394b518346053a5a7c44f169b15942a541c380d601a4285417f836a014c0bf41b18a2e06c20dfc1c300d206fa5a5c3f10b252d261f88ae6968f0fc41a74b4586520f2a5a1c54908c92d061918a88967f03fc59ec19f03f92cee191834e9673190432a42678b2a164a12ec25d001a099a59bc6650b56)) (q (ReplayFast.packedGroup 6 0x29ea28ec79b097202a4257851d0f4e227c607865b1a29147605486d3019a21343cd84b9095e125c2a8851d19fe1e9c52388868a3b15443d38c351552348443d87ab10f21fe40f3851c955315444238d23148d1e6e3cd880d985a345c1228b0f03ca0344585479b8f3621ac054879b10b61e6c4338c3503b61e6c054884d10460e242a88d1919c21eac3fc885f03ce100408c8b908f37076c05482c91a3603343cd8893059221a4054884d186a203441a87c1100e08c41c881e716b920361648869063220f4118839114f62dc4157880d03ce1f223cdc2c90152346468d80cd109a34743cd882d06122aa268cc0a5015233ac68f8d1895530e5c55488828f37347405482c903b6346c066884d186a348469284e509e61e6a692cc3503b602a4164884d1a36033468e8d210aa2207c691c7f703ce1e7268fc32b1a3d207e40f86690c5e2212690c3190aa20b241188389066e29ec3148ce1055e1a0440b81e70fbd3476054888b1a3a20da68fc56119d6152a68ec2c90f4202a40ed884d04620e245ae8cff9012079c3e34b5d8aa230d45984a8184620c241c48a8117f9207e67f88468df70c24431451d8b0219a431c86010cba1474157830d16ba28fc383451d8df606ac51f851d061e13dc40f4d1b99e2331c00580131a33097c2344c0f913220043dd88a1181e20b268bcc2d19d6119261bc1cb03c1221e4438c350c021974477884711d2128461b4c0f8942303a68ac85b1116226445082af16b9291e2c087a70d0218d4300865d1a2a345c68c8c0f148d34663fc88851011345e43d88851191345668a87ba967b079459e81e2981f06ac51f851d061e303a68ac5810c02197444c8801114213dc689c1ab0a3930de3ef8c37102e28fc4774d1184562f9a687c3ef1a1b167c2c94d0b83fa078a684c58111e1341e18082c08da707940f1819f0da534162c086008bbf11146414159897633da003c131000e177c0ac4ca18232081a426cca11099340e18c82af0c2b0e241188309066e0b5430a86269a0306ac1034cff871208c465447b599fe13cc27287b499ff2154273879e99fb33c42354cfb878221f415788f0948f1eac3e388858632291a369c6d302d2213e005801304bd213642783df07aa2132427c84f07b2221267cc53716e133de678846698d7328461a8ce118d5335e2228b4c98d718043e1866f18d530d62c08cd68f87328441e88bd16b60e3c65447a18f86139427387a090d321a427284e70f4521a643484f30f911d2e3a584a30e5d2d6e4358231107915065ad856e8a73150429c8c34985b0fec02b8c2c90770e341c8883a99eb224c1ca882c99e70e644494be797ce0cea675c44b089233aa678c44b198d33be56f83290826152c2b38b3d03c9317e2aa88989123072c4484c4791e2139c3f14357900a1fdc1ab8812966f0acc1714383860210721bec1ab166d0c1e0288b35060e01ca1bac38306ea311c1be4a7b87ae29ea587cc5f19d5224653881e087070e0c6778b0e870721fc4488383104d33be1bc838f105d2c3e41d837711510df6440837d10551fbe2ac85550fdd2aa65548401161d33b622184f709a12e162a68b8499d700540688cc699d30e1c1cd882e99cf04a40774ce58356080a670cce109ca338e27387aa99c31f7c279887899a7334c27384e10fc12d562008b0f14791ea63f88a7e8f4f1e9c27284e709c21ea2431c39716a91f0e3e184f310c5337e0668a4699bb05342484cdb821a078a66cc535099d335e2c188c699ab238c11b88789953160c6544cd391de13b43ef488787ba0f5444347a78f4e21dc27987da8f4f13ac27687a691bf237c27684e90fa11fc62ac87f091bf237c27887da99a3155454e40df87c2037a667c4f114750c7618e83bc999b039c0f24ccb8aca11442a54cc38a92151c6614c7b98f6025c0f24cc983ce2d52663c1e503c6067c0b44cc587ee2c1a211c3090845330e0a68494953b153454e4cc1888a12b42324cbf82ba060265ec5630a9532ee0fc81e0997332e443583e70dd532e61ef83e10d9d2c560668b14996f222c1ec885a8da732bc0b446cb87b21b2a368c6d107aa0f6c36946d1910a0f843684b6189c62d845d34cb589e218025d4c649174d2e3e11a8ba90c932e3c3244cb387ea03640f246df87ca1b7a541c3fb150531de63b856c987719bc3118c3a9963053c24a4caf889611aa656c4ef046e2dc236fc3d707ba1b7a655c3d707c6219a654c31916e1329e2aa88c0994b08dc5934ca383ce1a02650c3d707c60f744304bc98ace2f2263dc1e518f6036263fc5610a952abe5578c7e993f0fcc2184c9d82ae2ba2645cc8b0c91187e30f866c9733139c5cc4b0b88da119c12c8b0a955f2abc2984ab3956614c25aac11916a9326e1948ba096e315445b84c99811614b264bc04101c118ae0f781e08b8f02c431585c701912c7e2548ba888c312d429442d7846e13942a886810bde2c7c30b864105ae05c42304bc7844a2f1a64ac595097214a23d2c4e30f4907ce0f981e290db21b427884ef0f4d21b63e884f310d91e9627384e50f49324e18a83389923010c340861705ad323e23584670976097a646c1170cd5322e314833e9913155c4024c87888a12b42334c858662035c1e54b3196620cfa641c563091532061508025055131fe181850e98fb138c3004c7b83f6078263cc1e1020a) (q (ReplayFast.packedGroup 6 0x18c45c646d387aa217c3d584010da521363da875e8da704641c086d2908b15841d38a78906f20ec3da8844905f056441d837d0f6a2114054884d0152153c61a8837105e1eac421c7df10861eea422c0a90ff2202440b880110870e34317483b907621060ac877290770fec133883b0f0919560f2880d02ae0c5432a880690771ed41fd815904ce20d4395883b186a1c2c1ea854f105f079c30085f7105d20ee2a78c35106f1f1c08c81e70152222c1ee86010bee340241ac8df09c2139c27187d2905f046468048258aea164a40fc1350e75201e22084d08bcb17945c147b58f6a034c4038561065220365b58cc6900f034c40381e502ae331c0058323062a20341f78159075e076459e803b19b6293c1e68579055a04d4420882d07ba0e3419c86270c9e2ba439a480d901a1ed21c1c3ef01a62c441e78cdb07051ed606981e50f6a336c0ec8b3c8c97160452e8ba68bcb179432545e383ce06ac2f1480d83b220341f780d303c62cf40338cdb01fe15ec2bc8a95079a03bc16e82aa901b0fbc2c9480781a62b9458882b30ffb336c20e47d9835628fc2fd82028f8708d465447a586062f1c16346d383ce2e42317c2af046e2ff453d8627019a193c64e81e48a7308dc654437d8f4a21b2183c23717510566054853911260df40698cf10152078c1838159149e2034106846b0af2092c677837486af0e5c1c08824860f0df406981e303ca067c0ab81ef0a7233c40548159149e2034106846b092e15e4125859f19de321c29081dd114607ec0e7854b062a227c2b986790bfe19b4316866f0ca61eec18383ff06ae04645af430789ce0fbc1e68307055a03bc269810f08862d7c3fe45398c5e0df40698cf103c61b4c527820d08d6092c29c8cef0f4114e61be80d30da6293c406857919e2125c0f1820d0c5e077446b81cf17d614e23d0c39106f620ba317c7a107ba0df40698cf103c607bc3698a4f0c5e2034106846b0af208ac125881b0fba211408c8b5f177a0cfa369c37d02b302a4069815903c60fbc3cd86d31a191f06035841c8f6b0fbc1e68b0d1856309c0378ce68f4302a41be80d30f6a1e840ff86d302b2343a3d0c7b506fa1e8406981e301521e6c40d86d38da612f467b47b586fa034c0f187a107ba15446788a4f101a083423585790456092c41d833f0c52206c3f187a78b02139c65147a18b020f741be80d319e202a41c58b050c5e05643d38b030f42079c3f087ab061a2c023d0c37d01a6078c395879b87de18ce10685928c5f0e2c1ee880d08d6125c1158c3b0ae517ee2d585fa8a733444235415982b21b4a1ddc4bd15910df63b483bb06fa092c0528ceb08d50eee3c0837d07761d7c054884d0f6a0df461a87510c5e18cc3a3838b055e0c3460c8b550a721e6c258877a8f370e2c3ab877b0f42158c30e849111221c72319c31910f61e6c3198885019a07cc3f985590ae11e6e1c58b088c5f0e2c3d3854d0c5e1d1c1c5854d055e0c3460c8b550a721e6c258881319921f623cdc38b183215ac2a6879b19921efc3ec8119084e320c31d863d09ea194c66c8aea8f37204c4028563092222440ee462f8f4e21ec3f0881903ce19a4654862f04561e6c44247b58f821ed446547c18ed21e1c0ed837d0f82092c52787c30b3e0eee25d83ba8f8712f423647c187aa0df461a80a919c21ed440d87e31146079c2a886690b1e18bc2ff8cfb019a078c0ac81ef19ca23ca3dac37d097a0eea29cc0a519d50eee0528ceb08cd0df63c0875f06fa0eec3c385390ed202a43a88a4f0b361cec1ca8785095615cc3d0c31907aa2dd232dc32b0a9518565ba85728a730df41dd8787015214e4435883d11260abc118838f17fa29ec31480cd0cee07cc52087ea8a733384054884d0e761d1c68187508a3b0ab417143bb81521474449851d11a614741be83bb186a22f4527859f07ae235c3e6883d101e2034273838f092e12b43d0451d8152147444f851d06fa0eec61a80a91116293c2cf80a907aa228c3dd882d10022034273839503ce125c2568c5f153914763c083dd06fa0eec527859f186a147446588090f8e0e2c40684e703ce125c2568ca7153914761ee851d188e139c1c5880d092e12b429c451d87ba029430a838b0cb6203424b84ad0f42204c675855b0cde188c28e8bfc8f43154429c81e718a514e618c8551014a1f646758c570a3a14e232dc5511a4617bc6548aeb0456155466088428c2b0f7440d884b0fc60e240f38ceb19521476115846a877702a41dd8893077621a41be88d70f9a203c0f387c2877702a4426837d186a196c054884d186a1474463831919c221e44238d210c2a0eec540451d8a3a125c054884d06fa30d43da87a110ce232c40488370f8e08c41ca81e719f22a723dac5510a3a125c054884d06fa33843da8d030ff221f43d581e718d51ed62a8884b1a4631aa3cdc0cd19f91476054884d06fa30d428e865b8f6a216c45187bb105a2004184854d0cb514762a880a9109a30d428e87a110ce202441b87c70612196e0f388628a3b02a40528d1b019a213461a8ce10a3a0e2469087f90f56079c6758c5b195114762a88d23103e208a1bec1db0f360df42bc8a4e86fb02a428e88930a3a1e6c25c87a70152213424b8c350aa2196c41a87c1100e218445d81e706160df232dc0a90a3a1d8c36980cd10d62d6c41e82af0722) (ReplayFast.packedGroup 6 0x112c4538877814a21da4adc54d18a523b6223846a91bf0adc17148c589ce1e023fbc3fb05720b8a2adc7f70ab5230e45e889316b62ff245dc277126522c668383ce914f221c44ec44908d5221e0548b350a12221c03c8447162e119c0768360910f00a402d825f0cc2039c0f181cf03b922165f387508df70e6467446d38da61bea43ec4670892112c43bc09f00290d86290859286b70d841ad854a901300640a447998f322022436c1a502a121a6569846686130c24213486587ba0f7c42d4629814600520bbc1770c51218e2b3864490c32024409c39319e91fe660b841b082a042c5f947f78fee1fe411888009013212c451838911ad156e40d88130fee20044048bfb0ab50d5e1c68356909b00ac56b484180b62e2a05bc0b7164520de5cd84c8905b02642a5482187f60baa328c6510e6d1ffe18487fe9033013c07748158aae1d5a401c56f0ff7155c2aa88ae857f058459487fb057d1ffe118838914311fee0b087e380b6060215fc44702c2136c26f8303057e087c235479b83ea295a314c79b0ffd05de1c981768237011c08d807907ea0dcc2ce8a76823701e442080a9008e046c1dfc3930ea1046e1df88350236011a0bbc3870ff5046e0ec87e306e6046c03c81d91a12153c1fa8177113a23b440a88c503ce0dec18c83d711621a042c785670c511e6e1bd88028237034c0f1811b03f219a20bbc37300f20764684854f07ea206c47988a303ce06ac1bd8177116e232c2b3831907ae1a042c786298c5217fc680810f08660cf4206822b189e0b8a1dfc079108202a41df479987260e6c3cc43bf80f2011c1df83730f3610cc40c8b3d10420e4c44f482187261f9c2ac8821094a1d32410cb610456039c09547c587360e4c41647ad87260e1c3d6411b80f2336c08d84328f4f2d043e243918f4e0e441bd88328f4f22041c2882a877f02a4023837300f220843cd88370866228c1ff8819167a23c406682e50fc6153c46583d706320efc31a87a71035208603c879b0866206459e80d3083e0c040738a548f371e6c03c47bd8f720dec3de47dd86da2a641b347db8552320401a47c587ea0924544832505da0b8c0758a5b0865134e0ab84d28f87034c1e7479b8236038c59e44d3855a134a327c06900ce07f2317c441099d011e05480468c5712a42528736808f011c2f2c0790a730fd457340478fe2011a205c623067d03962c0889e808f20d43cd840b01ca1794655864f008e18ac43b87db0a72230a315c62b0c5e21ea315c54f10ca1f1441087a6808f30d403c84210c56036c02387c70c5e1eaa327c809102e18bc3fc45e5986a039465b886081cb1d4407283d70ebd039639585e511de1cac2f287e10e56179461a854f00f21e9c0f386290c6a17bc4648ca915d608ac2a985570c9e1f0c45a83a301c917962f2862b8fbe30d442645e5894a30d403c842101b6011c3e383190fba218c5d485530aae08ac3ce87bf074615cc33786230c620394327404783ce011c0d581570c561792431c4a50f6921863dd8801114221360f388478a9e3152205c8350f36034c0f181e5033e211c2058d0b039e203418a8751109a23bc66a84a517cd213606981e303ca067c2058d0b039e203418a807905ca21343f087ab094a0f8c183484d8a9e21341f18746909b193c31486770f4e322453f484781a6078c0f2819f0ad619a40fd81dc8cbb08dc32e4843874610ea1e0c3a316410b962038ade81cb0c641eb83f5019a0efc1e083ff055a10cc07282e490831664527483b92b6270a41bc0790b2e0e94417c3f508751e6e3cd8786881701e41fa806f08162c345ce453983ce14e2410c629108520660678cda8fe3142403c45e187ea164a0bbc07907ea034c0f181e502ae067c334840b02362e7407782ad00822ba42f08176896f157c25b47c390321f8442481e70f851f7611a84a7175112de2cb83ad096d1ea6035841e8f3701e41fa8b2e8cd301e40698a7300e60acc2048b9c8cbb08d44104655870e229a327cc931019178e2f18a4480f301e4420464b8ac6152c320c44f180d18e612482e28c4b332c00a407980f21da22f1c66f0c462dfa2dbcb970cd901e6054807882b3138c41740798ea2178c0ac85b703ae01e446387f10ae101e603c88470ebd01e61c584a50ebe18bc3a380790f0916de2db85e382b2178c3a886d30c721e041c58c350a9a138c2f7862517021d7a31cc72b03ce1c2a2f1c78109c605643a883dd0716178c0698cc703ca078c0e78b6d0caa0c5427a8837092e126c41d877a8bc7034c0f2815707de056459e8cdb16220f3418a82ad0672189c314864f0cee2ba43d445b781a61e6c0f142f98656113c65e415982b21e1a0bac32b169d04fe27884e30fb901e62cd8a4e808f079c41884f10882153c334863909a20be42f78641163e180432e84a5035605d42f1864b0a3e04fc03c8047046e16dc18845e58a9e294a0bac4a50bca05d2423c319106d210e11b833e907720340f2854914e2123241bc38b07ba1852417c56d14962e0a3dacb750ad91bee45e83d7112505660ac87688da70f741ea888a85af0fec133415983b605643b9882f02b220ec1be87b5186a20dc42686d30e8e02a442180a907aa153c0f38785108a1bec423882d055e0b5a1c0c3d507022da451e46d38a9e1b4c1ea854f02321d5c2008381172210940f3863b0fbe)))) (q (q (ReplayFast.packedGroup 6 0x1dae39984a70ed5260622a85d488b7260422d899c997b2bf42344c9182c2060228dc30d0a3531361fb826697ff16645244b738b3606dc298468989fa1a224abc23717a5254e2c882ec929f044c551488f8a6e14cc44740c98ae603242e28676911f0f945b945e9835617a2440cbff11020e4c1cc887e87030e4c447416f88020e020b6c16f12ae253c0b6895291032ffc4548bff071a220247bccb7051624ca260c44d088e130247ac8f511ee3132601c1eb09e632425b5c4e119d927961bc89c1862e08dc1f18336937b079c5a2468b82c2137a33fc01508aa059c2eac2bb09bd0c4e2c882e282e3025c189416f82de27940b889c082df05cc0b789bc8b63141c286830309bd050e1e180d8806304bc00c8031028617542d846198c321e0231bc0250069170e012867e89ab135416382c107da0f2a059c0b30b8609aa244c487091118366618cca880b09cc345435386a62dac20286370c190f16034806b0a1903fe07f8c02806301fc018430186020f12000c085032209fc000442d885a0dc223ec48108f932de65b892d04fe286265bc27304f224ea65ac4f109de1eaa446c393073222323dcc2db15a91ec63d887b886d7159c1b54cab87f60b8a654c0d503c52e0627c8b80994f079408281e0994709fc139892e807f023c01f403d811e00f2429c3e507ce214a647c32119793226186842698d70c5c1bc833898bf0abc4184c5b8b322d2a62bc3a916412d0e1278b43170d31561f485928ccb153c3324a13892e0a14509493788ea24da308c34b04c50196308806498a70ca41e84c4b8b0213941f38600988f1b941f088bc987730ac616c15d03c130ae00a80d703c530a615984090791309e0b08c0118470604045805e983716042708b84981f07ac1f086008cfb0c0c33e41f381a607ca303c0530305180e3038602981710fc5bc48cd912a30a44664839871e302a414c839185220a2605c3951119223e1cc888e8337066c2944541888613dc24f8540878b08941e282c6980f20b400a4b27964e2efa5cec15d03c9018e01380628bd3079c10141ad90c600520cdc3050335061615d8b9c8283041c66d413180fa0614098801902da06b42f4814080f701fc03d898e97f700ac1a74aa9889a2aa25f9c3211835000617e800080cb03cc041806497d708cc5e94bd78aa20f943004bbd977a1dc43c184990ef12ef65de876f093e1daa5dec49b094a1dda482c905018e03044b64905920a030c4904ba98ad6132a5d3c2ad07912e962cb843a833b05e409e4103826e06740a740b9812a2a6c05c409b8136040a360cba5101e04543604ba58232044c3754b9785762b925c8c095017906960d28154971b0e4c1f28b84965b100459645ad8b5a2f92587c597161d2e2e1f8859918411f2e22784908f7b29441b847b98f720e343e547b187320e4c3d847ad8f5a1ef25c1c3f705d92e06226848c96ff0cb41b64a8b810a0bcc5454b75836e166c10b4b3f8a9a0f9c0f48c52899f312c26747358e661cd427b87368beb061c59f45ed82ca056c03c431381ce03620d7c085035e0c4c2fa85ec96d70bec5eb426b85ee08741354b69888e136a5b2c3eb18152d7e2268af296bb0f7c30045d385fa04bc2e94b5b87be308a5aac24f1649297652e8bd28a57166c0db852a8a4b14940c140df83d2037a0d8c18b03612c3e2b08b0e9043016c410462f89c618ba3e1c3ef0f85201e27188068c730fdc31c46df8b3a2e92368c6df0da12cee2718ba6952f082c54b4ad987d22b6232bc3eb1675174e23b86570ba52d162a78cb4966b0f642f74b1f805629a40564b0f874a15fa12fc02b04bd066e0cd8b6495672acc29441b5809e06d2586c06d00de142a45dc299125a22ec49f4b03816a0db257dc1cf0a952b4e27f8c82953b1124123846494ef11b4233844904bd291e1eb8ca8891312242a547ff8aca1242184ca470ffe0c240c183fb15a60964581887c948f0c243ff81830302291c054815d153a0294293809f0b26077457d8a769613112c2334ad395a611b2581c3fb0b26149c0c14a4b8896292a575c01501a2078a32dc5670cb52b7e0f180ff16790c26054850910c20c2256cc407168909a613488b6861314240548308955313e426d430986121e1a52bc5630c8904a607d812893c72f3c29649bb88ce230e224844b10ed21a657e846a90cb219444983e310d50c2603c8869061212b427c852c8ab70cfc3a84309888e119c0528a57013e291c2c98447092e14842b984db162e19bc0b38623002a0af415c88c30ab60464184873a92a30f743a8494d929a278c4aa8171137d25364a6816d02e625424a6c94d02de26ea184c6770c7e1da43a38865061121a64348078953b2a74006887c953b11b4052825e9533112412284649513151c2484a8189461dea53dc329175d29e60ca819b09b521a652b844710d100ee012803a8207040c05d4a5787ea01e42238a5714ef0fec1fc846b109a03a4539c1cf03c5295e52381dc837b2f3c0de4a478b361784523859b15b1291e2cd8a470b25294e10f8014948f1ffc44383fb07de321c03c80a503ae111c64783b701d211ac330821f03c615a458b8ab1148d292e0058013191d291e60b8368910f06dc0c147ff910e03b4583479d8f561ffc3ce47a980ce1ea2522c1a302a129060d3850e938726cc49f88a7818225e2443c88708d6) (ReplayFast.packedGroup 6 0x15241b84c138b32304c298419b8b32125c31a819b1a4934fe2a487fe881f103c20987f890670e6c41947a1870e1e8269ec3f515ee2c822f1c8970bc61bb269dc4ff091d22ae1c38399115534e63b98d37894a1e12651c0b51945326e2038c9a9a6b078c04d81d49a6705343ff4d3186621892697c32b0c95207604b80ac8d8b0ae418946498c921b1440e4d2d873204546444d2b87261ed2361c0a5163603443614d2981a62f7c4e0810d16790bbe1ce82ee9a4f0fa45734d258b320fcc21d4d238206123a417c11f105d140e281850500e5348608381e298b331640ea4d1f8a9e2de268ec3e1153d346e0f78bb49a3313c45c24d178642192a68ac11317ed16ee2e885ba81fb03f405f4d1380d601bc0914905920a2642688c17d0302022c0e04bd38a921252596c11716592efe0f48113040d1b0e5678af28c930f941f186c288470f8c11b84230a6a14dc3248bd291e723cc5df4c5187263142399c49b0e652b8e1578ae298a323cc6284a91888e0aec26f89df02ce34441988a7d04b214845484d118576111c26f8167162629b412c8245185519fe12b867e96272e5c06b8b130576077c67a84dd0d0601345fa4d0f82ce0782686c3050be51a1615d85d509ba1134342483f962615241f682bb0baa077c1e6482b8992119a32ec82b0cba20fa33fc261172e035c33f4c61959e152a588c1ab0df127060528b108bf7255c63089c085d72fdc2fd8ad2844b05741fd805b1a1a088411282ea9a1b026400a4b1196522c440ae8330841f090c54340ff841e03fa11dc5990a51086610c823a8ba708642e94ca5870e3292685c5330a7a1ed2470c39311c1341e13c89a09a070dec4ee4d018b2214ba606c4f715a5288e24f8a22854f130c1534a238aaa138427b8a22966b160c59a4b7780b6060a313c62709d212645bb442389de108a2d6c3790b5a0f946064a5d89de10fc52e4b77887e2dda664c5990a5d30861f88c2098af0fc42184c1193be15245894c0d86f2277259cc43f0932117252dc3f118ad1de60b381e4893b1ce43b8849d0ef1124e52d893d0926289252dcc1114b624d2234c57f0a8a11a2571cb3b167218ba315cae30c5630343b74ae38f062b8c39c4cb79712098a659c7a90865328e51681ac993f153c2a8889492e3177417347e98aae1fa232dc56b110106b632d81ac92df257c4b8820112dd32362a5833186620cbc00a4c8b87161d32638c7830e1206ac3944c679372269c23b898898bb10ec08084309853165c1d2843086670d141994abd85c22af22a0c5550a810c0e345830315e5301e215806b00ce0d7420e4b6b88aa057c26d48f1818a26d221bc8f1086d2a7e2a68a9e95db31745768b6a97d7008c60346c587ce0f8c3624025804a09925d1c323066202b2451c8a3071a235a5a3c3e908120f3259bc23d11bd184e1c5871084db09b4309826a964f16641f9853105d2022c3ea4ab7897617362368b091735037e06f83e10b9923861f182371916255a3eac2e9156e0b8a09fc13f0faa139c47049b1893a10fc5f545ef89d217ba28fc30d0a3d118627c8460932f0e2c4cd489b89622e2239fc89b09ca215a28cc6eb07161b62024c2cd00910bbe1908b4680930bbc024451587c232321c4c23107121cfa289c513131e14544d845138a32144c4cb485590aa138442b47e98ab21fa257cc55711492b4e2768d1291e713bc4794a89896a2b4a52dc27d19451e9e2a48a888237116408d404788b2011a17bc3a90f4d09b617b826c880b0bc4202407d87d230a203dc07d00f528460db817c8f97158c3e54a0f87d62be2075c0eb199103ee07180fa8a8715442a147f9860a1fe23ecc1e70fb10c1e271830691e30fa465948df87da237a1c8c7c50721210e1f988428d030fb459b428f895231c20a1c107012e03a40a14287878e296a13ac287196e0a0c13d827512550a1e34088f1051e0a1c49848f1941e0a54494468191e2284231ec0a70142190231ac599193d108e1ef823707162c9a1dec39914d62a121cac395084618ec31e86430ce2319c5d142cf8d02291c31a82cf07793106620857299130f7c6444ca5816203225f9c59b037612ec2984b5987f22fca592c3ab1681146e275851a905f167441745b78b6e15b2511cb590add23de265813491e70f8c65245ef83d217ba2f1c3e50bc511e621f849d08f123c647b8a2290ff23ac47984f711e1209e1258b248f430e4c441450d89be13640d0850c8337066c298435786ae1e84413838510fd18460158610983b0c8c1ce8407183a10ca67fc36d012a1f720aac10302aa068c0f04cfd82ce04f267dc4b908cd041608181e103ca068c08281fc99f30d144764cf78baa15245cb410b8216107241ec84b107a0dfc4194cf5959e137a1afc35f0135108e1ef842299e30c5c2ab87b49207030406189028907053409e41a589060692598c24b08d91cfe2a88b308e5b1cb43a4873e99df002c00780ac99db003c009884f1616098a3a4c7490e5a08c43984ceb814a027c3204ce980561a1a396c72d0e91339e17683ed058e0b9a32cc4bb08cd0b3e16582cf0cb116be2d7826a99cb17bc29d845c98d302646344cdb881a10ca66cc5b314820782312cb4f0c49335604b80d881f7025c07d80d89993022402fc02700bd330e200876899830fac3af4bcd89be06041818bcc8ed71dac24c84a10e61)) (q (ReplayFast.packedGroup 6 0x125c56d469f958e1cca349c6f70d3e1a4a399c11d051a125c26a86a30ed20f8459887328e83035c66347338d461a5634a80250fde214c3c046d5823a1352366c011001a02b2309c563073e06ee1908cfe824325443b4411d990e04840dd83f50c260dcc590811d06e60a3424b87da8c270484023877287a7184c3f541bb80f2048609083d3051a1b340dd849704920bb42d482a48d9b048435183e50ea106ee0dd8cb88243321c090469f83ce1ada090c121004a128e2b581dc8377125c1d48a5b154a0aa2090c6a30d2a06ec146849709460ea452d81210fb5128e0dd8cc506fa065c2518559090e2e120ddc1bb0d2b07ac38544ab80da05a432441bb918a065c251828d092e1a5456685590376125c2558b848d2b065c2518559004a125c5c283730cb6158c67f8cef148519260fb81e089570dcc3ed44a3804a1c7224fc5810de10e2634a83e5093d0a3625587330e7612ac16c828d0ad6208a16cc0250ad6125c5b981dc851b0a3462d82d8851b128c2558b81051a192436686d4851b2e041c484a3095615343a587070d3e1d041468775143e08c42c084f31806291c5b882ad0eb20c5c56e875287132e0425184ab0e961d8438387410eea287c279838897030b6425584970bad0b6625184ab05b2287e383871983d61a7a16cc2d90ab212ac50f42d9894612ac38c428d85260a3425187750b020b62429c54d14fe214c3374a1f89461d843ba87070d3e16045cc4719804a1c62411c309051d1b2636483e71045284e5098a1f17de24a2581c1eb0f1d12ae39d8b0309561e121c4c58107112d7629e83368def07ac0f486f6918b23143854b4787ca0f743754b03990e3502525c641091905465b7815090ab20b4056473f90aa13ac39f488d86620f223b2c3ff174d1a5639e83e70d2d127e1f1869487031d9424f83808ecb322c3b2436b889222320cbc5810f010096012836b0f4905460a8819702f91e963bd849f0f091cce399856b0ca11cce25584a30eed009658580248217111412d810a86d7009424b8a4b0b321e945a1823b156e2ffc399836b0ff6119c578809717762acc5a38b5c86d716641d1832d160602d41b5840d15652d763a88b558ae21d7a593c09703c5214e2c08b268c9319242518852964f18046258ce294ef11b40158a769617125c5c442d98a9a128c383869f05b21d02581c44710c5292e24b80250f4a292c56dcb5508962a746a34ac38d4607a43954a4b8e6600943d28ac71586219424b846d0456292c3fd8a7f0ab719bc311855a949700943d2849708da094c43e8ac314962b1c4328c4307fe1a8c3a88769160a2a12525c49708da292c5cd4ac7872633ca561c49716612abe2b38b028f4b1ccc3d24a81892e27962368245161522362258d468f831a0420e476189461d823d2ca810e751cce64380248d5f079c0f486ae8b97010c2e580e08d9b0f8c36645d78b3208ec5578b268b830e6453f86790bfe19dc31f866f0b9204641f081e9150a109c556820505e6021407c81890bae170402180e08b8b13bc5ae4025804a135626a87728a030c841b844d589361dea243c3990ed110461c0849b11190a3e1478733051e1cc2012c1d70049032e03387c0805b13e42944025804a350469c802d092e02ac05186410aca0944647841514b62b1c27f823a805b34e42b280250156028c3208d41081e02a45c584971762152c1a082ab005a22ac40a8a7f0cee1b042e280ca881f159405580a30c820d142a542e988a2352a128c3230a9507e615285dd05d9066e12880230555042e1938b4c804b35042b28d390ad6125c0cd8025021613fc69d860d0916113c69283b10822072c03781e31a923352085c025033635042b5849702160ec420e80670fb5042e012819b0aca125c085848b14f6305c690841a8217042c0e584971a72042c243852d004a11340a081e1157e29c2085c025033607e456d8565021607520fcc4971a7215945c08d410f96123c3ff85010ff2103c228807303f2190406b8cc705d22afc0c142e98bba014c5e282a483f3125c4f240b799021902012c19b1a82159469c856b092e02dc1d8802509fe34ec692848a804b066c2b580b7076234e46a08025092e34940a6856505520a843308bea804b34e40cd856b016e07e46a083b1004a125c3ff4025892e15945c08549089e0aa41508c810bba00943208035011e14c42c882e90f4a035c26a41f99a7202dc0cd856b076235042b28497091a15242968b811a6a07ec0fc8d4315862afc155880d19aa035c01586409a4b121c1548c1399022ee6533852c9513064c0c589ec891307e424445e381aa07ec0f1448983f601ca05bcd411a72159424b80b715122ee469d40b7988605d405b814d002a304c243848914f6125c0e58d4903c602740338a950bc5304e2b2849719062ee60e88d24816f310c24b848f0ffe14042a48641016e01cc4f2c0330bc700ac152419b9a7235042f1819b08522c622f1cd391a8235344f28c1306e6166427f850117722ffc2f14c13892e2f920cdc49703360aa4150802504422d3a5f2cc130fb5279669c84970475178e3ab85e317ca19bc3a887470c4627926a6c49707460aa41508c81033600945628d2e9a97113c6a34d49814a2baa6a3c0ab0c5135161f68bf5079201341984d419a821cea6a1c1fb157e01e26a0c4a90ee5223e0f4888e9a4b) (q (ReplayFast.packedGroup 6 0x13040768397014602ac57e846b069a076c5838470872f02ac05180ed03b6345c26381b103b60e5c39d44c183b603b42cd8471157228ac4ea447188e2218458f8a2b098111c619080a30156192c238471189962752242c1db090a0edc05580a301da0c8455c864b01fa27522dac99f125e03044ba4485842e12140ed8861163e2ac407685b5145a11aa2dac72d12e624b4060899c890b02ac05180ed0642076c32580fd103d0e5e45d839b072e1d9a07ec4c70b260d3435e40ed975a076c07e871103b603b440f412f81520972076c9370e26132c09780ec890324844fd827f13e504be07e853907f618cc56a8b77048a04bc43b417384fe279a022c93b026227a200dc01b02e616d40224145928e240c4a5412f9a1e01e2076c73b01fa1c4c26580a9126e0e4422c84c903fe03b4109846f014a2b5c242848112322474097814481db03f438984cb015224dc2c983ef14d214e442784c908c6029419980ed01d2294c23e84d900f2060c10481e28e27076c389483d87f20fec12e4713960e1c4c07e83f907f60c2412e4713926e076c07e871181520eca348c82f00f119264a6870881fb2eb407e4629876a207a0a7c9c7024a053a2f5c4ab16da20343248cd48bb713e46918aa88bb3085c2e8c0fb03c512ae66384ab19a903f607e873a83630d342c940fd83622c1c07e834d03b617441da82748ba303f40d8859b16950e1609e8c25092906c639d81b101fa1a441a58134836303f4314869106960d341a281db0996132422c8ae7070a11bc096800f001607fc48c8c0908fa2b54242891d028b1c442ec85db0ba217ac0a2801903611c465ea814b030e280a314c73b0e2603f4388862902691c4e38881db01fa0ed41a38ae68c53076c265825b84b6091c31447118d221cea37dc16d0e151a4650984928ad3040c0d28b6888e723dc39d4385870a20f2238c4c9103d0e1637d83848453151c11442e188e6246c238891e81fb2eb417080fd03b62bc41d9839117c2130645d873a81fb075c07e82e103b6130427c8569098e16b622389c511d9130607e8c0503b60ecc10481e3012e02b40158936842313e460240fd85c207fc0eb81db07660e442608af10c5624fc4e48019114e26cc1058211141628040c4813113d6040c4ec85ad039203f44bc45ad82921c3438d86910e221c4c11a85ac914f076c1d984c107220b84578862b127e075c5c888a68983076c17084cb09921304476802b138a2c7c0568481012e13640f182db0c6516c62d884da96432b3c26d49d589261cea170cbad164233bc1708bdd13a9271e5508b51042d27160158854923324644e3827f13892f860158abd8d9a098a4eac1db0e760ecc13a49d18056098a170c2e1110e2c1c0ed8027076630bc056809908fa2f3c55e893784ea1cea239c473126d247648e89d104fe27525d4c1eb0de10b865d682e116432c842b583b3103d0b865908ba90ad613241708cef14262f76663802b1039284e590856b14550b86222846b05c218cc56a8183005220740f142e1805602b404b8a6903c60b841048182824b01a403681248927284c24941b1927624840d88940946f0a645f048a984fe28da1c2c397070a22a23aec745055e1d72590c1db0f0d2bd61d18c9a911316645908c5d15e91b5e44483db0dad187e30f856e91171b641ed888a91730e1c3df48b1870e22b210fc3231162087c1e743798aae0de2410c7e707ca1ae2317c37d17fe20d229fc56f086b19bc338864310410de61bc8bdd18d50cf6321862308ba14fc19e418d87d22b6420380d7086a2b2c1b440078c5e2ba40c680068dcf22e41ed86e6979b055c5764a9d8b022a725e2c15d177707946538cd4974f28ac23648b1864622c45b2488f911e22825ccc4bb16612b8e11b8ae29717093c35e4b8587d22c623b6c76d09d21df25c0c24511bd1e3608a878c96e3111464747dd8ac61f724a7c1e9129d2d0e1588a5310812ce655f817c8dab155436a4b1d804e207244cc7bb181a226254ec4e7181d202e1b58b1c8d7b028c055886889532a74584846d04b618a224ec6bd022631bc40544238716108a147c28f09390e5625483948a8313842a045df8962177a585c4e916710cce11083329607153464f4add979a136a410c54f19c9133e27084ce8e930b243a44353801633b217dc2fb06a50c1e1f1830689a71f8c26988208d7b1af408c86e695b7045465246bb95b61aec0f5878a95b7079c0f486a69583151c5e9426580560992556c54b0cc20d1412f4a5b90a62e1a523cca51169290e194864a943f027459e49518a7a34ac07248c5988e0f541ed86ea8dc30f541f086e091030dcc21d8880911f1b6468a87ba90a708fc6a347bd869e1e961928d46823b04743d28b0b0f791a5e34b81eb0df905de0f3817690472b040f047bd823a34e23bacc930a951d861c987108eb315344478b8c8cab0e6432a475394a20da23a5c01314851b5653f8aad0cde06a42e48c9703051a7e0ae813c8d2b0fb417682e300b2014c159869485b30ca416c46958f3630ea2ebc115084d0b662b187bd18a507e61fb824903f107f60f08ca703f90a3606a81410799047616c811c8477050459e411d8fe20a3434f86d5092e2d0c08e85d70712166411d8ab3060a1a8c5f283730d291cce1c988968def0e4c44c469f8d3e0a3437b86d48d5f1abc58186bc8def) (ReplayFast.packedGroup 6 0x1a8c38e875103d60f942ac83930ada19bc311833f067208ac29e88ed0f02139c5c647678ad6077405180ab0ecd1e3e1c988f2831b0e8c0c6478b892e2bc408e476d8ada19bc31188f30d9e2e5442f476795fa006c127846a8ebb12ec23645b78aae16da1a3c3470ed91cbe5d884551a8d1c6e2ee82aa8e2f2714235470d8e1a119a38ac4bb15991c4e33082648a2b07a428a4711856a01ca387c17905cd1c3661984c88e070e644ad44cf89ee0abc26746e78516248a2ebc30d0732175a371cb8b099212a20d9c1b30a5d1b8627684e90e091b5e11b8a5c8d8b0fb458346bf8dc21b9a35ac0ab1a2d19760b08bba84d309a4425426f84de0c4a16dc3f105b6315a0a2c1450cb91ace354867a890333bc24046ab81d610ea354cb1b01ce324233dcc27004e3242325c9b5128203044bd40019356268c4c289910002244230dc0270159183e21e8afe8bd7009c176448b996a122a2ecc015057a33d216dc7a905b5146608c85188b5f147460c450d860a1432178c88b07ca0bc22d3c6d707ca0f5c37145398a720f941ed87ae8b4b156447945398d520f5c355412d825a351a28cc1130d5913fe27f84ed09e2204227fc79309d21e3a279c4f9089a320a260c4ef09e21e8a255cbcf1991122e43984f30fad12162cc83a907e20b6a0d2c4ef09e21e2a098c131034a1e52240ccc7086e335223fcacf04a111ce68082e2834b04c40d2447197e216941458d0688df09245c1443780da05a4653442f846e318c4ab442d917e15c444b44298ade19bc2148a9e8213294459e810903c510a65a284e90fc10e0653f83810add0e5e47d8600828705040a18b3c872b0f8c656432786e6011a178c3d70dc90b761a58be0841f1e941078d4685b73174091843a825f02ac097426f978e005212cc4e909e21aca122c23d0fed08a606983ef065e0af41e7421580e231b2108c32b18fd082e2278229091507de4148839119907d64508c39113d06960f486b482e705cc27784f10f3d052e611817c828b05140a5889482e71ecc2798850829708c411a8870828b08cc11a8858826307ac0f386be825f0c9c52d412d84861b1452f40fd94a219ec0f140ef8f6207ac28c40ed954e22fa03dc4f711b9019606781f703c5012e46b88cb080222da00dcbad0035011651788a9128500be2b186410929006e07e81f1025e03f407681d703b6012c1fd8b07149e08545d3824504aa21841db822b0426083422c835103fe027c43b89e5150204b426487dd062a006c16e84c908de1164032807b005e040c0d280ef0e7624640988173008903be4f6899113ee27ec50189f301e62a242d3402f88de03bc017872f17ce1ce2017c919123a00bc0c3861b029503be4df89f713e6120400c85ae80cb24844928911126624e449d818905e20874032826e80370fec06d80ef14a224144b1801b0289063e55c8134825f076c0978ab903b603f402583fb160e11ca097c1db01fa012c1fd8b0701520edc26581f481fb012c29c80ed03b6012c07e8309025e027c05480a51572097c4308d2f09922bc409a85070e6a194451c412f83b6012c07e8309013e02945158cbc81fb012c097804b126e076c0548539076d012e02581db03ae03b407e825904221ee41058a6f03e20edc0c7420b841608440ed80ed15720e745f042598422082c10bc34b163d084607e89d4831f063c233420b81fa207a0fac1010e7503f60fa804b0412084c0ed81d701da03f4677821103e22b541db8259036e148c105818f05b62d8c0f0421181da076c025821303ea03f458f8a2b009603b40ed821303ea03f410883b703ae321c2c983e906e6125c10b42998eba1dfa10bc7870fde15b433787510ebe188c4cd421183ea03b40ed804b042603f458f81d70417063c23540fd96e203f20fac04b03b6131c07681d703ea2a8423f8c8f19dd07d602581db099606dc5838523098e03b42b181d703ea0d241db83e9092a11342a485ea83eb158c5e9856319fd040645d829917c628da07bcbcb0a19012e07b81f1020203dc02580ed073a2c7c4ea404b809604040eb80ed03ea2b440a741f581da03dc02581010b3a085c558814f945a119a080c04b01ee0404076839d0b3a2c7c23585490a8a164c214842f042e2ac41b8410181ee03b40eb804b02022d240ed84c9088a2c7c2354101831e11ac62d8b1e809703dc0f880ed01ee053c1ce825d03b61c4407b8bff020209744ea810119de03dc0ed80ed098e158c2ce81d70096082c56885d9065210b2025c59d042e07d40fb8211072a30bc27f804a872b16742558cc702d2101c04b8436829f040412e893680972b9c1f481f503ee12ac0398183185e012c634847c82032d2407bc1db01da03dc0a7880b076e33bc12c859b020109665d3824504b2005404a8a2d14ae20aa080ca7d03b6202c1db81d701da063c235824504b20054297809506d2305c3078101042d063e2a4854519fd053e0ed818f0b36053c55c8472868f138c270876e831f053c0158abd14be03da0a7c1db029e0edc49b414f81ee076c6628710824b0d1c2c940f783b603b407b83b7157202ac35e80a313aa345c26340f78982121407581d715a2049410581db03fe0e5c4308cef163e053c07b818311da05a44a686fd0f3a1c0a07bc72d10762864503897313de273c0c780f703922a2c386870f0e2a1c6c1ca8716872f))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec016833d031a02a41c7842398a21d421c7c02d01760cf40c681d701521fb44398733112e15641f18cf1085a0b94456433d892e108c69c418d8b3a006c016818d07e20ea4355838e836b1fbc30987e8831b00b424581b50b3a006c0eb80bb071219ec437818d0ea106de0f08209036d06360c685350a6e156421787e4831b15bc3378623067a31ac11b885f031a15c443341b58cf606d2109c01b0426082454981e102ba164c42983490545134600d81d7017615ac309839f09861df459d822b0e36060a0dbc17b163a07920dac887036e006c0da8423096a12ac02f4423836e2b321e8ca11110e2c1c02f8343185e2dcc035847d0b650e3e00d80ab025e004c5e2815d187608240bd41b587ea047c5ba8c3d036a1a0c617402d83ae0e3c1e88497023a00b469b848a805b166c01643d1871e0f44211801b0152184c3f488ab0ada19bc25887690eae13443f28adb0d9d134665c86a30b9207ac021811501c112c63e687890d6e2b6c3df442387a2122c3a8876908461d1a245c0bb0ee5112621188f30ab21faa1e8cb4901761d443b987470e3a0e4c2d243c38e0a126c383438f871e02ec1e1848b015232e43b4870b0e8e1a8c1cc811503d6172a1e1cb49071f02ec26a87ef01761dcc3a8878f0e8d0e0605883170b6d0de645f88e110cd0cfe1c981728677070c5e9433994a62232178c3871065032631180c880ff344c66d4049832601fc079804884b7023c0c1422582c22b72106cc270052324207ec533183d03265ae8600817701f405483bf00fa26ec46180bb03ae11ac00d856b11361fbc2d6829b105e02a41c0866f0c46092c115875110ca0cfa05dc56b067201f425180a5118611ac2d6809f137602a405d84b10aca189456b82250fc502ee23584c909ce1a7c5cd407d80fa321c19c80c90176202c5cc8bff10261b0435187510e561dec5618b470da902ee03e8c870672032425184e70ad619ec05d837301fa2adc32c84bb012a15140ea81fb041a01ac3ed420d99b22afc29640fd86e603f464384e7163e0e44430846b0ace28b45c281cd015d02ee19c807d019208343ae867b0f1602ea106c339005601f406484a301fa2c7c40e81e303f602b404a838f0a9212ec138822b190e139c0b5878b08b2083409386c11366260c4c489af151a00c448a420d89761c542cc81a90372296459187fb0ada19bc33c86230bfe0cea07ec0ab0d7a096c0ae814a8193006c4438bf31732017a05dc7930e8e13943c0407d85e21af43a8839306720bc435e88ed08d6111403e81d70ea2112407e87ef0a8a15243c5856d0cde188c4cd80bb1a4e0f0c53e8b4706f2083406443c3867201f417888ed08d6111435e81d70ea21fbc3c5856d0cde188c4cd80bb1a4e19dc31f844901fa15142a4838918d60324104818302fa017c0ab81df00d60b041e883ff0786134457686f3150a2352268c6ef077a23421e1c4d10de103260f181e11876055c013818315aa0f0c1b888af11662bb445a40af98b2078a03ec2f10d7a1d441c9833905e21af4476846b088a1d44057856b03ba15243c585730cde188c4cd807d0b3e29f405dcbbb1182231c5e688c880fb0fcc095802700a621a4593848900fa230446385af119102be17886bd0ea20e4c19c82f10f1615ac35e846b088a0e243a88379089607740a885450a922c1405d86c10ab6075405780c88ab71b040f781cd0eae0dc41ff84250dd6253c40740bb86720bc435e88ed08d611143a8878b0ad615cc337862313360e241bc844b03ba05442368a2b0a8a156c40e8097004e060c0c081950382077c03381d519aa2bd405d455b83ca055c3ab8af51182231c57688c889a30ef446942f186721e2c11582f10036075c5c5889b04a6092c0a581570cf60e242f287ef0ab615b2178c56b04560ce43c5802b094615a4056881d071e02640f28b1b02ae134412582f106e62abc1c842f18ae619bc3118751067e2f9c1f28b4705e20c5c56c86dc89a3111421e83890bca15cc33786230ca60cfc0fa873f09a2227a2b4c6e304b60d14665438f8056207453989c486770e2419f86d9177e200219cc339118611ac19c88c301520cec1c783730ad2159433088770f8a12c4699438f8676226c2b58339067608ac054878b003607741c78cd6867715ac19c88c30b5a02a41df833a8bcb0e4c37b889f0a8222822b4c339013e230c251801b173615a434845ad8cb20c2219dc22b0672027c461856b0f161c342d681d709ce15cc33786230bca1d6419f899b06760f8c18a8317175e2bec5ef885c8eb30ce43c585730cea16ac054889f1002226445045e595e233f441b45ad8672230c04f84a300362e6c2f2856995e215a467e438f862a221219cc339071e11143b3846b19de1e745ee44e796de30da1c7c7670672075c1c785ad19de2f743ae81970d261d4439586a319a6139a2d6c38f11da094c3b385ad0671139e1c98758871f0ce40eb87670f16139c4768693071d139e3b3879519de2f721c7c1970ea21c2c351873b0f021dec27383e5071e33423cac22b06721d9c3c584470f291e7601585ad8b5a207453947958ea21a8c39d877b07ca0e3c5d9866f0c462ff44ee875f14f61d5a3b3c0ab01462bf4235880b06721d9c67081d70f16093c3c9c1970e561a8c39d874707362cfa3b3c8ed088e33e457d8d0f04b50ce63b3878b0e16) (ReplayFast.packedGroup 6 0x774015887d005615dc2bc8a4f15ad03ae018801b03ba03ac2bd81438696085c52483ae81d7006c0a1844700620774578857701d6095455640d9886e036466340eb805603aa0a1c01b0a0e00c401d81dd0286165c2bc8575024e04d423386610e6a112c6a383570d8226d20a1c02b003607740d88b3301d715dc2318854806300c4461846a8063006c0ee80310afa11b2018c01b03ba00c42bc846c806303ac4768bad08b2006c0ee84690972141c13a8735028605ac35e8caf06ae054c51a8941139600c44ed414388d212e424b88ed003611e2075c01b03ba165c23484b911da2eb416d827505d6164c5248c5502862eec219815b01d60dbc0c142eb8036077424b801b09020fa45d2810f05d50b6e32b82da88f31b04175c7350e6e1c7c17586f886670d0419982a288c31c140d5876e883f144c4d789b90a2e265208ac15d022910465b78a4503c1100634c84010d350f461f983a918420f4462e8411083d112622385b088772ef42618c71037e10b2217c0a30d6910b6283887f14090d6e1ad82a288531a2429444238a9e1712162cbc70589104603582b50fa90ff62a783e30dad0f4e12e849286ef0c5c1bb8b8e87872db40a5438987ee0b8a134c26911d50e06390899b0e450866301821882570164126812a8637298462442d9813e2d0a0dac06d00de143a0c2c56b005a077202bc3fb00ae30c208fc50d09b1019615c801480a30c6c2a48184805b006c22c802d023a01440da84d480a334dc016c02d01de0e2407783fb003615ac028859d023e02a442186df11020ffc3a8871d07021d5a028c0ef0152014407783d30ab20ff43a84051878603bc38584f100ca1d4420883fb089a0b640c280510da60bb41158c40882303bc3f783fd87f618cc5ef8b54878701e4077439d856a32aa1c4c3fb15aa2dda16cc50305b10c6e15d87c285b3136c26c85ed0e2106161fd82bb13be0614069828d1a1908e66878aea81df03bc251423382c207f2117c67f14d903be22c80ef1a7203bc08e804303e2006c24d849708b2166c3628b7308c2297c36882130fde10441e182391a31041e0b38bba81df010c00d80ef0a6e15643f4868d10421f9c0f883d30c2903be02180ef0ade19bc329810716c208ac11783f704662eec0ab851d15d108ce1158388845f041c5b0856f0cde08ac02180ef0c460e741c4822f0ebe265c3a8422f912615c445e417f855a3272083c78101de010c08382d90cb9041e61784fb02c205fc57740ef873a08cc083801b0086153c2b7866f0d4603bc34684b1153a1da2077c56f0cde194c5b084e30882293400f86a30b0213342b5842f0b1a1a5c07781eb045e1ed43e68481062a0c6c1f680070eca0ef2119c5590e39041e1ce801b00860ff421184290466010c0838bbb02ce04b2214c429020e1e02214c8c5042610a2211c3fd198a010a1fec4230466010c2b5839d0ade19bc31184230b1a1a5c2c580ef188208ac53683fd03d61a8a211c39d008615bc3378643084610b4217853b0b0e1174115895114da084a217ca9f168e1b6468e8892885b16142c48428884715bc3378623073a15ac02186c50da21d441fe821316890ff63d8899b0f8d0f461f9824918420ea45c3843b06022a3c173439d83e2010a1c7c05903050e2600d8b370d290de615d868b15de1524589433d82c22bbc181817f82fe1e6a083c2bb06461a341248a0f172e041c3e042d982c22bbc342883e85a305845af850503f908e638c83c283d3203c0f486ea84672ea43ef421b8db207a440042138b061d7a0dac4b50bb5010e05d8773008600b456140fd8156028c190856718c10386177860f1761018e2a685f70bf203f430040438e8e06d465c802d043608e40da84ef004a15340ff86c10456010c0518063042630d45dd8a9f0b1e256c0ab85550b9e22ac07086b505a220c44744213804a195c1b9819712b5018e37586f10b021c0a021c4ef036a00b436081270cf61a8c03188f500861c2a0dac21b0472084c16c83e707b21b9419181b5045608cc5c386c885b313bc01281ff045608cc17782d9186a31ec54f81570aae2be462f88b28427084c11c821b09de00940ff822b04660b645dd8167025e1cea17fc815153d0b661918b870e7508e610d8025071213bc0ff82370ea106d601281b50de22d842ab86dc843f11345a6421b805a128a109c3e70d4507fe2a6853f0a6a14cc5bc41ed84f211e20dbc45519f906d61ce8c9a831b0fac10f41598b0e342a08ac4510905044625a84f281bf07a406f40ff87ca34aa040c19901fd00b601680bb0102125c26a811d1a7213e42954081810202a40c681d701761dcc3a8839308921d1a040c747031a0cf40eb801b02b206d42b786770c7e020435c87eb1a5a1fca040c18d090e063419e815903ae006c0da80bb0ade19dc31f81b7005a19ec43786750b5619bc3218cb902d607fc3b482130a36147c5ad8c8905fe044408a86f1183607b404085b88427084c33d86f309a2045452341b7997221cc37688e50bae233a0acc18d067a32e40eb802d02d602ec24581b70cf6055c43784230fca21ac43d885b07261b3c43c85590c3a0ef4695876d0ae23104220854102b219bc1ff821b06360de411c88750ca6001c15682d8867b00b419e867b07a10cf6016818d110e19ec583802700be30bc1fe8b73179e2e8c23e418d8e8e)) (q (ReplayFast.packedGroup 6 0x14842938497024208ac2cd8595033a10742f981e118560ca406b8167026e2db4521835d06ca159c251813111d604fc12588610c960ddc000413f9a122c0c09f8c0b11cd08660868a7d0b3201441f681f70faa01ac5fa802901120a3402e859b0b2a0ee4164864f0432067420e835114f6118c1318271053609b436082e91351086653e859b021a166402883ed03ee1f5432785211a8a0f341e481df0c1a139c5ec41f794fa1664086859b005603540fb405d8056017453e810d0b3207de02883ed190a33bc19c405d80ba29f408685990b3607dc0ceca7d0b320fb4086859b01aa0a3402887d500d617cc06b80cb065201a4290859500262e0411e8223098e06743128cb083ef0fb406a828d00a21f5403585f301ae00540288cee81ab0aec15982b7050e08643fe405d8056043453e85950b36166406a805d0652086457280d7024208ac0288a4306be004c54c823d044619840d68b03051e0d74514890103ee1e6434980ef09e2302c475435f821a29f42cd859901aa0174194821915ca035c00a833d02ce013219ec3ed14fa1664086859b01aa0174194821915ca035c5218bc300a233643ea829599320cf210cc32908260aec15b8287101a159c59e405d80a2032c015805d17ea0aec15982b7050e1ff207bc3ed05760134608828d02ce351434440d594fa0fb46428599021a014410c409b81360d7c570404d87da0aec67b898109be137407b80d50a921a241e4804d067906762b18561098d043653e819d021a0fb41468b39021a2fd402c81a300b6014c34082950a4e2a5440e81f90696207a1bbc81b11ae045c37a429582fa067608683ed0b322fd402c81a301ae0674146859b00a60de4133815d02b605e4612801500e614b45c088df166e10e424b82430242131c69884a30e721dc43bf875506ee1d3a0d1cae5173a0cc2086c2b3033a068c55f810d1951068e0d182b7030605f402c82948347067415b82b3078e003c0048c2b028207945a98abf0c0d06760ce89c1071d06761f68c85079a0f242a4832f17ea016461d801503be0f440d1819c87a30fb41e683c9065e2fd402c847a871f0acc15b83d101aa2afc1c7847b9876077c0be43d187da0adc64281e507962d940ae85470a92005402c89c505d901c61d48b4107a101be037806b00e229640e042cd8726266a14ec2ed00ba31cc1c442539a7215ca120c5550c3e11ea0a7c461017302ec3c340958bba11b431b808f030609045788b3100d60b0414e8095017611840e185df04a631c40eb80b9029d094e43f895913fa27e41668744812b1d7432c8253053a28b404a8afc88f3003c651447793ae11d451344698ef6288c3c04461874e15842e6809516fd10161828a40843300ac056401d880a0074169821888b7230c67d444b813e02945a181a70fc501460288078886f034c5ce8c8c886332bc58484bd109d0afe2af857e852b057400a4225857e0892100ca7902f9069e0ae8167023503de06b85d880ff08cc57781a70d8500de21980370e7604d40fe84330b2e10c4100873b0a0e076401b801b07d20fcc1fa84c504ea118c07b807f006108060ec803118ca0da41968aca83fb080439d8295086e07f42cc8531097e1e1a21bc52305510a565528432840309c42cc843107ea315c31a8433006e09c458f827483fb166421883f50c6a010a091c1b50956048a0d1c1a3039608240fe410f821e08044b780c1124d0a0e14a8283121e09ec488428384fe0a0c4d542959342243414a89a284df0054330826e867b2fd452a8a6081b3004400987f101b10b4657e8ab515d50896223837902c22bcc34581e10cfa2c6c19e8ca705a2027410f420d888e0afc0b088ed044a1754106440183b200c21bfc56502162b5a1abc4610e490ba656388a285bb006c0ee4285830e2fa20a1c36d06d20ca4530412588ee17d2076c0ed1159031606180c5122903ae14282770522243205fc37f18ed02f605e80bf0012019c01a406d80da03aa081c10312d225ac4a2860512cd040e061898f1292262c302898c81d7019c0e040318036077401880eb020615f45d680a50152157c675854b0e9632dc4ea410381d6006c0ee80310abe040c67581050921040e07580a9024903ae00d81dd0062040c2be857b02860b74075428593320a1448542db883e1e120a1c14317d9040e00d81dd0062157c16d835705d20944248810317750d5e018801b03ba157c2bf8b890b2e2eb4674810106ae049c5d68b9113861cc4360845a85b7006c0ee8031024a157c05180ab0c82152c12887a50966006c5dd8a1f0206059c5868ac0824b006c0ee81250061054e0388aba824b12bc2af873b19d20dba018cbad00360774018857d05b61cec0a98595024a124a1e9c4010dd500c600d82db0e7607740a98031015609d462682610cc215dc09a42db8062054c16d801b03ba0b5c12e8bad0e7609d42be83d285b7006c0ee873b00622f845d682db0e7600c45f0836f975a09d216dc57d0925054e16d803106de054a1d7c57b0b250dbe41e801b03ba02a44128ce885b700c439d82db02a50bae2cb8a4885b700ec262821785ba04d20a9c03102a508064b782010182248a0a9c4c501d72eb44ea40318036077407584b90b2a00c4284826707f20ebc59940318036077407585950062050c00d81dd01d612e42ca8b3281d703ac05480310036) (q (ReplayFast.packedGroup 6 0x73c0e58641148618942f18d31092e132c21b83b307220cec05d866918e2213c03089ef12aa1c243a287830e520b4c3ec4049808200645ef80a5013e006c01e81dd039e072c32084908033001400c80270306006402080ab05ba00f42b28027001601140028cc7112201243d3832909960ecc1c88d3503be02ec3244049808a006416e8891001600f4013800519ae132c31586fb02d206842474019808a01045d1801900ba006c026803c803301045d182dd007a332c5a782dd038a01045d18045175a00146a38c3b0396006466b84cb0c5627440c182dd039a20745d68a97009201d4021874480eb068c02982b3091101263a485b4808b0014600878701761cec16e8bad0082132c02284e7036e1c2c3c3839b04a619bc32180490ede1ddc66789b1046a1d0c096874c8093006c3c3839b04a619d42d5862b09961c2c5d680050e5628fc0d5892304fe27d2022c565089a094453d8ce900e9010602080b90995010616e803d175a01045a78ccb19ae351c4e889d480830b7401e85650a920114315804119ba1e92022c0990a922fb44f28aac8083006c39d809900820b7401e8565175a00146748049008a0454036872d058a285c03a829902ea21dc021407587660402036cb770c36060a022c04518e10126491806d13e1010616e803d0aca2eb4002801b089a2bc4600854b0c5601040248ce9008a248c4f8873b00db09e44fa4045808a0e6c1ab821304a619bc311838100da06ac4de875b07ae1d32036c70113361bf2024c0a9020e1e92022c84916221c7a020caf10c5600f40028c01003631c416e8bad00361ca402081d10396078c08780fb1329010622687fe807b1e1c0028bad05ba07142738019180200f431584c900361dec2aa856f0cea16ac3b987850e561cec38584e9147606ac3738a3e80331dec00d8005099200f43158041068e141c30c89cd0e7615542b786750c9a28144a189e1030e00640a481ed14750106283843b10fe10b40b589cd12862784142860b16cd00f6264845901762bc447587390f0621fc28384a1140a27344a189e1030e2022002c01b037e01b40a982dd0262022c0c082dd003606fc0ae807503c6025c00284cb14561324085802b06fe0b440564005803606fc03a81e3012e03040a9806d05ba04c403481610a160574045809102d600f407a8137000a09740208877002a0b040218017028a286c504899f12ba24bc5108049142d010600d81bf00ea078c04b80f502a60b740368131011605740b08137000a097406080690a1600f400686cd17be0b0c249804104161042020c0410e6a1594525404184ba1cb45104005803606fc0a9806d0262022c0ae8161012e03d409b80c100d2142c048803d01521e946a38cd500862d3c00288eb10fe2dbc2cf8c67008a010209bc13707ee2edc1074137826e00345a186cc826f274467340f58952279453b40c1892e18ac54084a914ed01d600d815300da0b740988069037e0584285815d0116024403a803d039e072c0e681df026e03043158025171223ac43f865105c20a5c23b40c1803606fc0b58153007a03d409f80c1091a113c6758d4717c2339c02181450b69030601e81a9018221fc23487848183250c060897c827f02ec5c4887f008a1ce209bc4cb1456118c264833b0a9503d648a8983137225fc4d7898912be0bd407a8b67032216ea098c4891045048e2578b88821b269c4cf8279122903de164804281bb02a4021402d83ae00b206ac4bd08c1020625782be807f2e1405d803f09721e1a020c6c702262d243fa403f808200fc5ff808114ee0fc461e4041817600fc25d80cd075a1e1a01fc0b9097200fc020859901aa321c0da8c9481ab1ea452c403f807e02e2066c59903fa14a2040c081097216645998b0f01970eb42004081819602045c285d081971c5400d85990a5e321c38a80410612048a020c59914920102044c4b90171010628484470b32164c1f8846b0cb22c7a01fc4b9161d00a612a8249098d000600083ed0bd6043453e859900a2000418982bb00ba0adc00a8cef0002043453e859900a20fb42cd85950a220c8c5438a6d06e60174405803f015618941c482ad05660adc06a8cd91a8e0f2c066802905da0104555852d092e131c138808902ae2db42a980cb0efe1d8c35085c10e4d032e3c385730cde17243298ae90d5e127406e869c81130dcc0f081ef0f0e1cac3608693154500fe53e85950b360772000c10d14fa166c2ca8001064609541218257049208bc02e803f009b18940ee403f94fa1664000824306460954124822f0b361654263804d141e0acc66c852d007e0774314861117410136000824904aa29f42ca84c70b32090c0868323045e166c06a80888053058c65d4001805600a4000810d14fa166402883ed0b2a04c415d804d01ee059c1988b13172e1f545fa8c2b01ae032c2d4823d044609bc53d8c07026a1ce407787308263000419e4089821a29f42cc805107da1f541e48bcf052901760078740805300040868a9104960d4c3a089e48003086453e81f7021a166402883ed0faa148424b805d024208ac2cd8595000203dc6a283c9062a151c2a4832903c204dc24a8029104e0224098813f11d5022669a84a2805304841ba82690ff615bc3378623066e1d42000c219021a29f42cc805107da07dc3ea806b17ea00a404485a9051a) (ReplayFast.packedGroup 6 0x2f3c3ed40178dee155405c866f0a9a03ec04a8733087e17c41a883730cda00940e282711826019c4be8a2f14620904049826b043a051c09980b30c1203c42d18c67002e1062033c39303e9002e01080fb012a0dcc0608baf016e10f400582a10456088c22b813b14ce1774012816d02f600d405c866f0c8600940eb8bcf177220d422e83570f9e1f4c51187d08017002c0068456804303ec1b9856b053e030401080bb00d2130c033868d16b2010a034c0230c81019e2b584b505d22a5404784aa804303ec1b98baf0182159c2ee816101322a54034806b0066023404781ad02ca019c1b481430ad602ec02180211a7a130a0b2c0fb06e60d8c2198043030601e20b0c0fb175e0ca42b38c4f00d62a520afc0bb02a5056601d820282a706143b94151897a11920a7c4a10e75013e0278c90806300440184073891207840f18165019e01ca0a6c30b0e75052643181ad02be060c16f8cf481ef03dc35d400f88aa003c0b387790baa31e202fc1e5194e05f40c081b901ce05c4000805e824b0bf409240d191c613dc472407b91b201ec46d40558afe1584200403d888200f2027c04f00aa2bbc2448b1b06060344567413f81f6011a09cc189187d04d631389dc822b29ac212408983b6048c08a80890972325457881bc822b12e42ca8530811304d42ca8089022a04e4223844503b2116c236802b103a078c10a8ab2827302242334135811212a208bc1b90c0d045600d84bb16e5042e2c18a6481fb15e42bd893e81eb021417985be81b7091c44e40c7817219bc2a682130c0102e605c881501e902e605c801101521a3402140b9804a0efc2b9403f919e00bc3e6403b8f0a199c38540118e760016008800503b22eb401d850917fe031a01dca2b09250046008800506dd00460ec800500360ed41db80a90022049c5d6847106ee02ec0874005821600ec2b2803f03b207445ed84ad000900fe01d85650cc2274401f80a903b206c400d8a630d82045a01fc03b021607443ff82230c2203f201dc10b007e02e4262803b03a6198430881348173076405c403f803600fc06d84b9027100fe015803b0216076401f81150152074c34341158076076410b803f807e063a085c01b03b2042c08a84c7099204e605d803f06120ddc08bc01b024e00ec55c8282822b0454054856503b233a46438004822b00ac2b2840f17c202b4222882c821f0ddc086c10f005e1272085c0fd069603f41a981d90766159c1db802b18d20dc42158a49109903f601d813481b7076426340c780861e1a029caef02c205f43548c91041206640e080530cf5030e08a80c3018e2422057c4e11a09026e283809782c2042a01cc0d31652029404f815d066200a43e18bc9070500be01c802f0d4500e6054803880c70c8c1c14039830a075c0c2803903ce1caa01cc025024213c43a88769071605644ad402f81b603bc27881eb004a00bc03180db00861da40eb872b022e2fdc3c2839912b60004109402f87c21da2014cb9d00290046054801080430534017401180220e7c1908029069e2fec11f809701fa1a3401c8567064200845d8402980220e7c01c80fd0ace0c841f883eb069a2ec45e2842f08ae003418d8366802302ac2b38321015e004409c8d46802300a42b381d5176202bc008809b05de00e40ec80fd06420db428083490c66351c2288b6d03021014666810c815f2ec4014801101360bbc01c81d901fa159c22780710a020d2405781d50c661014054810d8d82049c14784c71372260c4cf8989021a174c4d340af9762113c00981508137159c190834b06d9025e1908bb10c4a18f40044029807207642b38321016a025c1a5802b0022198431282610052207a04bc0a9016a159c19081d10bce02bc0f181e107d6195c04d8b6d178e351a01cc36b1761008622b800b07850046010825b0071002605a856716fe159c19680b5027e0dc404b80110012003c1158373073e0a6c1d183a70242053c0eb8ac503c607ec62281cb02921e1c01285730ee62b0c21a4149812e078c0a48b9716363054530865f0dc22e7c2148784829329d41a3848f0002305a09fc0110292028c4e840c59386031409f4149816a159c5bf81d9157200fc002408b985a01e2017c56300160244045802f096a070a0a2c4bd166504fe48380c712bd0276194809c826f17740c140fb817622c40a281370f4222ac09f82f106e603ec0548bc4826f138c2c08137023a0bfc45c87a111560fc40f38ae7070e201209fc7a105e20dcc32b824f11620dcc32b813f031a025c115802b0646051408e8185167618943238675100505161c388b2827f1e841b98b4105e104de3d080a9070e04dc36e83db114904de178838706e604dc36e83e5110504de5a0804282631e14360841e825b0e841d58400822b245c4788960821f14643c686a48217111c1008448820f153c3394101897a26ea07dc3f110a61ef207ac0250add03ae3a383e701521a8a064c0eb02190076139801c8183002423c40bf8aae02fa04cc5c312e102462288d32811711441c240758aa20322038c32b06d9018624b83fc80bb1034614404d8b2a08cc27e81b280931224577404589ca2df2020c58118f900f63328b7b0596347a00cc2490d1a2e1c1d4807112a60c8c32f8a8f19650016002801b0082011400c80a9013e02945948bdf03de067c01e81dd0092)))) (q (q (ReplayFast.packedGroup 6 0xab44208bff001e224c33b863f11062cb436c402197fe005c00788930ebe02e43378631147a220a005c053000b00b40108185005e01040028121007e002c35683e701261e8a005c021030a00bc02080050242162405c867100161534023875f012601f201fc12107be0f541f0875f007e011e03180a1014e159c23f403f81261a9a002c185017219e42ff86770c7e009422c800b008e13bc2748051007e015c12c84ff19420e645428b01176a0bcc07c80050271015e0058021030a00bc023803f00ae1d7c27780010f55015e05c86790bfe19dc31f8025038a015a01fc459004200fa028c02108b200fc02380510ebe00840c280b90cf217fc33b863f004a0714017800b00af1e5c1cc8b01176a328408c80850312045407c84030b7901460108185004a002c0288bdf0982346c0d24047808200840c280b90cde0094017800b0a9a10d4300822b0b061d7c0238bdf0f9a346c3cb40478b061d7c5368042808300840c280b90cf217fc33b863f0cde00940e28459005e002c2a68047008201e408686b10f221f24102820707320ef4580818901f201dc07a4047804201e404881208043002c22c854d0042015c172875f00e60474251811b01720df433786710c8603840238b350e7901ce01083f5163234dc04785890042015c0c280b90ace19bc32180e1010601cc33080a5011a21da039ca83073a01ca041c02100ae0b941fa8b19011e06142c480b90cde190c070875f07ae0f642108082811f008402b82e50ebe160c005808f094a13a4083884703fe2a7c337822b0ab202e41778760811f061402b802107ea2c6422c80a905ca1d7c2c1800b0172028c33789bd0fc1015e01083f5027e2c640058185017219bc04c875f0b06015c0838b450fc1015e0058021011e0fd409f8b19030a116404c875f0146005c05c86790bfe10841eb83d90106091402b823903de0562041c79f0106215a051c4ff008e200204cc0d3045202563bc8876811f02a4010c0ef017219bc321802508b2023c2b3802105de0384330872f0c5d008604a875f0b0603bc05c866f0c46002c22c854d013200843008173067e266a04cc0950ebe160c07780b90cde188c005809907b62ffc0838b45059a1eda04cc2c9012a10845ff875f01de002c12c80c7008e14e404185a6812b023c60e804300022cac351800b01de009405c866f08b220d404a83e5100203bc05c86790bfe223a04ac54d0c0214cc29e849f01fe0392049c00f002d023e0478091802e003c021408f8086023c07780b90cde188c34786fd172a1bfa047cbff01de02e433780250842002c278808f168a031c0ff822b14da065a047c785059203bc0478083802e09c405c86790bfe19d42d58025100217a45698a3f17ee064c17a8083062203cc2d0408f8b0e002c07784f1017219bc5eb86a280fb042c59a87a2808f0ee41eb80c680171a4c251807d014a027c046801500162ac40e78047035a01c42298326808f128c00581cf013e01f405280b90cde188c2c6856b011e011c56787750121002e04f80a500fa128c0468015017219bc31180170ad6078c5ef80e901c61d7c005808f1336024640081e70f75023e0bb87ac801711642b58567035a0be43308453008e01e4005837307820a9a046c01708b2004c04681e10472069c53880470016099407d813b06b62fe45d7408d8026005c22c81cb036e011c08d800b06e6099400c407d802e003c05480f680d308c439d4067972a0dec2e3403987de034c5948bdf1a5227040ad803908122bdc40c848880cb0c641ee82ce809732ec68840338a9e17ba002c2710009009e1a289d080430f6c1eb86ca803309d4151873a802f00440af400f802e09240548b2517560c940074017802e009c3c38185015200643af824907ee1a343f4880b0caa1afc0108a7f0cde18c417182ad063a22b2013c01703e20772010c04b030a03b2007c0ab07ee351c0078bc50539006600b80191726054c3c3401983f20064054807d0f0d006600084c2802f005c23785dd04921a341fb801905460a941d483ab00b20b8c13880a31716130c01380010041009e032836116d5008620a84c30a220fdc17182ad056205ac16480270b260d845838527024e00841bb89a5136e26b44c982fd031606ba010c3f7082a2c1c09385930a4e0d840be815716de008424e8913134a26dc4c98125130d008605c866f0ca61fec3af849700422ba437480bf0db5009e261804b01da0f4c3fd8021817219bc32983f703ae164c288852702fa055c57487270b821d8a00cc01708de01642ee82490546028c1a08624802f0084124801914da005c5928323101602a40eb80ab014606fc093810f0c4a141c26182da8043000400cc019004211bc31c82c700d6009a010c02100320362010c0db064a00840ec824907ee0b8c11382a5169a130a013c0a90cbd00862ee846e803311bc2ee80190d1a0ccc5d540198032092423785dd0042009c152803301462c82019c21f04920fdc47683610985008623785dd0d1a0cca00cc24907ee0b8c15c81671a8d005e17b8018801703ec0058321004202541b9801706d207340e88d3f06e602e43378643004a15ac17487330dee10845f2850700ce28344e98a2f01f20bec59d8b0b11dd005e07d800b06420ca461a8549062a00841b983630602005c04887db006606b200bc373002e) (ReplayFast.packedGroup 6 0x71c3ab8a070a86193c0018319005a10ca003c005000200543c080270e8e00643b984ef0a9e12dc3bd80070ea200d4054801b15861e14008800c800f0004017871d096e1dec2ae802700321dcc3c0844100521d1c1f18237002e1d5c18b837b0162340c2fd81350c42125c3c2862d000e0d6200bc001096e00bc5878845002e125c0088ae2803f160c00f4019800200ac06a801880570004015875107e22cba01ac02701d500ae0008597005202043bd808900c61e140138747029a00ac3c08443099e007a015c001002a009c3a3806907c6165c01480810ef602240318785029a13ac395802b055a0b5430b8663147e025c385402b8002111c2cb808101122c5c08f8036805300041d280ca803f007c2c9402785d60002007c0010066003c200402384ce1e1200dc001002a0eac25984bf003a121444489e2803300042cb8031075a051200ac1db0001004630c877a8017330c3ab4005800210040008005002a006c0088b0f175a049c360800b005600042b08109006a00cc011881d04760dc2002c005000200540188b0f0ac22eb4008801b0212041416b8a4f0f0a15ec51681430c8a124402a89e50ed60312002c001008a006c00a801102122eb40188b0f008615840828047003215ec4dd802904221f2c195845306e2050459e8027007a0c140378bd10a5a01442da8785007e0012014c04900020294008801b00fe00540188b0f013e21dc014808b019e039c5ab81828093000400a8031161e006c008810500f206dc43b4047800200c42b080a910990116000801501522eb401880430ac2011c49a892f0cc224f402b80fd0089011e000804b0092016400a80a9175a00c40218561125624ec33080468097000400a80a9175a00c4021856112521984498804b1266011e2bd8045949e097a021c043009e011c0228930809f017449a40438086013c0298a2480bb017c49e4055803600440948ade806b0da41b6814100690056000857d0029008e2a4834110a9005600d80110212000401885790aee00cc038801500461314516805510ee293c218405580661c5a011c001006228b403e801b002204142bb8071002a008c01a814106d100d604e8b3c8047000443b813d036e058c0ae807907ea01742858c74802b00042bb803101120db400a8bad0031007600e80230552207a011c0010b2200742bf854707f2015401183f103b600cc2af81bf0062066c01a83c500ed01560008591003a015400e85910a62066c53382a9003b00040198083003a076405e401d81062a6c1a1800100f6020c1fb83f9010e0d340ed83f1024e12fc6608033066a008c0df8a9500d6105c042810313e627bc4fd895512da00744ff40858002076c01d4083869a0062011c34d0046020c00482aa81072eb440f4023806600c45438bc10046021c00c407d80fa0002011c001097e2a1c5e080230296076c0c181951466006203ec5770a95008e011802b003101ee0198030803b0d5400e4077824e04c202dc515162a037a019c001074215840dd802f83b20002012c027012a009401780328073016c052809f197e2d0a00bc01f005a005c1d187530071014650e8051142901ce044877280db030c3254063829e1e1202fc2730e75016613e873a80af09ec39d405384f21cea028c27f0e75013e145873a80970a4c39d404985021cea023c2890e75011613b873a80870a4439d4041861e1cea01fc4a70e7500f61dc841a80730f2c3af4033879e1d7a017c2bd0ebd00b6203875e804f034c3af4025865e1d7a010c3ef0ebd007e1f4875e802f0ca43af40158442009a009c44702a1003624c803c8017032439d400180021e1a003c3ff01990016068807a8003122c00080dd030a001400080b90cde001c01680430c460e4c4cd80390ebd001e000885b00160014003875f03e600e2003c00b001a02e433786530c62190c012800502d6004c44f844116760abc022801f045a055c00381e5063e337a009c00b001a02e43378643004a117c44f400d809e0012005c0010085002654981368003001400b8001001a004c00782d90d9900060008185004a02e43378643167608ac32980050012017c0ab880715d213d4156870f08e500262b58185004a02e4337864303ae001427185810a9a005c0078653167608ac00481210c02110426986230b3e29f43af800b132e07a2005c185004a02e4337864303ae194c271800508822cec11584d3002e003c10d400983ae0fcc5ff82e302fe012a000c1850012005c0078005017219bc3118671089633bc0eb800117fe002c3af8c350de20f6c00a4001801206140eb8017001e02e433786230ce20084000875f158e266c44f4021802e003c090856b0b3e29f461a86f1002b23bc01988168017003c095801501ae2b64378889f172a22ca004c0210012002c00b800f000a2ffc2b583b1022e2a541514021802e002c002818500420ad4017800f0ace01b40be84d7105900be0dc80488043001400b81850016002453682e305ce0164010817900bd00862c881110ace2ffc0a4852f0a921154567886d016a1fe41b84009802e002c0028185004208f4126800f00120fec02d859310ee14945b54009801202b2010c01700162ffc007865b00021d7c00b822b001e061405c866f0c462ff401081d71001008600b800b000a061411580b90cde188c3af8bfd0042)) (q (ReplayFast.packedGroup 4 0x2c04115878100260102007c001002a1cac00187690232001c3b980890f0a00243858bf70bee13b40f381bf00761a8c09383e111f20e5a004c015000e1dcc001800d024e00540008123011200bc10685930212026c008857b001201b2006c00102020012003c0070e8e003401c80150002001c3a380030ed2003c3a8838d0e5604643518127002e008c2a784e900b5005e00083af11f9003600080150006001c3a3800f0242153c395876902321c2c0f382670f0a00ec0df8bf70bee02bc4de87810b0623ec0128126800f00540008007032e1cac001876907be153c08c84ef04ce1e14186800d01521d441c68237084e102c31d400d802a1cac001876900b61a8a003c2c90d66000400a872b00061da408c870b03ce164c2ca8785007606fc1868bf70bee23fc21140038002165c00f8015004e1d1c00c877309de153c3958007001a000c3a88033006a00c409780a90d46044c33581ef1a1d000e000800d004e00643b98747066a000c002837b096e1d5c3bd8061161d003600080150b2e17845614003802a000400180190ee6009c014802f0ea21d1c00284b70ef610fc38e815502121c4c2b08757016217ec4bb847512c9000e0008015005e1c74013802900321d443b98747046e001425b877b0aba10fc1f181550212273c4b980b10392) (q (ReplayFast.packedGroup 3 0x1400181270d461cac3b48119005e1c741c680670eae016c1d388fc80170054000802f00161dcc27484f109c61e14385804d0f01002e00080890f0a13ac27084ed0e8e1e04112870a8013000400383fb0e8e002427584ef00e61e12004c0150002001c01083f90ea20c640018769071a0fec3a385910e56046401780050012079c385800d00fe1dcc3c08307055e125c0b78ac90ead002600080030ed2001c1fc87510aa200140108319071a160c1fd87470b2201941ca800b07761dca003c01500021cac00187690232001c3b980890f0a002438581e717ee13b42fb85fd0c7e003c0548751024215441c68075015e) (ReplayFast.packedGroup 0 0x700021d442a8800280030004096801c8007005400080090016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19539 : (runProg 6 (evenMask 217) (s19539,get4 s19539 0) p19539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h82 h84 h90 h93 h94 h99 h104 h118 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s19539 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5616 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1614,Z7728,Z1614,Z1614⟩,Z2402,Z3620⟩,⟨⟨(R u7 Z342 7),Z5759,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1826,Z2644,Z3874⟩,⟨⟨(R u71 Z740 71),(R Z6647 u99 99),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u71 Z2018 71),Z2858,(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z7407 u82 82),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,(R u12 Z2249 12),(R u62 (R u57 Z3129 57) 62),(R (R (R (R Z5189 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5661,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z1694 65),Z7817,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2454,Z3707⟩,⟨⟨(R u74 Z473 74),(R (R Z5787 u63 63) u127 127),(R u74 Z473 74),(R u74 Z473 74)⟩,(R (R Z1865 u99 99) u104 104),Z2672,(R (R Z4917 u20 20) u84 84)⟩,⟨⟨Z804,Z6835,Z804,Z804⟩,(R u121 Z2112 121),Z2909,(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R u71 Z1171 71),(R (R Z7469 u99 99) u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2271,Z3318,Z5260⟩⟩,⟨⟨⟨Z247,(R (R Z5697 u63 63) u127 127),Z247,Z247⟩,Z1741,(R u57 Z2512 57),Z3763⟩,⟨⟨(R u12 Z551 12),(R (R Z5831 u63 63) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,(R Z1920 u69 69),Z2713,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z6880,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,(R u74 Z2166 74),(R u57 Z2947 57),(R (R Z5143 u20 20) u84 84)⟩,⟨⟨(R Z1233 u84 84),(R Z7520 u82 82),(R Z1233 u84 84),(R Z1233 u84 84)⟩,Z2320,Z3390,Z5285⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5725,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1761,Z2585,Z3830⟩,⟨⟨(R Z678 u10 10),Z5858,(R Z678 u10 10),(R Z678 u10 10)⟩,Z1968,(R u62 Z2774 62),Z5030⟩,⟨⟨(R u93 Z1058 93),Z7201,(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2225,(R u121 Z3047 121),(R (R Z5173 u20 20) u84 84)⟩,⟨⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z7632,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,(R u62 Z2364 62),Z3527,(R (R Z5311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5631 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1637 92),Z7774,(R u92 Z1637 92),(R u92 Z1637 92)⟩,Z2429,Z3644⟩,⟨⟨(R u71 Z362 71),Z5765,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1830,Z2657,Z3878⟩,⟨⟨(R u71 Z748 71),Z6763,(R u71 Z748 71),(R u71 Z748 71)⟩,Z2041,(R Z2873 u127 127),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u7 Z1137 7),Z7421,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2253,(R u62 Z3191 62),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1706 u99 99),(R Z7828 u99 99),(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2481,Z3713⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z5800,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R (R Z1869 u99 99) u104 104),Z2680,Z4927⟩,⟨⟨(R Z809 u76 76),(R Z6856 u99 99),(R Z809 u76 76),(R Z809 u76 76)⟩,(R u121 Z2121 121),(R (R Z2925 u104 104) u118 118),(R (R Z5125 u20 20) u84 84)⟩,⟨⟨Z1182,Z7475,Z1182,Z1182⟩,Z2279,Z3328,Z5265⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5706 u63 63) u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1749,(R u121 Z2541 121),Z3782⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R Z5836 u63 63) u127 127),(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,Z1924,(R Z2717 u84 84),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z6935,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u74 Z2175 74),(R u121 Z2961 121),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨Z1358,(R Z7562 u82 82),Z1358,Z1358⟩,(R Z2342 u125 125),Z3452,Z5294⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5734,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1773,(R (R Z2610 u82 82) u122 122),Z3840⟩,⟨⟨(R u74 Z685 74),(R (R Z5865 u63 63) u127 127),(R u74 Z685 74),(R u74 Z685 74)⟩,(R (R Z1974 u104 104) u118 118),(R u62 Z2783 62),Z5038⟩,⟨⟨(R Z1072 u69 69),(R Z7241 u99 99),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R Z2237 u99 99),(R Z3069 u127 127),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u62 Z1516 62),(R Z7678 u104 104),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u126 Z2377 126),Z3546,(R (R Z5480 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5640,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1649 92),(R Z7799 u99 99),(R u92 Z1649 92),(R u92 Z1649 92)⟩,Z2438,Z3651⟩,⟨⟨(R u71 Z368 71),Z5772,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1834,(R Z2663 u99 99),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R u12 Z765 12),Z6789,(R u12 Z765 12),(R u12 Z765 12)⟩,Z2052,Z2878,(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R u7 Z1148 7),Z7440,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u12 Z2257 12),(R u126 Z3202 126),Z5243⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5678,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1723,Z7842,Z1723,Z1723⟩,(R Z2501 u104 104),Z3735⟩,⟨⟨(R u12 Z503 12),Z5812,(R u12 Z503 12),(R u12 Z503 12)⟩,(R Z1893 u5 5),Z2695,Z4933⟩,⟨⟨(R u1 Z817 1),(R (R Z6864 u99 99) u104 104),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2128 121),(R (R Z2930 u104 104) u118 118),(R (R Z5132 u20 20) u84 84)⟩,⟨⟨(R Z1207 u20 20),(R Z7482 u104 104),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R Z2291 u76 76),Z3357,Z5270⟩⟩,⟨⟨⟨Z288,Z5711,Z288,Z288⟩,Z1753,(R u121 Z2548 121),Z3801⟩,⟨⟨(R u93 Z631 93),(R (R Z5846 u63 63) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,Z1931,Z2741,Z5013⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6978,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2189,(R u62 (R u57 Z2971 57) 62),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u92 Z1375 92),(R Z7614 u99 99),(R u92 Z1375 92),(R u92 Z1375 92)⟩,(R Z2347 u125 125),Z3489,Z5299⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5741,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1818,Z2619,Z3860⟩,⟨⟨(R u7 Z710 7),(R (R Z5871 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1984 7),(R u62 Z2790 62),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨Z1082,Z7263,Z1082,Z1082⟩,(R Z2241 u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨(R (R Z1579 u29 29) u63 63),Z7710,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,(R u126 Z2386 126),Z3610,(R (R Z5505 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5651 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z1663 1),(R Z7808 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2450 u127 127),Z3689⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z5782 u63 63) u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1838,Z2667,(R (R Z4912 u20 20) u84 84)⟩,⟨⟨(R u12 Z777 12),(R Z6802 u82 82),(R u12 Z777 12),(R u12 Z777 12)⟩,(R u57 Z2089 57),Z2897,(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R u71 Z1163 71),(R Z7461 u99 99),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u12 Z2261 12),(R u126 Z3304 126),Z5248⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z5687,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1732,Z7851,Z1732,Z1732⟩,(R Z2505 u104 104),Z3756⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5817,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1903,Z2703,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),Z6870,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2159 u10 10),(R u57 Z2941 57),(R (R Z5136 u20 20) u84 84)⟩,⟨⟨Z1224,Z7488,Z1224,Z1224⟩,Z2295,Z3382,Z5275⟩⟩,⟨⟨⟨Z292,Z5715,Z292,Z292⟩,Z1757,Z2560,Z3823⟩,⟨⟨(R Z647 u69 69),Z5853,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1950,(R (R Z2766 u118 118) u125 125),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R (R Z1044 u5 5) u29 29),Z6991,(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,Z2212,(R u57 Z3022 57),(R (R Z5167 u20 20) u84 84)⟩,⟨⟨(R u92 (R u90 Z1424 90) 92),Z7628,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,(R u62 Z2356 62),Z3500,(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5749 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1822,Z2634,Z3864⟩,⟨⟨(R u7 Z725 7),Z6305,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1993 7),Z2852,(R (R Z5061 u20 20) u84 84)⟩,⟨⟨Z1105,Z7288,Z1105,Z1105⟩,Z2245,(R u92 Z3115 92),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨(R u93 Z1590 93),Z7722,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u126 Z2393 126),Z3616,(R (R Z5607 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5623,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1628 u28 28) u64 64),Z7729,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2403,Z3632⟩,⟨⟨(R u7 Z343 7),(R (R Z5760 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1827,Z2646,Z3875⟩,⟨⟨(R u71 Z742 71),Z6727,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2019 71),Z2863,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z7409 u82 82),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,Z2250,(R u62 (R u57 Z3130 57) 62),(R (R Z5190 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z5662 u63 63) u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u65 Z1695 65),(R (R Z7823 u99 99) u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2475 u64 64),Z3708⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z5788 u63 63) u127 127),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R (R Z1866 u99 99) u104 104),Z2674,(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R Z805 u76 76),Z6837,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u121 Z2115 121),Z2911,(R (R Z5119 u20 20) u84 84)⟩,⟨⟨(R u71 Z1172 71),(R Z7470 u99 99),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2273,Z3319,Z5261⟩⟩,⟨⟨⟨Z267,(R (R Z5701 u63 63) u127 127),Z267,Z267⟩,Z1743,(R u57 Z2518 57),Z3776⟩,⟨⟨(R u12 Z553 12),Z5832,(R u12 Z553 12),(R u12 Z553 12)⟩,(R Z1921 u69 69),(R Z2714 u84 84),Z4991⟩,⟨⟨(R Z887 u20 20),Z6883,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u74 Z2169 74),(R u57 Z2948 57),(R (R Z5145 u20 20) u84 84)⟩,⟨⟨(R Z1234 u84 84),(R Z7542 u82 82),(R Z1234 u84 84),(R Z1234 u84 84)⟩,Z2325,Z3427,Z5288⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5728,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1762,Z2589,Z3831⟩,⟨⟨(R u74 Z679 74),(R (R Z5859 u63 63) u127 127),(R u74 Z679 74),(R u74 Z679 74)⟩,(R (R Z1971 u104 104) u118 118),(R u62 Z2777 62),Z5033⟩,⟨⟨(R u93 Z1060 93),(R Z7211 u82 82),(R u93 Z1060 93),(R u93 Z1060 93)⟩,Z2228,(R u121 Z3058 121),(R (R Z5174 u20 20) u84 84)⟩,⟨⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z7639,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,(R u62 Z2365 62),Z3531,(R (R Z5312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 Z1638 92),Z7792,(R u92 Z1638 92),(R u92 Z1638 92)⟩,Z2431,Z3645⟩,⟨⟨(R u71 Z363 71),(R (R Z5767 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1831,(R Z2660 u99 99),Z3879⟩,⟨⟨(R u71 Z749 71),Z6785,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2042,(R Z2875 u127 127),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z1139 7),Z7436,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2254,(R u62 Z3192 62),Z5236⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5670,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1712,(R Z7830 u99 99),Z1712,Z1712⟩,Z2486,Z3715⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z5801 u63 63) u127 127),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R Z1870 u104 104),Z2683,Z4929⟩,⟨⟨(R Z810 u76 76),(R Z6858 u104 104),(R Z810 u76 76),(R Z810 u76 76)⟩,(R u121 Z2123 121),(R Z2926 u118 118),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1197,(R Z7479 u104 104),Z1197,Z1197⟩,Z2282,Z3335,(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨Z285,(R (R Z5707 u63 63) u127 127),Z285,Z285⟩,Z1750,(R u121 Z2542 121),Z3783⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u28 28),(R (R Z5837 u63 63) u127 127),(R (R u12 (R Z572 u10 10) 12) u28 28),(R (R u12 (R Z572 u10 10) 12) u28 28)⟩,Z1925,(R Z2718 u84 84),Z5002⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6942,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u74 Z2177 74),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z5152 u20 20) u84 84)⟩,⟨⟨(R u92 Z1372 92),(R Z7563 u82 82),(R u92 Z1372 92),(R u92 Z1372 92)⟩,(R Z2344 u125 125),Z3454,Z5296⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5737 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1787 u3 3),(R (R (R Z2611 u82 82) u118 118) u122 122),Z3854⟩,⟨⟨(R u74 Z689 74),(R (R Z5868 u63 63) u127 127),(R u74 Z689 74),(R u74 Z689 74)⟩,(R Z1975 u118 118),(R u62 Z2786 62),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z1076,(R Z7243 u104 104),Z1076,Z1076⟩,Z2238,Z3071,(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R u62 Z1520 62),Z7683,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u126 Z2380 126),Z3547,(R (R Z5493 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5646 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u92 Z1650 92),(R Z7801 u99 99),(R u92 Z1650 92),(R u92 Z1650 92)⟩,Z2440,Z3663⟩,⟨⟨(R u1 Z401 1),(R (R Z5773 u63 63) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1835,(R Z2664 u99 99),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R u12 Z770 12),Z6790,(R u12 Z770 12),(R u12 Z770 12)⟩,Z2053,Z2884,(R (R Z5093 u20 20) u84 84)⟩,⟨⟨(R u7 Z1149 7),Z7441,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u12 Z2258 12),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),Z5244⟩⟩,⟨⟨⟨Z180,(R (R Z5679 u63 63) u127 127),Z180,Z180⟩,⟨Z1724,(R Z7844 u104 104),Z1724,Z1724⟩,(R Z2502 u104 104),Z3737⟩,⟨⟨(R Z519 u3 3),(R (R Z5813 u63 63) u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,Z1899,Z2697,Z4934⟩,⟨⟨(R u1 Z825 1),(R Z6865 u99 99),(R u1 Z825 1),(R u1 Z825 1)⟩,Z2131,(R u57 Z2938 57),(R (R Z5133 u20 20) u84 84)⟩,⟨⟨Z1212,Z7484,Z1212,Z1212⟩,(R Z2292 u76 76),Z3372,Z5271⟩⟩,⟨⟨⟨Z289,Z5712,Z289,Z289⟩,Z1754,(R u121 Z2550 121),Z3803⟩,⟨⟨(R u93 Z635 93),(R (R Z5849 u63 63) u127 127),(R u93 Z635 93),(R u93 Z635 93)⟩,Z1937,Z2744,Z5014⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6980,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2194,Z3018,(R (R Z5160 u20 20) u84 84)⟩,⟨⟨(R u92 Z1377 92),(R Z7615 u99 99),(R u92 Z1377 92),(R u92 Z1377 92)⟩,Z2348,Z3491,Z5300⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5742 u63 63) u127 127),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1819,Z2620,Z3861⟩,⟨⟨(R u7 Z713 7),(R (R Z5872 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u7 Z1986 7),(R u62 Z2792 62),(R (R Z5055 u63 63) u127 127)⟩,⟨⟨Z1088,Z7268,Z1088,Z1088⟩,Z2242,(R (R Z3097 u28 28) u64 64),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u93 Z1580 93),(R Z7714 u99 99),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u126 Z2388 126),Z3611,(R (R Z5507 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5652 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z1668 1),(R Z7810 u104 104),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2451 u127 127),Z3690⟩,⟨⟨(R u65 Z424 65),Z5783,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1858,Z2668,(R (R Z4913 u20 20) u84 84)⟩,⟨⟨Z788,(R Z6811 u99 99),Z788,Z788⟩,(R u57 Z2093 57),(R Z2899 u64 64),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R u71 Z1165 71),(R Z7463 u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u12 Z2262 12),(R u126 Z3305 126),Z5254⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z5691,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1734,Z7852,Z1734,Z1734⟩,(R Z2506 u104 104),Z3759⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z5820,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,Z1905,Z2704,Z4980⟩,⟨⟨(R u65 Z856 65),(R Z6874 u104 104),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2160 u10 10),(R u57 Z2942 57),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1228,(R Z7508 u82 82),Z1228,Z1228⟩,Z2310,Z3384,(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,(R (R Z5716 u63 63) u127 127),Z293,Z293⟩,Z1758,Z2576,Z3826⟩,⟨⟨Z652,Z5854,Z652,Z652⟩,Z1955,(R (R Z2767 u118 118) u125 125),Z5025⟩,⟨⟨(R u93 Z1051 93),Z7012,(R u93 Z1051 93),(R u93 Z1051 93)⟩,Z2219,(R u57 Z3032 57),(R (R Z5169 u20 20) u84 84)⟩,⟨⟨(R u92 (R u90 Z1433 90) 92),Z7629,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,(R u62 Z2358 62),Z3501,Z5307⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5751 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1823,Z2635,Z3866⟩,⟨⟨(R u71 Z733 71),Z6307,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u7 Z1995 7),Z2854,(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R (R Z1123 u82 82) u94 94),Z7289,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,(R u12 Z2246 12),(R u92 Z3116 92),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u93 Z1591 93),(R Z7723 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u126 Z2394 126),Z3617,Z5608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5624 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1629 u28 28) u64 64),Z7732,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R Z2426 u63 63),Z3633⟩,⟨⟨(R u7 Z344 7),Z5761,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1828,Z2648,Z3876⟩,⟨⟨(R u71 Z745 71),Z6753,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2023 71),Z2864,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),Z7419,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u12 Z2251 12),(R u62 Z3181 62),(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5663,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z1703 65),(R (R Z7825 u99 99) u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2477 u64 64),Z3710⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z5795 u63 63) u127 127),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R (R Z1867 u99 99) u104 104),Z2677,Z4924⟩,⟨⟨(R Z806 u76 76),Z6852,(R Z806 u76 76),(R Z806 u76 76)⟩,(R u121 Z2117 121),Z2913,(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R u71 Z1174 71),(R Z7471 u99 99),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2274,Z3321,Z5262⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5703,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1744,(R u121 Z2535 121),Z3778⟩,⟨⟨(R u12 Z555 12),Z5833,(R u12 Z555 12),(R u12 Z555 12)⟩,(R Z1922 u69 69),(R Z2715 u84 84),Z4992⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6906,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,(R u74 Z2171 74),(R u121 Z2955 121),(R (R Z5146 u20 20) u84 84)⟩,⟨⟨Z1341,(R (R Z7548 u82 82) u99 99),Z1341,Z1341⟩,Z2332,Z3437,Z5289⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5729,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1763,(R (R Z2607 u118 118) u122 122),Z3833⟩,⟨⟨Z680,(R (R Z5861 u63 63) u127 127),Z680,Z680⟩,(R Z1972 u104 104),(R u62 Z2780 62),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R u93 Z1064 93),Z7223,(R u93 Z1064 93),(R u93 Z1064 93)⟩,Z2234,(R u121 Z3059 121),(R (R Z5175 u20 20) u84 84)⟩,⟨⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z7641,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,(R u62 Z2367 62),Z3534,(R (R Z5463 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5634,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1639 92),Z7796,(R u92 Z1639 92),(R u92 Z1639 92)⟩,Z2432,Z3647⟩,⟨⟨(R u71 Z365 71),Z5768,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1832,Z2661,Z3881⟩,⟨⟨(R u71 Z751 71),(R Z6786 u99 99),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2044,(R Z2876 u127 127),(R (R Z5090 u20 20) u84 84)⟩,⟨⟨(R u7 Z1145 7),(R Z7437 u99 99),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u12 Z2255 12),(R u62 Z3193 62),Z5240⟩⟩,⟨⟨⟨Z141,(R (R Z5671 u63 63) u127 127),Z141,Z141⟩,⟨Z1718,(R Z7831 u99 99),Z1718,Z1718⟩,Z2487,Z3716⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z5806 u63 63) u127 127),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,Z1871,Z2693,Z4930⟩,⟨⟨Z811,Z6859,Z811,Z811⟩,(R u121 Z2125 121),(R (R Z2927 u104 104) u118 118),(R (R Z5127 u20 20) u84 84)⟩,⟨⟨(R Z1203 u20 20),(R Z7480 u104 104),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2285,Z3337,Z5268⟩⟩,⟨⟨⟨Z286,Z5709,Z286,Z286⟩,Z1751,(R u121 Z2544 121),Z3784⟩,⟨⟨Z599,Z5841,Z599,Z599⟩,Z1928,Z2719,Z5007⟩,⟨⟨Z958,(R Z6955 u82 82),Z958,Z958⟩,(R u74 Z2180 74),(R u62 (R u57 Z2966 57) 62),(R (R Z5154 u20 20) u84 84)⟩,⟨⟨(R u92 Z1373 92),(R Z7566 u82 82),(R u92 Z1373 92),(R u92 Z1373 92)⟩,(R Z2345 u125 125),Z3456,(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5739,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1788 u3 3),(R (R (R Z2612 u82 82) u118 118) u122 122),Z3858⟩,⟨⟨(R u74 Z696 74),Z5869,(R u74 Z696 74),(R u74 Z696 74)⟩,(R (R Z1976 u104 104) u118 118),(R u62 Z2787 62),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z1077,Z7244,Z1077,Z1077⟩,(R Z2239 u99 99),(R Z3092 u64 64),(R (R Z5179 u20 20) u84 84)⟩,⟨⟨(R (R Z1521 u26 26) u29 29),Z7701,(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,(R u126 Z2382 126),Z3551,(R (R Z5498 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5648,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u92 Z1651 92),(R Z7802 u99 99),(R u92 Z1651 92),(R u92 Z1651 92)⟩,(R Z2448 u127 127),Z3675⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5777,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1836,(R Z2665 u99 99),(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R u12 Z771 12),Z6791,(R u12 Z771 12),(R u12 Z771 12)⟩,Z2083,Z2885,(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R u71 Z1158 71),Z7442,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2259,(R u126 Z3301 126),Z5245⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z5680,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1726,(R Z7845 u104 104),Z1726,Z1726⟩,Z2503,Z3739⟩,⟨⟨Z535,(R (R Z5815 u63 63) u127 127),Z535,Z535⟩,Z1900,Z2698,Z4935⟩,⟨⟨(R u1 Z827 1),(R Z6867 u99 99),(R u1 Z827 1),(R u1 Z827 1)⟩,Z2136,(R u57 Z2939 57),(R (R Z5134 u20 20) u84 84)⟩,⟨⟨Z1222,Z7485,Z1222,Z1222⟩,(R Z2293 u76 76),Z3375,Z5273⟩⟩,⟨⟨⟨Z290,Z5713,Z290,Z290⟩,Z1755,(R u121 Z2551 121),Z3805⟩,⟨⟨(R u93 Z641 93),(R (R Z5851 u63 63) u127 127),(R u93 Z641 93),(R u93 Z641 93)⟩,Z1945,Z2757,Z5016⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6988,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2207,(R u57 Z3020 57),(R (R Z5163 u20 20) u84 84)⟩,⟨⟨(R Z1393 u89 89),(R Z7623 u104 104),(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u62 Z2351 62),Z3495,Z5301⟩⟩,⟨⟨⟨Z334,(R (R Z5746 u63 63) u127 127),Z334,Z334⟩,Z1820,Z2623,Z3862⟩,⟨⟨(R u7 Z716 7),Z6041,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1987 7),Z2825,(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z1098,Z7270,Z1098,Z1098⟩,Z2243,(R u92 Z3104 92),(R (R Z5183 u20 20) u84 84)⟩,⟨⟨(R u93 Z1581 93),(R Z7716 u99 99),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u126 Z2390 126),Z3613,Z5596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5653,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z1672 1),(R Z7811 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2452 u127 127),Z3691⟩,⟨⟨(R u65 Z431 65),Z5784,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1859,Z2669,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z799,Z6814,Z799,Z799⟩,(R u57 Z2095 57),(R Z2900 u64 64),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z1167 71),Z7464,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2269,(R u126 Z3306 126),(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z5692 u63 63) u127 127),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,Z1739,Z2507,Z3760⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5822 u63 63) u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,Z1914,Z2706,Z4985⟩,⟨⟨(R (R Z859 u82 82) u89 89),(R Z6876 u104 104),(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,(R Z2161 u10 10),(R u57 Z2943 57),(R (R Z5138 u20 20) u84 84)⟩,⟨⟨(R Z1229 u84 84),(R Z7510 u82 82),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2316,Z3386,Z5283⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5717,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1759,Z2581,Z3827⟩,⟨⟨(R Z673 u10 10),(R (R Z5856 u63 63) u127 127),(R Z673 u10 10),(R Z673 u10 10)⟩,Z1957,(R (R Z2769 u118 118) u125 125),(R (R Z5028 u63 63) u127 127)⟩,⟨⟨(R u93 Z1054 93),Z7014,(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2221,(R u57 Z3033 57),(R (R Z5170 u20 20) u84 84)⟩,⟨⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),Z7630,(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,(R u62 Z2360 62),Z3505,Z5308⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5752 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1824,Z2640,Z3868⟩,⟨⟨(R u71 Z736 71),Z6335,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1996 7),Z2855,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z7292,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,Z2247,(R u92 Z3117 92),(R (R Z5187 u20 20) u84 84)⟩,⟨⟨(R Z1604 u127 127),(R Z7726 u104 104),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2396,Z3618,Z5612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5625,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z1632 u28 28) u64 64),Z7772,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2428,Z3642⟩,⟨⟨(R u71 Z361 71),Z5764,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1829,Z2652,Z3877⟩,⟨⟨(R u71 Z746 71),Z6762,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z2024 u99 99) u104 104),(R Z2872 u127 127),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u7 Z1135 7),Z7420,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u12 Z2252 12),(R u62 Z3182 62),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5665,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u65 Z1704 65),(R (R Z7826 u99 99) u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2480 u64 64),Z3712⟩,⟨⟨(R u74 Z484 74),Z5796,(R u74 Z484 74),(R u74 Z484 74)⟩,(R Z1868 u99 99),Z2678,Z4926⟩,⟨⟨(R Z807 u76 76),Z6854,(R Z807 u76 76),(R Z807 u76 76)⟩,(R u121 Z2119 121),Z2922,(R (R Z5123 u20 20) u84 84)⟩,⟨⟨(R u71 Z1175 71),(R Z7472 u99 99),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2276,Z3326,Z5264⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5704 u63 63) u127 127),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1746,(R u121 Z2538 121),Z3780⟩,⟨⟨(R u12 Z564 12),(R (R Z5834 u63 63) u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,(R Z1923 u69 69),(R Z2716 u84 84),Z5000⟩,⟨⟨Z917,Z6913,Z917,Z917⟩,Z2173,(R u121 Z2956 121),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1355,(R (R Z7557 u82 82) u104 104),Z1355,Z1355⟩,Z2336,Z3439,(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5731 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1764,(R (R (R Z2608 u82 82) u118 118) u122 122),Z3835⟩,⟨⟨(R u74 Z683 74),(R (R Z5862 u63 63) u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,(R (R Z1973 u104 104) u118 118),(R u62 Z2781 62),Z5036⟩,⟨⟨(R u93 Z1067 93),Z7240,(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R Z2236 u99 99),(R u121 Z3060 121),(R (R Z5176 u20 20) u84 84)⟩,⟨⟨(R u62 Z1515 62),(R Z7669 u99 99),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u62 Z2368 62),Z3545,(R (R Z5472 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5637 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1640,(R (R Z7798 u99 99) u104 104),Z1640,Z1640⟩,Z2434,Z3649⟩,⟨⟨(R u71 Z366 71),Z5769,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1833,(R Z2662 u99 99),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z758,(R Z6788 u104 104),Z758,Z758⟩,Z2047,(R Z2877 u127 127),(R (R Z5091 u20 20) u84 84)⟩,⟨⟨(R u7 Z1146 7),(R Z7439 u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2256,(R (R u62 Z3194 62) u64 64),Z5241⟩⟩,⟨⟨⟨(R u12 Z156 12),Z5673,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1720,(R Z7832 u99 99),Z1720,Z1720⟩,Z2493,Z3733⟩,⟨⟨Z493,(R (R Z5810 u63 63) u127 127),Z493,Z493⟩,Z1879,Z2694,Z4931⟩,⟨⟨(R u1 Z814 1),Z6861,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2126 121),(R (R Z2928 u104 104) u118 118),(R (R Z5128 u20 20) u84 84)⟩,⟨⟨(R Z1205 u20 20),(R Z7481 u104 104),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2290 u76 76),Z3351,Z5269⟩⟩,⟨⟨⟨Z287,Z5710,Z287,Z287⟩,Z1752,(R u121 Z2547 121),Z3789⟩,⟨⟨(R u93 Z628 93),(R (R Z5842 u63 63) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,Z1930,Z2740,(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6957 u82 82),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R Z2183 u122 122),(R u62 (R u57 Z2970 57) 62),(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R u92 Z1374 92),Z7608,(R u92 Z1374 92),(R u92 Z1374 92)⟩,(R Z2346 u125 125),Z3458,Z5298⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5740,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1791 u3 3),Z2613,Z3859⟩,⟨⟨(R Z702 u94 94),(R (R Z5870 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u7 Z1981 7),(R u62 Z2789 62),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z1079,Z7246,Z1079,Z1079⟩,(R Z2240 u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z5180 u20 20) u84 84)⟩,⟨⟨Z1553,Z7708,Z1553,Z1553⟩,(R u126 Z2384 126),Z3598,(R (R Z5502 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5649 u63 63) u127 127),Z35,Z35⟩,⟨(R Z1656 u94 94),Z7806,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2449,Z3677⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z5778 u63 63) u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1837,Z2666,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨Z774,Z6792,Z774,Z774⟩,(R u57 Z2086 57),Z2888,(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R u71 Z1161 71),Z7443,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u12 Z2260 12),(R u126 Z3302 126),(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z5686 u63 63) u127 127),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1729,(R Z7848 u104 104),Z1729,Z1729⟩,(R Z2504 u104 104),Z3754⟩,⟨⟨Z538,(R (R Z5816 u63 63) u127 127),Z538,Z538⟩,Z1902,Z2700,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z6868 u99 99),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2157,(R u57 Z2940 57),(R (R Z5135 u20 20) u84 84)⟩,⟨⟨Z1223,Z7487,Z1223,Z1223⟩,(R Z2294 u76 76),Z3380,Z5274⟩⟩,⟨⟨⟨Z291,Z5714,Z291,Z291⟩,Z1756,Z2556,Z3806⟩,⟨⟨(R u93 Z644 93),(R (R Z5852 u63 63) u127 127),(R u93 Z644 93),(R u93 Z644 93)⟩,Z1949,Z2764,Z5018⟩,⟨⟨Z1023,Z6990,Z1023,Z1023⟩,Z2210,(R u57 Z3021 57),(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u92 (R u90 Z1421 90) 92),(R Z7626 u104 104),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,(R u62 Z2354 62),Z3498,(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5747,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1821,Z2632,Z3863⟩,⟨⟨(R u7 Z722 7),Z6043,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1990 7),Z2826,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z1100,(R Z7274 u99 99),Z1100,Z1100⟩,Z2244,(R u92 Z3106 92),(R (R Z5184 u20 20) u84 84)⟩,⟨⟨(R u93 Z1582 93),Z7719,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u126 Z2391 126),Z3615,(R (R Z5597 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5658,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z1692 65),Z7813,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2453 u127 127),Z3696⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z5785 u63 63) u127 127),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1860,Z2671,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨Z800,Z6817,Z800,Z800⟩,(R u57 Z2102 57),(R Z2904 u64 64),(R (R Z5115 u20 20) u84 84)⟩,⟨⟨(R u71 Z1169 71),Z7466,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2270,(R Z3315 u127 127),Z5258⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5696,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,Z1740,(R u57 Z2509 57),Z3762⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z5827 u63 63) u127 127),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,(R Z1919 u69 69),Z2709,Z4989⟩,⟨⟨Z883,Z6879,Z883,Z883⟩,(R Z2162 u10 10),(R u57 Z2945 57),(R (R Z5142 u20 20) u84 84)⟩,⟨⟨(R Z1230 u84 84),(R Z7518 u82 82),(R Z1230 u84 84),(R Z1230 u84 84)⟩,Z2318,Z3388,(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5724 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1760,Z2582,Z3829⟩,⟨⟨(R Z675 u10 10),Z5857,(R Z675 u10 10),(R Z675 u10 10)⟩,Z1959,(R (R Z2770 u118 118) u125 125),Z5029⟩,⟨⟨Z1056,Z7200,Z1056,Z1056⟩,Z2222,(R u121 Z3046 121),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u93 Z1487 93),Z7631,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u62 Z2362 62),Z3521,(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5754,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1825,Z2643,Z3873⟩,⟨⟨(R u71 Z739 71),(R Z6515 u104 104),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1997 7),Z2857,(R (R Z5064 u20 20) u84 84)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),Z7305,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2248,(R Z3118 u122 122),(R (R Z5188 u20 20) u84 84)⟩,⟨⟨Z1606,Z7727,Z1606,Z1606⟩,Z2401,Z3619,Z5615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19539 ok19539)
