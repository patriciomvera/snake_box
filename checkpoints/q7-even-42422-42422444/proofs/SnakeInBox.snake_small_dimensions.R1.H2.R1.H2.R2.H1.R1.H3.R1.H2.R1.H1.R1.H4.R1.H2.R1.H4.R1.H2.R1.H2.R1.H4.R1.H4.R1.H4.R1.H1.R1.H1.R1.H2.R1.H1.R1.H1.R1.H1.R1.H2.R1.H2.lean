import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s22946 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131957099724906) (lf 286725) (lf 286725)) (node (lf 16644571321) (lf 8560199052099731406856) (lf 16644571321) (lf 16644571321)) (node (lf 6510321693) (lf 130854232637520) (lf 6510321693) (lf 6510321693)) (lf 3211559)) (node (node (lf 3288604689) (lf 8855401031261475225664) (lf 3288604689) (lf 3288604689)) (node (lf 125908377247941) (lf 828744804740546580) (lf 125908377247941) (lf 125908377247941)) (lf 15839592677) (lf 3514795)) (node (node (lf 720662262378037388) (lf 131955086458956) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 42336231399437) (lf 7231979443291280621590) (lf 42336231399437) (lf 42336231399437)) (lf 15906726117) (lf 8043555121041219354652)) (node (node (lf 11678351531) (lf 6272523563778688778248) (lf 11678351531) (lf 11678351531)) (node (lf 1761367) (lf 7453250308979743342630) (lf 1761367) (lf 1761367)) (lf 13872496543863466164312) (lf 112163071557696))) (node (node (node (lf 10000375941) (lf 8043699245025388494892) (lf 10000375941) (lf 10000375941)) (node (lf 105565935485086) (lf 7231790286609372577804) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332690034775) (lf 8560262132181328658494) (lf 53332690034775) (lf 53332690034775)) (lf 3440955)) (node (node (lf 14295474325) (lf 112163608428616) (lf 14295474325) (lf 14295474325)) (node (lf 14430101699) (lf 8560009907512451268628) (lf 14430101699) (lf 14430101699)) (lf 66528037642343) (lf 3285391)) (node (node (lf 10805829787) (lf 126458065109076) (lf 10805829787) (lf 10805829787)) (node (lf 8707854107422429315212) (lf 720660608143589402) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13503521126143398363182) (lf 7527172387765978988572)) (node (node (lf 129754184654988) (lf 8559964864919107715080) (lf 129754184654988) (lf 129754184654988)) (node (lf 6510288983) (lf 7010555475006696325162) (lf 6510288983) (lf 6510288983)) (lf 2105581) (lf 136352864600136))) (node (node (node (lf 9887797112474236461060) (lf 9150593961442522431532) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 141300197695665) (lf 7231817308207136849932) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 1071975465952673872) (lf 1843297) (lf 1843297)) (lf 3375437)) (node (node (lf 2214764553) (lf 9150620998433449492552) (lf 2214764553) (lf 2214764553)) (node (lf 57730333810761) (lf 7969876226739257507860) (lf 57730333810761) (lf 57730333810761)) (lf 132506789388489) (lf 3449251)) (node (node (lf 6510092321) (lf 136353804124246) (lf 6510092321) (lf 6510092321)) (node (lf 62128917192783) (lf 855771895499833376) (lf 62128917192783) (lf 62128917192783)) (lf 62129856716849) (lf 8634031075386093895708)) (node (node (lf 11745452199) (lf 7453232278088559411208) (lf 11745452199) (lf 11745452199)) (node (lf 136903762043093) (lf 8781650071668893925418) (lf 136903762043093) (lf 136903762043093)) (lf 3449251) (lf 126458065109076))) (node (node (node (lf 647199) (lf 7822338327135587500096) (lf 647199) (lf 647199)) (node (lf 55530505183301) (lf 7969786150348663422988) (lf 55530505183301) (lf 55530505183301)) (lf 1153045214564941984) (lf 3539285)) (node (node (lf 18143888236557) (lf 8265123241897275113548) (lf 18143888236557) (lf 18143888236557)) (node (lf 58829979623499) (lf 828753600967917590) (lf 58829979623499) (lf 58829979623499)) (lf 130857723322538) (lf 112160655638556)) (node (node (lf 2885984291) (lf 9150666049822886068324) (lf 2885984291) (lf 2885984291)) (node (lf 1744981) (lf 972874282441244708) (lf 1744981) (lf 1744981)) (lf 1153054011731804336) (lf 128653330300956)) (node (node (lf 106114751766673) (lf 101164197216264) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765570287955625000986) (lf 882809992917844030) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211535) (lf 136354072559706)))) (node (node (node (node (lf 1589380) (lf 2031736) (lf 1589380) (lf 1589380)) (node (lf 172627352436762) (lf 8191327221019652587528) (lf 172627352436762) (lf 172627352436762)) (node (lf 15101305051) (lf 1044957171689521246) (lf 15101305051) (lf 15101305051)) (lf 3162411)) (node (node (lf 10805715085) (lf 8412724209487914467392) (lf 10805715085) (lf 10805715085)) (node (lf 8412670172896167502018) (lf 7969669061156398088212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1892455) (lf 3457381)) (node (node (lf 990879889489035404) (lf 8855401042256591503444) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 100344827939107644646129676) (lf 7453367393773962166294) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16175177933) (lf 8855211860285916020764)) (node (node (lf 1417261) (lf 630578719991365640) (lf 1417261) (lf 1417261)) (node (lf 14967054551) (lf 882806693175001126) (lf 14967054551) (lf 14967054551)) (lf 141303956185273) (lf 123158187999296))) (node (node (node (lf 1122313) (lf 112161729380396) (lf 1122313) (lf 1122313)) (node (lf 105565935485086) (lf 8191020978444014092300) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025195735) (lf 972885277557784644) (lf 123710025195735) (lf 123710025195735)) (lf 3408193)) (node (node (lf 712727) (lf 116561655005256) (lf 712727) (lf 712727)) (node (lf 117661570236610) (lf 828753600833699860) (lf 117661570236610) (lf 117661570236610)) (lf 62129454227529) (lf 3408241)) (node (node (lf 10671579287) (lf 136353669906516) (lf 10671579287) (lf 10671579287)) (node (lf 6376005711) (lf 882806692369694746) (lf 6376005711) (lf 6376005711)) (lf 132507192058063) (lf 7822338307344378200092)) (node (node (lf 4228259887) (lf 8559982879317617229832) (lf 4228259887) (lf 4228259887)) (node (lf 53332287332425) (lf 882806693443436586) (lf 53332287332425) (lf 53332287332425)) (lf 17249018097) (lf 119860458373196))) (node (node (node (lf 112711552868493) (lf 125355869110316) (lf 112711552868493) (lf 112711552868493)) (node (lf 1153027620231119024) (lf 7231844329804901122060) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 53332287299617) (lf 3490125)) (node (node (lf 1261056276323024916) (lf 131954818023496) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 12101532535098593321028) (lf 1044916484390387732) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 1117024664621465828) (lf 3187075)) (node (node (lf 123705863954589) (lf 131956025983066) (lf 123705863954589) (lf 123705863954589)) (node (lf 62128917192777) (lf 882793493264105504) (lf 62128917192777) (lf 62128917192777)) (lf 13577312604388730732592) (lf 117658213859356)) (node (node (lf 16040452263) (lf 6494019600652427411464) (lf 16040452263) (lf 16040452263)) (node (lf 123709622493385) (lf 972878686393663536) (lf 123709622493385) (lf 123709622493385)) (lf 3178761) (lf 1736788))) (node (node (node (lf 1695889) (lf 8412634137495366893632) (lf 1695889) (lf 1695889)) (node (lf 97926681115943860034904068) (lf 909828289194442764) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 7181475939) (lf 3359067)) (node (node (lf 33537051025421) (lf 8412724216084984234060) (lf 33537051025421) (lf 33537051025421)) (node (lf 129206375243971) (lf 7969759134248457289750) (lf 129206375243971) (lf 129206375243971)) (lf 1941613) (lf 123155772080156)) (node (node (lf 6912532515) (lf 128658296356966) (lf 6912532515) (lf 6912532515)) (node (lf 102762974726248130400632852) (lf 118759604551716) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 811091) (lf 112161729380396)) (node (node (lf 864788446912544912) (lf 1071957875511640072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245001371) (lf 999903583229689918) (lf 122610245001371) (lf 122610245001371)) (lf 3326223) (lf 128657893703776)))) (node (node (node (node (lf 4630585349) (lf 8265006130714777223212) (lf 4630585349) (lf 4630585349)) (node (lf 499741) (lf 5682263784414951669772) (lf 499741) (lf 499741)) (node (lf 15101305045) (lf 7969876249829001691198) (lf 15101305045) (lf 15101305045)) (lf 3211569)) (node (node (lf 11879587985) (lf 125357211287616) (lf 11879587985) (lf 11879587985)) (node (lf 8412670172895966150788) (lf 7231817312605183361044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407277777063) (lf 3309929)) (node (node (lf 4228128799) (lf 119860995244116) (lf 4228128799) (lf 4228128799)) (node (lf 112713566560397) (lf 909809593470238742) (lf 112713566560397) (lf 112713566560397)) (lf 15906480301) (lf 7822284264148849655836)) (node (node (lf 24741897609229) (lf 828743704423596040) (lf 24741897609229) (lf 24741897609229)) (node (lf 122060287959190) (lf 999900283486847014) (lf 122060287959190) (lf 122060287959190)) (lf 140754200363192) (lf 112163608428616))) (node (node (node (lf 109960827576452) (lf 9150539918246993887276) (lf 109960827576452) (lf 109960827576452)) (node (lf 1441187619047702576) (lf 6272568601973985820684) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123710025162911) (lf 8781623064364780814404) (lf 123710025162911) (lf 123710025162911)) (lf 3547567)) (node (node (lf 14362591383) (lf 119860189937736) (lf 14362591383) (lf 14362591383)) (node (lf 126458200178882) (lf 101165002522644) (lf 126458200178882) (lf 126458200178882)) (lf 13282196226605860044872) (lf 3359091)) (node (node (lf 14966579351) (lf 8486511197877514797142) (lf 14966579351) (lf 14966579351)) (node (lf 7449862223) (lf 828753601639006240) (lf 7449862223) (lf 7449862223)) (lf 1080995317913796814) (lf 8633995046589074866204)) (node (node (lf 7449468971) (lf 8560009900915381501960) (lf 7449468971) (lf 7449468971)) (node (lf 5973385289) (lf 1071957877793341482) (lf 5973385289) (lf 5973385289)) (lf 17248952513) (lf 128656551526476))) (node (node (node (lf 112711552966797) (lf 128654404042796) (lf 112711552966797) (lf 112711552966797)) (node (lf 1597507) (lf 972854491231846412) (lf 1597507) (lf 1597507)) (lf 12986944727638820388896) (lf 3293521)) (node (node (lf 120407194837147) (lf 8265096220299510841420) (lf 120407194837147) (lf 120407194837147)) (node (lf 15638143177) (lf 7010456384819777716246) (lf 15638143177) (lf 15638143177)) (lf 1117024664621449416) (lf 3416479)) (node (node (lf 123708011454621) (lf 128657893703776) (lf 123708011454621) (lf 123708011454621)) (node (lf 101553901350691461298487312) (lf 1044923081460154400) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 132507192074417) (lf 119857237147676)) (node (node (lf 62126769446957) (lf 7969759126551875895304) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008925627905638600) (lf 855780691592855600) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3326217) (lf 126458199326806))) (node (node (node (lf 113261375897744) (lf 8265096213702441074752) (lf 113261375897744) (lf 113261375897744)) (node (lf 125907840311491) (lf 7969849200743446724620) (lf 125907840311491) (lf 125907840311491)) (lf 57731139264581) (lf 3277151)) (node (node (lf 85837127663781805736280084) (lf 8855464088253328293964) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 981897982156300482) (lf 855785094336987158) (lf 981897982156300482) (lf 981897982156300482)) (lf 7315742765) (lf 131951865233436)) (node (node (lf 1884327) (lf 792721503199559712) (lf 1884327) (lf 1884327)) (node (lf 121510599237781) (lf 1044942872669356068) (lf 121510599237781) (lf 121510599237781)) (lf 958549) (lf 123156845821996)) (node (node (lf 1080969475564863632) (lf 8191210127429340741640) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122060489179290) (lf 107764488208452) (lf 122060489179290) (lf 122060489179290)) (lf 3244315) (lf 126459138850916)))) (node (node (node (node (lf 4630814725) (lf 7822320301741961707564) (lf 4630814725) (lf 4630814725)) (node (lf 1564735) (lf 6272559594774731063308) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 972881979022901310) (lf 14832803997) (lf 14832803997)) (lf 3359031)) (node (node (lf 1220629) (lf 7822338331533634011208) (lf 1220629) (lf 1220629)) (node (lf 15503794371) (lf 7010483405318030360596) (lf 15503794371) (lf 15503794371)) (lf 1908841) (lf 3441003)) (node (node (lf 6375596059) (lf 9150593983432754987092) (lf 6375596059) (lf 6375596059)) (node (lf 1062970472097464516) (lf 8560262110191096102934) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 62129856929871) (lf 8412580074508629049372)) (node (node (lf 96768634470540) (lf 5903633718300100444168) (lf 96768634470540) (lf 96768634470540)) (node (lf 66526426882133) (lf 882796791798988838) (lf 66526426882133) (lf 66526426882133)) (lf 893021) (lf 125357748158536))) (node (node (node (lf 109960827576452) (lf 9150548925446248644652) (lf 109960827576452) (lf 109960827576452)) (node (lf 106115691389089) (lf 7231799293808627335180) (lf 106115691389089) (lf 106115691389089)) (node (lf 1008928926708973726) (lf 8560262138778398425162) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3490121)) (node (node (lf 5972877333) (lf 8855464086054305038408) (lf 5972877333) (lf 5972877333)) (node (lf 44535120437257) (lf 8191210134026410508308) (lf 44535120437257) (lf 44535120437257)) (lf 136905372803303) (lf 3252619)) (node (node (lf 2214830097) (lf 125358687682646) (lf 2214830097) (lf 2214830097)) (node (lf 1827023) (lf 999900283084193824) (lf 1827023) (lf 1827023)) (lf 1076488969238724782) (lf 8043735265026314502172)) (node (node (lf 11879702699) (lf 882780298319003656) (lf 11879702699) (lf 11879702699)) (node (lf 8120967257) (lf 7969876238833885413418) (lf 8120967257) (lf 8120967257)) (lf 3219847) (lf 117661971955796))) (node (node (node (lf 918828892453732493) (lf 7896107289032050409536) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 13624713411) (lf 7969759128750899150860) (lf 13624713411) (lf 13624713411)) (lf 141302345441441) (lf 3391829)) (node (node (lf 14631010459) (lf 8855392030659290234956) (lf 14631010459) (lf 14631010459)) (node (lf 128106595131529) (lf 8560009908611962896406) (lf 128106595131529) (lf 128106595131529)) (lf 13355938164705535475754) (lf 3539325)) (node (node (lf 1008911880453079196) (lf 8855473108646722584676) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 6107619411) (lf 855777391849848868) (lf 6107619411) (lf 6107619411)) (lf 1153054011731837160) (lf 123155772080156)) (node (node (lf 11216124835161333678096) (lf 8560081958509419560968) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1794139) (lf 8560172052492199690288) (lf 1794139) (lf 1794139)) (lf 3260685) (lf 1753174))) (node (node (node (lf 5435957261) (lf 9150539929242110165056) (lf 5435957261) (lf 5435957261)) (node (lf 112713432342661) (lf 1071933684510752780) (lf 112713432342661) (lf 112713432342661)) (lf 107598678076773038304280644) (lf 3408225)) (node (node (lf 88521223348365) (lf 8855473095452583051340) (lf 88521223348365) (lf 88521223348365)) (node (lf 1053962173398212802) (lf 972878684648833046) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 7315693645) (lf 7379472334386467536924)) (node (node (lf 7181017131) (lf 5460866824533992112136) (lf 7181017131) (lf 7181017131)) (node (lf 120960776315028) (lf 1044953867785797668) (lf 120960776315028) (lf 120960776315028)) (lf 7986798679) (lf 131952938975276)) (node (node (lf 170432221659174) (lf 7969876220142187741192) (lf 170432221659174) (lf 170432221659174)) (node (lf 6241869901) (lf 999910180299456586) (lf 6241869901) (lf 6241869901)) (lf 3195173) (lf 128658296356966))))) (node (node (node (node (node (lf 548899) (lf 1917034) (lf 548899) (lf 548899)) (node (lf 4228210715) (lf 972852292208951304) (lf 4228210715) (lf 4228210715)) (node (lf 6241820749) (lf 999917876880851032) (lf 6241820749) (lf 6241820749)) (lf 3227943)) (node (node (lf 5436088337) (lf 117660629778496) (lf 5436088337) (lf 5436088337)) (node (lf 117111747289221) (lf 7010438369321756573716) (lf 117111747289221) (lf 117111747289221)) (lf 15571132612) (lf 3375461)) (node (node (lf 990879889489084564) (lf 136353133035596) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 44535388872717) (lf 7969849206241004863510) (lf 44535388872717) (lf 44535388872717)) (lf 15906726093) (lf 8264916049926136627228)) (node (node (lf 128654538801323) (lf 6493884492663606050824) (lf 128654538801323) (lf 128654538801323)) (node (lf 52232775720983) (lf 7969759143044550311974) (lf 52232775720983) (lf 52232775720983)) (lf 1693419988264583272) (lf 116561118134336))) (node (node (node (lf 13221601413) (lf 8412634126500250615852) (lf 13221601413) (lf 13221601413)) (node (lf 12886466734) (lf 7453151215494289850380) (lf 12886466734) (lf 12886466734)) (node (lf 105784551419033653416149022) (lf 8781695118660283990078) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522875)) (node (node (lf 14295408773) (lf 7896161336625625464904) (lf 14295408773) (lf 14295408773)) (node (lf 15503843523) (lf 765693303332306964) (lf 15503843523) (lf 15503843523)) (lf 62129454243913) (lf 3309935)) (node (node (lf 10805829783) (lf 128657088397396) (lf 10805829783) (lf 10805829783)) (node (lf 1062970472097415308) (lf 7969714100451206758426) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507192090855) (lf 7822320292945868685340)) (node (node (lf 1433647) (lf 5903651732698609958920) (lf 1433647) (lf 1433647)) (node (lf 66526426882121) (lf 7969786166841337839658) (lf 66526426882121) (lf 66526426882121)) (lf 2105565) (lf 1638472))) (node (node (node (lf 9887797121270329483268) (lf 123156845821996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 141300197695649) (lf 693631313797922828) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332690018385) (lf 1071978764487606352) (lf 53332690018385) (lf 53332690018385)) (lf 3391821)) (node (node (lf 5972959253) (lf 126457259802696) (lf 5972959253) (lf 5972959253)) (node (lf 48933703852041) (lf 8560172037099036901396) (lf 48933703852041) (lf 48933703852041)) (lf 136904835899593) (lf 3473785)) (node (node (lf 53330676293649) (lf 123159932829786) (lf 53330676293649) (lf 53330676293649)) (node (lf 53331750395977) (lf 7969849211738563002400) (lf 53331750395977) (lf 53331750395977)) (lf 62129454063665) (lf 8855392004271011168284)) (node (node (lf 12819226795) (lf 747672310303211528) (lf 12819226795) (lf 12819226795)) (node (lf 123709622509769) (lf 855785096081817648) (lf 123709622509769) (lf 123709622509769)) (lf 3482023) (lf 128657088397396))) (node (node (node (lf 1216014783430770704) (lf 7896125303430559924288) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 55531042054213) (lf 8560081960708442816524) (lf 55531042054213) (lf 55531042054213)) (lf 1153045214564909216) (lf 3359063)) (node (node (lf 33537319477275) (lf 8412697194487219961932) (lf 33537319477275) (lf 33537319477275)) (node (lf 12175328513094859710530) (lf 6494019608349008805910) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 1071986469458493610) (lf 116558702215196)) (node (node (lf 2886000675) (lf 131956697071716) (lf 2886000675) (lf 2886000675)) (node (lf 51132995625029) (lf 1044931877552914468) (lf 51132995625029) (lf 51132995625029)) (lf 1153054011597586608) (lf 131951865233436)) (node (node (lf 132504104607917) (lf 972878683709308936) (lf 132504104607917) (lf 132504104607917)) (node (lf 12765561280206010400794) (lf 909831590682116158) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3244303) (lf 1785946)))) (node (node (node (node (lf 1089541) (lf 7527136367765052981292) (lf 1089541) (lf 1089541)) (node (lf 172627486654490) (lf 8560262102494514708488) (lf 172627486654490) (lf 172627486654490)) (node (lf 14832853205) (lf 1071978769453793374) (lf 14832853205) (lf 14832853205)) (lf 3195179)) (node (node (lf 11879456909) (lf 8486511185782886891584) (lf 11879456909) (lf 11879456909)) (node (lf 7822338331541218279556) (lf 8559964871516177481748) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 61029942616103) (lf 3506533)) (node (node (lf 1302559) (lf 9150548947436481200212) (lf 1302559) (lf 1302559)) (node (lf 100344827939109294114897932) (lf 882787995705966614) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16175177901) (lf 9150359765465805717532)) (node (node (lf 26941055131685) (lf 5534689829625983565832) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610110881943) (lf 909828290939273254) (lf 122610110881943) (lf 122610110881943)) (lf 141303956054201) (lf 125357211287616))) (node (node (node (lf 4899086345) (lf 7896161321232462676012) (lf 4899086345) (lf 4899086345)) (node (lf 12819218590) (lf 8559955859918876213260) (lf 12819218590) (lf 12819218590)) (node (lf 123710025195727) (lf 1044942872669454404) (lf 123710025195727) (lf 123710025195727)) (lf 3440961)) (node (node (lf 1294487) (lf 8265105225299742343240) (lf 1294487) (lf 1294487)) (node (lf 126457663258818) (lf 6494019607249497178132) (lf 126457663258818) (lf 126457663258818)) (lf 66527500738633) (lf 3457393)) (node (node (lf 12819095707) (lf 8265123247394833252438) (lf 12819095707) (lf 12819095707)) (node (lf 7449747535) (lf 999900282681540634) (lf 7449747535) (lf 7449747535)) (lf 132507192058031) (lf 8265060165114212745244)) (node (node (lf 7449485359) (lf 828750301493461000) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769429) (lf 101166478917674) (lf 66526963769429) (lf 66526963769429)) (lf 17249018081) (lf 123158993305676))) (node (node (node (lf 95118293049477) (lf 126455380754476) (lf 95118293049477) (lf 95118293049477)) (node (lf 1153027620231119008) (lf 720652911562194956) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 12986944728738600517712) (lf 3178833)) (node (node (lf 1269787) (lf 136352864600136) (lf 1269787) (lf 1269787)) (node (lf 14564270277) (lf 8560262109091584475156) (lf 14564270277) (lf 14564270277)) (lf 1080992019110461640) (lf 3219847)) (node (node (lf 123708011454623) (lf 136354072559706) (lf 123708011454623) (lf 123708011454623)) (node (lf 101553901350691461298487368) (lf 7969876233336327274528) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 132507192107241) (lf 8265123215508996046876)) (node (node (lf 16040583343) (lf 828755799051681800) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930389) (lf 1044936280431722544) (lf 136904298930389) (lf 136904298930389)) (lf 3211529) (lf 119861129461846))) (node (node (node (lf 1433759) (lf 8486421113790339317824) (lf 1433759) (lf 1433759)) (node (lf 117111478853827) (lf 101164465651724) (lf 117111478853827) (lf 117111478853827)) (lf 7181492323) (lf 3391835)) (node (node (lf 18143888187405) (lf 8634085144969901506636) (lf 18143888187405) (lf 18143888187405)) (node (lf 129207314784459) (lf 828759098526138390) (lf 129207314784459) (lf 129207314784459)) (lf 7584194667) (lf 125354795368476)) (node (node (lf 1324114368627269666) (lf 9150666050922397696102) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 102762974726246480931749908) (lf 130854232637476) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1666396741098553426) (lf 116559775957036)) (node (node (lf 1080969475564880044) (lf 7231979435594699227144) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122060556427466) (lf 1044939579503476798) (lf 122060556427466) (lf 122060556427466)) (lf 3490073) (lf 131956428636256)))) (node (node (node (node (lf 1409392645) (lf 8412580083304722071596) (lf 1409392645) (lf 1409392645)) (node (lf 4362575917) (lf 5903624713299868942348) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 8560172060188781084734) (lf 15101305037) (lf 15101305037)) (lf 3244337)) (node (node (lf 792721505079361672) (lf 126456722931776) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8412670172896167501956) (lf 693635711844433940) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15638257831) (lf 3342697)) (node (node (lf 6375612447) (lf 8412724220483030745172) (lf 6375612447) (lf 6375612447)) (node (lf 121509793849485) (lf 7969903249436533407766) (lf 121509793849485) (lf 121509793849485)) (lf 8855504637150434525356) (lf 7896071240443822080028)) (node (node (lf 26941055082509) (lf 7010429355525432049672) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 1044936279760633894) (lf 1777753) (lf 1777753)) (lf 140754200232120) (lf 116561655005256))) (node (node (node (lf 109960827576452) (lf 116559775957036) (lf 109960827576452) (lf 109960827576452)) (node (lf 1441187619047702560) (lf 6493929530858903093260) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 122610245099727) (lf 999910174259544138) (lf 122610245099727) (lf 122610245099727)) (lf 3195205)) (node (node (lf 14362591383) (lf 9150593976835685220424) (lf 14362591383) (lf 14362591383)) (node (lf 1646665) (lf 972878684514615316) (lf 1646665) (lf 1646665)) (lf 132506789404901) (lf 3391859)) (node (node (lf 14966841503) (lf 8855446079352376918102) (lf 14966841503) (lf 14966841503)) (node (lf 1695947) (lf 855785095008075808) (lf 1695947) (lf 1695947)) (lf 1080995317913796782) (lf 8855355975473992138780)) (node (node (lf 4228243495) (lf 765686706262540296) (lf 4228243495) (lf 4228243495)) (node (lf 8120901717) (lf 7453340383171314171946) (lf 8120901717) (lf 8120901717)) (lf 17248821441) (lf 131955086458956))) (node (node (node (lf 774704907479523460) (lf 131952938975276) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 5033730115) (lf 1044912086343516172) (lf 5033730115) (lf 5033730115)) (lf 123710025212065) (lf 3342673)) (node (node (lf 10604478619) (lf 8412670172889455689804) (lf 10604478619) (lf 10604478619)) (node (lf 14564270217) (lf 8191048005539336503318) (lf 14564270217) (lf 14564270217)) (lf 1925227) (lf 3441021)) (node (node (lf 123708011454609) (lf 9150666047623862812768) (lf 123708011454609) (lf 123708011454609)) (node (lf 101553901350691461298454544) (lf 8560262115688654241824) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 141303419363505) (lf 8412724189696705167388)) (node (node (lf 11215908654132681342992) (lf 8781415865796572561416) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1117012018962530504) (lf 7969849220534656024624) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3178765) (lf 128657222615126))) (node (node (node (lf 1187857) (lf 8412670166292385923136) (lf 1187857) (lf 1187857)) (node (lf 125908377182403) (lf 7969876222341210996748) (lf 125908377182403) (lf 125908377182403)) (lf 59930162520133) (lf 3318163)) (node (node (lf 88521223397525) (lf 9150611993433217990732) (lf 88521223397525) (lf 88521223397525)) (node (lf 1053955576194228418) (lf 882806692101259286) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 7584194661) (lf 136349911810076)) (node (node (lf 15436464295) (lf 855771897982861344) (lf 15436464295) (lf 15436464295)) (node (lf 119311307415701) (lf 972888576092618788) (lf 119311307415701) (lf 119311307415701)) (lf 8121147495) (lf 125355869110316)) (node (node (lf 1515669) (lf 8560145008904202862600) (lf 1515669) (lf 1515669)) (node (lf 1810525) (lf 972885284000301124) (lf 1810525) (lf 1810525)) (lf 3391773) (lf 131956697071716)))) (node (node (node (node (lf 9463472261) (lf 9150485875051465343020) (lf 9463472261) (lf 9463472261)) (node (lf 532543) (lf 6493920523659648335884) (lf 532543) (lf 532543)) (node (lf 14832738461) (lf 999903577189777470) (lf 14832738461) (lf 14832738461)) (lf 3522871)) (node (node (lf 5704491029) (lf 7896125307828606435400) (lf 5704491029) (lf 5704491029)) (node (lf 14430101705) (lf 7231844334202947633172) (lf 14430101705) (lf 14430101705)) (lf 62129454243941) (lf 3457387)) (node (node (lf 4228112407) (lf 123159530176596) (lf 4228112407) (lf 4228112407)) (node (lf 990904631520952460) (lf 8781623039076013375510) (lf 990904631520952460) (lf 990904631520952460)) (lf 61030076833871) (lf 8486367050803601473564)) (node (node (lf 129754184655018) (lf 828744803935240200) (lf 129754184655018) (lf 129754184655018)) (node (lf 5973401685) (lf 7969876236634862157862) (lf 5973401685) (lf 5973401685)) (lf 892989) (lf 126457259802696))) (node (node (node (lf 1155085) (lf 117659287601196) (lf 1155085) (lf 1155085)) (node (lf 141300197744825) (lf 7453160222693544607756) (lf 141300197744825) (lf 141300197744825)) (node (lf 1008928926708908190) (lf 8781623067663315697738) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162443)) (node (node (lf 2214780937) (lf 9150611991234194735176) (lf 2214780937) (lf 2214780937)) (node (lf 57730333745221) (lf 8560145015501272629268) (lf 57730333745221) (lf 57730333745221)) (lf 132506789404873) (lf 3375481)) (node (node (lf 4362346525) (lf 128657222615126) (lf 4362346525) (lf 4362346525)) (node (lf 1958095) (lf 1044936279357980704) (lf 1958095) (lf 1958095)) (lf 1974385) (lf 8265096193911231774748)) (node (node (lf 11879702695) (lf 6272640657369000624136) (lf 11879702695) (lf 11879702695)) (node (lf 8120901705) (lf 8560172049193664806954) (lf 8120901705) (lf 8120901705)) (lf 3318163) (lf 119860995244116))) (node (node (node (lf 918828892453707908) (lf 8265042170506912530496) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1663171) (lf 8560054939110678544396) (lf 1663171) (lf 1663171)) (lf 1153045214564942040) (lf 3424597)) (node (node (lf 14631026843) (lf 116561923440716) (lf 14631026843) (lf 14631026843)) (node (lf 128107668906121) (lf 765694402843934742) (lf 128107668906121) (lf 128107668906121)) (lf 13355929156955920744490) (lf 3383707)) (node (node (lf 1008911880453079184) (lf 9150621013826612281444) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5839151171) (lf 972870983906312228) (lf 5839151171) (lf 5839151171)) (lf 9445818464107210014896) (lf 8634103132980131954716)) (node (node (lf 106114751783085) (lf 8781442887394336833544) (lf 106114751783085) (lf 106114751783085)) (node (lf 51133398278171) (lf 1044931877553176624) (lf 51133398278171) (lf 51133398278171)) (lf 3293453) (lf 125358956118106))) (node (node (node (lf 2214731785) (lf 116561118134336) (lf 2214731785) (lf 2214731785)) (node (lf 125908377215173) (lf 8560262104693537964044) (lf 125908377215173) (lf 125908377215173)) (lf 107598678076773038304280612) (lf 3440993)) (node (node (lf 121506840682645) (lf 126457528238156) (lf 121506840682645) (lf 121506840682645)) (node (lf 1679437) (lf 999900282413105174) (lf 1679437) (lf 1679437)) (lf 7315693613) (lf 7527046286976412385308)) (node (node (lf 7181000739) (lf 5682227753418909384712) (lf 7181000739) (lf 7181000739)) (node (lf 118761551593620) (lf 1071975465952673828) (lf 118761551593620) (lf 118761551593620)) (lf 974951) (lf 136350985551916)) (node (node (lf 170432221659158) (lf 8560172030501967134728) (lf 170432221659158) (lf 170432221659158)) (node (lf 6241869853) (lf 118759604551760) (lf 6241869853) (lf 6241869853)) (lf 3227941) (lf 131956831289446))))) (node (node (node (node (node (lf 1161964990027153412) (lf 136355548954736) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 172627486801962) (lf 1044909887320621064) (lf 172627486801962) (lf 172627486801962)) (node (lf 6241820701) (lf 1044953873154637912) (lf 6241820701) (lf 6241820701)) (lf 3309863)) (node (node (lf 5436219409) (lf 8265123235300205346880) (lf 5436219409) (lf 5436219409)) (node (lf 125907840311429) (lf 7453160227091591118868) (lf 125907840311429) (lf 125907840311429)) (lf 15839568068) (lf 3391845)) (node (node (lf 990879889489084556) (lf 8265105231896812109908) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 100344827939109294114947140) (lf 8191210135125922136086) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906726061) (lf 8412490002516081475612)) (node (node (lf 15704883371) (lf 7231754255613330292744) (lf 15704883371) (lf 15704883371)) (node (lf 103367511432038939215151126) (lf 828759099599880230) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1693419988264583256) (lf 117660629778496))) (node (node (node (lf 13221666949) (lf 8633995055385167888428) (lf 13221666949) (lf 13221666949)) (node (lf 12886466718) (lf 666609716033650700) (lf 12886466718) (lf 12886466718)) (node (lf 12913153249393756454942) (lf 909834882237677636) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3350935)) (node (node (lf 116558702747780) (lf 8265096218100487585864) (lf 116558702747780) (lf 116558702747780)) (node (lf 15503909059) (lf 792714901499183124) (lf 15503909059) (lf 15503909059)) (lf 66527500755017) (lf 3342703)) (node (node (lf 12819112095) (lf 9150666041026793046100) (lf 12819112095) (lf 12819112095)) (node (lf 1695823) (lf 828753601236353050) (lf 1695823) (lf 1695823)) (lf 132507192090831) (lf 7896107269240841109532)) (node (node (lf 3288719403) (lf 828747002958528520) (lf 3288719403) (lf 3288719403)) (node (lf 5973401673) (lf 8560081977201117233194) (lf 5973401673) (lf 5973401673)) (lf 1941725) (lf 116561923440716))) (node (node (node (lf 95118293082253) (lf 8634103141776224976940) (lf 95118293082253) (lf 95118293082253)) (node (lf 141300197630113) (lf 7969687071156861091852) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690018337) (lf 8560289168072744091736) (lf 53332690018337) (lf 53332690018337)) (lf 3440973)) (node (node (lf 5972860937) (lf 128656283091016) (lf 5972860937) (lf 5972860937)) (node (lf 57729796874249) (lf 909808493958610964) (lf 57729796874249) (lf 57729796874249)) (lf 136905372803273) (lf 3506553)) (node (node (lf 87046201075363972919820304) (lf 125358956118106) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 62127843418185) (lf 8191210140623480274976) (lf 62127843418185) (lf 62127843418185)) (lf 13577312605488510992464) (lf 116558702215196)) (node (node (lf 16040452267) (lf 7969741112153366380552) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930391) (lf 882806693846089776) (lf 136904298930391) (lf 136904298930391)) (lf 3514795) (lf 131955623329876))) (node (node (node (lf 1302673) (lf 8043699256020504772672) (lf 1302673) (lf 1302673)) (node (lf 55531042086981) (lf 855785093665898508) (lf 55531042086981) (lf 55531042086981)) (lf 1153045214430691488) (lf 3408215)) (node (node (lf 51129505521691) (lf 8855419052257054507084) (lf 51129505521691) (lf 51129505521691)) (node (lf 120410416455883) (lf 828755799991205910) (lf 120410416455883) (lf 120410416455883)) (lf 129758144315562) (lf 117658213859356)) (node (node (lf 1315075282931302404) (lf 136354743648356) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 48933972254741) (lf 104465953177636) (lf 48933972254741) (lf 48933972254741)) (lf 974947) (lf 105564659515436)) (node (node (lf 132503030833297) (lf 999900281473581064) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610379350171) (lf 104465953325118) (lf 122610379350171) (lf 122610379350171)) (lf 3260687) (lf 125359358771296)))) (node (node (node (node (lf 872488965) (lf 7822284272944942678060) (lf 872488965) (lf 872488965)) (node (lf 532541) (lf 8560289124092278980616) (lf 532541) (lf 532541)) (node (lf 14832853197) (lf 1071984267011932264) (lf 14832853197) (lf 14832853197)) (lf 3309867)) (node (node (lf 10805715081) (lf 9150593972437638709312) (lf 10805715081) (lf 10805715081)) (node (lf 8412634141899923931268) (lf 8781325800401094754324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13208400242012188368994) (lf 3359079)) (node (node (lf 2214846491) (lf 117661971955796) (lf 2214846491) (lf 2214846491)) (node (lf 121509793849541) (lf 7969876227838769135638) (lf 121509793849541) (lf 121509793849541)) (lf 15906676941) (lf 94568469331996)) (node (node (lf 26941055131661) (lf 5682263782215928414216) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564384919) (lf 101166210482214) (lf 14564384919) (lf 14564384919)) (lf 136904835801273) (lf 126456722931776))) (node (node (node (lf 1188989885118226436) (lf 8265096202707324796972) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1581121) (lf 8781316788803793485836) (lf 1581121) (lf 1581121)) (node (lf 123710025195679) (lf 8191327254005001420868) (lf 123710025195679) (lf 123710025195679)) (lf 3473729)) (node (node (lf 14362591383) (lf 9150548940839411433544) (lf 14362591383) (lf 14362591383)) (node (lf 126458200129730) (lf 7969759133148945661972) (lf 126458200129730) (lf 126458200129730)) (lf 66528037642313) (lf 3482023)) (node (node (lf 14966579355) (lf 119861129461846) (lf 14966579355) (lf 14966579355)) (node (lf 6375989323) (lf 8191210137324945391642) (lf 6375989323) (lf 6375989323)) (lf 131407411994831) (lf 8412634117704157593628)) (node (node (lf 3154468903) (lf 720650712538939400) (lf 3154468903) (lf 3154468903)) (node (lf 6510288981) (lf 972878685991010346) (lf 6510288981) (lf 6510288981)) (lf 17249018049) (lf 125358016593996))) (node (node (node (lf 112710479093893) (lf 8855491092258906521644) (lf 112710479093893) (lf 112710479093893)) (node (lf 1153027620231053472) (lf 7969714092754625363980) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 12986944728738600517664) (lf 3211601)) (node (node (lf 6107144219) (lf 7896161338824648720460) (lf 6107144219) (lf 6107144219)) (node (lf 15638012101) (lf 8781623037976501747732) (lf 15638012101) (lf 15638012101)) (lf 1117020816129425608) (lf 3375485)) (node (node (lf 106113677893777) (lf 125359358771296) (lf 106113677893777) (lf 106113677893777)) (node (lf 101553310987325458780586000) (lf 8560172043696106668064) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 132507192107185) (lf 8412697168098940895260)) (node (node (lf 8781505959783715651750) (lf 7231889363602151653384) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 136903762026697) (lf 1071957878195994672) (lf 136903762026697) (lf 136903762026697)) (lf 3227913) (lf 123159664394326))) (node (node (node (lf 1695903) (lf 112163071557696) (lf 1695903) (lf 1695903)) (node (lf 125907571876035) (lf 972878683977744396) (lf 125907571876035) (lf 125907571876035)) (lf 7181459523) (lf 3440987)) (node (node (lf 33537319477261) (lf 123158993305676) (lf 33537319477261) (lf 33537319477261)) (node (lf 129207314800843) (lf 7010555464011580047382) (lf 129207314800843) (lf 129207314800843)) (lf 7315742821) (lf 126454307012636)) (node (node (lf 1425575) (lf 136355146301546) (lf 1425575) (lf 1425575)) (node (lf 102762974726248130400518164) (lf 972881979022753828) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 991349) (lf 117659287601196)) (node (node (lf 1080961229026328720) (lf 855758701360300040) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122060556427418) (lf 1071961177267748926) (lf 122060556427418) (lf 122060556427418)) (lf 3522841) (lf 136354475212896)))) (node (node (node (node (lf 2483134469) (lf 8486367059599694495788) (lf 2483134469) (lf 2483134469)) (node (lf 4362575901) (lf 666609713080860684) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 8781532989073698357310) (lf 15101304989) (lf 15101304989)) (lf 3309873)) (node (node (lf 1812127763) (lf 128655746220096) (lf 1812127763) (lf 1812127763)) (node (lf 13893181635) (lf 7969687075554907602964) (lf 13893181635) (lf 13893181635)) (lf 16040911015) (lf 3359083)) (node (node (lf 2080595991) (lf 8486511196778003169364) (lf 2080595991) (lf 2080595991)) (node (lf 121509793800333) (lf 972859988790345750) (lf 121509793800333) (lf 121509793800333)) (lf 1957999) (lf 8043645193033766928412)) (node (node (lf 97318390292621) (lf 7969660047360073564168) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287348821) (lf 1071957877524906022) (lf 53332287348821) (lf 53332287348821)) (lf 136904768684216) (lf 117661166649416))) (node (node (node (lf 13422895236) (lf 8265105209906579554348) (lf 13422895236) (lf 13422895236)) (node (lf 1441187618913386528) (lf 828744804203675660) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122610245099679) (lf 1071967769371213898) (lf 122610245099679) (lf 122610245099679)) (lf 3227973)) (node (node (lf 2214780949) (lf 123158724870216) (lf 2214780949) (lf 2214780949)) (node (lf 48933703852101) (lf 7231979442191768993812) (lf 48933703852101) (lf 48933703852101)) (lf 136904835916005) (lf 3424627)) (node (node (lf 8191210140627843104918) (lf 9150593984532266614870) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14966972619) (lf 882806692772347936) (lf 14966972619) (lf 14966972619)) (lf 1080995317913600174) (lf 112160655638556)) (node (node (lf 7449468967) (lf 792708304429416456) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769417) (lf 8560145027595900534826) (lf 66526963769417) (lf 66526963769417)) (lf 1157561459784024256) (lf 136353133035596))) (node (node (node (lf 918820095555379332) (lf 136350985551916) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 5570601027) (lf 828753600296828940) (lf 5570601027) (lf 5570601027)) (lf 123710025179297) (lf 3342675)) (node (node (lf 119857371906203) (lf 8486457149184428113996) (lf 119857371906203) (lf 119857371906203)) (node (lf 15638012041) (lf 828750302432985110) (lf 15638012041) (lf 15638012041)) (lf 61030076604459) (lf 3473789)) (node (node (lf 864779649745649808) (lf 131956428636256) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5839167571) (lf 101166210138148) (lf 5839167571) (lf 5839167571)) (lf 132507057856689) (lf 8486511165991677591580)) (node (node (lf 11216124826914795126800) (lf 828759097586614280) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1117015867454570696) (lf 8560145030894435418160) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3195149) (lf 131955757547606))) (node (node (node (lf 1140957193) (lf 8486457142587358347328) (lf 1140957193) (lf 1140957193)) (node (lf 117111747322053) (lf 909804095912099852) (lf 117111747322053) (lf 117111747322053)) (lf 59930430971973) (lf 3342687)) (node (node (lf 88521223397517) (lf 125358016593996) (lf 88521223397517) (lf 88521223397517)) (node (lf 1053962173398221003) (lf 909828289865531414) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 7584194637) (lf 1277980)) (node (node (lf 15436464295) (lf 87968782614560) (lf 15436464295) (lf 15436464295)) (node (lf 121510330671253) (lf 127550328799268) (lf 121510330671253) (lf 121510330671253)) (lf 8121147479) (lf 126455380754476)) (node (node (lf 1507476) (lf 7453367386077380771848) (lf 1507476) (lf 1507476)) (node (lf 6510321755) (lf 1044942878038360132) (lf 6510321755) (lf 6510321755)) (lf 3440925) (lf 136354743648356)))) (node (node (node (node (lf 10000343173) (lf 109962706092076) (lf 10000343173) (lf 10000343173)) (node (lf 4362592287) (lf 828743704692031500) (lf 4362592287) (lf 4362592287)) (node (lf 8265136760400524181660) (lf 1044939574134571070) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3359035)) (node (node (lf 10537312389) (lf 8265060189303468556360) (lf 10537312389) (lf 10537312389)) (node (lf 15503843529) (lf 720657309608706068) (lf 15503843529) (lf 15503843529)) (lf 66527500755045) (lf 3162479)) (node (node (lf 6375596055) (lf 8634103163766457532500) (lf 6375596055) (lf 6375596055)) (node (lf 1062962225558880396) (lf 7010483408616565243930) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 110620845065368920025317422) (lf 8855301932278463594524)) (node (node (lf 1062946280693907596) (lf 7010438362724686807048) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287348809) (lf 972868784883367974) (lf 53332287348809) (lf 53332287348809)) (lf 761917) (lf 128656283091016))) (node (node (node (lf 42334217805837) (lf 119858310889516) (lf 42334217805837) (lf 42334217805837)) (node (lf 106115691323553) (lf 675616915288408076) (lf 106115691323553) (lf 106115691323553)) (node (lf 1008928926440472734) (lf 8781650089261079969866) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3195211)) (node (node (lf 5972959255) (lf 125357748158536) (lf 5972959255) (lf 5972959255)) (node (lf 48933166948361) (lf 7453367392674450538516) (lf 48933166948361) (lf 48933166948361)) (lf 136904835915977) (lf 3408249)) (node (node (lf 6509830173) (lf 9150666042126304673878) (lf 6509830173) (lf 6509830173)) (node (lf 16040845519) (lf 1071957877122252832) (lf 16040845519) (lf 16040845519)) (lf 62129856913489) (lf 8412670146501176623132)) (node (node (lf 12819243183) (lf 828753600028393480) (lf 12819243183) (lf 12819243183)) (node (lf 123709622509781) (lf 1044928579018293290) (lf 123709622509781) (lf 123709622509781)) (lf 3326211) (lf 123159530176596))) (node (node (node (lf 647185) (lf 9150485886046581620800) (lf 647185) (lf 647185)) (node (lf 1613893) (lf 828759097855049740) (lf 1613893) (lf 1613893)) (lf 1013431976714764448) (lf 3473749)) (node (node (lf 1286173) (lf 8265105227498765598796) (lf 1286173) (lf 1286173)) (node (lf 1044953874296242312) (lf 792716001010810902) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 131407411765419) (lf 94568469331996)) (node (node (lf 1008911880453062800) (lf 8855491123045232099428) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5839151123) (lf 1044928579017981988) (lf 5839151123) (lf 5839151123)) (lf 1085498367919587504) (lf 125354795368476)) (node (node (lf 132503030849709) (lf 855785093397463048) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909840411) (lf 8560262124484747264048) (lf 52232909840411) (lf 52232909840411)) (lf 3326221) (lf 126458467762266))) (node (node (node (lf 3288473609) (lf 8265105220901695832128) (lf 3288473609) (lf 3288473609)) (node (lf 117111478853765) (lf 5903633724897170210836) (lf 117111478853765) (lf 117111478853765)) (lf 130307766132933) (lf 3473761)) (node (node (lf 121506840682637) (lf 8855491109851092566092) (lf 121506840682637) (lf 121506840682637)) (node (lf 44535388921925) (lf 1044936278686892054) (lf 44535388921925) (lf 44535388921925)) (lf 7315497005) (lf 7822194192156302082076)) (node (node (lf 10994736874783114616866) (lf 5903588682303826657288) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 120960574849172) (lf 1071978764487606308) (lf 120960574849172) (lf 120960574849172)) (lf 974935) (lf 1409068)) (node (node (lf 170432221462550) (lf 8781532959386884407304) (lf 170432221462550) (lf 170432221462550)) (node (lf 6510321749) (lf 122058139484240) (lf 6510321749) (lf 6510321749)) (lf 3309861) (lf 136354877866086))))) (node (node (node (node (node (lf 1597573) (lf 1966192) (lf 1597573) (lf 1597573)) (node (lf 172627486801946) (lf 1071931485487497224) (lf 172627486801946) (lf 172627486801946)) (node (lf 6241755165) (lf 1071975470918910040) (lf 6241755165) (lf 6241755165)) (lf 3326247)) (node (node (lf 9731940489) (lf 119859653066816) (lf 9731940489) (lf 9731940489)) (node (lf 125908377182341) (lf 675621313334919188) (lf 125908377182341) (lf 125908377182341)) (lf 129757943210180) (lf 3424613)) (node (node (lf 990878240020267148) (lf 8412679184486756958292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 100344827939109294114947084) (lf 8560145016600784257046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16175177957) (lf 8633850931400998748188)) (node (node (lf 15704899755) (lf 7453115184498247565320) (lf 15704899755) (lf 15704899755)) (node (lf 12618104419557713788950) (lf 855785095410728998) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1693419988130267224) (lf 119859653066816))) (node (node (node (lf 882786900221427845) (lf 8855355984270085161004) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 105565935485086) (lf 7969660049559096819724) (lf 105565935485086) (lf 105565935485086)) (node (lf 12913153249393488019486) (lf 7969903274725300846660) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3375425)) (node (node (lf 253975) (lf 9150539933640156676168) (lf 253975) (lf 253975)) (node (lf 15503909071) (lf 855765297221894164) (lf 15503909071) (lf 15503909071)) (lf 66528037642341) (lf 3375473)) (node (node (lf 14966595743) (lf 131955623329876) (lf 14966595743) (lf 14966595743)) (node (lf 5436465227) (lf 855785094605422618) (lf 5436465227) (lf 5436465227)) (lf 132507192090799) (lf 109961632350236)) (node (node (lf 3288719399) (lf 7969687068957837836296) (lf 3288719399) (lf 3288719399)) (node (lf 8120901719) (lf 855785095679164458) (lf 8120901719) (lf 8120901719)) (lf 17181802716) (lf 117661435084876))) (node (node (node (lf 112710479126669) (lf 8855464070661142249516) (lf 112710479126669) (lf 112710479126669)) (node (lf 869299194036617376) (lf 7010483400919983849484) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332689952801) (lf 8781695132953935151192) (lf 53332689952801) (lf 53332689952801)) (lf 3457357)) (node (node (lf 5972959241) (lf 9150666034429723279432) (lf 5972959241) (lf 5972959241)) (node (lf 57730333745161) (lf 7969903248337021779988) (lf 57730333745161) (lf 57730333745161)) (lf 9150666052579048063176) (lf 3539321)) (node (node (lf 106113677910173) (lf 128657491050586) (lf 106113677910173) (lf 106113677910173)) (node (lf 62128917192781) (lf 8560145022098342395936) (lf 62128917192781) (lf 62128917192781)) (lf 13577312605488510992432) (lf 8265105201110486532124)) (node (node (lf 12819226791) (lf 8781397851398063046664) (lf 12819226791) (lf 12819226791)) (node (lf 136903762043081) (lf 101166881570864) (lf 136903762043081) (lf 136903762043081)) (lf 3547567) (lf 136353669906516))) (node (node (node (lf 1433745) (lf 8265060184905422045248) (lf 1433745) (lf 1433745)) (node (lf 97926681079912863791333380) (lf 882806691430170636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6913040483) (lf 3424599)) (node (node (lf 15944730714125) (lf 119860458373196) (lf 15944730714125) (lf 15944730714125)) (node (lf 120410282221763) (lf 7453250300183650320406) (lf 120410282221763) (lf 120410282221763)) (lf 130857655943338) (lf 119857237147676)) (node (node (lf 10773348923200854310916) (lf 8855491124144743727206) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 102762974726248130400632900) (lf 111063023042596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974931) (lf 109962706092076)) (node (node (lf 132504104607889) (lf 1044936277747367944) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510733373595) (lf 972881985465417790) (lf 121510733373595) (lf 121510733373595)) (lf 3293455) (lf 126458870415456)))) (node (node (node (node (lf 2483101701) (lf 7896071249239915102252) (lf 2483101701) (lf 2483101701)) (node (lf 499757) (lf 5534689831825006821388) (lf 499757) (lf 499757)) (node (lf 14832853149) (lf 882809985938522174) (lf 14832853149) (lf 14832853149)) (lf 3178801)) (node (node (lf 11879456905) (lf 123158187999296) (lf 11879456905) (lf 11879456905)) (node (lf 8412670170696942895236) (lf 7010456383720266088468) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040927463) (lf 3457383)) (node (node (lf 2214846487) (lf 8265123246295321624660) (lf 2214846487) (lf 2214846487)) (node (lf 130305886871749) (lf 8560172038198548529174) (lf 130305886871749) (lf 130305886871749)) (lf 15906676909) (lf 7527136358968959959068)) (node (node (lf 59926672416811) (lf 5903624711100845686792) (lf 59926672416811) (lf 59926672416811)) (node (lf 14967038103) (lf 972878685722574886) (lf 14967038103) (lf 14967038103)) (lf 140754200363224) (lf 1572928))) (node (node (node (lf 9664798852) (lf 8412670155297269645356) (lf 9664798852) (lf 9664798852)) (node (lf 35738356162593) (lf 675616912335618060) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025162959) (lf 8560262135479863541828) (lf 123710025162959) (lf 123710025162959)) (lf 3522881)) (node (node (lf 1753239) (lf 117661166649416) (lf 1753239) (lf 1753239)) (node (lf 126458200178888) (lf 855785094202769428) (lf 126458200178888) (lf 126458200178888)) (lf 13282160193960349040712) (lf 3506545)) (node (node (lf 12819095703) (lf 8412724221582542372950) (lf 12819095703) (lf 12819095703)) (node (lf 7449731147) (lf 8560262112390119358490) (lf 7449731147) (lf 7449731147)) (lf 131407411994799) (lf 8486421093999130017820)) (node (node (lf 4228243499) (lf 7969714090555602108424) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865737) (lf 999900283755282474) (lf 66526426865737) (lf 66526426865737)) (lf 17248952545) (lf 126457528238156))) (node (node (node (lf 112711552835717) (lf 9150638997438796218412) (lf 112711552835717) (lf 112711552835717)) (node (lf 1153027619828400288) (lf 855760899175383052) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 12986944728738332016672) (lf 3244369)) (node (node (lf 10404368998033204142098) (lf 8043735291414593568844) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 13490495625) (lf 828747003898052630) (lf 13490495625) (lf 13490495625)) (lf 1117024664621465800) (lf 3391869)) (node (node (lf 123705863938193) (lf 126458870415456) (lf 123705863938193) (lf 123705863938193)) (node (lf 101553901283135817486237712) (lf 909815091028377632) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 141303419363561) (lf 8855419025868775440412)) (node (node (lf 1450033) (lf 765686708812726280) (lf 1450033) (lf 1450033)) (node (lf 136904298930377) (lf 7231979457584931782704) (lf 136904298930377) (lf 136904298930377)) (lf 3293449) (lf 125358687682646))) (node (node (node (lf 1695919) (lf 7896161332227578953792) (lf 1695919) (lf 1695919)) (node (lf 117111747289283) (lf 1071957875780075532) (lf 117111747289283) (lf 117111747289283)) (lf 1876069) (lf 3244383)) (node (node (lf 85837127537679366701088780) (lf 8634103159368411021388) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129207314768067) (lf 8560081966206000955414) (lf 129207314768067) (lf 129207314768067)) (lf 7315742797) (lf 128653330300956)) (node (node (lf 15436464295) (lf 136355548954736) (lf 15436464295) (lf 15436464295)) (node (lf 121510599237829) (lf 972885277557686308) (lf 121510599237829) (lf 121510599237829)) (lf 958565) (lf 119858310889516)) (node (node (lf 1080969475564880016) (lf 7969849198544423469064) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 120960977551514) (lf 909834889216999492) (lf 120960977551514) (lf 120960977551514)) (lf 3195163) (lf 1835104)))) (node (node (node (node (lf 4630618117) (lf 105564659515436) (lf 4630618117) (lf 4630618117)) (node (lf 4094009373) (lf 6124985642184786214924) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 8560199081786545356862) (lf 14832804045) (lf 14832804045)) (lf 3326257)) (node (node (lf 5570256915) (lf 136352327729216) (lf 5570256915) (lf 5570256915)) (node (lf 14430052547) (lf 6272613642368306118676) (lf 14430052547) (lf 14430052547)) (lf 130857454854310) (lf 3391851)) (node (node (lf 4228112411) (lf 8855446078252865290324) (lf 4228112411) (lf 4228112411)) (node (lf 130305886822541) (lf 1044917583902015510) (lf 130305886822541) (lf 130305886822541)) (lf 62129856929895) (lf 8265006121918684200988)) (node (node (lf 130304007577741) (lf 8559955857719852957704) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106603593) (lf 7969849215037097885734) (lf 48934106603593) (lf 48934106603593)) (lf 1153058409375531192) (lf 123158724870216))) (node (node (node (lf 13422952585) (lf 8412679162496524402732) (lf 13422952585) (lf 13422952585)) (node (lf 106115691389105) (lf 7010438364923710062604) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708973774) (lf 8191327257303536304202) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3457353)) (node (node (lf 1543675913) (lf 8486529204579442917448) (lf 1543675913) (lf 1543675913)) (node (lf 57729796874309) (lf 7969849205141493235732) (lf 57729796874309) (lf 57729796874309)) (lf 128108608659657) (lf 3506547)) (node (node (lf 1318945) (lf 123159664394326) (lf 1318945) (lf 1318945)) (node (lf 16040714443) (lf 972878685319921696) (lf 16040714443) (lf 16040714443)) (lf 1080995317645164718) (lf 7896161312436369653788)) (node (node (lf 7449600047) (lf 855758700152127496) (lf 7449600047) (lf 7449600047)) (node (lf 6510288969) (lf 8781505956480817807402) (lf 6510288969) (lf 6510288969)) (lf 3195139) (lf 1671244))) (node (node (node (lf 918828891648401540) (lf 7822320312737077985344) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1614019) (lf 7010528436916257636364) (lf 1614019) (lf 1614019)) (lf 123709890961569) (lf 3375445)) (node (node (lf 119857371906203) (lf 8634031101774372962380) (lf 119857371906203) (lf 119857371906203)) (node (lf 119310502109321) (lf 7969714098252183502870) (lf 119310502109321) (lf 119310502109321)) (lf 13355938164705535475786) (lf 3506557)) (node (node (lf 1008894837821505680) (lf 136354475212896) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6107603027) (lf 101166478606372) (lf 6107603027) (lf 6107603027)) (lf 141303419314353) (lf 8634085118581622439964)) (node (node (lf 91882494649641645491191824) (lf 7453277314084833198088) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1117015867454554312) (lf 7969876242132420296752) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3244301) (lf 136353804124246))) (node (node (node (lf 3288473613) (lf 8855392024062220468288) (lf 3288473613) (lf 3288473613)) (node (lf 125907840344261) (lf 8781559983183671934988) (lf 125907840344261) (lf 125907840344261)) (lf 57731139018789) (lf 3375457)) (node (node (lf 121506572230797) (lf 8634112166567665778764) (lf 121506572230797) (lf 121506572230797)) (node (lf 1053962173263995074) (lf 101165136740374) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 7584194605) (lf 7084324429206577840156)) (node (node (lf 1400875) (lf 12348989520) (lf 1400875) (lf 1400875)) (node (lf 120960776315076) (lf 999917870841004068) (lf 120960776315076) (lf 120960776315076)) (lf 991351) (lf 128654404042796)) (node (node (lf 4228177943) (lf 882780299124572168) (lf 4228177943) (lf 4228177943)) (node (lf 6241869909) (lf 111063023091786) (lf 6241869909) (lf 6241869909)) (lf 3277089) (lf 1867876)))) (node (node (node (node (lf 13221568645) (lf 7822338316140471222316) (lf 13221568645) (lf 13221568645)) (node (lf 516127) (lf 7010429357724455305228) (lf 516127) (lf 516127)) (node (lf 1826911) (lf 8191327250706466537534) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 117108525670533) (lf 8633995070778330677320) (lf 117108525670533) (lf 117108525670533)) (node (lf 15503909065) (lf 7969714097152671875092) (lf 15503909065) (lf 15503909065)) (lf 57731273498697) (lf 3260783)) (node (node (lf 6375858207) (lf 125358553464916) (lf 6375858207) (lf 6375858207)) (node (lf 1062970472097464460) (lf 7231844337501482516506) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 13503521126143666798638) (lf 105563585773596)) (node (node (lf 129753983303820) (lf 7969669054559328321544) (lf 129753983303820) (lf 129753983303820)) (node (lf 66526963769431) (lf 8560262118987189125158) (lf 66526963769431) (lf 66526963769431)) (lf 1711431637323710524) (lf 131954818023496))) (node (node (node (lf 9887652997286160605188) (lf 8412724198492798189612) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 106115288670369) (lf 7010456379322219577356) (lf 106115288670369) (lf 106115288670369)) (node (lf 1004422578034032798) (lf 1044953867785797712) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244363)) (node (node (lf 5972877321) (lf 8855473093253559795784) (lf 5972877321) (lf 5972877321)) (node (lf 57729259970569) (lf 882786896194338836) (lf 57729259970569) (lf 57729259970569)) (lf 136905372803301) (lf 3424633)) (node (node (lf 53330676293661) (lf 131955757547606) (lf 53330676293661) (lf 53330676293661)) (node (lf 62127843434569) (lf 7231979448788838760480) (lf 62127843434569) (lf 62127843434569)) (lf 62129856913457) (lf 8486457122796149047324)) (node (node (lf 16040468655) (lf 7231871349203642138632) (lf 16040468655) (lf 16040468655)) (node (lf 119311441764553) (lf 8560262121186212380714) (lf 119311441764553) (lf 119311441764553)) (lf 3350935) (lf 125358553464916))) (node (node (node (lf 385055) (lf 109964048269376) (lf 385055) (lf 385055)) (node (lf 46734412161093) (lf 7010555458514021908492) (lf 46734412161093) (lf 46734412161093)) (lf 9445746397716005191840) (lf 3490133)) (node (node (lf 18143888236565) (lf 117661435084876) (lf 18143888236565) (lf 18143888236565)) (node (lf 1663051) (lf 855766396733521942) (lf 1663051) (lf 1663051)) (lf 130857723322570) (lf 105563585773596)) (node (node (lf 2617548835) (lf 128658162139236) (lf 2617548835) (lf 2617548835)) (node (lf 102157552558725185994768402) (lf 855780690384781348) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1153054011731837104) (lf 126454307012636)) (node (node (lf 132504104607919) (lf 882806691161735176) (lf 132504104607919) (lf 132504104607919)) (node (lf 12765570287955625001034) (lf 8781650074967428808752) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3162383) (lf 131956025983066))) (node (node (node (lf 5435957257) (lf 8412679173491640680512) (lf 5435957257) (lf 5435957257)) (node (lf 125907571875973) (lf 6272568606372032331796) (lf 125907571875973) (lf 125907571875973)) (lf 129757943210180) (lf 3490145)) (node (node (lf 121506572181645) (lf 128656551526476) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535388921869) (lf 1071957876451164182) (lf 44535388921869) (lf 44535388921869)) (lf 16175177963) (lf 7895981168451274506268)) (node (node (lf 129204361732267) (lf 630578717038575624) (lf 129204361732267) (lf 129204361732267)) (node (lf 990910679573102740) (lf 828755801064947750) (lf 990910679573102740) (lf 990910679573102740)) (lf 2039929) (lf 109964048269376)) (node (node (lf 16711688377) (lf 909801896888844296) (lf 16711688377) (lf 16711688377)) (node (lf 6510321741) (lf 127555697705040) (lf 6510321741) (lf 6510321741)) (lf 3162407) (lf 1884262))))))
set_option maxRecDepth 524288 in
private def p22946 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x169a6a2c41306312bd657a8be29a8709142d34d418482169a69fc1ed0b62092a69ec2cd055529de1958a769a770ca43404d39825e01c22abc5570b4d34de09880aa9a6b140c2724d33837e07a2698c1bf0aa207b2697c06b02a934b628485a69a03105c2d34c69826631a267cc3bf0c351496292807098d3072c6344ceb86720e3c1574ce389fe139261dc339055130de61d8331186d338629d84ca995f0c0c02042d985b200d263ac41706f1089e0338065044d1b6e12b828a8db31a0467c46d7839614da36ac06504551b4e19d86d184ae0aaa305c1a50c1605f2366c4f30d351b2e28185a68d93095c14646c18b3e18bc11946b9834e01dc00a8193195d1ad603f8d008d5b0ca467046a58352338a351c41b18e90db62b8836c86d715c41b543698ae20da22c1c56d0b05161e2b6858686cf15c41b344798ade11e223dc56f08f51a7636086b48ccf1b0433346878d821a1a34dc6d10d99190e36886428be71b442f945fb8d7217ea340c6c919d518ee364869c8c631b2431d462f8c6218ba311c6310c4517b631885ec8cff1a0433f465f8d02197a324c6810c9118e634086388d2b1ab434d468f8d5a1a3a323c6ad0c8d18de35686368d131ab434445bd8db616f2346c6db0d29189636d868c86bf18941af46a18c4a1a92349c6250d2519d631286748ca7189432946738ce61a8a348c6730d2117f633985fc8ce31a8433845f78d4217da2dbc6cb0b6d18ce36586328bf31b2c2fc459f8db2167a367c6d70b3d1b36367859e8d6f1b342cf46b18daa167a32ac6d30b3d15ae35b856a8b7b1ac42b5435f8caa0d7a002c5bd000916de2db8004992710646494c818b523202635c25b18d5318e00f8c629a5716bc2b14d298b663142693c3c70b1d349609180aa9a47144418c4d21824e11540ab4af5971607dc57a4d1f80ee064c00a803e9a3b048c0384d1b800e0aaa68cc49302dd328e0e2853880c7018c2a08ca29a2f0ce403845e58bca018a68accbb0085344e16780329a23023c0384039803e00e2687c1bf067601c265fc01b197d34362a0834e9a17145c40348c9858a232231ec6cb0c79177e0dc80708003018c2ef86c90b9200b40008caa9a1302440ab4d0780460152682c541100d340e0dd80709a030ae41a64cff80d207ba67ec00d00851d7e28b875e99f706b467445e38bc6018a67cc64b069d33de0e281868bc7178c67ac5cd005917a62f4806299e7008c0294cf1888e3172677c271090933b60e8878e99d7177c0314ce982c632aa651cca303b132ae655816a98e331c40ec4ce781420df2359c6d10d6615aa672c2570551338e11781d899c3111c1a94cc7837a331a306c6730c19337e0df85388c6b1ae431a4cbb9976018a62ec06306a631742ef4cdd837e156266dc62b046933661fa835908420f8266bc1a1033e06e40c3461f8da2187a632c01d18c9335632986250bb918ae35f862a8b7f16fc3294cd38382061a668c1bb02d9333e2c18ccd8b3e1af436886ce8cd7019430a45858ada0d5c1d983f70b0917162e2865e8c4f1b44335461d8c3a1b6c31346bf8d821afa2f3c5e700c5196636886589997023c30a4cc982a20932663c12b0455331612785ff811217fa661c12f0155182636486088c071ae430145cd8d721732660c5410a3d32fe043802e994301b4115460b8c1632840ea45d58d961752652cca503a9315e2b5859f18ae1ac265ec151049d32ee2ef86c90ba532e601180568b7f018c2df85e8996f178c0314cb582c605aa659c0f902a932c60e18186995f00fc653c1d30baa328636586108c2b007401745bb8b7618522ffc0f9194117be0c58ca68bc31b242ff45b98bde16e42f08062995b01940f446058b76181234bc6d10d2d32ae30280630b76179a654c2d70069329e0e98ca580c6328e30786c90bbd32860108052993f0194355c0670455170e2a382258b861aaa111c22500d6088a30dc275082e0dda2e3c5c70c3532761e08592993712f42c7458586d2197c2c285c58b8a1b1264cc401027a1132313c6270465325e2b984a50b0103c606680f0990b321430e45c18d7e17043158230990716a46414c938782324a64ac419192702841bc4c918c4e186636d8618991f01bc21e4c8d826608a2645c56d0b09322620685a6990f02a40fd46b58d6a15aa2fac5f50cb71b0432d45eb8b8a17aa334c6db0cd1321636d86ba990712e42c74c81898a163a331c6db0cc531fe0f381df00e1011e20d8047029e041263ec57d074202a41c24c7b8386060263cc3cb0b56163a63bc503081a0bac18c444b88961afc360867a98eb168c209815902ae0494124443984b610e2639c33304b60be2638c5ff0d92183a637c06900da055a018c08d006131b62cf86870d821b4a635c333055131a619e807098cf16b42cb4c65811a00ba631c08d05ae00c20aec413064505660ae806502b1318628885a698bf024411f81ee98bb1b243254c5b837e14da21cc33305e110de21c806d086d29c62bb83b90b0928de51b80bd14e1316620d85a698af1b6c3664c558d7a1a16368868498a71444628c4130b4d0f8e1fc82e107c5313e24a8174989b15b42ba83a70b09245e6268917073224ca626c39f07562422625c56d0aee161238ec20d04221c72624c4f703a21522102c21b041a08120bac1c102e90f7e1fa842106b20f7a2c0c56d0b01) (q (ReplayFast.packedGroup 6 0x152454285869ceb0cf4099843a8e23083410887109b8708443a44b239646370c27a84f311dd370e591895d09f223f2591c4eb09de13b44784a45948a370c5914e7388220de2738c09108b9230625488c092b712a425184ad12b5230e4618517118939be3d084a10f3539b63cc88c1895a1fd245dc26504c61e4245cc49b0952129c46048b7917622e445b4e6b825a034a078c3fb01e139a62d8855e9ccf123c70d42f989ba0be2713c08d1c4d32ce09180891965399600c82b708ee099a731c50305d2137a730c1e90a1607ba72fc09102aa056c0f481ef1cbb105472dc5af1c7114ce09782288a6314c4037853298bb06a4042854318b939661cd83a1074e246272bc1571ab6055272ac037006a01a4729c0070551394627c84789c1315cc2338e090b05393e20d81089c8b03ac72245fb8bae17ec0b340f581ea0152726c3f706ae0d9a724c6bd07ee0d5c7244e2582be3892725c5c10b0d36ae6d584509c9319641b34a4581d6037c5224e478a1a31625d7cc0b17f213545d74e45832600fa110c2390441390e0e88213046939061eb8e3f882e0df271ec193008516fe2df83509c7705e41024cb58aea322a308c1ad196917e62fc86109c73142c2d3498993fe0c044c44e378b0238d62de86ba88f711a4276847a99cf12142684b3595e602ec59a49a38a220144191498d8832339a4bec40b0b4d25ee4bd898f12f203844c6497b92f625f407389a292f703ac06f897a9c67078c1274e318a1e169a717c35506cd38b64f180bd13352a1e05d80c1150d2d265a482bf16a138ae05081f49c53143c2424e2785b600da712c1a71955324664882329c470e340564e21881e042270fc15f036a05aa70ec41906ed38461a68cf599ea193a00dc01b1c2132a600f8ca88c7f18d431f4e1b86760aaa70cc06d00d2056a70bc06900ce14e270ac25905e1158608e85e68abb15742d085609c27103417284329c23021c0194e0f8282053c2c34e0d829237fa705c6b10d2a135a704c6bd0d0a11e2703c5730b0137f627c8dfc9c0b007401a4e0384c6380623484789bff10542304dfd84c212ac23c4dfb824a369a6fcc4f307fa0ea425482631ae937ce10b8df29bef169408281030042015a190c2eb064137d618286490d1537ce27e803d06171ac4323830a84db09b413f80089be3008c02d4def96fe2e2c26a8b949bdb16b42c84deb95d62e140fb8bc29bd315b41da84011abd379e33183849703101404d8b809bcb104c2d986ca9bc712dc23f4c578af611ac62b4de1814a07d2585c3450a8928f61e3859294732c2c51e82fd14712c2e17f83011615377e0ab824a9bbb0f142c9456b8ad6376e32f83669bb3141c2d34dd788360c7a6eac5230ab5374e28384809ba30f241bb419d8b4a06726e7c411077a0de26e6c5210ce6179a6afcd5f0ca9293e52781910316297a527ca4f031a2d7a6e5c46908f5321e115824c976715f46434b8186aa0e6c1b44ae782f20b845d98ae703ee2e026e4c5a50209371635882250a89170e2e186b0963b1ac4523c68908f128fe5238a3e953315dc6e44a479b8a2a640738a46947f28fc58e4dc983f6322c2e3c5c70d8d371e2e28368948703ac06f8a42951f35fc1b34a3f951e03ac51f4dc581be038450f4dc381ce29326e0c2bf08ee1e623dfc7bf0f4a36fe13087929b7b0f7c1cf8421089b189c33c844c9b7706942f34db988aa10f269ec2571a790be617982f9081a0fb26dbc32d0d0136d622184269b6702446d8c12500e136be048812700e1358e5f982b917f52c6e19d82ae917f12ac25388be91731284252849d11712ba662a8582959b0bfc17e8a20955b358c26c4a8d8a8e2a1611286c294ff2a1453f80b7018a2c6c26a8ae894ff2ab405f8a7f09aa2a32556caad09aa2b3253cca27017e283a53bc089144929d653b8a79065e29d26d6c2c305722c3253bc32714ed36ae33f86ce9b53135428f4da7838601c26d2cc730872140c2704da3838e05b26d0c06900ce14d26cfc1a502c2062c0be4d9d80de05ba6cdc38d1b3304a40594d978712361619c82ae83e30ccc6c24197832e022c02b41eb83e2019c0f54d95849603ec2d34d93883601440844d91837a08aa6c7c5ad0b4d363620885a69b1710446ad4d8988220dda6c3c4ff0b4d361612d82aa8d0f1a1c34c4d838b52169a149c5070ac50a2614480070525360635882250a910c46011831104b20a2a6bfc65f0d9d35f62d585a69af70fd42264d7988160de26bbc2eb1aa535d632c868508f215a41b34d73898211fa6b8c5b308b535be2d7846485030a042424d6d8b5e169a32dc65b0c4135ae2d98151049535a620682eb07d5359e32f86c5191518ae2d885a6829f18ac1194149829e05240384d6581220552666cccd0b01358e35f86989ac333643368d5f8d7e322a6aec46909b5356e2d985a69ab302240384b2d881a0fba582c25705960aa2569c2f505f209640ae4ad195a204545824ad195a62b4408e8b2c95a7046c08b811f15a52c1608c81171609355e20a8108886710cc1f544638a220c8222ec4630b4611726aac1290155354e204842907d5354609080f301a530ee12b838f1875353e03c80170606010a6a6c50109c9352e0488ac719653526099843c958f02442ff80f90042065c02a80a5082e350a542ca85016e03145894a85950a02fc5634d478832) (ReplayFast.packedGroup 6 0x3f42d34dd780a2375a7b1c4151af93d86093843c88c7106c2314f5f81b60402737ce6f0f3d3d7620783ea9eb716345f84f598aea1f627abc1bf03dd3d56028819e9ea709642424f51882a356a437c86f07623d42437c86f074a215a7a8c39b10b137f61d987c890330ecc1dd881896f70eec1d988a8914f2dec4534b7396e62dee1d8839b115d2dce45483a51219229e48583a5114d2dae2348dfc89b705dc16f84da96cf2d6c5b984d516f52d5e5ab8b6b09aa2d9a7a7c25705593d3623484d692d7127c4b54f4b8956129c3cf4f4981522be2759c56f1d653d1e20187b69e8b0f0c2324f43878635ba66accd506a13d0620a84649e7f07fc1254c9b8b560f3c64d4f3d8b560f3c2324f3b80d210fa79cc35512593cde20c8378925f0e9c4974e8b8ada3a2a79ac5b118fe093a799c54319491ade1fc86b69e63142413a83189e5f09bc1be4de79bce1aea2bec4ed0af935861cf8d609b970efc1bc43e186b20f8262accd50699170625381d10b8115f62c08c551b950f862be80a908420f82796c4b91bd93cae1e688b08cdb099479543e18cda0f82795c26311393ca62f2867108453c9e1e083789e47106c7914f2584c6236a226c3f5074211341ef4c81878e32022cac3c70b29211642284eb09e213b44234cd99292336449f4f238a12360a790cc6d1c012bbe0548aee9bf3023408446a99bf21aa2336c66d07093b66170830491df3b644774f1f8152241a776c2651dd9309e1c88339087529ce12f8c29184e0bfc5394f1d868a0c1278dc3b70742228a455c3b1073622aa78cc06908793b9e2788ee68c5b08943164d618aea358278bc50d04ee130c24345c383a2170a487c90f1e2b008c08346a786b2108463e454783a2151a13fc27f0905189631286a69e2707443c44f11866a0bca6b9c5071ae53a9e2838ece91c3141c24348cf91c2233a749c35705c20ea412f834306ce0c14323865c88970d0c2258c8a921f040c083808900ad233e48783ff07ea233a487c8d107f2243a746c89907fe22923c9c7c1094a1e4a556caad0b05381e2b6857308d638d47034919883614340268e929167246c1da88a887470ee448d439d90e20ed442b42e585ca0c621cbc3971d1a3a9c1ce4397874622cc1cb43a3920a24641d188a491670e641d788aa872f22cc1cb8934873b242c1ce88a689b311ac28b84d89e1f15b46af4f0d88320df2785c1250205306e1d383bb11552d065a08c1b08922d125a0c44508862d025a1cb431832111c60f4f0980de01a40f64f078206041c044815a830706e40c146b78d6e19a41f14f039e0613bc782c4f110513c0e42884fd11fd209641284ef09e213ac4134f018b42163a77fc3c106ed3ae624b88fd86760aa2426c50d1d71209641288fd09fa21324aec40107fe1cc217bc25905ed209627a84f7104919b6333866c908b257427b84f3108925764ae84fb10991d6e3ad84fb0e0d3bf60108efb8116014a77cc71507ea1c5a666c56d19993bde62a85809deb141c259847e9de713b4278870491d323a41ff84010e593bc67788867080e1c5a778c3ff08021c3a474c8e9080e1d4a76dcedb11da101c3ac4edb87fe100439a4e958a0e3b6a39dc50b1d291ce639c83f507f61cea39cc90f08021ce22e0c5c10b052ba62768ae91c013bbe27d869a9ddb38046edcddb0d151d2e20283f707fa1d2a775c357151d3ba61328d749dcf084c36748e187ee100c1fe88e08b2f16a426285969d8b02240294cdd99ba3b12772c41308b53b8e7128a169da33b443454de989e237a266eccdd0ac5337e66f8562951f15c45474ee18976156276fc5150ab13b761e78c809d9715cc7654edb8b5212fc2ac4ed989da3b62477c8ef09f613e441248ef908a13f44774ed989e213bc4114ed7807a1b3c32483088e57121424084c105151ca63958ed70e520ffc39d4ed78802101c468472b88060ff4202872a9dab073c0cd4ed3800e0152768c65f06d93b3e25984809d9b0cdc2af4ecb893a160a764c4f91c1135fe6bf836c9d8f096c19982f29d8b0cdc29c4eb586ae3ad2705c46909da382a761c4a50fe13b0609e87189d7f01b4114445f9aa2117a75ec21b1d313a2e2ba8e8a9d6713cc7594cdb99b6322a6aec4ed1ab93ad623585730d663ad275dc65f0d15381e2508e069d7309dc6f14eb78cfe114275ac6bd0b053ace2538eb18d363abe35e85869d5b119c24d84f316393aae1a48daa9d531a5c354c6a90a893a9e1cf83b511453a966ba86bc9ac7358c4f14ea3889e19de33486769d4316bc2304e9f83c2068234ec06b02b51a6634e869909b53a7624b84bd05513a6e13b84849d33053c6254e97850a121274ac1e31cd13a4e14283229d2304fc6d54e8f8d7a1602746c3a907560e544564e8b873e357a708c07f1c2137ce2038df29c1f0ee470742f9866e0be2704c49d1c1139160408e449d13023401b4db5865236d2078c21101e138f600a8e3c9c0713b47014321881a0c8245fc49d117d32be03c8cae9b6706f46d94db9824e36e2356c0830d591a9604086a49ba310446e849a38836268a719c5b11c653a1e09180ac99fb01d467e4a718ada29c2742c50109bd37762d58ddc9d0707040c04e8185e609641be4e7f838a01c273ec33907122c122e2c5c5189939ee1e4845a9cf305446ff4e77877e0dda0ddc1bb02e52a1628084808a93))) (q (ReplayFast.packedGroup 6 0x4c405840638356018a2f7c1a50bdd1d562828f628e371d540a0871a968716ac2324b4196822d0a7e6c4b509013f2e0e0816c9f9319ac05546938666096c15844af8916387c3038693095d3f1e7e3888f027a1c7a7e3c14102761d627e2c50109c13f0e285819a9f830bac5964fbf825e02c2215c42b08b53ef61d984051e1d35ee2108d7a9f770c9c1a74e998b563a6273dc4110b5e39ea19ac33505e13ee641883ad108120b61dc83b310593ede2818d8e9f6b0fec7d9c2110d353ec60f18faf8b6209327d6c56d080e08547584ea99d52135a7d5c5ab079e163a3cec79b0f3a145c3cf4c35865a0ca41988c349f5313ac27787b29f4f04840694fa58a1214440f54d0d810a34327d1c541010a13540d883270bd21a8428f4fa1892634f230bc6530c2d399617e8e649f3b07040384f8188160fb2354c34909e61aa2312c62509193dfe31a82669efb0b7c26f4f7789ba0bca7aec27b1ae531b66368e509ea702dc4d8c0b51361371e6e3858083f3086c0fc4f4d8a1616c40f1855a9bc7141c13d8de295a70bd42848ad29c8b12547b84013802639126dec3f51b792b5e27f8ad688c701442314f3d88263cf2798c4ed1e9939e620b8f308e9716cc73c47398e961ce274bc5111d2d3bbe26e8cf69c0313b470042818a1a0a0271ec0771c790c862818320974310245d0431d88160dda18dc31d0b4a0c6a775c56f1ddd3b361fc86549d3f00940524e99878a163a2fac0250515053e0a7858281e30fec1ab809b06d217d40784e8d837e36ba66fccdf0ab12ace55989e3016e2be2745c1a1033e076c0c34d57808a3a7a44ec023004a040243cc06b00da14d2219c40f0865212e1fb8eea8e5705446ab44339eba0fbc219812d00e1155e74683fd08062272259cf810966155c28381a1083621e22abcf810966155c7c084b30a0e06844258419090215440ee8e850e56223270bc3ff1d152f2666984970a4614ac0c3469d80ce1a7244bc12101b5215610d88968aaf141c24085070aae06820eec19f034207740c344b390aa141c6b688b309652e8e2938dd50abd2e8621483ec896712cc2838d6c896712cc42ac85501422d861be8b5b850e3dfa5acc27306f92b5e29184e094af07a42ae44b389662022395c507090a009439544b38966374a2a7ce170ab912ce25988551f02141c18f884b0932161c2a78ad710aa3e040c28f7d0f463b3409b810903e60f5c5e44a4f949e2e8452b819316b1298674c891b080623b2259c4b303e1153e56b854f0966148c2ae454f8a0e120442a85070b4e153c0f88e848e57141c7a9872a94b30ff43e44a5194a22e8c530819116c12946528818b03262962528ca51031a2d6a766c6c50cfe1fbc76687b69edf0ff42284ecd9d323daa749c09102b507a603781e89bab06e40df84e095af215443cc5071edd21760dc818090ab106420a88b310ba212c20a841b0832103c1f985a315ae3a4c6ea885490bb168c2838ad710f2212c2d183f3081e106420d8ecd15ae141c2b6856309322172766c41b081e168c4258f9d0a0e3ddc76684849f13007c01a48798966158a42ec85d1e063e2242ac85d10f22152767cbc314ca064c5b24dd58a0e12cc6ea4cad80d632b256bc5a3082a1064425840f08363e742838ecf12522b5c24c88b30a0e3b3c2078415083610641f9885d1e063a4c2b68f89841a3ac2494ce171a65215642a890312523e244a54f9d8a0e121424085511d0a138412c81b905e207a603481e89097141c2d8884b082a169a425c84b0b623e72657c017195d3ad609580da909716c4283884b0b4d357e12c80089097141c7c08f9f1d9e16c41f9840f0836212c0a380fb07ae07d40b88239047e12142408d250932309c1cb8ecd1eee3ad4749856d1abd3b3612c8ecd05e1212e7c085071f3e3e8476785b11f46141c207841b07e63e7c76785b115ae22cc24c8e930ada212a7d0c41b081e141c7bb848504b21cac178809d1f413a4e4948e9312ad3e8e6e98551049a3e5c0e58ca09f4301b47af4ad78a0e1562544c06f0301265656b8a9f132a02ec5444f9f83c606827cec5071a8d21e643c890295af26bc4cf80c115ad26be05a80b7135d3e6e5a589f91f3303045604e9392da232c4818e9312953e1e2d881e3033632c41264d5f90963e1c42a484b9e0615dc425820f1abd05f626a817c9e77019479d4f97839614e27cac33905553e4e05d8b189f23036c0814f818a0e3e042424f8f8ada3ac264bc4f11005217642e8c969f1b3c441f740d181a20fb27c5c4fd0f6d3e2610984fd1dd53d9e7b38ab69f0f25b44818ae712953e1612b8008912b05e444a4f7584361e3a75ac5071eea061260dc3b918352f265e48b6903162eb2425c85510a220cc41e884b0ada3ad27c0c0231efe3e047c1c27100113e0601186da9eff09cc0044f7d9086215440b8f03041a3a647bdc56d0aee357a7bcc06d05553dde2838f759d0a3dce272852703013dc60e4816e9edf155c2404f6d97ca11245994f6b8686114274cc3fd07fe236a749c4ef1d25392610d820d1d3135b620a8d6c916739241d988b2911b08040fa48799196097c494485d90be21b412f887a873b0e7442e8879075222321cec39d075e0eac42d4e49919624a41d48956992f225c449885f10f6221c7248c969ecf3d9c5814f69867614da7b3c0b713dd3c6e1d68f1a9ecb) (q (ReplayFast.packedGroup 6 0x1945138db3142606cc81a8a2b006e0acc222810b00da1224512808318ba33c450d853b18b50d2e03281311452048c509812f143e40d451580c712f201b40358037005e0acc003801f1442289429e834b0912122c0b78a16a06b031c81d897880f701ec290ca2714f2031c0918a1280f701ec2908a1280f701b403d8a2b0176283c50e858d05a20e3458283d507a610441be4521824604945078a1f0a42317e0fb8a1680f740fc035807b12eb05b450b407b8216317c5078123142601ec81a897498bf02ec509812520a5148605d8a13143a148403f8a248a43049450f81b7024e28a4198810b00d617a43508c5f0a4212240b94c5f80d614ec62f8a1b0a822892828c06b02d940d61628a24a04706d419285209f3b01fc2f14e4586760ac26dac00f142934760488d1c85c70c9c12982e29b6734948288a2b095e02346d98a29024e0ce403881c9145a340c50d853f1f3a286450a8199031615743bc4db39b6a36cc2448171095d36d672284ae9b6728b419884af1b46287c0db8a0f023641445159055144e0e0c512853d1b6912be50b9051145602346d98a2d006e00bc50a82b3003e3ffc80d84ae9b67285c8288a2b011a36cc50d9023143200dc1678a151ffe0664512818b206a150c24385070ef1415604682d3006d36ce50b8d25141e0cec6d9905383ee287a828c2d51d11413e15982bf0556095c5105023867602346fd81c5143e3474811501d800e23f231dca2d0a820cac0428489034601bc14f901d141e046c0fb8a170382286431d8dbaa03b0a9480e504d8a862892825c091209302ec5094227845a089a823c0bb208b02ac5075043839e04dc049903d1986283a820c38f145133c61948cf0a07f0cac512503d811a284c16980bd144d40ee16a803681670174030832706520cac5118a29145a1a4c74680b3143540e6085810f141e0e2c0564ee39b2e12242498ee28923068c0d381ab142e12445165037846e287281aca19142a286c0cc818b0ee540ce0928e5ea06308fc50e502f80fe00b2816c0850a860d4a0eac18b03a940ae1678038a05302040899020a04f0214512451da04e286430886070d42147426984d514460fa46395027867204cc6d3808d1426043c507838f1b31408629f848b1a27069c6558ca502c6062463d8a1892eb122c4ba469f944a12240d3800106560ca45168a290166284c05d8a0f02620e3c34f8c6a816712240938339092a123c50b8a2b034e344c0388a25011a25e41629025144602cc8105025864e0002811c1f7141d02ce14f808d091e0ce46dc80b305b9408619c81271a2601c404689791fce31ac80fc38f14f1344e2478a2b092a285c0d38489038a286430886030c2628942a181d503162852059ce7d024e344c1c780b29a2729e44bc801f011a344a34fc29f016518ee3398520884b10946928a12884b04346aa8a10869706dc195811f0886148434f863b0ce2192c212834b07b20bec1788ac4a03b06dc19582a905560e041c7838d091228a4513811f1b6b14846da86710d3d406e29e8a24a03312dc2878ce6a02f0b347335015808a04226fbc5091bed404e27d84f910513ee61d983b912252b7610d889295ab086c4484a7d8436205a4d5cb37135602fc56a4a33817e03140638a7c861b0c346a04a2f945e06440c58a32945f28bc0c68adc905b20b47dc40d1881e03427ddc41b06312afe5668abe958b3eec562830114493eee18182fd144533d603f8cf51b513a4617e8da909aa18f6326863d05c536a617e8fba92eb06d40004737836236a21f2c21512ea3a4206bc12d07ca035a392d0130e6e0ec43925013874a0e6c3915011843621ea807c21b1105156e27f8dd50a4e156a806c0bb162d402e0608ac8a013023c01b48d5880a101c46a5007868e11421b4c35507320da26c6c35701360da2642cc4b190a081254ac5af1b1929165228a94a00b0f246b7500384f639da800c3c91ce53b862848ee0954b06440c68aa49c1715bc70549b58a2231624c1cb3301762bc24c0c0b7155d25fe4c089b512fe062c4c149b5831a06444da4e9188023a427ffca1508ee28824e3c40907dd26ee4dd84d5138d26ce1b9828e930326044d9819313913ff628684809ff7142c6c14ff989de101c34d4ef79dee380277cc40107fa1cf24a1c7510802250a442cef908020fec4424ff7833e3fd604580549fe713ac7874ff1842e100434d4fef88b60d7e2d28558800b0d7c0024fed81220682790c4ed1e41053e2bb814e922b0ee448a4feb9d1a1562031c08500c53fa624b829f09a12ab6235851709422ab276ac20d0436081411881771da93f9e1c48c6a965b2cb47f2ce6b07d53d6e7ad8c289aeb35d4747405b8042016a7f1c50f09013f8604681569fbf02644464e8d867a3a327b2cf65062e143c65c45f985220f24146416580fa06940b0800f0316074c2fc81648c7f111c0a2426784a60b8c31f82669fbb373c20883bd1fb700941bb4fd98a1a121a7ebc52309bd2c7e03a802c953f09847284a498ae2101434d4a419482039c06f8a48948329040758b1e9537001c0194a95944e2a540708a9e95232a440708a9a9fab3f543fa880509361ff27eacfd50fe612843f84fd5893a129c3fd45fb802a064c2fd8e3c9fa7072c29a4e2d9c5a031c05d8af8819f10442324095812a033a248c49102dd3f462bf84d09f9f) (ReplayFast.packedGroup 6 0x47c2f486a10a3e1cdc2698183143104c6244800b145604c469881ed145a01bc0dc8a191a7a28840b384cb055607c46a6825114462894197803912f20d2c15c88c31d21059e0058a2b007225e41688a27018e40c2098c063142e002c515800103b628940988167143206b40d8c1751a2e28a20bac2cd14420b4451382b3007225e4729863282cf002c51582cd007200042ef8027052a0022098c1db026104e60af800f205e059c2fe85ce8263002c5158489099600040f880711cca1454742810d9a16200a031c4890375002e00584890272002c000848b1a1e28b2005c063145a00040058a17021a365c038400b8262018c51680011a060c9419c82a3054e0a745148175001600220bac03912f22894162853d069640bc2e785d10d22194c25883530afe110422183d5144d04c609881398376285a098c063145a000408685df1432408c30885e10b9200e44bc904f007225e4016801120aa288453c825705960aaa086ca250a7a3b8c30340638002343a01cc039145a04340318f71142d018e0988a2b007228b42f28a1b00c628942a18db3142604e432885bb0d4a287c81381a7044e076209cc10d026228ac01c8a2d0bca286c0318a250a86409c19d8db3142604e41558e45056640f43569041141d043601c8a2d0bca286c2448495142e069c08686130c063b8c0b5413984ae096c5108a23056e36a2086c039145a179450d81311456125450b848900c628942a18db314261a942488a1f141e410c50a82f90272289a031c039145a179450d833b026228ac6d98a13000201c40d181c9038a072c50b8a19143e058c031848902d6180c309904d0d49018e6d98a13007228b40e58a1f0222179450d81311456072450b81a3204e28942a186a50c1e1a04193832903ee288c5148a0f04b640d201cca15026228ac01c848b142e1224031806702dd018e0988a2b00721224512853d06560d2c2458a1702ea28640d88db31426000403182b3059e0b4c5108a2708920d4c31e8651066616ec68181d51435018e0198d9d1a3500e628a8063026228ac512853d1b66284c19c8a29144a111c09880390ff61f9c750807b8b5e0d7a01cc33314462894034813114560a7401c8fff06362b3424187ac80c7000403d8a1700c6286c0478d0280c701ec50b8db31426368c50f8111045e28941958063144901ee0988a2b1b66284c0868a290a3a287c03d8a1b0a7e4164352407b821a28a46d98a1302260cc403d8001011e177c50c902319d114761988131145636cc50980012052286c0de8d10821b04c4515807b1b66284c81080610222043450f8a1120361472810c131145636cc50990571436409c29f90590d4a287c81f9020a0b3184c3018e1f1429415e0008d111b2f06f450f84af83ee415450744919b66284c3528d96826304c451682d51cce001c01a413185aa28941959057143641545078491145204e40988a26892328941a5832b20aa283c82b8a1b092236cc509810f0bd219d416a8541088e16fc17d9059144631ac2578438a0b328947c48acca0af023c81d42d9803e0b62812c001015629e234fc1a7204e1224812869f1445405e12b9016a06340c45095055800202aa829ca25065228a209ccdb3027141467d08a2aa0730e2453c415b82b6284a81ac38f1c89408e1a58a249dc7057c50a4e65867628b2729c11d023e283c6cbccc3143d18ce221832906961a0432586b50c660bec21c83d91e520e04221834b00023ca41c180ad141d18f61958a23158a18cc26a82530c79317616188c48c0f122c0da816b0c0e1a848114975865606dc65b4671943e046c2128a0e8c670d2c5118ac5064e0d322f2c33b000206fc68842f9834e02040af816b0c02181431982f914520ca42b044af87020f6421142f986760e246cb8fe71cfa0aa42478a23144209447328a2a82fb06c40be41319b66284c04090391dc6285203dc001034606ac6888a1a800301ec4bc80010566414a03dc001144a01b415c82c5144228ac69e848f00f628b2000ca2500020ca45148131206a25e2098ca2500020c9c5118329145204c451382d31fcd04c65128001065228a40988a0f024e04e605e8a12800328941a582f9095e284c00089790272287c0978a0f144a0d2c8288a17021602f451382d3201228547128a1a827300044bc806d00ca1794507813905a60e344ba4139944e04c409c8a288bcb414462f4001a0a2285c7298a2506960be48288a1702160002290c38d141d12be512834b05f2414450b810b095e04944bc8a1f036600021a5c07f0106317217cc489144a414450b834b12f236cc509852105aa0b3c1698a2b1442289c2458449145a289408590550d260e0417c85e50d0219c4325834d05f610e41ec8435084628a217cc25b20a2285c0d981ad143e2864095813305f141565128a23158a094c1a6864f0c6a399450a452180da019454d82aa86971224085806d20aa14841558257069541568288a171ca706cc7298a1e8a43148408582cb0697288400885e2827304e41a58a2ca0a7019401b4e53824a04bc72944dd89ba125a81ac131024e394e8248a0e99e316942b14c5d942636cc4bc4c5b858a01fc19485e292eb394c019413980d625d4513852112f236cc50980bd141e04a40808065005e285400f810b0366057c81a8a2b1ffe316c655813909061baa62dc52112f2)))) (q (q (ReplayFast.packedGroup 6 0xb842108ea307bd03a601e86f5082e102c208839312a223fc4a3896d079a0f04462893b068604f42108359089e19ec3338c7c807b1bd4205841708220fcc01e895111fe251c09e80e90cf61afc53840e987263dac6bd88c5077e24ea01ec6f5007a15dc1c98c8b0816105c07488e70ada1af42e488f509da3ed2074c2e101c7102c3f1403d8822102c20b86f5007a038c27783f3072603b445a83bf01d224da076c6f5007a1044205841701c613bc1f985a30b4a0e4c09e80ed060e1e8c1df8dc30ada1ac46d58f0f1d621a5419285650932135c76f893e860f22c41df892c81db13bc1f980e98aea12c2071c8e711da22841df88df027a36f201ec417007a038c27685c911e9038e20b83f30726172447a84ab0aee0844666403d88160fcc1c9803d0686038c07685c9128900f6277841107e6168c2d280e9068a25542e4894d08d212ac1308a9f0d061a2c346864909ae0c2428a803d0abe210c0f18fad111d03a627780e881db13bc2e740e988220fcc074830504c217244a640e98c8a1afc62540e386de0fcc2d283930686038c24c84ab08fe1fda071c4ef0ada038c18380e90ace160466686c501da3ada074c4ef01d236ac07086b681d303b407484510cee0f8a071c4ef0ada191432086470d7e19a433e86b10b021144071856707c5173e255826108d237d454f45c98b4a2d6c24245618b5e361a192c347064a237a292c5250936128c3cc45258f3612a43f84521893e1fca005c00b12b6148425584a512b114864ad896108de256c4b5451f830206140e28e628a3b0eac666451993aa2f1c15c8bc489b3142c6fb44b184223c3a257c5090b5e3142248c21b0276053a213c4ff08723f5a212c5b10a16078c2b143678a4e14921afc2651ca10a0e1418e3e84ff12dc13f434b8b0e03242f586c4852b396414a83b307722412199c3b312290c96210844c80c7018c5318a530316296a17cc5a104910a5672c89351cb20eb4485428795ee2ac405b89e084cf108449f425382423f82113cab3044e2a04062899a844f02fc05c8990844331bc21e421d83c609220eac38903a70ce46a441c99c5a26aa0e3c2870011070610b84fd1dad06ee27584d883730e640d8c35504ca100c1b3418384263baa0bec2eb1a6905d62888dd681ff07d401080ff00aa105c052416f8652047c340415b839636c2059cacf01c228d2031c063174a06445b14063832606345ae40398b460422007c0831a75002e45b88bf1172231a000d055141e00e44bc90490016024450d8001034a28640d58a2d034e313c50b4001a0aa283c005803912f2412c0008a25065228a482a800b007225e40499039016500060079055141e002c033803912f2000405d8a1d0442284a007d055141e287c62f803912f236d482a8a0f143e046c01c8979001601cc34085c900c6288400090471426003c53b4063801600e44bc800102fa29dc0ad400f807225e4005807300d200b416290508017018c512816f0016003c50b81a7007225e481381751442004415c85e282eb05bc005800f142e069c8138257196e06c450c8a25001600040c181750556369c03882a9143e071431d4175830628940b7800b001e285c813833b145a15040dc82ad091205d46898a1e8373002c813800f142e069c1998a23067228a46db860f144a0cec516854103b208b40378001070206e41148a1e8373002c0078a17034e409c0b78333144617a433a8339145236dc3078a25067628b42a081d9045a1a942138a13088238620d8ca2502de002c0078a17034e00e44bc902719d236ec65b84890ce617340be8a2104ae060c0f88e1b144628b426a8cc0830700e44bc8a250b9a05f451082cb204905f600882b9205d05d600784af142d05be01c897902de29e48298e7d07122884512803912f20184005800f142e0c9c15c8a230d3e1a4a0b7c001015a0e3c82940638002029c822400f801e28940b781c114320724516806f0016409c01c897900c63e842498a2103e205d45114063801e05bc0e48a2d001628942a081cf007225e4515855d1191003e0b781c9145a002c0e08a19038e287c0d19027007225e41598a15001e062c01685c90b9e18242dd8d9f00c6074c10e85190d0105be51280011a3201c40b7803912f228ac162800b0a86073c24a829d0aba1e7a031c1a503a9002e50d800b1456018c50b84930375018e512834b1436018c000817d0bbe0c9419c833b142a28a4516815f1c3e06d43028183195505f6512834b1436018c0008a19035a1844301860502fa01c419283390bce28a40c1c4250ac2283a0bec34b037e06f45168a1f0ce225d20b3c011057233d2098cfcb033d018e5128131007225e400080630372397c0add0471425018e1a5800b145604c40b38a2d00c6285c244815b03e2288c19781b5007225e450c816309aa05d451082571a7a0ab47ca806f03d228a4730818909c605f462e860d144e1584290417589aa0cbc00882b9158a094c1338e9108de33820adc2b300c6285c0058a2b0262059c51681b505a20b345128a210306056c0ba41678aa23d5a0adc0010bbe286401c8979144e12240ad901f0d25056e51280010c7a1104224815a8263018c50b8489001628ac00081310a7615440ef81e3145a28940da81b102cd060e19c817582ea28a20b3c34b000240fc03881f10672288c5149037143e) (q (ReplayFast.packedGroup 6 0x26260848023032d0c061808987930e0bfc17e8a66930f2fbc1818a688bcb17944c482fd0606261a180ca6b17ee0c045f84b0b9616041a5d1c21b028232445d94b83900a30125aec06b16b92dee0958f0a8117022c02c4b63841e3c3a390c40508061c825aec06d1c19159e54785671e1d2d3e2888d8e914b100c13288a50aca159c6ed8e508d3f1a7c7474b1187662c4232dc2df1281081e06689910cb6081a28ec5770a392cb62888f54963f15dc514479b893a1e6a343c2e10d0d2c4634f8eae8ffb08343fe45478a0235f21afc49b0a8d06c61af8ebb036118b613288568a8f390c31685469617225c084415d8a120572584c23d20652b8e04e8008930b16bc2ac45e58bca26121a5c3a706952b6e2868d2895b313e47664acd8b6632f2559c3550d652ac6284862a955b08445244aa1873638ba54fc40b06f91a8625086a0953b143c6a343db933202e44c7400587b60012546c5050b4d1a862b984eb0a2e1a8253cc0510a22068253bc50f1ec529c62788c56948f1974279849b148d298e1cc8e06914b13e44524a5d89f2119c6364a5b841a0c2a523c467148d294e208845a8a8b13ac28b8544949b10448024a4b804a3c523fec56f1d591e863d087f5093e1ff2272c4df09ca07140c04a3d893210944024a3b89ea2c2a51cc2ff19f91a1e70086871e6128d657e80bb13cd28c651880e701c22a72518c00101be292a460c4df1d1501de03b8a6b010a297203bc07700f22f1a402c8051e9639b43f94805900a23043d0432f86560cc41978c32945f3cec22e4a2d80f2020c5264a2b8afe0a524a9c50b1a55135e51c84d714760c0c5884353865615041a9466b8cd602b249ec465024e116a492c3151a0d245e2b98aac872b245c4a9893d072a24924c0c98113b928a62b68cce866f0cdc7bb4a278256034a210c421115d289623f8bf48e47101c20187228017002c2638c04825f2a94000412980d6019409781231a7e32b2080c1290201288e0808109081e3ad2094ce21025128862d784130ac60c7c045831f19e60c621d6c13d075a03c250fc56f09e63eca50ec56f1e411aa625486a88c3b086c30e830a9437148c7704a1984ae3e5250bc75907561d124c9c993017e2a0a4c5c0bd1315285627a84f311e9138e0bf84e2942705dc56b432d87ba0cb4794467984361c7a0b0c16102be2e0a2f5c2ff064e34521d4c21b0d810c2e10d820681d7292433c857104be0d0c1d485eb08a203ac1854a1195423d4c56c4a0f97ca2f0c2a08bec93d31214166848093ab2abc59980b515e106be0d981af16fd26e65d084291f4e118222fcba10852117a4d9ccd319ee125a4d7ce6b1f4e11724d5c4171a59151e27b85468d3f13e434f499187ee3632290c4a30a4100f620c803c85cf0b9c596442b881210aa4c1c32b1a1925e61e4861a85c70bf417143df8b620f7a4bac51119111136283844c92d7105c79749658a1235124b0c1e31f85256e0068b1e92b3142c7cf494b88160faa076c0f901d90c260798308928313fc7eb41298252036a49fc50b1f0d15ae2b8856a925b13fc7b941dd8a16077248ac4ed1dd9243605c89ae921713fc5d148a796f6229a482c4131e890b9620682e4920712ac76148c984ae0df2463c44317c9230e26f84e5067639fa45fc0891a0d03d604480f49177060428f806f092e0aaa45cc11f1b9922de2d78ee4915716b4322468d88ce12741cc868c914b0ffc13283ab1ae9220e75285868fe30ffc80347bf8782163a3d6c50b1a8d1cde10d8bb2869702a41a546f7883239da346c68d1c5d1ade25e8dec8443049c11046ad8b663d02352cde70b011a8654685828d3f100c7744691874e3d22346cebb08f11716202809b0b8a0da210ec5b104391a0e4a480cd0ec510d65d88a6f031a2f32219c98313b90bb659e8aff017627a2068c43305da01c421a80d08cfb0ecc486467b89ca137c0e285368cef3fac2b146739e3622ac45283a5120919c601289b28bc317845178a308cd33db45f34667837a07b40328d908ca32cc457080bb137919160ff85928c83119c1af463d804a1b2231dc501090918ce2d681ff1479184e1cf8cb48c23232c45a839f115d183e63f8fae8c1b072c099822a8c1316c46c3455386aa15d46e3454d8aa615342d3438b87163f3a303c5ad1e7d181613b8fd88c07083c10686f68bfb085c10a88108bd715c46bf45e781a6036409683ea8bcb27dc17f89f489af28e4584447f88fe135c3d645e1807628bc56d819315c5177e0068015002e26e22e7c0671a5d135e3df847f04be1e6223fc8bb0f7d113e0448058889b130424043e58436217a0ddc17903750f8e2828d8e87bf142c4be43259fca0fba184c12101a903b604480e98042015201ec40b082e00f407480ed06120c94170894b078224b2192c417007a03b418486f506de102c20883251282255c1df88cb06860f7c63782f5184a09842e4896487bf31cc4ab813d169d0c960748417007a03b418484ef0dea0dc420883cd078224dc457834307260c940ff81f4864b24dc09e815907ca220a184c9030782237a076c6f5082e102c208839301da239c4768359084204f463e86670cf635ea076c411081603a401e86f501da0c2417083df064a255a1efc3cd116a0c96210813d08990c26795894a860f10843f740ed81d21bd4205841107261fbc1a1813d0fc6) (ReplayFast.packedGroup 6 0x1bc43f986ed0f2620042bf8fd501d615b414f87d5189a1af47fc89790f651bb63c985770fd610041dc86ec91b310a46a98d7f05e5186e0588fbf0246092a215c3c9063a186c215840b04d60bca3f9c7930aee1bc43e283b3080a1e4c376cf0f0dda1fca400c7931001235e14c80088ddb1e4c276880089431bc425086ec8e9b1d3420388e291a71dac72187828e830e9c1d989088e63234c3a084030e61234e202840711ad1ebe6da87ae88a304f422848b995e202fc4ee47af91b2101c3a14793853a1e4c3d74873877e0dea3c9c0eb053a1e4c24c84250afe0a64685888c905f05b424b4793853a1ebc3c9829d01d6077414c804b00111ebe68c89028f271e4c37a87c90b8a1f623c9c29d09323f8c481829f01d51cf6124824b028e31fa36cc20d0db11cb6396873c88e324744178e3b10e50a7614e84990f5e1e4c28388b901d61e4c7ae84711e0629841d18d0d1ef522e62d789851a56337c19e874b125122660508dca8f5f1ebc3c9850709320a742d789850676337a40bc3b3123d1cf6469873c8f5f1ebc0758f5d0f251c6e38d86c09027326440987188f1b1e2c24e878c8f5f0e8c3d747e98fd20eac3e147af853a03ac24c89030dea1fbc20086050dea1ebc2bb8d1b10051e4e14e890288e30a7407584990c0a240a14ec0eb0f2611c414f8419102e16bc73d83c9149a40044bc893d01e60a7476389c7087d205e3c98471102e0e4c64a4895931a09f613e826b0011205e23880eb0aee378c40b88ef1a1a1fbc78783ff0f6d205e3c9847101d609d473c8c7301422a7a3eec21b10d91cfe44a881688e31cfc238879311321d5e7a387c88e7f11c4332ca590fdd11c675384710eae03aa238c0eb0f261cfc238889911de15fc10082231eea2f9c1e18f590fb911c639f879301d61d2c20f841502a23d0c7ac856d0f921f641aa80a9070a199432c86b31c5e11c43fb48998b5e142462c484b95c607d23eecd0d1e1d1cfe7538d0d0fba23bc39f460f80ce0194034814d0456183a3eecd0d0fba03ac426878f0fde1f241d5884a8fbb14243c985b118b11e4e3c980eb11321f7413a8e79053231cc6858a9e91331e4c428c6f5080a1f223eec7dd1db51cb620284030e5910b60a5842c816702cc064484b8aee3c3c62586bd1b3a060c27688508ff30cc445c47dd89320f24526841120022a946328f8505b91d6e779875a8f271bd43c987af842e1df23c9cc9701d615dc7878757853e0e9c3ec473f8aee03ac787829f14551cbe2d889aa8e43001c02944ad92ba1d5a252cd75080a35820e0cef91132244a075c4ad1a621e8c25681c101d615fc6e341c189323f8c3cc40eb81d61fe420885af1bb2340a075c4a5095a288407587210e5e1cfa075ca2101d61294256856d0f261dd437687af19ea375c12f84fd0382212c54782df0fba0d546a987d081d7288425284ad0f2632943ba86ed0f5e375c27e80ea94431fe4256849914411fe625284ad0ff2375e3ba8dcd842e1bb23fcc577095a1fe267ac2c1057633d268dc56d1916346c35e47f9894a32943fc87751bd21bb26e3c4b30f3136f675c88e585521d3e037816c8e67239439983f90e9d239620383fb11c936ee1398d0a9b4f10c46484ce1854a33823a6c74d07f21cb2409c2171025238e1fd88e2895b1e8c6d384ad100d36de43c822a9b6b101420187329b67101437a4db1842e08543b24c97992e1df26d5c40507fa1d626d4c4090649369e7538d029b3f084410786dc9b3b22444af88491b2f05e46424d8d88220f526bfca6708b9259e12b8eb891f31b7c06687868f971f2c2508fa910011f2e3e5896709de23e247bcec71aa51f2e27584f511ed1ea672687cb0f52100c5504d7b8f8212843e24d758f4a101c3714d6188061b826a2c50f034134fe24c84829a771ffc25088069a6334c42bf8e6e9a6312b425287fa9a5f3e2c3be479186021e4246aca6708c110b621684608e431c8425288d49a371a6c7fc8f049a3312647f14cf58ada12943ba86ed1be61eba46ec3ab0732237266ec6f5042a1e3a1d1c3b30745336e0998c268e3704ec38d443d94a21b72172c2e50879329625287e6920f0e9c1d989069933084c10a87048e5f100c3974a218b5e33d42848cdd14411b661078812823f0ee464586c70c5e1b1433f81410802085464c845119b608cc1948085023e06a465286d909fa12c2301c2110c05234e20388d292071fdc3cdc49d0ffd0cce199849d1f711e66481879b12061e62205c40b0649345e0328f189a2713fc29185589a2309d41be4aa584fa0b7400e837e952f00045528a969a1f00840ee4d0d841e1df2685c0a30011340e3d184ab0fed33d62d785090ab133867ee8ce099e73f6c1bc4ce98b4a1192670c28d1b1119f61d3867c99a70e9c1dc8936999f1fdc664c4a7100d24ce1dc83a71265330619d815a82df06a40b748999df210143a94723842a2922390c7210e46226265ec04b05191aae09286ab02ad32462088c90996f0974656c3bd1b1132461de845a88e711cc3594c7d88520e42636c41308c9317e1078eea98bb02847394c5187da0f5c6aa8390989f3f2c24b46ad8b663322297c1510d5914b6296852f00e130ce63584de984b15bc58e4bef877212c234cc1790d312f162008a28976303346b04ba589f63c3a534c5e1017e25fa1f0c0cd07c1299e034806d02a9))) (q (q (ReplayFast.packedGroup 6 0x11a435d856d0f0a087c0af425182ba03ac2bb85810d7a1a14700825d01ca00ec12884910de10946656857f040222042db80a909a22002072c7f701d6039401d85770afe080471582510aee00141068ff2800b15dc2c086bd0d0a38042b684690d66095423d80190d7618641b187370009094627685810d761f141b1848c81cb224407585770afe080471585810d7a1a14700825d08d213b434b86bb0d421e0c231836301c905762bf80eb040200ec0ae81591f8e2cec59b82d109a105762bf815d08e215fc01d80eb0aee160435e86850d7608042be88450c7e0834234847b1c022c7c00c884b09420d8c1288381000915f62bb857d0fca0504724457d8b021af434b84ed0afa2984246c20d1e1d11c6075857f040215dc2c086bd0d2e1e2c3c48e2b0f061a841fe857d01cb317c3b2403b81d600ec072848d092203ac2bb85810d7a187c71d857f08e21c322f9c4f11fe21fba246c0eb0afe00ec07284710aee1604246871f0a0e1af43b28db109e22a545248782891b15dc2c086bd0ada1b7c3c4848d0ec911c64468e291b7611c2072c03b0a0e15fc24084c1096500ee075803b01ca17cc44884911b2e1c12238c88d1a1e0292072c0eb0aee15fc01d85810d7a187c10080e50be638ac31f86d901d635b425784e9163e365c2388403104518fe07586d90c7d17ce07580e50aee202c2c0430b9346357c0ba417b8afe05761008e2a81cb224401dc57701d613b40bd803b01ca312c77b86bd0d8e097434b862f0c062c7c185815d0b5e1294284896505be3cc428a855f039e1d02185c17b007603ac2bb80e50c06312c35d86190d7a187c2768b1f1dee09742f98cad061517ce072817b02bb3f1c72440e5807605ec276857701d6160435e86850d2e380412e86030dbe1cfc3c480e50d42259416f8d5d14921a3a072c5770b021af43428e0104ba13b430186df0e7e1e2465685af0d2e187c2b68f8f1ff20fec3c38a9f0816026405182df1e621454072850902ba3bec2af403b8a1600ec62580ef8d7a1b1c30f862f1da900ee285817b0aee15fc07585810d7a17cc446809903ba00ec0108009014a2a543e5805505ce221436f8fc711f203ba3e5c50b00ce0794371c1870335128662586bb0c321af430f857709da1f2c58f83631c761b8a0bdc0eb0aee128441b8ef7189609744c686bb09da05ec1b1820d163d20de2508c4b10171b1c31786bd0c3e142c76a44a18aee15fc10080eb0b02202c35e86850d2e38ac35080eb1c020974250480b81d615fc10085771c5611a427685810d7a1a1434b8e0104ba118c350473f88023e3a350c7830d3e1e02347c179101912862848fbb05be1cfc6ae417b9896025e35e861f0941001662586bd0c3e15dc2b68a5b190a05ec3598097000918fe6cb821b1c1e20fa14bc297001117be1de8ce08afb13b42348ef704ba118a1a5cacb141603045a9421f8b021b0c34782250a8a1a84042863f06961aec30c857d0bde087c5d9451b9c7620da246c4f11fe10d2e235851b09190396405886302f203941a547538ea604ec7608888885b102421648a5841a2e8a3d0c3ab11491e663cc87a086a702141a9463f89d6245a041c0830c7d238e5ad898c85cf103417348bb9d0622ea32ac56f0ca91246106849091af3bd480c489989d63aa2007c113001d20ae2d78fee901f02247b2463f822618fa26dc4031229118e59684db08c51d4e38c81410ea520060578afc8e0f083c10887068f7b0834107880c8e2f1ef41d388008bfb17f438b4801901e085c38947f384221c5a3efc13d06951f2e2bb85810d76186435e86031dee11a412e898d041a083c2b686e31566203a3dec213042a0e9c37f47118f7a1a7c38847bd841a084438747af8a22013c01283228f530a94004435d83e60d723c9cad509f629f2353c6a71ba11d0611a8741046116f6026802686c715b42348ae906c616f2072c0e504111d0e05b8b188e8304ec33c43f592860fd41fd875886bb25ac141415f8d660d740af42839a160a0c00446ed8726119414a46e3901a1cdc41544ad81d6097413a8b1f11d215dc574895d095a101c47546a784d6342c800430b9b2e0c2c10d8ebd01ca2ecc37f46918d4e1b9a300c6e3042e1daa1adc6bd0d76196433187a90f7a1eec35387b881d70d6c24c8fe31a1a03aa2dbc3c9015e1a42236c20f04221c121adc793199d09fe1aa8e3483fb0ee4497416b883222620afc61901522ecc0fe815f036605ac30085b708da0d6c2de40eb81d609fc25387f68943248c43d8e3b106503ae3e580eb0e8212843c980eb0cfa0a7c1d98d7a894303ac7bd84a1109a1d5a250c7931a7509fe2bb8743094209fc20c879301d602843768d1116451bb60758793094209fc37684190142372c49987d50fd63c3c70b83f50f6609d454f87de8e87128413f80eb04f62632376c27f094203ac1c3c3c918b909fe3c9827f0f8a1e4c2bf8fd501d60e1c14f87d4870f0ecc62586bb0cc615dc1aa80a9070d09fe07586ed04fe235a376c7931af61e4c2bb83b301d612643e58f0f080618143d944a18dda1284075874184f634fa250c6ed0f961e4c07585770e821d0c25083b3109a1ebc78747418f2615dc37687cb0e823ef46bd47418dda1f2c3c980eb109a1fcc14f87408fe71e4c3d78f7a8f971e4c07584990fe618143e547f3909a3f8c41246ed8f26) (ReplayFast.packedGroup 6 0x7223c3c06700d6055a3afcd9f19991d2624b82a30a691d1e63782a88e8307b4037843e8e6f0244393c15700d607b2391c8210df603c440f471d839636da38ccda30c5a3a72210c8b1084222d238bc9db09aa272238ac23d09411c4e4dd89c08e2327344fe84d513e91c3e01281f48e031aac12446f1940e27fc26a89ce8dcb0e943eb46df9ae20ce467240c9819220e236cc0b303a62022359c5131df60c6a350ce051f120df231fc4110c0b11f46ad457d8afa181416282b713bd18164f382b917e915a61378282867f0edc1d2893484cf30045fb84d5175508867028f8906f5074e302833f04ce0cfc11081d3115d08860ff85ad1b4221e40ab86071b22093a0e9c33f03fe16b40e9860704920884048815702423e044588727116a0fd41f041d383fe289c0e9863f11690cfe1e588aa84cf22ac2d681ff04ce0cfc2b48607049231bc048815700d607b46358b0503ea0dc45638c610602237a2b4c33f03fe37b424c84eb0b5a289c0e98f81126e0fd46e18568867f07fc3508ded0caa16b4359860704920884048815700d6048c0908187067d1ace0ff86a10caa07fc5138ded015e074c658833e8d431a3c3038c6f055d099e35085ad03fe181c12482210122055c0908f8104ce1a0c59546a183fe289c0e9862d1f023f4c6358cb1175e099e13389548d1f18b415740b396e602ca260c8ad015e3d22059c4c101662022330c0a90fad03260548b130f6a0b843f040b383fe37b406488af0b6607fc05780c9016612d432a88a906aa1264054899b0cc2314c45084db117919862d981ff0b26110425081530296115c22a81851f4e363c57b8afb15ca2b3c289832900fe046417d834d0c961a040d181a5045607b40b68dea8bdb02a445140c983fe37b40ff80c90b661f2405984b50b26126405785ed12721a5c3a445ed8caa16cc2f68c5301521a3a2f6c5b3094211540c28fa7067f02a4244899b15ca2b3c57b8afb00560cfc08c8cfb09262b82059c0c90b661f240ff80af0a62132c28d84a10296034c56d87d9015202cc3af8afe81672e0404d8661150217b402d80b28d2f101404d86668d1f0a2423f8af2819303243ea466784c63b4470140c98ec6249c5c0809b0cae198430c85ed019204dc30382191765195670281f4819302a406444c1898207fc40444c18982232c32a84c107a219cc5fd834912ad19564b784c187a2130231fccb118d60fc45d784211161099e13389488c5b01bc6504605872622aa2fec301113d16de0e384d08afb2ffc4f082bf17e115a61a48569049e073c4bb8d808ad304dc1a489771d55071e7148373038d146e71484f19d3e07d2260c5ad0b2512b657f8af70a822baa250c24f0cce092a246c5ad03fe132c2c8447b8b5e35bc49e8d6488f30e9c49c447188e2101c1fc870088e31bec1fd882084ab095443283fb0e1d025e04b825907dd118e433826510e107763e5805503b90e8e2c186bf0ca90dae342865908f215a41b5439f8a2233bc74b800884d709843164255880e0fe438a4251896616d210fc8d1073e233210ac7210635071e2e48e2916b2071a0fec50d1f06339a0fdc50d19ce3f620a7c26d1c51025e7c68f80800b025c00283b31246053c00283b90776025c4a888c5195a09742088cf9053e400c47f89691d92257a0a7c005074e24ec04bc14f03f600141d980eb0aee025c2c1414f800a03ac0a781fd000a0ee41dd83a703f615dc1c982150822087c801885e843f216413d8d88842b03ac408825509e20fcc20c85fd145107f600283bb03f615dc1c980eb0ada160c35e8685192a07f410a8cad04ba38043d18813195a33e413588ef11b21d3434d4215800a15dc07582510b061af41dd83a703f6087c10a87a2843f187c28d421583fa15dc075821e83fb00141c98c950aee03ac12885830d7a0ee41dd83a703f607f43d180eb19f223bc10a881311d22c7a10ac5770b061af4574825d1cee0fcc0c18b1f042a1c0a0fec005072620d460d81fd0e8e1c5c278818307f612b418e892a86c71304302427384ca1a1a0fdc0eb000a053c13981fb000909ce0758363000a0eec128847110bd094600283bb0f4603ac2bb8273000a0e9c1d182510b061af4342856d08c63fe423d8cad19f20974700886888f70e8c00283a70aee03ac10f887e88c703ac10882518e26094438c43a3800a0e8c00280eb029e00141dc83bb074e09cc2bb80eb10fa118c42d447184f638a2231ccf91de2219c27787f3145109ce13980eb06c7053c0024273800a0e4c64a81fb876621ea0a7c5770b061aec30c820d043607ec05e814e84ab21f4801885a84a332dc574421f95d209746e8415f8812396a002c803000a1e3c07585770b021af430f8e3b0ef900163c7800501d615dc2c086c70c5e1af430f850f1da9057615284ce81cb15fc100803b9c52095c4254019931a09cc42540058fee0064075857709da03940ae803b02be00141288ff307e615dc2c086c70c5e1af4252821f04aa04ec39188d284ab365c36e400589da1c740028b1e82bf006407585770b021af427680e502bd087e2bf821f111909462bf86030e222234209821f8f5e02920afc6df155a1e0a00cc15d01d615dc2c086bd0d0a380412e8cad01ca094400c85770b021aec30c873709221b9200cc5770b021af43428e0104ba32b42bb85810d7a1a14700847b0032)) (q (ReplayFast.packedGroup 6 0x9241e584d1050218b417a879103a616cc0e7824f0492014c6c4845500160f2c26784d1050207d46a88f810c5a0bd438e84890bfe061410c8247072601dc28c85e301662a645ab8def175e029c61a8e24839f014c0e984111ab6073c19fc5550db1073e00581d300a607d420885b309422b1c0e781db8906076a0e7c00b03a616cc250815303da06fc03780531b1211540fa8d511f022b1c1e5818509a20a0417a81cf0bfa22844c38266839f002c0e985b30942054c0f6806f00a6362422a81f51aa23e041e584d105020bd456381cf060224020e7c1d300a636241e584d1050212640e783930822356c27485e30a920d143db424783a616cc0ecccd11b4609220d6c51900ee06b46f78baf04ce069c15c89870b7e046459441ad8de2179438981ad048e02140ec861706a1091e38b89d683b7356c2898c6b0635074e02981f50146002412b81d303b6014c0fa85b107aa0dc43a38d8f0aaa1c0402a41d380a607d4051800904ae074c0edc8ab01fe217a0e3cce7100a1fca07fc33f0c21002e02981f5104203fc0e385b3082238c426587470f461b9400583730af9071e0e388ab099e3f8c7a7831c838f071c24683d481ff014c0fa80a3104203fc2d9841118a621941e585b71366076c12780ed0331076e0ed8cd10e923ae207fc05303ea028c07f85a5048e21967c28376848f20840e9c3d500a6074c40140ff9d1603fc0cd8cb1030e1e1c12340ff83ea028c004882103b607846688ff501fe1d241408b4f09a11b961dd86e4863b1f543cc831d0d1e21163088421086e311238ccded07a91b662be87a28d1f1fcc19fcc1b067d178e36c8802817f2e3c05f8ae08a4f3e742f1807514d50e7e31d8d5f1a990c4618889c3057a2e62188c2c3056a26fa029ce550d1e0c4402985b109fe15646898b1a8623014c34788450e32207c0ff83d3114e21942938523099a18ec1cf8181062224b240fc5b110e2092238cc84500a61a3c27f81e30aa2207c4558718908b1a3c2d8805310f207fc1e988a710fe09347df88810a461334422863a9103014c347886510ff014c347887903fe078c2a8871990ba1c6243ecc6b128121e62d884ff1c66093c2a8885d09c121c6092890b0455219627f8e688e332b5c7e284cc8dff13fc2918e688d1f014c116868f07a6229c37f8a85100a282c5bc871916a6219411c823f18422f740b28bbf1f962e7c0fb8e871631219637f868f114e0f4c0298a8517051c6634783d30dfe229c0298a85100a282c0578f928dff1a3c02984d10b8e133a1cfc39f117e3512347c05303fe16b4455874703ea13c41e880a50c76001c265868f08ae054c0a583e30a5a1c64635824910ba139a347c74700a607fc278863b099607d405280070c0e123c38c45c798d60a4e2478e8480ab07fc2d6824e80a70154029801b12b216c432a8e05006e07fc03281e7011a0f4c45380d3030a09345228a5104321c2c37f829d0aee16042e38bb280a71a3c02a85b100a60a4c34780550b621d1c02988a707a621943d1405380aa1a3c4348dd300a521a64b08cf71e9921962b185090512218e23f87ca80a71a3c3a380550b62079c45383d30f46014c14482570a1220de47e855880a731ac3e5847f0a120c6c2ac901d00a51f2e6178c29058a27e23a3c1ff1bd91a3e3e58837093201542d881850d1e22ac4538863047e1d1c2838ea71bb209fc5288089124a12123a3c8a709321e8c34b8a510112113c02984af000e1d1a0b8c49302e1218e34788ab114e13c442fcd630f451a3e3e5805507a607fc25c881f0aaa1a3c17c485999a2368c12648459d3e265213fc27f0eee11ac3ba47cb8f9607fc1e988a703e620e6057899484ff1dec3b6876b0ada15dc13f8580851f009414746978ee61ddc36e86970ed51f2e02a85b1049607d405280070f9520de02a883592c233dc39d482192c232c410e481f87a60f4422b8d82902727145cd82b9173920461cb8d62835b06b40da89d2900306b40da81b3176d1d063a0896c8fab07fc63347418e0e3e3a0e0c409087d015602a880281670c043d840559caa0704059857f114e03ac1e98741141608b45bc848309e201543af8481030a16945df880102ca08fc5ee4055816603ac2bf83d3114e1d040e0848309e201540c28bbf18d630e426a825711fa311a0e0c1c1016615fc1e987d50512104c36f41c1816615fc45380eb07a61d0450587a30aee07043f9436d800e02920e0c5810d7a196412e8ef703820db456580af0e850db604c80af06da3c7c58c47d5816615fc45380eb07a61d045058c2f0faa1e8a405c257051d1fce5058c2f0fab0ae461f475f9c52143c3ea8d5a8e8302cc2bf8fd107a61d0456d87f3104a15dc252857f114e03ac3af48018b6611923f9ce290a1e356c7458409117e28bc49247418e8202cc7e8857f0fe6229c07588111016209440048118afe229c67381fb09d22002405cfd10afe07f614281fc86230c44528877c90031ca46cf8f8e8fe7015471447d59d16008c18a89251fea019c37140558a1e1f546a08d450336008c0c38067073e01523eac50f1d160c544928311083a019468b80d307e11ebe4e2899f03ee27ba3a0c0b31fa215fc1e980af0a3607d40528007004a339c0fd85a10b4a1ebc49e846502a626bc6b88f1107de1d0417c87cb8c5a0aa23d7c5a10f5e1d1c12747af8e6e) (ReplayFast.packedGroup 6 0xe5e1a48a05201a2d421a4c39706860d243d943978fd60d143d54377940a2a1c5a841c7899a33c2093c1f303fe002c1bb88b30e52071c1f1878718de34941c8841f024e35646a2818114a21dc43b4877b072e1d9a1f1c1ff03e60ddc45983d5038e09342d084851f0a008c0d0899501563554035818106b50f5611c8cc313290e5e2bb844a838f22cc14487a3072e071c1268d2508fe27e456080b71619071e2d085b1038d0e5e144823908fe3e6a1bbc00b03e635e41bc85a306ee09346928391024e309a1bbccc319b60e421adca4508790bde1bb85a50909065e5a689fb01762c3a064c0630dba1dc439f877a808f0eec1db87ec8017011c0058e05006e006c0a6808f00a700e4511824c808f002c17b80c9032e0d6c1e88053008d0da60998b5c808f07fc6b58acd037a106c7db8cb1165a331c02381ec86b715a44c6419785ee07fc0fa800b013a0bdc1ad81ff1ad62b340a88f63032e331c6e4435b80160bdc0ff80c91c560f4217bc0c900160bdc1ea8151082a2b341e980a1131a04243878f510ad2065a17bc0c907a60d7400580c907a6028420c8b61001603241e980a107aa1cac4c680230bf20f4c20c80a11191032645580c885eb2c546d6899e83fb106c6c9824318c1032617a8f4f05ea03240dac96704ae239207fcc950511032617a800b03fa03240da82711095032602981fd00160bd426881f50e1e32546af80af08fa14bc07f825d039203ec07680f31a8635141f784e5030a294407f8499019107f617a805309a207f40058c95015e229c17b824303e6265217bc00b00a6134464a82f5015e11f44538f510b4e103c0f9899505ee08fc4078d4485ef02bc45384cf09a2126412e8995047e203c2e382f7030a2944064c35b0b0e032442742f587c6120c00583690b420bd46358fba86d3002c1f18e4705eb14a417a413993c62fec5b48bad14da2e3c0c8813885eb002c70e852f0aae0bd4057839709322fcc4f18af909822fec2f680b70aee16040e482270d7a03b432c8a6d06d20c0c44d452980160bd470e852f10210bd602982f50b42339a17ac00b07c6391c1f18053099e002c70e852f072e1264635848f0926171c2948e3103e606140578995047229843d7882505ea29fc10787768a53169467343e38016387445381b5044306b43d141b580a613420d6c7cb035a0adc15c8a0a835b280c15f8c3e80a7014c0d681b503fe0884137c4bf1bd90886029800b035a06d41108f23051108860ff8e2a836b002c1e983d501421cac25980230d9209bc00441ad836a06b20e7c41908360a220dac5b10c8906b600581ad192a002c25980530b6234b414441ad80a6002c20c841b09660a22029c1ad00a6002c0da81ff131a0f440a88d6b1d4204cc3168f34836b002c4c683d2835b002c2d881ad0faa263402984b30b4e1e8c453850910c506b62d88053001614ec116898d1156229c25985a70aaa152c28480a78f4601f626684890926204c23f8b6f13f230c45eb8e1f036a01f463840538016106420a83d10016014c05387d50965029e029800b097e12ca029c0531156002c20c84150ce6106c207886307c5014e0058419082a19cc42f88ab0016106420a86730b4a13340f980af091e39a411f89948017014c00581ff014e08846c686a0814f073c0d680a703b63d3a18ec55d00c614543b4876f0ee61a1c3bb41db84ae076a053c053014e104436f81ce814f014c00581cf03fe0f54053831c8a3321643c3816c814f029c0e785b1035a169412b883681271574294852b00e2054c049448d853a20221f1c43707aa10844228c2d16ee370450443518a46313c56b42f5963e20220d6c7a3001607fc37281cf00a6002c05385b103fe0bd41ea836f0c7e361c1ae8499035a202217ac053039e0bd418eccf31f090bd602981cf015e10441ba8257055231bc4ca41cf801607fc02981cf07aa07cc1bd41ad8aee06b2123c1ff0c0a13420e9c0a90fb1029e0538f4f00a6002c05381d3048e001c6de42479f0a029a0edceb90e9e2c120e9c1ff16b613420e7c00b039e014a053c0a70f45062e031877c814f029c24181d30315076658b82b9161d062e029837b06ee16940c541d3801607fc02983d5039f10440f9837c835b160435e86850fee200c5b587b68317002c0ff80530316362407f81c68317002c0ff805307aa0dc46ad40a7801607fc02984d119ce16940f98b608017195400540778b4a1182005c00b00a607d403b84ff0b62361c54a837106ea22ac31d887d099a0c7203bc05303ea028c7c2800b00ee1d1c54287a3100a014c0538d890d1d029e053800b00ee1d1c1ea85b303b231ac0c58b1b055e2a24273418b8b66125c250814b02a614b2053c00b00ee1d1c54287a3100a014c2828d8b0e321a3a03bc1f500a601dc2688dbb0c7501de02981f511560f2c1b983710c760f8c2658c6b091e139c0c08c7b0f0e181a005c1f500a6002c030c0a31f09002e123805303a636242088d5b001607d42d981cf049e09240a98d5108aa3e0403b805d1982157202ec7a3095e14ec0fa85b3049e17fc6a8814b04920614220822d0a9618b41158ad3034601740d680b280bb018402e8a75065e30d42ef8b7d18862f0461e8bdf031617aa03bc1d300a616cc0e7824f001607d42ff841103b6014c0e98d890b66073c127845503ea35447c0800b0bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x35e42d280d90872011c0d3832f83c62174272848d064f080c5a980c11595058631e810b8056024e14e87a2805701dc0ff800b005607cc0e3810b15b60f5c0498270821707fc0058077047e00ac0f981c7048205841eb832708fa350420483930932042a193c43d0909058603b823f03e600ac0e381ff0016024c267848f054a0a9c3d4816108fa008c6a0832711820bc41f384091166291437a432790ba1384763832708ba30ec4ca82210f450c9e20e88b3132a355469b83f082c338a4045802681273a9c04982571a7a3e5403680ab0721042e40485770b021af437a87c90fc619644c840938aaa1212015c49900ee08dc120823f03fe002c26684d10912078c0ef85550aa218ac0f383f303e621743d1816d15ae1ea41538c7f02160d2c25789ab19120f5c45980d91b4a080c0158023148a1d6c049402b902620044018b6702c226540158d37195630dc19783271881080e4d389ef040627421a5c4d1099a2b5c1f9805911de009c1448da712fa0dbc06c804709322914049cd9f01250cd660c82b918210b1e1638a10865b26844d88996858f030405d8a8a85771b6c14ec29d035a0b1c15d82c113ed0a4e5978bbf04063082110c3bb0441091e2f287110f6107660ec89a0832f0ddc0cb8f530572265a110c3b10f8d062e40284c10f4505c61448220824f07c470d8e84812f2b1455f8abc81273e3c3794077812e024c56d8093012e07fc03b8a8509061d7c0c28df10896062a03bc093012e07fc005812702e2133c123875f030a01dc11c81530296123c24982a7069501de0f9800b012e024c09381ff02e2133c123875f030a16cc1268cc3071201dc6f8877d12fe178405b80bb152d01de03b8484848f16cc280863b1ab6115c204824d0c5a385414942078ede1dac36e8d9f040d05c62838485202e39a2093c093012e16cc0ff800b024e133c0b881f3091e124c15282a7048e08e40a9814b1a4a01c41c88c7d039a114c19a8e311d0a0612123c0970016024c2d981ff049a330c513839118fa10c419a822b1d0a019c0e1875f00b20d6c12383bb1011091e5348819103505c60058411048e32b2093c507024e1212049c0970b6611040ff800b070208b404984d1100a05c42098de51a52314c1cb8393077a1e8c0c2852d047211546928fa7137231cc19685490a520c5c1f1432d95a227644d48a0113e62814506808503520cb22a4c2b916ea2f6c0b28bbc8a5b104c28cc5b305090e5e04b81ff0126134440285b302e2314c6948de5001607cc6e787a3072e0c5c14e43978f460614031831d0d2d05c60ff809309a2201404b85b3001605c41de81f3072e3494144847f13f62c3c05b8ac2872f0a241268cc3057b11fc0cb417183fe024c40284d102e20a243d1829d835a0a7415e82b514090a764fd82c3185505c604b800b01933f743648cac8127025c25780c9012e16cc0ff800b02e20e4c3d183970a3221a40c2829d0296113c049879907c7018c34b429d90d20614144822d053a0a9423f87990a510e5e2d981ff0016133437f83970472054c0a584571c72123c24982a707c50a764348185051216cc116824d043211fc6cf85290f320a7415386f30f8e0bcc1038d530fc1146627f8562872f07fc00585b3072e157c21ec5a5050b0e2423041718192025c2d981ff001608b43d18171087a158c28584ff030a113c142443d8b6609346618391086208ac0e5855c82e3002c0b880c90512025c0ff84cd091e0a943d48027087a1cec227443d8b660934661839118fa10c419a822b1282019c49f805882e305c406480970b6607fc1168425087a0934076856309fe1e8c0c28284863b206418e4285851211fc28c82850a5327ec5b88bd902ca2eea28cc9f917ae2dbc0b28bb8887b025c2d9823919d205c404b85b30ac50a16163829d12fe1dea0b8c0970b66002c14285a50a1613fc2a58d71127a1194217823902a605c41f1c185069707340384285850a025a18ec3b110610a160ff84cd0b660f8a064c097095e025c2d984111b0e002c65681ff0bde13343cc84251be206140c5409783fe025c06482710b620c72138c1fb04e20a14004431d8a1a0c7424240c9812e07fc0f9835d07ae22cc06485b1048613440d3c805069503260ff809706ba0f5c45982fb045a14640648f8500460c74268880514f6282c5ee8b79173e01d40c98cfd034e329a18ec5090ac6049e80b855e819307fc04b835d07ae22cc06484d1044103260ff80970a12158c284843c812f07fc0f9812707ae071c3d180c904861e1c7d38d250a5614a412e88bf06de25642d38d870302025c4ac8d9f063914a61be85a50a5114ae26888050692281456480b7162d14a62b1843d8abe0e5e24784cc819307fc0f9812707ae071c3d180c90b6213444028349140a402c5a841c78b922d82064c12703fe0f5c0e3836f0b4e13a43d1824d19860e4c21e84cd0f320e5c71c8df118f6367c064443d83fe071c0f987a3049a330c21e84d1100a13061a48376887b002c0ff812707ae289c1b787a90046169c12e8e391b0e31ec6cf8097063b10f418e844b81d6202221ec4e90f460e4c24c8803087a380434586890c721b0c16487ef0686161c3da443d8dd61fd439f87e4838f07fc09383d703e60df42d287a3049a330c0e3843d09a220141cb443d8ac60f8e247855e838f1e8c2668799038e) (q (ReplayFast.packedGroup 6 0x1bd206bc5ad02c21c0425040a781120c6a049c00b0056011c04980d70b62093c05383d71a4a16c41248509191205c41c840d7805607d404981e31dfa035c0f880470056042c18d40d78126078c0ef85b1014e00ac00582a718fe04a406b81308127029c023802b021607ec04941718a1216c473a855e8273133c09c40a7808e00ac00584171562029c0f8841703ea0a04051810b06320c6c2d085110a061acc66240a7854a0a0a023c047014e002c2d6802b1bda32740fa80a5000e02ec15584b5001600ac2d68c9d09e237b42c987a3072611fc1a48f5a82c31cdc25041399cde3012053c02b03ea05c40158cd1014e058423783d711663a7c052851b004221746b18138814f058402383d71166029a0b8c02b03ea0584023802b07ae22cc74f80a71c520294010848319ce18ec76385a505f232c4192821914a2081a0b0c02b03ea011c015800b1a160a9426782570db1011e023802b00163cb42d88c9d01760aac0038de0817718b46378606808f011c0f385b1005602ec03681611bbd059626686d882c3011c05d806d03be08aa06bc13307ae0e4205dc0470056078c0ef81e700e204a405d85b10016035c098c24b07ae36bc1c840d7808e077c0f381e300e202ec2d881330256049c1f8841d1bb218ac3d182890aaa035a093cc7b01ed02ee02381df0b6200ac05d806d18de08ac12540bb805602ec0fa410b8e1e3e1207bcec715ae07c205dc0470056078c0ef81e700e204a400585b101ee092c6d780bb072103de023802b03c6077c0f38071025208f40e480bb832e0dc419f862a80ef0c4440940478b6200ac12486ab049d00ae015800b008e02ec03b85b302a2106c23240bb808e00ac20d8ab103fe09c4023802b08362ac40ff84d1017608fc6a087a302160c5c72780a101ed042e4c680d787ae0a7205dc04703fe035c05d81ff008e00ac20d8ab1100a134464a88b317ba282c08581fd045a2de40b28bbf0302071445d410b992a03de04e880a817707fc023802b08362ac44c6809387ae134404940478056002c023823f017610543a58431085207cc7c840bb805603dc47181ff07ae002c0158047017607cc11f8f8500462274710810101b604b41c840bb801600ac02380f7047e042c3a584151ea210c405d410b83fe00ac023823f01ee07cc4c688b307ae12142d281031aaa265207bc047047e00ac07b81cf05123504050898881ef002c015804701ee08fc120841500ee119207bc04703fe002c015898d07ae22cc05381df03c608dc11f81f30f4606040d684cd0aaa35043d4802701ee080c23f8f991695029e2688170808f00ac0058047014e054420a85b30d5a3d441b480bb8a0207cc05d8102814f029c023802b03fe002c47183d70216095c7c2802300a634941c88f95001607fc015804711c60f5c05388b302163e1401180531a4a0e4412181471a8a049c0c28a51054e10ec20785a708fa04c4075877a82632b2c3a18a0a824f095c280812709ca0a9c178840f18a20fa4487410b91c6095c2fa40a7808e00ac00581f3014e054420a86ad1ea2040c5bd8501017723dc06d40a7808e00ac4c681ff11660f5c0f980a7001618ec24184cf19ce235c2d0818509260a9c1528e670012009c1ea824d039a051c6ac40a783fe12ca023c02b03fe002c02380a7017634943d180ff05120ef4050852a8177029c0158047039e0a2400580ff077a02840818d5503fe134401580a10315029e0158047039e0a2400580ff014216c471c8d87121e029c126889707123b1c4a540a7847204243078cb8808f00ac0ff800b008e26341eb807782a2105428c4047805607fc64a852f116605c40ff84d10a7613340158c950a5e22cc116848f014d00ae01580471ffa02ec03b80470056090411f81ff01ae104c2578461100a07cc1c5813481af0d741eb40bb80ee011c05d810b005608dc120823f03fe31b406b81890a2207846308a3d1a0224944598131187e2d4c6108a0b14f62e7c61c8a2d022200340d985ea81af01dc11f8241008e31b40f9885d0176002c0ff804718ea01dc085802b046e08fc45980d70722355419388050a120cba06bc04718ea07fc45980bb04ae01dc0858d3519a200ac19c8f95092e06fc29a8237047e07fc284854d01ae0cba085c30f061902ee085804700ee090411f81ff001607cc72084130509011e0b08047032e02ec0158077048208fc0ff800b038e0f5c21e8480832f0dcc74f41618056120c05dc1ff008e02ec144837300ee002c11f802b071a0584402813482c301dc120804701760a241b9800b071a08fc42c836f005607fc2a684970f3204d6163832c817700ac0ff8077047e04d40f18a3d0f46011c005838d057a0e340ec83bd0692281405d8b50826b00ac0ff80770016011c09a87a3100a0e340ec823f03e6065a09ac00b00ee09040158047047e077c0f38059071a0e2409a81f102c2118403d833b125a14e20b0c02b008e01dc0f3805900160e341c4813503e207fc12083d703e6009c1be885d0012169467182a119bd04d603b8237048208fc0ff800b054e31fc09a816107ae10b406c41618f52028c013404782c2011c0158077046e090411f81ff150a12042d2850f08ca37c40f981c710ba22cc76385e7064e291407586f282c3011c0158482808f00ac03b8237047e07fc00581610f46024c1448dcf06f2) (ReplayFast.packedGroup 6 0x2d9453282551d9e064442e8ba684e320942bb80eb094a09be6cf8a2884cf2b54808826704ca1f72133cad50f262b748079011094a1a3212dc5750d49090e2868243090109563b586dd0eda17143bd424f889e1192123ccd30fae0e843f642439d36133a120ca6101d60a547c7820f04fd08fe65c898c847b0e1c00542398f8a15dc11c41bb919e14ec41281ba8477145c11d41bb81d606ec3f387750f82083c28e41bb83761dc43b5876f0eee0d5c1d58e06837715cc075856d041e1ac4666869503761fa211dc2e1113108e63f5877907562d8a10ec0eb0ada08ec11c87a50ed21ec410e820f14e108ee3e887750f820e641078f8e847315dc2b68239043a08f4107823a847b1de43b68a630eed08ee075856d1f1e315c1cc87d284731f0c3b587bb0f7211ac17083590d3108de3c587810f121e843c14221868e0ee4228421d86ae3ce210ac2010a35081e1328a5c827f04fc30e42038fb61bac3e78bb10fc907f65ad863a83f7103455841ad961606b4487415b89ee056a026c503083600ac272804d05d62c2a0f3ca41152200020f0c0ed08c9070e0e1845a83bf04bc55141c78a02212c12c84e482e3404c0b8405d80ba342a0e1cf3b021506ce19e867a82fb05f410241a7834e09520d6c02301b5069e2388733043617020cec56d07660d5c71b419984221c7a0bec17702f9062e2b68a29093a1c6c449417191ea13f442441658b5e0f24208810a82c325142c2891e82bb160c35e8a291dd613cc429415b8426170a04bc0970bca02dc26b415590aa0e9c807414d93e6304c15c8c1c828f2aec58380b5168d04e6740894a825319e41fd821b110d030655a89eb01822cfa093cb1b0ab103f621080fc821724f40aa846481fb2ae45a280c113e103ee46a82ae81ef0afc1628c0e81b72c2c02b806501b503c60378ebe81af33644aa40cf9fee066a064c63b0a02357c27240bb91722f9a059c0bd15e1029e6dd82f681270cd44f7402b8012147c015406389fe24b426f405d85de102a015c02b0011014e4168217142d011e1778da880570ba469a4019803213dc27a84f31045006600c884709fa23c200cc4f909f6209a005c00b003216cc01b806700ca02340478c868033002c01b808d011e00642d88c9f0499006600c800b1c0a00d401b80670036023c01d818100ca023402980d3000e01a47c481ff0056071c31d81fb11660f5c1798a51148a1bec37c8a730df900ee0cc81a10a0a061a015c1ff00161344402803700ca023c04680670302321c005803700ca381400d808f011a014c06981ff0b4608ec35088b307ae0a4a00cc6550017011c005802b1ad616cc1b48acd1b2235aa005c0470056002c00c803b00b900662d88e3903c638cc10e80fd033a051c0e1822a8017011c0158063001609bc259400b805607d4023802b00c6212c003800b0b5a391c00c824f029a015c1248c7b1bda12d407d839f1b1e11f431686d701263b1c059834904cd024e3ce84351039006601581f500c6002c023802b109621742d68e471bda001c1cf8019028e352c11e8d9508fa3b1c18087b6803300ac2d684a08017011c01580631096024c7fe8007008e00ac00c800b11660f5c15282bb0271024e023802b109605740054063808e00ac031805d0b620924127814d0c5a056c2ae806300560174023849901263c8c0fa802b0b6209241278047029a002c316815b1cd213fc2d28c930b2637ec07980f901320a241c9838901ee0fb43c888cf01661f2433387f6812700ac02387a31c5622cc1eb810b1ac501f64c08af080c7011c015800b1c5607d4425809d10ba01742d881df03ce042c15082a504b601c439e8d3919c6051c7cb812b09b2316402b80a680bb00ac02381f5013a212c715800b00ba37b43d484ca80bb1e8c45983d702160a9426381ac808f011c2d9802b01260924127814b1b4602ac031800b095e14ec6ee822d03ea08ac40f8a270c5a03b40e581c310422e840858cad014a001c1558ea7092e1e8c2af805d08aa01f4534831c8127011c2d9800b00c6024c0a58c7f085e324401580ab1bba13c41c88457054e37640b24093801600ac023806303c6024c2d9824b095e077c0fa822b0c5a04a463d81270216338c052800705563a9c3d1857d01161544053c47f166a091a049c5b30175018e031802b03ea011c2d980931c62146c1ba8e288127011c01585b3001607d40318c531bba134440280c91d3e2892031c02b03ea011c2d9800b1bba024c124824f0432289c63d85ff1742042c656806315b610e405382210f21029e023800b195a00ac2d98249144e2e84078824e80c713443d1880500c60c7410340938056011c2d98715005607d477e885d19a23c2402385b3001637741258d5101222e840f6810b037e32b46d280a5000e0aac7f4849715b61264049880907761e42049c02b008e002c0fa85b3049635445d08d251b4a139c0858cad026e024c3c8826716ae261c39180a717520ae44e540bb877a033a053caf503221354537409386362094015800b008e37743988740808f024c023802b01ae029c71986ab0439029e0058ab10b5a32740b084f11e5a02ec02a86a303e2029a05dc5ad1e5a142464481e701760aac639821482c33cb428481f109c9035e0238093001600ac06b85ad12ea3274098c7c90fde1f8c1d686f481e304dc3e487e301e2))) (q (ReplayFast.packedGroup 6 0x14c0ae8099009e13b40e2859d08d213b42c186bd0ade3ecc3a2819d0ea1013e17384d30a22335c02780088133160c35d86630d7a057402e800b0262105c13a8cf906fa026406b89510ec21f7c49d40d780ba105c0058cf919a6189c2b781610c120fd406b8eb309e6370c0998a1f0d2104c6401805d00a60574098800b02c60b9c004415d80ba014c2d98c5280a706642bb8053001601742b7858315d21af412e86f502ba105c67c837d013217cc107415d89da367c0e240538332002c02e80530336367c0ae8161100505761fa815c8337014c397805c80a7069c383805d0afe06642c186bd0cb2069c2ce86010b36014c441825d18ee066c10b86f4834f06640d381b7038b28a46d58745178a246a0dbc59902b9069e2c186bd0cb206642bf805d03f61ce43e48eeb033720b4386899110790666005805d033225e42bb8d9f09da2144514419980ba37944014177882615820b4c2e70505058e027827906410586175850319f209d44a58fc1025a0b920afcdcd03f905564a787a11241054e0b1860a80bb039402e87f6819f033c66b405d80ba083402e80190331047e1ec843880bb1edc0a984a70956006400280e50f1e15dc37a880700ba047c3f7405d920601743d1415382a6101c37a415389f22c7a094c56d0746159458e410382d2182a074c1b70ff103260de8b088033006407280c90932240c0758ccf0a463d32064c00b01d2225406440e9820603942b68edb01d215dc2c186bd0252240439a8a151f6504a6072810301d215dc2c186c50cfe04a435e8edb0ada13e409983b902a61fc409e86f482a73ecc3b141339f661d62094cedb11ea1d744b18221129903a60818edb001600644b08959041204cc1ef8835025205fc0a980e909f20dec476873511ce0e4c1df83e111bd054e00c813307be002c4ac8961025205fc0a980e981da03a436a8fb082a715dc1bd83bf04cd04ce10481031db61edc27c8b110aee246c5f7874482071edc07280190016054c099838702062c443e441038032002c07281530266071c20a857f070e16cc47a8817123e15dc08184030132154c0b081a71271054e24c8215199d04ce2d9800b00320394104813302a607a4591842b0aee15b42c186bd02aa2ba412e8cad04cd05564a38fb50ec1054e00c8209026603943e484a502a6240439a8577142a0ecc2584153894a13e41328dfd110504ce2d9800b12b204cc20883c903c239ca099c96100161cec0e2857702ee057c0f1883502a608ac10c8125026611741c983c30b02055435e87451222033430f820a8207054420a800b0e56040c65f804b1aaa002409a82990991054e28285b303360934777814b02a6230a10ac1e312a507a62828d8a838f10540a8850b1f623a846ab8c690e7500660e38019093203ac0f48cc9041107a62d88d12803315fc0f48018841f210c38687df1075006600c82090f921fbc3d087b6841303943fb40198afe032411e8018840709946df41fd8ee612743ba41c7838e15fc0f4c00b112a00620e3c0e5120603262bb80e50fee1f2406487b6837702a41aa825a8323357c1f5418f94763c7428a8f7c819f008406740d78d06035a0bcc419013e2c2a0a7c3ff1b0104a62d881e312b225840bf8d07117e019464340e5825203940a7800a81cb04a40728170819f033c0748067030d05c60948e29032215fc094888d1b760852094c129031e18ec2418005096e002a094c1710afe063c0948d73096504a60b888e30afe090c6fe818f0c7605c44718129090a16842d28825037605e447b8a611a1a3e3a0bcc57f0b0e1af430f87c9104a00141208151094207cc13f81030196083c7c78209080605e43d841bb8f922094002800b0fc60fdc10e81c7037608e20e3c3c30a5d069e1e1845e831f063c0c8c26d0015063e0b8857f000a08040e3418b83d2157a0b8c57f003205c4005884d06c6090a0b8c1290afe006414080050c7609dc301878f0efa1bd43e487a3080a15dc10d83af199a392c0c78c8481930ecc34f4019803203240c5800b1b3e05c437a87b7080e15dc514829f1205062e0b886030fee1bd43db84070aee28a448184ab053e1e8a094c499150a03aa064c0c9094a367c3e48d2f07663dea064c0190192002c13d83bf05ed03260028a8509320a1200cc0191011018e24c83511009017627f85230976261200cc0c900ba018c00c812882ab160435e865902a9006600c818b0cfa002c2bb82930f921edc2d884bb0d3e0a84075418b8aee11b439689071e1d0066005801911de16c425d82a0825305c409441558d3e1cd45c088de825312942bb890304dd018e064805d00161a9c0b88d9f0aee3b6c1238f0e80bb0324002805d052a018c446819115ae31ac7e584bb09b901760028603019215dc0aa84ff111a017454a84270406404c76d8129031505560028603019215dc446805d02aa069c3a640c98192002c136844d0c7609c4005826d09060b4417b40c9815e0014100863b03fa03241368e9f003e0f4c11342a794520ccc7bd42a195ae156c0c042958c0600642bb84a50cfa3c3a0aac60300320552149c0191b3e1bd43db87d9074e101c7bd42858dea12443c742678dea1f6412a83a70961095637a83fb0fc505562bb8a291e1e332423c41298aee04a40aa8f0e8323088c02d80af0402064442a866115e10646100822304ce) (q (ReplayFast.packedGroup 6 0x25a013ce55006a002c10080270b1a07cc02b81db18f2002c54f837d1c7e01b401e8159038900f61a8803c806b3954005820100ae009c2c680fd07a2162c02381f3004e0f4402b800b040216346358da9015e03f43d1858b021600d403d800b07a201642098c6b08c20c6c19c8f3b0e420aa203dc00b0402009c1e881e300ae07cc2c6858b01fa1e8c01a810b015e0166111847f026a030456a84a9100d00d608583d118d636a406c80af06a22f2401a83d1095e31ac005807b1d42088c6358339087e3cec035805902da048203dc00b044612bc2d2807b0ac61254045812182ea11fc0f3410b87a231ac057800b14ce173c22b82a9105e169c003810b0a6a14143658ec5012d042e2578e39089e025e04b87b681fb076c2414047851239f4582841311a900d62578e3903ba407403d402783e6002c10080270b1e168c2d5815906f202bc72a813a804f07cc005820100ae320c25a802702b2011c65f8037006a3e24033806500d2023c003837b02da00ec0698e9d0ce6060428a8a4514a21be437e87090e0a1aa438140478016009c0ac80af03e604ec00581591af2058c03640278016080409080570926002c10081f31ce6162402b84b5190603f43d18027030a011c2d28513190631b4085845b14ce368479d82e71d39011e00581eb1ce602bc2d384130276113c05c4027824e1694281824f03860a2401380470011049e63584e481fb320c00581e318d6123c6d481c30b4a30cc66b80fd08ba0ce479d8ed3055103f62e781b70dc502e611180b90366057a07dc06f19fd01b61f2822301f9015e005820100ae16a403680fb1e46263405087ad083232546c383cb024e06b209cc7710eda22943b24127883202840938109047e008c68b8190824f38646dc813881f73954005820101f6163403680570b5207cc15681270b4a232207dc0fb0f4607cc0058159015e058e4ca80b9844602e41d2900e81f7002c100806d07960702036c0fb033601b433983d100160abc0f98e19107101b602b80fb0016080472e806d0b1a0abc58d8a5680db397420a8f230b52002c0f9806c81f739540ce80fb07a2002c0ac80af027503ee0c3800b0402015c2d4800b02c6361407d41638b4a058a0c3c19d0016015c0c380af034e015c285800b040216a40e0858d024d07066c28d7f055d069e0ac83d10275061e2858cbf006e07940d0415f9ece02e64c980c50172267207ec159086e03f2090c03700ca01a4046845d03822d0a02bcf4f00ad036e0848121020d015e0f080db0996002c100898d0336069c0e381e90b5610540f980af04461a4c6c282af16360ab40af806f00d2001c6ff81d9112e2c2c0db8ad100ae061c0e841e98ce60f443f941d183a202a480741d19846305c5da8bd51f4630720d3c19b131a132c005820103a20f9411181a70eaa078c298879d03d1069e33983d1034d07a623f8c148337381465f803703360194046840f1ebd074600581eb015e2074265879f0efe1e5429281d115dd078e2d58c5283c3395406d87a303e6132c0e3800b015e0abc5338134838f148429287fa838b3f1c1a48b49135906ee05487cc836f02440f741a784460f946108c1116da37044f740db9e9e036a0cccf010901062e03280d281b7002c1008199001607cc714818b0402069c72384850b4a01b66c282af055a057c22d806d000e036c783418b801608040c581998b1a120a0c5c1f30332062a0d9ca5114f9062e0058201034e121405785a5036619cc72a818a8367361422d41a78b421624243419d86da0ab20cdccbf1bf200da0ccc5c906fd04ee4ca886f14661c9409d83da831705644ca418381521e120bbc7970efe22943ca41758dde1b9c36e8ae70dc105a615782ad00d22a6a02bc4150b561d54365805682c70abc58d818a82c328c45908a3114862a4a0aac155049504860908e9282bf361434983ea82bb12ec43e41559a120922097c5a9098a1642000c001025e064c5554153908204f4385409f8832027c5258f0c82a315bc201820682670d542bc856a8263080c792412d91ba087a075c26304c22182015c081000a013c2bf802b02ea0ba4100884a805715fc0408201000a013c0fa809d0055035e0d984de8103013c237808101d6035c2d88d87081e106c213890281af3324040c019009e020406b89b5048a29e206bcd93013a0c2a040c04f0836002c2bf80810b66054411e89050e961bb420f87c903761f62040c04f0016225403886bd0f921fbc3be83fd18bd01c62bb858280a7055447d404f88de02046678071009e3374040856f00a615dc2c186bd0c3e035c27982550d35035e3418a5a813313cc4034081810215fc02e804f000a11bc24c879b00c6140c291855d1baa12ec4174081809e337402780990aee160c3c7804f000a1b1c31786bb0c321af430f81890a76134c10d823104660204096409981ae15dc2c186bd00e2013c1fa80990f1d04b6102815303f1035e027805d02ee001204cc1830ef901c62bb85830d7a187c027800500ba05f4029c04f0f1d0126175840d0a06384c1f78d69025a0c7c024807106ce138a027c46f009e333c02780eb00ba3794005849d093211bc2d881fb084a286c4d587390aee0ccc0fe815f1749013e2bb815d00ba002c2b785830d7a1aec331809909da013c67c816907ea28a41fa81331b863ecc348404f80ba) (ReplayFast.packedGroup 6 0x2e543068b87045e06a40a281d706823452056c0ad1cfa2e3a093c2d71c09044607080d31649043e088810f170e3efc5704015802a2d52056c113166200c403280bd015a2b82090c113006201940568650822700c40348065011a26f40568db9017d042e0338189031a042a018c113011a2cc41c4838f00622e3a089c9bd07120e3c05f410b83022dfa06ac0d51649041617d8303066e09645c440ff8c9e03a62e6895a801f2e345c88329002601cc034800f15c2047434085e90c9619d41a682fb06060bfc5c48b8b08720f64211802d87020e0c5828b8e801f2e345c88329002601cc0348067001e2cc40468d1d137a2e14006802d1c221744181865317120d4c8168b95202e2e4a007cb8d17220ca40748381001e004c5c6807300d2192c1a6830305fe2e245c58b0518d62e3c16780c7137903a65c88113171a0ca400980730d023ca432583d9069a0bec17f80e880272e3403482b300262e3c16182b5058226f45c48b93011e021c0468257202e2e1452a8b3105522e542a08449070206ac0828b91022603fa082cb8d00262e3c16189bd056a2e24159808d166230ec018c0bd15c1004e5c6806900262e4c16282b7137a2e240478087011a2c1473e8b8514aa2cc41c08b910a86111c089803101ff2e3419480730b7e3ca417d82ff07b203a621c8b8a806306a464f8b8680270acc5c680690026405c023848f17120e2407f81f11722023c043808d1716261c5c28a55166204042e98631001e0b8c0d284d319462dfa009c2b300d22e540188b91020a2e2469e8b0509120e34570811d002603a45c280910ca103a65c88b95171a01cc03280670a8208ac0748b8680272e341958073011e021c0468b8514aa2cc40d58cbb002504160188b91171a0cac03982b9137a023c043808d170a29545988541060604042238cd480632e3419582b300e601a40328e7d1fce0e245c48b8b05520ae417e8007137a00c404780871c462cc45c28a5515c204040d5810f1975004e00f810105f60bfc5c5825900260a2c1b98aa88027004c5aa41019c7a2d5207fc9bd171a0ae469e8b8881fb02ac32840f78b52164207ac1ff0d6e002a060c2c31c2102e648c8f831c5101162d185a1008a3fb480a40b38c66002a04bc45d0b56025c2c7409381661e8c2d780930182154405c858f0401030606085af08b616942b184c51011024e2d7845b0b4a03d42b184bb08ba03dc003833b01260ac207bc5af08b610545298de081eb03d42d78a53116e154473880b905ba34cc12b870f1fc60a4207ac45d1d12030476e8808816716bc52988b708ba0acc07a8e8905660a2405940f5856616bc22d85a51d4e03d436988e081eb405c24240c18b5e116c20a88b700b902e622e814b067631fa059c29d012f011c049cd250721000600081de810712e42d480270b21015e20a85608073002c10040198166024c65f81370402002c07a824d0b42168c01c8fc900ae2d7c5e88a5f012e32a416d8323090e2f3c5ea801908ee0c0c47940578166024c100800b05a602cc04980390402002c05c8895026e03d41268cbf01ba185403385a103423f242d9822d00ae28dc68f86b90326176441685f7172e30640418173183e0a7c68b40b9826e02cc049820101ea09342d08cbf007206847e485b30172015c51b80970326054c02781710e0a04f441f409797a602f457640398166024c100800b05a632fc09b80971aaa28fc05780b30126080407a824d007216cc1c780c081eb32fc09b8ccb0172025c07e8d551a6e28fc22e80c196821ba205cc0b301260804169800a816704dc05980ff13aa0b4c01b80651c4502ce5f380c3017a2abc7e48af08127024c05c80b317ce030c5578e050cd60b542ca40b981fe024c09b80c113a902ce0598be6812703dc04984990172326c74c8e54817302e4060810501ea024c654810b08ee1264241812102021d4a090c1370c0d042e58080b51569041605c80ff85a6381205cc093093203dc2c78cbf0b4204dc64185ab0b5a3f1c01c8ccb034218542d181051c0a0a7c6cc8d1716821fac0dd81391e262bb2049c0f7012612f42c680b8812704dc04982d31caa38141c6814681ef03dc07f810185a6066a07fccbf01ee07cc07ec1370202025a07bc0f701fa0f3c1e2816881fb03dc2d5858f01ee04dc22e82d51c0a33ac04b40f7826e181c7e340f5954e02d456f405780ae2db2060c0af078e00dc03280aa817300dc70280650156025e04b80b5017a2ada04bca8301862c0a049cc21018e030c05e89f315763f24583408b871a02ba03dc02319ad01de040800480db02040bd405993ca0f744d24057817a030c0638adf154e3f244db4047891e2c6a01ec995146600f448680c3133100f6519898b131d00d60bf819e804f002c1008057004e12d407e8198804f009c01a898d192a095c73e800918d6252c0118178806b015c01a81b50f46009c005819b006a088c7ba814d01ee27b415b89ea806b07cc01380af0336002c10085890b1a00d40e780ff0b4e26d43658fa5062e061405c83e50446057a01ac00b0402163402b8027015e066c24980350ce605dc111807705ea07dc0494035801607cc013819b015e015c10085890b1a3d8c20a848f0926088c01a85bd136a01347d28009030a0a8c0e6814908c900d620a8c6b1686116c49e8339087e0aa44e3800701ea)))) (q (q (ReplayFast.packedGroup 6 0x284c49840338aea06e41cc8d66803f00741068665005615b42bb85830d7a196400f812d1f1e236c46f8e2f06aa11ca00fc4f91451007600e801f006600e414f8034807301dc0168ecb1d921af436382650c3e18bc41985051da900d6019802b08de240c029403382d6013a00fc01d09f20204027802d0066007c37b829f04ba382440a4033803a0204447887b0f42127414f8892803b0204015886d009e05ac019807709a600ac0168665053e15dc46d88fb07563b2c35e86bb0d8a1b1c30c867f0c5e187c106821b03f20814047801d020608c2019c02b11d900b6015805d00da06246868081006601dc015802d006a201c2918ad71f96057424b40338cca13ec0c4846f0afe013c03b8033007200b403187a9013a013423f8128807302042bf8213073a01dc33284fb031211bc015802d0f46018c07588830f7900d625384fb19da1fbc01f87b680670a7c016c081005600b42bb866509f611bc153402d88de084c016849d046d00b6237888b10ea21ac3c687a0803f012c6498039003e1064050810700a2012c79b809f1e1a00b46e78c93006612cc3d18349071a0a1a019c4190142012c00f810700a22324022401f8142007a016cc630066021c084401f8096002c6aa802d006a001420c8f271b9e2154024801f0a22014406d81a0809310647938dcf0096094454e401f8446106479382011e1a012c146801f00f900d612b8f0c805b10647938f0d1b9e2a342da802d0092095c786804b006a0a32024c4191e4e373c5468049112e364a025c27d10e6028c14b4045997a3c3201ac5051a8e012c0bc8045006a0342024c0490b69001e04980071f09024e1bd8a190721001e0038f790155024610683a8811f15bc366408d89863f8a01fc56d007d022e3db84070dea02261e58c94810b0ebc44140358a0a00d2034c3f900d101fe049882a80f3045404a40738ae21a6a034c4ef1db1017e108813e80b712640a840439e4e168c3df4041896a374a01fc347029d00c627a82250c8e09840c7402f8b5212e4689402d9eba12ca014ce0b1b8a0bf46124025912a0172007c4c3001d008625a858e802712fc009401d82863dbc0428234802b16a42c9401381ca2022007cd270b4227a2006c4b901ed000e5c68003197e000c0078b31137a004c00a8aa901da03e42ff8511001a007405f80170626169c22c800b02b100760058cb2801b000c0078b31002a2aa401080f9137a004c006801d024602946e88156803b000c0078b31002a2aa407685ff0a22062407c89bd00262e24008807f001a2b8405f8d2105a22e445c98329023a005c1898e57024a2e1c00e8b8503523cca00ec195035e316a00bc5ff004203e40768d2306e2029200ac9bd001e00b459840138006003c598800d002600b4554401381da03e418a83171cae048c0cb80be8007000c5c4801315c200544de80b7155200947c2401580062e24006902a8027003c6928b308007003400182b3057200dc4de400394aa000c00989bd002a06246a780e90bad00560078b3101922e1c014830300f2003400a80dd195e174c2ee8653069e14ec0f681a30d02046c08b8ae11aaa2c9200ac00f166200a44de830300f2003407f86b5069e110429d87268027000c5c28a5500260c0c2eb8100802703a44de400394aa0c0c00b8013003a2d54554802f172611dc00a8031170a38f42fd85d700063dfa018c303002e003c5988029006218d4169826906ca2e3a018c30300f2003c59885d70c9e32bc1a680dd01ce11041298b24805f003481d402986560ca45ca8e8d1721004e006802e801f003c4de80131552030c5c782d3002b003401b4013801e26f40068614801f00a409b80c7171e022c328400d80ca00340078a55010e03f2007c031172200345988b8d088e0ca40098073007e0d3432685d5001e0054020400f801a2cc4007806501ba038406a403f971a0c0c5c4800f171a01a417d82ff1c2a2e2a006c00d155202344de802d816e0314570805f171d0036007803117220c24592811900ca019c0348d5914aa02344de800d01222e145c6803117220ca4009807316aa256c29381930b9606ac0d285d5172a2dfc51c8043020a2e2a007c031171a0f64007802d164a0fb42d2840d007e295407080e716622aa40488b8500b600945aa81a11712064c181876880b70f64007802d164a00fc52a80e7155200c47c080dd014900fe01883d9005a0fb420685a507e22c9400780dd01122cc406f8aa90042016c00482ef019d00b600780dd0315003e5c680311722004c039808f14aa02d4598808d012226f45c2800d001e110c5c7802d00be2b8405e8095164a042c056803f170e05bc2e940bd81d217c2056c08d137a289c07980b71551017e1c68e86805b00c45c88b8d08862e3c08c811d164a366c570400f811e2954018802d00be003a016c073171a004c0188b910652023c52a80b5166202344de80bd015a2e242118381005a3a1c57040bd81d219ba05ac08f14aa2e340188b910652004c0398065026e111c0558ae1015a2e2405a8aa90ca202f40938b8e805b00c45c88069005902b61818c55195d023e03280ab0112021c32840318242023c0898b3100ca021c52a81110061023e09080dd006302b45c4803102262cc40878013171a01cc0478087170a295400b8303195e042c2ec85db0bba17dc2dd86531306) (q (ReplayFast.packedGroup 6 0x140048067003202cc2ca83c7001e323416a838f0175003e00280190166088c00284890032006c1e38595001e001c033801717da2f9c5f4829b05aa34f419889dd17c22f94008844312361f9413280c0803700146408009053614da00cc0050912002400c85971ed2001400c88ab001212240b9800300ce005c00d803306723d845f68be71666122c0638beb05aa277200dc0050912006434988ab0012019c00d8d990a662c9c5f18be907ba01c200dc02d0032002424481730006019c018848b00362f9c578838317d1006e00280090d2622ac00b822902560494038801b180630245fc8b3905aa031c02c403195fe302c1c18c06803300242448173006202bc00c403180121224022402d801212240168031008b01140308ca10a6d01860978004808b122403380610a761a4c16582d317c62f840228be480c312247b44031800a002403380171156165c29b893701e20cf4036402d815e0024244817300ce005c016803100c207545f640618006122c033801703aa0b445f54031800a019c00b88ab006624dc19c8f610cd100b6004848902e6005c00c8937006201840168c0280c311142238bfa80630014455800900ce01845f680311679018600288ab001212240b9800300ce122c03082d500d601b65f488c717cd01ae00288ab001208a409281c880c300240338beb167600c609282288033000c03382d105a600640188bed09162faa018c0030062122c59d8bff019215746828bca8063303459e80c90aba00c44034019826e28d424582ec801300140048055039606f400c85ad0166186c0028ded000a02cc262880703a612b202ac00b044500260028067002e01dc0308be900d602c4578811d00aa068c00485ad04960554036824901ba27740df8bed0662260407c8d5114ca2c9c03a85b900f1002600b806b0d3a002202ac055002e01dc00d4055800a01ac03780170102015434e85ad0166186c0e98afa80ab00140338be9037a015203bc0050166006600b869d00d6088c004c06700320022036c0051156389c3a3405580aa088a033c0051eea019600588ab05a21d1a031c10d0ffd00ee5f08037812a2f9200bc0050b56005c1e78592802f002c7ba80051bba02bc2d585930016088c000805100fa31ac01b8257002e0c0418d87b6806f002c154884b14cd006e18387d88003195400d800b0446009c0cd8e05006e3a24804800700ce0194069803b0302000451f8a4f0db90006808867914fa026c000403d800a168c2c780050b46164c0f9837b08321044003837505b200144558159015e00f2030c06b191d013603680768087013404e40238c4a1512004c0ab0865001e002800700123bfc2d181f31939002603080079926028c1e088ab1b9e3c9c021837b18ea05642d283f301c6126412e82d9014a001c1529017023e002426f807f004601ec03186030ec228743ae40a587820dec1668042800f0f04003837a81470f040518b5b06f5028e1e080a680c729144bd808702c1015e02780571d8e018a050c0130fed027e0268806813b0b243d1409585721e8a049c2c50f45023e1d887a2810f0b0c3d1408589521e8a040c3d9087501fe1ec80d880ef0fbc3f1407187e21f8a036c2eb0fc5015e21487e2809f10243f14029893600a201cc2610f4500ae1a187a2800b00144044025883e01fa00ec49f0f450016104802b000a009401c400580ae00740278e5d1992001401580810f02015c03b85050aee03bc2c14005810215fc002806d0aee160c35e8265080613e47ef836a800b013c02b801d1cba3324040887b041a13e42b680710d7a1afc34d8ad9000a1f8a036c04f00ae007472e8cc880c70fac3f140578102018c027807700ae0072031c2231eea07ac2bf8201006a2f0a002c063000a1d5c332857702fa35dc31086bf0b06322c24c8ffd120d018e015875680bb097c3d14053881a1f8a01cc0e50afe1e8c00587f70956007401c84d10056014c144805d04022fd202ec1310f45014e3fb800b02f6013a00cc019166501467ba8432809b128c3d1404b876e1e8a024c3450f4500a623480288083291c7174013802612fc3a340138082012400984bf1d2a2a144944049897e141c2d485628027004c7f1404582ce277201fc4c31f5500e603b84ff1ada013a01ac80719da1df2019c0f11a9100c60188bcd0a863002018c53d0a7e2f1a016c44917f9007e1e785ab098a35bc33b807e803b0074036804e803b00ac00f88ed0056007c48d801d0cda199427c87a30956021200fc01d006200cc00e802b114200c413184ab0756161c35e801f0d8e18bc33288830c3e13a4015802d1daa20a2018c02b0f4a00d42558030806b00743d14031876a09841a185870d8618dc164401f8cca00740158077010200b42bf839d003e00d4430880d10ae13e413585050aee12ac1a18e09191621d435e86c30c8600c4182865b10ed00d6015808110da00ce3d084ab0f45007e00e80810afe0e74332802b10ce118c48d885b09f212ac441401d803e00d400e802b010221b4040803310f50076040801d003e1e1201ac895009d007e0278895003a00ac00f8035025a1e9c65a86bd0cb200ac332856d041a1a6c23a8e2f0f4900d6253849d0cca15b427c80350066246c30986bd041a1a6a01ac7b909f2199403b857f0ada0994106859f0ace188c1d58395040a) (ReplayFast.packedGroup 5 0x15404782891eea3042005c00300221fdc004800f0f6e00040058039004e01540038f750f920a240478c10801700140018803001e1edc00887f709f215bc64d87ff002e1f2400c80890016337440380630051005e0028c9b0ffe15ec00780110fee200c23480090f6e100c13280170fb20d541cd80a9154206c402086570932201c33180250709005e0028c9b1d32320402b849900c609ca008c005007e001400787b70026201c2d5800900421ffc024809f00221f2400384110fb215e42a3801680330014007808a802f201c401810d08d6008a008c003000a16ac00480210ffe004c04f8807001e1edc024878f0ae2100c00b8803021a11ac0ad823b0021005e0028003001e1edc02e84030ae216ac00480210ffe004c04f8807009213d43c7801705be0c1432486af18921df453b8cdd0d9d005e00285010b5600840098e8501ae025a004c005001e1edc1c983c5079e0f2c3ec87c908060174550865d0d1218dc00b80090fee004c28088070092010c7e687fe8013001402e80090ffe00bc4038049010a027200bc005078a1f641e587c906aa0f3c1c9800f0f6e200c00b87f709b6007404287ff0106201a00bc003000a003c3db880307961f2420183c50fb20f3c02e8aa10cba191c32f85710b561e3c009880700923b9c03480118efa013c718400f800600143c78015001e1f2478b8c9b1e7a00442b887f7026e005c7ba820d0d823d8c6d9401780061ffc3c785090a22140c403877d00c60d7a007c005000600543e48001082616ac047802700aa0f147ba8c53001e14247d2803517a500561ae80008023001427484131e2e007c04c87f6801f35f4002400d800a13ec279877d1ff6201a005c00500060f3464184c5007a059423d854e80130074320400380ca0012000c0010006088c00280f50ffd000600080030ffd0006002800100ce12f4004800d100e2fac2ca80f5002e02bc57881bb0306050459981b71786150c5f24001802a003c02a806700222f84002800d100e019c00089dd00162f94043809317ce2fac0238b0501f6283a00ac005001e0154033800113ba001c0088be117ca021c0498be717d60e3425a82a515e20a3c4c0401180aa019c000803713b9003e02a80670002277401d806700aa00044ee80110016005c3688be5010e2f9c1c68e1900a1000e0338489001e000402a89dd000600467a7803a8007003c02a8009091205cc001806700222fb424581f117d600542658e8500c500560028067001e0154244800902e6000c0088bed09162fac00089dd0016005c0098015071a2f9404a8be104ae34f43388e1913a90046033800113ba1224369803a801f))) (q (q (ReplayFast.packedGroup 3 0x1fdc0098807000e1fbc3c780010dea002c02f84f509d6032c06687b7009a200a005c003000e1fbc37a840102b21e3c0a082231eea25cc0484001800a000c00080070fde02e40468fe30f6e012c01580550b1a3dd460c400980061e3c00387ef028215bc00487b7002a199400680908013000c2b7878f000e1fbc0a083ff09f20242003c00100121f2400386a7004d0026002800b0036003c00887f700121edc1b082650032005c1cd8c9b0fb21ffc02d8e988037001400185ab0f1e33741098415151a1df200cc003000a00443fb800f00121f243db8265002e326c3ff846708061e3c3fe8133100e32043ec40178006) (ReplayFast.packedGroup 2 0x28440340038006000420c87c9000e1fbc2b883f30f1e05040484001800600143c780070fde050400487f70026201c000877d0426390c27b8629001a238c3e4866500e5003600280030f1e001c3f7814100121fdc009880700021df4721862909ee084c0f580350dea056420089710d35000600280030012)) (q (ReplayFast.packedGroup 1 0x1bd400080070fde00143fb84f90011001600280030dea000400387ef0026201c27a80098f6e005402983ad0f91000e002800108361edc00184f509f2) (ReplayFast.packedGroup 0 0x1800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22946 : (runProg 6 (evenMask 217) (s22946,get4 s22946 0) p22946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h82 h84 h89 h90 h94 h99 h104 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have u27 := (R (R (R (R (R Z5101 u20 20) u63 63) u84 84) u91 91) u127 127)
  have u29 := (R (R (R (R (R Z5114 u20 20) u63 63) u84 84) u93 93) u127 127)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s22946 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5187 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z6872,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u62 Z2364 62),(R (R Z7762 u28 28) u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3500⟩,⟨⟨(R u7 Z342 7),Z5622,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1755,(R Z7043 u28 28),Z1755,Z1755⟩,(R (R (R Z2608 u82 82) u113 113) u122 122),Z3763⟩,⟨⟨(R Z699 u94 94),(R (R Z5751 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1931,Z7257,Z1931,Z1931⟩,(R u126 Z2803 126),Z4929⟩,⟨⟨(R (R (R Z1070 u69 69) u81 81) u93 93),Z6719,(R (R (R Z1070 u69 69) u81 81) u93 93),(R (R (R Z1070 u69 69) u81 81) u93 93)⟩,⟨Z2189,Z7572,Z2189,Z2189⟩,(R Z3092 u64 64),(R (R Z5116 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5260,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1600 u91 91) u93 93),Z6893,(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨Z2402,Z7792,Z2402,Z2402⟩,Z3593⟩,⟨⟨(R u90 Z485 90),(R (R Z5662 u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u99 Z1802 99),Z7080,(R u99 Z1802 99),(R u99 Z1802 99)⟩,Z2671,Z3823⟩,⟨⟨(R u71 Z733 71),(R (R Z5782 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1975,(R Z7302 u104 104),Z1975,Z1975⟩,(R Z2850 u63 63),Z4991⟩,⟨⟨(R (R Z1128 u82 82) u94 94),Z6762,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u12 Z2249 12),Z7634,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u126 Z3201 126),(R (R Z5136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5296,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1650,Z6924,Z1650,Z1650⟩,⟨Z2454,(R Z7845 u104 104),Z2454,Z2454⟩,Z3671⟩,⟨⟨(R u12 Z557 12),Z5700,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1835,Z7148,Z1835,Z1835⟩,Z2704,Z3861⟩,⟨⟨(R u12 Z777 12),(R (R Z5816 u63 63) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z2038,(R Z7456 u104 104),Z2038,Z2038⟩,Z2888,Z5017⟩,⟨⟨(R u71 Z1167 71),Z6812,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2271,Z7686,Z2271,Z2271⟩,Z3333,(R (R Z5152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5598,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1724,Z6988,Z1724,Z1724⟩,(R Z2504 u104 104),Z3715⟩,⟨⟨Z654,Z5725,Z654,Z654⟩,⟨Z1879,(R Z7217 u28 28),Z1879,Z1879⟩,(R (R Z2767 u113 113) u125 125),(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),Z5860,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2136,(R Z7518 u82 82),Z2136,Z2136⟩,(R Z2929 u104 104),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨Z1222,(R (R Z6843 u28 28) u104 104),Z1222,Z1222⟩,⟨(R Z2318 u61 61),(R Z7733 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3384,(R (R Z5170 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,⟨(R (R u29 (R Z1472 u25 25) 29) u61 61),Z6878,(R (R u29 (R Z1472 u25 25) 29) u61 61),(R (R u29 (R Z1472 u25 25) 29) u61 61)⟩,⟨(R u126 Z2377 126),(R Z7766 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3517⟩,⟨⟨(R u71 Z362 71),Z5632,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1759,Z7049,Z1759,Z1759⟩,Z2613,Z3780⟩,⟨⟨(R Z704 u94 94),Z5758,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1949,Z7266,Z1949,Z1949⟩,(R u126 Z2812 126),Z4934⟩,⟨⟨Z1076,(R Z6726 u104 104),Z1076,Z1076⟩,⟨(R u99 Z2220 99),(R Z7589 u28 28),(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3115,(R (R Z5120 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5267 u63 63) u127 127),Z141,Z141⟩,⟨(R (R Z1604 u91 91) u127 127),Z6898,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2428,(R Z7808 u104 104),Z2428,Z2428⟩,Z3615⟩,⟨⟨(R u27 (R u12 Z503 12) 27),(R (R Z5671 u63 63) u127 127),(R u27 (R u12 Z503 12) 27),(R u27 (R u12 Z503 12) 27)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z7097 u28 28),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,Z2678,Z3827⟩,⟨⟨(R u71 Z742 71),(R (R Z5788 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1986 7),(R Z7354 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2857,Z5002⟩,⟨⟨(R u7 Z1137 7),Z6777,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2253,(R Z7644 u28 28),Z2253,Z2253⟩,(R u126 Z3301 126),(R (R Z5140 u20 20) u84 84)⟩⟩,⟨⟨⟨Z289,(R (R Z5302 u63 63) u127 127),Z289,Z289⟩,⟨(R Z1654 u94 94),Z6938,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2472,Z3677⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5706 u63 63) u127 127),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1839 u35 35),(R Z7165 u104 104),(R Z1839 u35 35),(R Z1839 u35 35)⟩,(R Z2714 u84 84),Z3866⟩,⟨⟨Z788,(R (R Z5836 u63 63) u127 127),Z788,Z788⟩,⟨Z2047,(R Z7463 u104 104),Z2047,Z2047⟩,(R Z2904 u64 64),(R (R Z5028 u63 63) u127 127)⟩,⟨⟨(R u71 Z1174 71),Z6818,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2279,(R Z7693 u28 28),Z2279,Z2279⟩,Z3351,(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5602,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1738,(R Z6995 u28 28),Z1738,Z1738⟩,(R u57 Z2512 57),Z3733⟩,⟨⟨Z660,Z5732,Z660,Z660⟩,⟨Z1903,Z7234,Z1903,Z1903⟩,Z2772,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u27 Z932 27),(R (R Z5865 u63 63) u127 127),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z2159,(R (R Z7527 u28 28) u82 82),Z2159,Z2159⟩,(R u57 Z2945 57),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R Z1229 u84 84),(R Z6847 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2336,(R Z7738 u28 28),Z2336,Z2336⟩,Z3390,(R (R Z5174 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5240,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6885,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u126 Z2386 126),Z7772,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3546⟩,⟨⟨(R u71 Z368 71),(R (R Z5642 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1763,Z7060,Z1763,Z1763⟩,Z2646,Z3799⟩,⟨⟨(R u7 Z713 7),(R (R Z5767 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1957,(R Z7278 u104 104),Z1957,Z1957⟩,(R u126 Z2818 126),Z4981⟩,⟨⟨Z1082,(R Z6738 u28 28),Z1082,Z1082⟩,⟨(R (R Z2238 u105 105) u123 123),(R Z7594 u28 28),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,(R (R Z3119 u122 122) u123 123),(R (R Z5127 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z5275,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6905,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2434,Z7814,Z2434,Z2434⟩,Z3620⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u91 91),(R (R Z5686 u63 63) u127 127),(R (R (R Z544 u67 67) u76 76) u91 91),(R (R (R Z544 u67 67) u76 76) u91 91)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z7132 u28 28) u104 104),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R Z2691 u20 20),Z3833⟩,⟨⟨(R u71 Z749 71),Z5797,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1997 7),(R Z7413 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2872 u127 127),Z5008⟩,⟨⟨(R u7 Z1145 7),Z6791,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u12 Z2257 12),(R Z7651 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u126 Z3305 126),(R (R Z5144 u20 20) u84 84)⟩⟩,⟨⟨⟨Z293,(R (R Z5309 u63 63) u127 127),Z293,Z293⟩,⟨Z1659,(R Z6955 u82 82),Z1659,Z1659⟩,(R Z2480 u64 64),Z3694⟩,⟨⟨Z629,Z5710,Z629,Z629⟩,⟨(R u99 Z1852 99),Z7179,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R Z2718 u84 84),Z3875⟩,⟨⟨Z800,(R (R Z5849 u63 63) u127 127),Z800,Z800⟩,⟨Z2054,(R Z7481 u104 104),Z2054,Z2054⟩,Z2911,(R (R Z5035 u63 63) u127 127)⟩,⟨⟨Z1197,Z6825,Z1197,Z1197⟩,⟨(R Z2290 u76 76),(R Z7700 u104 104),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3359,(R (R Z5160 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5610,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1744,Z7005,Z1744,Z1744⟩,Z2563,Z3754⟩,⟨⟨Z675,Z5740,Z675,Z675⟩,⟨(R Z1919 u69 69),(R Z7248 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u62 Z2781 62),(R (R Z4918 u20 20) u84 84)⟩,⟨⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u91 91),Z6305,(R (R (R (R Z967 u67 67) u81 81) u84 84) u91 91),(R (R (R (R Z967 u67 67) u81 81) u84 84) u91 91)⟩,⟨Z2175,(R Z7544 u82 82),Z2175,Z2175⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R Z1234 u84 84),Z6853,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2347 u105 105) u125 125),(R (R Z7743 u28 28) u104 104),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3445,(R (R Z5178 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5248,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1553,Z6889,Z1553,Z1553⟩,⟨(R u126 Z2393 126),(R Z7787 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3572⟩,⟨⟨Z440,Z5653,Z440,Z440⟩,⟨(R u99 Z1794 99),Z7073,(R u99 Z1794 99),(R u99 Z1794 99)⟩,Z2666,Z3805⟩,⟨⟨(R u7 Z720 7),Z5772,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1971 u104 104),Z7288,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2828,Z4985⟩,⟨⟨(R (R Z1123 u82 82) u94 94),Z6749,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2245,(R Z7607 u104 104),Z2245,Z2245⟩,(R u62 Z3191 62),(R (R Z5132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5283,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1638,Z6909,Z1638,Z1638⟩,⟨(R Z2450 u127 127),Z7838,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3658⟩,⟨⟨(R u12 Z550 12),Z5695,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1831,Z7142,Z1831,Z1831⟩,Z2697,Z3854⟩,⟨⟨(R u12 Z769 12),(R (R Z5806 u63 63) u127 127),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7450 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R Z2877 u127 127),Z5013⟩,⟨⟨(R u71 Z1158 71),(R Z6798 u82 82),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u12 Z2261 12),Z7663,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3320,(R (R Z5148 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5589,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u65 Z1692 65),Z6978,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2499,Z3708⟩,⟨⟨(R (R (R Z650 u69 69) u73 73) u93 93),Z5714,(R (R (R Z650 u69 69) u73 73) u93 93),(R (R (R Z650 u69 69) u73 73) u93 93)⟩,⟨Z1860,Z7200,Z1860,Z1860⟩,(R Z2741 u61 61),Z3879⟩,⟨⟨(R Z807 u76 76),Z5854,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u57 Z2095 57),(R Z7503 u82 82),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z2925 u104 104),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R Z1207 u20 20),Z6837,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2295,Z7710,Z2295,Z2295⟩,Z3376,(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5615,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1751,(R Z7030 u104 104),Z1751,Z1751⟩,Z2581,Z3759⟩,⟨⟨Z689,Z5744,Z689,Z689⟩,⟨(R Z1923 u69 69),(R Z7253 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u62 Z2789 62),Z4925⟩,⟨⟨(R u29 Z1032 29),Z6713,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R (R Z2185 u105 105) u122 122),(R Z7562 u82 82),(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,(R u57 Z3032 57),(R (R Z5070 u20 20) u84 84)⟩,⟨⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),Z6859,(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨(R u62 Z2356 62),(R Z7756 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3489,(R (R Z5183 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z5189 u20 20) u63 63) u84 84) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u29 Z1461 29),(R Z6874 u104 104),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u62 Z2365 62),(R Z7763 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3501⟩,⟨⟨(R u7 Z343 7),(R (R Z5624 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1756,Z7044,Z1756,Z1756⟩,(R (R (R Z2610 u82 82) u113 113) u122 122),Z3775⟩,⟨⟨(R Z701 u94 94),(R (R Z5752 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1937,Z7261,Z1937,Z1937⟩,(R u126 Z2806 126),Z4930⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z6720,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2196,Z7574,Z2196,Z2196⟩,(R (R Z3093 u28 28) u64 64),(R (R Z5117 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5262,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),Z6895,(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨Z2423,Z7796,Z2423,Z2423⟩,Z3596⟩,⟨⟨(R u90 Z486 90),Z5663,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u99 Z1803 99),(R Z7083 u82 82),(R u99 Z1803 99),(R u99 Z1803 99)⟩,Z2672,Z3824⟩,⟨⟨(R u71 Z736 71),(R (R Z5785 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1976 u104 104),Z7303,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2852,Z4992⟩,⟨⟨Z1129,Z6764,Z1129,Z1129⟩,⟨Z2250,Z7639,Z2250,Z2250⟩,(R u126 Z3202 126),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5297 u63 63) u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1651,(R Z6927 u104 104),Z1651,Z1651⟩,⟨Z2459,(R Z7847 u104 104),Z2459,Z2459⟩,Z3672⟩,⟨⟨(R u12 Z559 12),(R (R Z5701 u63 63) u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1836,Z7150,Z1836,Z1836⟩,Z2706,Z3862⟩,⟨⟨Z778,(R (R Z5822 u63 63) u127 127),Z778,Z778⟩,⟨Z2041,Z7457,Z2041,Z2041⟩,Z2897,Z5018⟩,⟨⟨(R u71 Z1169 71),(R Z6813 u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2273,(R Z7688 u28 28),Z2273,Z2273⟩,Z3335,(R (R Z5153 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5599,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1726,Z6990,Z1726,Z1726⟩,(R Z2505 u104 104),Z3716⟩,⟨⟨Z655,Z5726,Z655,Z655⟩,⟨(R Z1894 u5 5),Z7227,(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R Z2769 u125 125),(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R Z5861 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2141,(R Z7520 u82 82),Z2141,Z2141⟩,(R Z2930 u104 104),(R (R Z5055 u63 63) u127 127)⟩,⟨⟨Z1223,(R Z6844 u28 28),Z1223,Z1223⟩,⟨(R Z2320 u61 61),(R Z7735 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3385,(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5236,Z35,Z35⟩,⟨(R (R u29 (R Z1473 u25 25) 29) u61 61),Z6879,(R (R u29 (R Z1473 u25 25) 29) u61 61),(R (R u29 (R Z1473 u25 25) 29) u61 61)⟩,⟨(R u126 Z2380 126),(R Z7767 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3519⟩,⟨⟨(R u71 Z363 71),Z5633,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1760,Z7051,Z1760,Z1760⟩,Z2620,Z3782⟩,⟨⟨Z705,Z5759,Z705,Z705⟩,⟨Z1950,(R Z7267 u104 104),Z1950,Z1950⟩,(R u126 Z2813 126),Z4935⟩,⟨⟨Z1077,Z6731,Z1077,Z1077⟩,⟨Z2222,(R Z7591 u28 28),Z2222,Z2222⟩,Z3116,(R (R Z5121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5268,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),Z6899,(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨Z2429,(R Z7810 u104 104),Z2429,Z2429⟩,Z3616⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u91 91),Z5673,(R (R (R (R Z540 u67 67) u73 73) u76 76) u91 91),(R (R (R (R Z540 u67 67) u73 73) u76 76) u91 91)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z7107,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,Z2680,Z3829⟩,⟨⟨(R u71 Z745 71),Z5789,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1987 7),(R Z7359 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2858,Z5005⟩,⟨⟨(R u7 Z1139 7),(R Z6783 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2254,(R (R Z7647 u28 28) u104 104),Z2254,Z2254⟩,(R u126 Z3302 126),(R (R Z5141 u20 20) u84 84)⟩⟩,⟨⟨⟨Z290,(R (R Z5306 u63 63) u127 127),Z290,Z290⟩,⟨(R Z1655 u94 94),(R Z6941 u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R Z2475 u64 64),Z3689⟩,⟨⟨Z599,(R (R Z5707 u63 63) u127 127),Z599,Z599⟩,⟨(R u99 Z1846 99),Z7168,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R Z2715 u84 84),Z3868⟩,⟨⟨Z794,(R (R Z5837 u63 63) u127 127),Z794,Z794⟩,⟨Z2051,Z7464,Z2051,Z2051⟩,Z2905,Z5029⟩,⟨⟨(R u71 Z1175 71),(R Z6819 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2280,(R Z7695 u28 28),Z2280,Z2280⟩,Z3352,(R (R Z5157 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5603,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1740,(R (R Z6996 u28 28) u104 104),Z1740,Z1740⟩,(R u57 Z2518 57),Z3735⟩,⟨⟨Z663,Z5734,Z663,Z663⟩,⟨Z1905,(R Z7238 u28 28),Z1905,Z1905⟩,(R u62 Z2774 62),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z5866,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z2161,(R (R Z7530 u28 28) u82 82),Z2161,Z2161⟩,(R (R u57 (R Z2948 u25 25) 57) u61 61),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R Z1230 u84 84),Z6848,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z7739 u28 28),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3437,(R (R Z5175 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5241,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u62 Z1515 62),Z6886,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2388 126),Z7774,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3547⟩,⟨⟨(R Z386 u104 104),(R (R Z5646 u63 63) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1764,(R Z7063 u104 104),Z1764,Z1764⟩,(R u99 Z2649 99),Z3800⟩,⟨⟨(R u7 Z714 7),Z5768,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1959,Z7279,Z1959,Z1959⟩,Z2821,Z4982⟩,⟨⟨Z1088,Z6739,Z1088,Z1088⟩,⟨Z2242,(R Z7595 u28 28),Z2242,Z2242⟩,(R (R Z3120 u122 122) u123 123),(R (R Z5128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5276 u63 63) u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6906,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2438,(R Z7834 u104 104),Z2438,Z2438⟩,Z3633⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u91 91),Z5691,(R (R (R Z545 u67 67) u73 73) u91 91),(R (R (R Z545 u67 67) u73 73) u91 91)⟩,⟨Z1818,(R Z7133 u28 28),Z1818,Z1818⟩,Z2693,Z3835⟩,⟨⟨(R u71 Z751 71),Z5799,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7444 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R Z2873 u127 127),Z5009⟩,⟨⟨(R u7 Z1146 7),(R Z6794 u82 82),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u12 Z2258 12),Z7654,(R u12 Z2258 12),(R u12 Z2258 12)⟩,(R u126 Z3306 126),(R (R Z5145 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5311 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u1 Z1666 1),(R Z6957 u82 82),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2484,Z3696⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u93 93),Z5711,(R (R (R Z646 u69 69) u73 73) u93 93),(R (R (R Z646 u69 69) u73 73) u93 93)⟩,⟨(R u99 Z1853 99),Z7185,(R u99 Z1853 99),(R u99 Z1853 99)⟩,Z2719,Z3876⟩,⟨⟨Z804,Z5850,Z804,Z804⟩,⟨Z2055,Z7484,Z2055,Z2055⟩,Z2913,Z5036⟩,⟨⟨(R Z1203 u20 20),Z6828,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2292 u76 76),Z7701,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3372,(R (R Z5161 u20 20) u84 84)⟩⟩,⟨⟨⟨Z334,Z5611,Z334,Z334⟩,⟨Z1746,Z7012,Z1746,Z1746⟩,Z2566,Z3756⟩,⟨⟨Z679,Z5741,Z679,Z679⟩,⟨(R Z1920 u69 69),(R Z7249 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u62 Z2783 62),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z6313,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z2177,(R Z7553 u82 82),Z2177,Z2177⟩,(R u57 Z3020 57),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R u90 (R u89 Z1317 89) 90),Z6854,(R u90 (R u89 Z1317 89) 90),(R u90 (R u89 Z1317 89) 90)⟩,⟨Z2348,(R Z7744 u28 28),Z2348,Z2348⟩,Z3452,(R (R Z5180 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5256,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 (R u27 Z1554 27) 29),Z6890,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u126 Z2394 126),(R Z7788 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3579⟩,⟨⟨(R u12 Z453 12),Z5654,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u99 Z1796 99),Z7074,(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2667,Z3806⟩,⟨⟨(R u7 Z722 7),(R (R Z5773 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1972 u104 104),Z7289,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2837,Z4986⟩,⟨⟨(R (R Z1124 u82 82) u94 94),(R Z6754 u28 28),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u12 Z2246 12),Z7608,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u62 Z3192 62),(R (R Z5133 u20 20) u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z5284 u63 63) u127 127),Z247,Z247⟩,⟨Z1639,Z6911,Z1639,Z1639⟩,⟨(R Z2451 u127 127),Z7839,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3661⟩,⟨⟨(R u12 Z551 12),Z5696,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1832,Z7143,Z1832,Z1832⟩,Z2698,Z3858⟩,⟨⟨(R u12 Z770 12),(R (R Z5813 u63 63) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z7451 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z2878,Z5014⟩,⟨⟨(R u71 Z1161 71),Z6806,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u12 Z2262 12),Z7665,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3326,(R (R Z5149 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5591,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6980,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R Z2501 u104 104),Z3710⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u93 93),(R (R Z5716 u63 63) u127 127),(R (R (R Z651 u69 69) u73 73) u93 93),(R (R (R Z651 u69 69) u73 73) u93 93)⟩,⟨Z1864,(R Z7203 u82 82),Z1864,Z1864⟩,(R Z2744 u61 61),Z3881⟩,⟨⟨(R Z809 u76 76),Z5855,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u57 Z2097 57),(R Z7508 u82 82),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z2926,Z5043⟩,⟨⟨Z1210,Z6838,Z1210,Z1210⟩,⟨Z2302,(R Z7725 u104 104),Z2302,Z2302⟩,Z3378,(R (R Z5166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5616 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1752,Z7032,Z1752,Z1752⟩,Z2582,Z3760⟩,⟨⟨Z691,(R (R Z5746 u63 63) u127 127),Z691,Z691⟩,⟨Z1924,(R Z7254 u28 28),Z1924,Z1924⟩,(R u62 Z2790 62),Z4926⟩,⟨⟨(R u29 Z1041 29),Z6715,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R (R Z2186 u105 105) u122 122),(R Z7563 u82 82),(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,(R u57 (R u27 Z3033 27) 57),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),Z6861,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨(R u62 Z2358 62),(R (R Z7759 u28 28) u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3491,(R (R Z5184 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5190 u20 20) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R u29 (R Z1469 u25 25) 29) u61 61),(R Z6876 u104 104),(R (R u29 (R Z1469 u25 25) 29) u61 61),(R (R u29 (R Z1469 u25 25) 29) u61 61)⟩,⟨(R u62 Z2367 62),(R Z7764 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3505⟩,⟨⟨(R u7 Z344 7),Z5625,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1757,Z7047,Z1757,Z1757⟩,(R (R (R Z2611 u82 82) u113 113) u122 122),Z3776⟩,⟨⟨(R Z702 u94 94),Z5754,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1945,Z7262,Z1945,Z1945⟩,(R u126 Z2807 126),Z4931⟩,⟨⟨(R (R (R Z1074 u69 69) u81 81) u93 93),Z6723,(R (R (R Z1074 u69 69) u81 81) u93 93),(R (R (R Z1074 u69 69) u81 81) u93 93)⟩,⟨Z2212,(R Z7578 u28 28),Z2212,Z2212⟩,(R (R Z3094 u28 28) u64 64),(R (R Z5118 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5264,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R Z6896 u104 104),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨(R Z2425 u63 63),(R Z7803 u104 104),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3613⟩,⟨⟨(R (R Z488 u73 73) u76 76),Z5665,(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,⟨(R u99 Z1805 99),(R Z7084 u82 82),(R u99 Z1805 99),(R u99 Z1805 99)⟩,Z2674,Z3825⟩,⟨⟨(R u71 Z739 71),Z5786,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1977,(R Z7322 u28 28),Z1977,Z1977⟩,Z2854,Z4993⟩,⟨⟨(R u7 Z1132 7),(R Z6769 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2251 12),Z7641,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u126 Z3207 126),(R (R Z5138 u20 20) u84 84)⟩⟩,⟨⟨⟨Z287,Z5299,Z287,Z287⟩,⟨Z1652,Z6928,Z1652,Z1652⟩,⟨Z2461,Z7849,Z2461,Z2461⟩,Z3674⟩,⟨⟨(R u12 Z561 12),(R (R Z5704 u63 63) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1837,(R Z7158 u104 104),Z1837,Z1837⟩,Z2709,Z3863⟩,⟨⟨Z782,(R (R Z5827 u63 63) u127 127),Z782,Z782⟩,⟨Z2042,Z7458,Z2042,Z2042⟩,(R Z2899 u64 64),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u71 Z1171 71),Z6814,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2274,(R Z7689 u28 28),Z2274,Z2274⟩,Z3337,(R (R Z5154 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5600,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1729,(R Z6992 u28 28),Z1729,Z1729⟩,(R Z2506 u104 104),Z3718⟩,⟨⟨Z656,Z5729,Z656,Z656⟩,⟨Z1899,(R Z7228 u28 28),Z1899,Z1899⟩,(R (R Z2770 u113 113) u125 125),(R (R Z4912 u20 20) u84 84)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5862 u63 63) u127 127),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2151,(R (R Z7522 u28 28) u82 82),Z2151,Z2151⟩,(R u57 Z2939 57),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z1224,(R Z6845 u28 28),Z1224,Z1224⟩,⟨Z2325,(R (R Z7736 u28 28) u104 104),Z2325,Z2325⟩,Z3386,(R (R Z5172 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5237,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6881,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u126 Z2382 126),(R Z7768 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3524⟩,⟨⟨(R u71 Z365 71),Z5636,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1761,Z7052,Z1761,Z1761⟩,(R Z2634 u35 35),Z3784⟩,⟨⟨(R u7 Z707 7),(R (R Z5760 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1955,Z7268,Z1955,Z1955⟩,(R u126 Z2815 126),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z1079,Z6732,Z1079,Z1079⟩,⟨(R u99 Z2224 99),(R (R Z7592 u28 28) u104 104),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3117,(R (R Z5122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5270,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1606,Z6900,Z1606,Z1606⟩,⟨Z2431,Z7812,Z2431,Z2431⟩,Z3617⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u76 76),Z5678,(R (R (R Z541 u67 67) u73 73) u76 76),(R (R (R Z541 u67 67) u73 73) u76 76)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z7114,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,Z2683,Z3830⟩,⟨⟨(R u71 Z746 71),(R (R Z5795 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1992 7),Z7367,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2863,Z5006⟩,⟨⟨(R u7 Z1141 7),(R Z6788 u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2255 12),(R Z7648 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u126 Z3303 126),(R (R Z5142 u20 20) u84 84)⟩⟩,⟨⟨⟨Z291,Z5307,Z291,Z291⟩,⟨(R Z1656 u94 94),Z6942,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R Z2477 u64 64),Z3690⟩,⟨⟨(R u29 Z609 29),Z5708,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u99 Z1847 99),Z7169,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R Z2716 u84 84),Z3873⟩,⟨⟨Z798,(R (R Z5842 u63 63) u127 127),Z798,Z798⟩,⟨Z2052,Z7466,Z2052,Z2052⟩,Z2908,Z5030⟩,⟨⟨Z1177,Z6821,Z1177,Z1177⟩,⟨Z2282,(R Z7696 u28 28),Z2282,Z2282⟩,Z3353,(R (R Z5158 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5607 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1741,(R Z6997 u28 28),Z1741,Z1741⟩,(R u57 Z2524 57),Z3737⟩,⟨⟨Z666,(R (R Z5737 u63 63) u127 127),Z666,Z666⟩,⟨Z1911,Z7239,Z1911,Z1911⟩,(R u62 Z2777 62),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u91 91),(R (R Z5871 u63 63) u127 127),(R (R (R (R Z964 u67 67) u81 81) u84 84) u91 91),(R (R (R (R Z964 u67 67) u81 81) u84 84) u91 91)⟩,⟨Z2162,(R Z7535 u82 82),Z2162,Z2162⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z5064 u20 20) u84 84)⟩,⟨⟨(R Z1231 u84 84),(R Z6851 u104 104),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2344 u105 105) u125 125),(R Z7740 u28 28),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3439,(R (R Z5176 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5242,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u62 Z1516 62),(R Z6887 u82 82),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2390 126),Z7775,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3550⟩,⟨⟨(R u1 Z398 1),(R (R Z5649 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u99 Z1792 99),Z7064,(R u99 Z1792 99),(R u99 Z1792 99)⟩,(R u99 Z2658 99),Z3801⟩,⟨⟨(R u7 Z716 7),Z5769,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1968,(R Z7283 u104 104),Z1968,Z1968⟩,Z2825,Z4983⟩,⟨⟨Z1105,Z6744,Z1105,Z1105⟩,⟨Z2243,(R Z7596 u28 28),Z2243,Z2243⟩,(R (R Z3121 u122 122) u123 123),(R (R Z5129 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z5278,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z6907 u28 28),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2440,(R Z7836 u104 104),Z2440,Z2440⟩,Z3635⟩,⟨⟨(R u12 Z547 12),(R (R Z5692 u63 63) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1829,Z7137,Z1829,Z1829⟩,Z2694,Z3837⟩,⟨⟨Z754,Z5800,Z754,Z754⟩,⟨(R u71 Z2018 71),(R Z7445 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2875 u127 127),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u7 Z1148 7),(R Z6795 u82 82),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2259,Z7658,Z2259,Z2259⟩,(R Z3315 u127 127),(R (R Z5146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5312 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u1 Z1668 1),(R Z6961 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2487,Z3706⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z5712,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R u99 Z1854 99),(R Z7192 u28 28),(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z2735,Z3877⟩,⟨⟨(R Z805 u76 76),(R (R Z5851 u63 63) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u57 Z2086 57),(R (R Z7491 u28 28) u82 82),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2917,Z5037⟩,⟨⟨(R Z1205 u20 20),(R Z6829 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2293 u76 76),Z7703,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3373,(R (R Z5162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5612,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1749,(R Z7022 u104 104),Z1749,Z1749⟩,Z2572,Z3757⟩,⟨⟨Z680,(R (R Z5742 u63 63) u127 127),Z680,Z680⟩,⟨(R Z1921 u69 69),(R Z7251 u28 28),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u62 Z2786 62),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u91 91),(R Z6329 u104 104),(R (R (R Z969 u67 67) u81 81) u91 91),(R (R (R Z969 u67 67) u81 81) u91 91)⟩,⟨Z2180,(R (R Z7559 u82 82) u104 104),Z2180,Z2180⟩,(R u57 Z3021 57),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z6857,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R u62 Z2351 62),(R Z7746 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3454,(R (R Z5181 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z5257 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1556 29),(R Z6891 u28 28),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2396,(R Z7789 u104 104),Z2396,Z2396⟩,Z3589⟩,⟨⟨(R u90 Z483 90),Z5656,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u99 Z1797 99),(R Z7077 u104 104),(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2668,Z3818⟩,⟨⟨(R u7 Z723 7),Z5775,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1973 u104 104),Z7298,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2848,Z4988⟩,⟨⟨(R Z1126 u94 94),Z6755,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2247,(R Z7623 u104 104),Z2247,Z2247⟩,(R u62 Z3193 62),(R (R Z5134 u20 20) u84 84)⟩⟩,⟨⟨⟨Z267,(R (R Z5291 u63 63) u127 127),Z267,Z267⟩,⟨Z1640,(R Z6912 u104 104),Z1640,Z1640⟩,⟨(R Z2452 u127 127),Z7841,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3663⟩,⟨⟨(R u12 Z553 12),(R (R Z5697 u63 63) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1833,Z7146,Z1833,Z1833⟩,Z2700,Z3859⟩,⟨⟨(R u12 Z771 12),Z5814,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u71 Z2023 71),(R Z7452 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2884,Z5015⟩,⟨⟨(R u71 Z1163 71),(R Z6808 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2269,(R Z7680 u104 104),Z2269,Z2269⟩,Z3327,(R (R Z5150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5596,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1712,(R Z6982 u28 28),Z1712,Z1712⟩,(R Z2502 u104 104),Z3712⟩,⟨⟨Z652,Z5718,Z652,Z652⟩,⟨(R Z1870 u104 104),(R Z7204 u82 82),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2761,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R Z810 u76 76),Z5857,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u57 Z2099 57),(R Z7510 u82 82),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z2927 u104 104),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z1212,(R Z6839 u28 28),Z1212,Z1212⟩,⟨Z2310,Z7728,Z2310,Z2310⟩,Z3380,(R (R Z5167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5618,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1753,Z7038,Z1753,Z1753⟩,Z2598,Z3761⟩,⟨⟨Z693,Z5747,Z693,Z693⟩,⟨Z1925,(R Z7255 u28 28),Z1925,Z1925⟩,(R u62 Z2792 62),Z4927⟩,⟨⟨(R Z1046 u5 5),Z6716,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R (R Z2187 u105 105) u122 122),(R Z7565 u82 82),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,(R u57 (R u27 Z3034 27) 57),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),Z6862,(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨(R u62 Z2360 62),(R (R Z7760 u28 28) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3495,(R (R Z5185 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u29 (R Z1470 u25 25) 29) u61 61),(R Z6877 u104 104),(R (R u29 (R Z1470 u25 25) 29) u61 61),(R (R u29 (R Z1470 u25 25) 29) u61 61)⟩,⟨(R u62 Z2368 62),(R Z7765 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3506⟩,⟨⟨(R u71 Z361 71),(R (R Z5631 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1758,(R Z7048 u104 104),Z1758,Z1758⟩,(R (R Z2612 u82 82) u122 122),Z3778⟩,⟨⟨(R Z703 u94 94),Z5755,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1948,Z7263,Z1948,Z1948⟩,(R u126 Z2809 126),Z4933⟩,⟨⟨(R (R (R Z1075 u69 69) u81 81) u93 93),Z6725,(R (R (R Z1075 u69 69) u81 81) u93 93),(R (R (R Z1075 u69 69) u81 81) u93 93)⟩,⟨(R Z2213 u35 35),(R Z7588 u28 28),(R Z2213 u35 35),(R Z2213 u35 35)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z5119 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5265,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6897,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2426 u63 63),Z7804,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3614⟩,⟨⟨(R u27 (R u12 Z499 12) 27),Z5670,(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,⟨(R u99 Z1808 99),(R Z7086 u82 82),(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2677,Z3826⟩,⟨⟨(R u71 Z740 71),(R (R Z5787 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1981 7),(R Z7353 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2855,(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R u7 Z1135 7),Z6775,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u12 Z2252 12),(R Z7643 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z5139 u20 20) u84 84)⟩⟩,⟨⟨⟨Z288,Z5300,Z288,Z288⟩,⟨(R Z1653 u94 94),Z6937,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2463,Z7851,Z2463,Z2463⟩,Z3675⟩,⟨⟨(R u12 Z564 12),Z5705,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1838,Z7159,Z1838,Z1838⟩,Z2713,Z3864⟩,⟨⟨Z787,(R (R Z5834 u63 63) u127 127),Z787,Z787⟩,⟨Z2044,Z7459,Z2044,Z2044⟩,(R Z2900 u64 64),Z5022⟩,⟨⟨(R u71 Z1172 71),Z6817,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2276,(R (R Z7692 u28 28) u104 104),Z2276,Z2276⟩,Z3339,(R (R Z5155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5601,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1735,(R Z6993 u28 28),Z1735,Z1735⟩,(R u57 Z2509 57),Z3719⟩,⟨⟨Z657,(R (R Z5731 u63 63) u127 127),Z657,Z657⟩,⟨Z1902,Z7232,Z1902,Z1902⟩,(R (R Z2771 u113 113) u125 125),(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),Z5863,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2157,(R (R Z7525 u28 28) u82 82),Z2157,Z2157⟩,(R u57 Z2940 57),(R (R Z5061 u20 20) u84 84)⟩,⟨⟨Z1228,(R Z6846 u28 28),Z1228,Z1228⟩,⟨Z2330,(R Z7737 u28 28),Z2330,Z2330⟩,Z3388,(R (R Z5173 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5238,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6884,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u126 Z2384 126),(R Z7771 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3545⟩,⟨⟨(R u71 Z366 71),(R (R Z5637 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1762,Z7059,Z1762,Z1762⟩,(R u99 Z2645 99),Z3789⟩,⟨⟨(R u7 Z710 7),Z5761,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1956,Z7270,Z1956,Z1956⟩,(R u126 Z2816 126),Z4980⟩,⟨⟨Z1080,Z6733,Z1080,Z1080⟩,⟨(R u99 Z2233 99),(R Z7593 u28 28),(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R (R Z3118 u122 122) u123 123),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z5271,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1614,(R Z6903 u82 82),Z1614,Z1614⟩,⟨Z2432,Z7813,Z2432,Z2432⟩,Z3619⟩,⟨⟨(R (R (R (R Z543 u67 67) u73 73) u76 76) u91 91),(R (R Z5679 u63 63) u127 127),(R (R (R (R Z543 u67 67) u73 73) u76 76) u91 91),(R (R (R (R Z543 u67 67) u73 73) u76 76) u91 91)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z7128 u28 28),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R Z2689 u20 20),Z3831⟩,⟨⟨(R u71 Z748 71),Z5796,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1993 7),Z7393,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2864,Z5007⟩,⟨⟨(R u7 Z1143 7),Z6789,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2256,(R Z7649 u28 28),Z2256,Z2256⟩,(R u126 Z3304 126),(R (R Z5143 u20 20) u84 84)⟩⟩,⟨⟨⟨Z292,Z5308,Z292,Z292⟩,⟨(R Z1658 u94 94),(R Z6950 u82 82),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R Z2479 u64 64),Z3691⟩,⟨⟨(R Z621 u5 5),Z5709,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u99 Z1848 99),(R Z7178 u28 28),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R Z2717 u84 84),Z3874⟩,⟨⟨Z799,(R (R Z5846 u63 63) u127 127),Z799,Z799⟩,⟨Z2053,(R Z7474 u104 104),Z2053,Z2053⟩,Z2909,Z5033⟩,⟨⟨Z1182,(R Z6824 u104 104),Z1182,Z1182⟩,⟨Z2285,Z7697,Z2285,Z2285⟩,Z3357,(R (R Z5159 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5608,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1743,(R Z7000 u28 28),Z1743,Z1743⟩,Z2560,Z3753⟩,⟨⟨Z674,Z5739,Z674,Z674⟩,⟨Z1914,Z7246,Z1914,Z1914⟩,(R u62 Z2780 62),(R (R Z4917 u20 20) u84 84)⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R Z5872 u63 63) u127 127),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨Z2173,(R Z7542 u82 82),Z2173,Z2173⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R Z1233 u84 84),Z6852,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z7742 u28 28),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3443,(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5246 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u62 Z1520 62),Z6888,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2391 126),Z7785,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3551⟩,⟨⟨(R u1 Z405 1),(R (R Z5652 u63 63) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u99 Z1793 99),Z7070,(R u99 Z1793 99),(R u99 Z1793 99)⟩,(R (R Z2661 u113 113) u123 123),Z3803⟩,⟨⟨(R u7 Z719 7),Z5771,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1969,(R Z7285 u104 104),Z1969,Z1969⟩,Z2826,Z4984⟩,⟨⟨Z1118,Z6746,Z1118,Z1118⟩,⟨Z2244,Z7601,Z2244,Z2244⟩,(R Z3123 u122 122),(R (R Z5131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z5279,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1637,Z6908,Z1637,Z1637⟩,⟨(R Z2448 u127 127),Z7837,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3656⟩,⟨⟨(R u12 Z548 12),Z5693,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1830,Z7141,Z1830,Z1830⟩,Z2695,Z3840⟩,⟨⟨Z758,(R (R Z5801 u63 63) u127 127),Z758,Z758⟩,⟨(R u71 Z2019 71),(R Z7449 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2876 u127 127),Z5012⟩,⟨⟨(R u7 Z1149 7),(R Z6797 u82 82),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u12 Z2260 12),Z7659,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3319,(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5588,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6973,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2493,Z3707⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z5713,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1859,Z7198,Z1859,Z1859⟩,(R Z2740 u61 61),Z3878⟩,⟨⟨(R Z806 u76 76),(R (R Z5852 u63 63) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u57 Z2089 57),(R (R Z7502 u28 28) u82 82),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2922,Z5038⟩,⟨⟨Z1206,Z6833,Z1206,Z1206⟩,⟨(R Z2294 u76 76),Z7708,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3375,(R (R Z5163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5614,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1750,Z7026,Z1750,Z1750⟩,Z2576,Z3758⟩,⟨⟨Z687,Z5743,Z687,Z687⟩,⟨(R Z1922 u69 69),(R (R Z7252 u28 28) u104 104),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u62 Z2787 62),Z4924⟩,⟨⟨Z1023,(R (R Z6549 u28 28) u104 104),Z1023,Z1023⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z7561 u82 82),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,(R u57 (R u27 Z3022 27) 57),(R (R Z5069 u20 20) u84 84)⟩,⟨⟨(R u27 Z1358 27),(R Z6858 u104 104),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u62 Z2354 62),(R (R Z7754 u28 28) u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3472,(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5258,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 (R u27 Z1565 27) 29),Z6892,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨Z2401,Z7791,Z2401,Z2401⟩,Z3591⟩,⟨⟨Z484,Z5659,Z484,Z484⟩,⟨(R u99 Z1799 99),Z7078,(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2669,Z3822⟩,⟨⟨(R u7 Z725 7),(R (R Z5778 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1974 u104 104),Z7299,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z2849 u63 63),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R (R Z1127 u82 82) u94 94),Z6760,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2248,Z7628,Z2248,Z2248⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z5135 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5292,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1649,Z6923,Z1649,Z1649⟩,⟨(R Z2453 u127 127),(R Z7844 u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3665⟩,⟨⟨(R u12 Z555 12),Z5699,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1834,(R Z7147 u104 104),Z1834,Z1834⟩,Z2703,Z3860⟩,⟨⟨Z774,(R (R Z5815 u63 63) u127 127),Z774,Z774⟩,⟨Z2036,Z7453,Z2036,Z2036⟩,Z2885,Z5016⟩,⟨⟨(R u71 Z1165 71),Z6810,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2270,Z7683,Z2270,Z2270⟩,Z3328,(R (R Z5151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5597 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1723,Z6983,Z1723,Z1723⟩,Z2503,Z3713⟩,⟨⟨Z653,(R (R Z5724 u63 63) u127 127),Z653,Z653⟩,⟨Z1871,(R Z7206 u82 82),Z1871,Z1871⟩,(R (R Z2766 u113 113) u125 125),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),(R (R Z5859 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2105,(R Z7513 u82 82),Z2105,Z2105⟩,(R Z2928 u104 104),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z1217,(R Z6840 u28 28),Z1217,Z1217⟩,⟨(R Z2316 u61 61),Z7731,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3382,(R (R Z5169 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5619,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1754,Z7041,Z1754,Z1754⟩,(R (R Z2607 u113 113) u122 122),Z3762⟩,⟨⟨Z696,(R (R Z5749 u63 63) u127 127),Z696,Z696⟩,⟨Z1928,(R Z7256 u28 28),Z1928,Z1928⟩,(R u126 Z2800 126),Z4928⟩,⟨⟨Z1053,(R Z6717 u82 82),Z1053,Z1053⟩,⟨(R Z2188 u122 122),(R Z7568 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3071,(R (R Z5115 u20 20) u84 84)⟩,⟨⟨(R u90 Z1433 90),(R Z6869 u104 104),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2362 62),(R (R Z7761 u28 28) u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3498,(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22946 ok22946)
