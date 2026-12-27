import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s36751 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109960223064075) (lf 96767358402586) (lf 155653)) (node (lf 55528357437477) (lf 1026904284770107416) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477224663142137864) (lf 918836585410691130) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 62129856929895) (lf 13288562758) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 352267) (lf 128649974431751) (lf 8781587017975575740452) (lf 352267)) (node (lf 11068316686594672459788) (lf 1026932871938015272) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8707854109071898132676) (lf 1026926274868330560) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3195139) (lf 15570370568) (lf 3195139) (lf 3195139))) (node (node (lf 5704425477) (lf 112159246712908) (lf 7674737344151785357360) (lf 5704425477)) (node (lf 1507476) (lf 8265006130714777223212) (lf 1507476) (lf 1507476)) (node (lf 1744981) (lf 981896874993303628) (lf 1744981) (lf 1744981)) (node (lf 3391789) (lf 104463000387596) (lf 3391789) (lf 3391789))) (node (node (lf 4093911061) (lf 7527046284777389129752) (lf 4093911061) (lf 4093911061)) (node (lf 1597507) (lf 918844280247222326) (lf 1597507) (lf 1597507)) (node (lf 123709958095056) (lf 125352379465828) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473755) (lf 6125012669280108625942) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597579) (lf 1053925884748972056) (lf 828753601639006240) (lf 1597579)) (node (lf 56628540203047) (lf 1008900880973791272) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033081294923) (lf 1053944574500323386) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974385) (lf 1044912088490803208) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 1008908580172857402) (lf 909828290939273254) (lf 1187979)) (node (lf 4228259887) (lf 131948912230440) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 8855464081656258527296) (lf 7449862223) (lf 7449862223)) (node (lf 3195149) (lf 6124994649384040972300) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279781031942) (lf 9329115222) (lf 127556503666756) (lf 84023517546408279781031942)) (node (lf 32439015923739) (lf 8412634126500250615852) (lf 32439015923739) (lf 32439015923739)) (node (lf 1540278906820018198) (lf 1080980466318360660) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3473723) (lf 5903633724897170210836) (lf 3473723) (lf 3473723))) (node (node (lf 6375858207) (lf 7527109335172172431384) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 1008922871206674486) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132933) (lf 9933119508) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359079) (lf 90170020102166) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074084997) (lf 9328967720) (lf 7305793446681575456800) (lf 11074084997)) (node (lf 58826892337187) (lf 864793387331960872) (lf 58826892337187) (lf 58826892337187)) (node (lf 129207314800843) (lf 1026922977675739194) (lf 129207314800843) (lf 129207314800843)) (node (lf 1085498367919390896) (lf 6493974564656153624584) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1140957193) (lf 105562176667712) (lf 1044946175365038118) (lf 1140957193)) (node (lf 16040583343) (lf 131948912361512) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192781) (lf 954873079011115080) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326231) (lf 84671790792716) (lf 3326231) (lf 3326231))) (node (node (lf 1261025489527668744) (lf 125352379449355) (lf 111063425695806) (lf 1261025489527668744)) (node (lf 35738356244535) (lf 8855419034664868462636) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853205) (lf 1080980466855444564) (lf 14832853205) (lf 14832853205)) (node (lf 3195205) (lf 7305631310497920057364) (lf 3195205) (lf 3195205))) (node (node (lf 6509830169) (lf 7822320290746845429784) (lf 6509830169) (lf 6509830169)) (node (lf 125907571875973) (lf 1053967664244621366) (lf 125907571875973) (lf 125907571875973)) (node (lf 131957033566408) (lf 127554087247904) (lf 131957033566408) (lf 131957033566408)) (node (lf 3408241) (lf 104463671476246) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1630343) (lf 1053936877918584839) (lf 93469494558756) (lf 1630343)) (node (lf 8633913991695816810634) (lf 1008911876090232872) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724082885) (lf 7822338327135587500096) (lf 114912724082885) (lf 114912724082885)) (node (lf 25233924212) (lf 93467615510536) (lf 25233924212) (lf 25233924212))) (node (node (lf 14026940553) (lf 981894675969933319) (lf 8781505956480817807402) (lf 14026940553)) (node (lf 132504104607919) (lf 7379535393577343860780) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709085556881) (lf 8634085142770878251080) (lf 123709085556881) (lf 123709085556881)) (node (lf 3277089) (lf 1044926382410612748) (lf 3277089) (lf 3277089))) (node (node (lf 3959644179) (lf 864774695634141208) (lf 1044946177512521798) (lf 3959644179)) (node (lf 35738356162593) (lf 954865381221548086) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321423) (lf 1008926171352268890) (lf 15101321423) (lf 15101321423)) (node (lf 3490125) (lf 7674728321559367811092) (lf 3490125) (lf 3490125))) (node (node (lf 8265006124671624741008) (lf 8265096191712208519192) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 56630687948871) (lf 864793391090106426) (lf 56630687948871) (lf 56630687948871)) (node (lf 130857723322538) (lf 909823889604427824) (lf 130857723322538) (lf 130857723322538)) (node (lf 3449251) (lf 6493974574551758274586) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548899) (lf 774702707851493400) (lf 7305793443383040573466) (lf 548899)) (node (lf 88255274378863047984037892) (lf 1080947480969658392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147913) (lf 954865381355978810) (lf 128106595147913) (lf 128106595147913)) (node (lf 110620845065368920025317422) (lf 14899175518) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1400971) (lf 131950455947318) (lf 1044957170347261988) (lf 1400971)) (node (lf 95119232770189) (lf 116554004594728) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 105561170034752) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3449251) (lf 6124985642184786214924) (lf 3449251) (lf 3449251))) (node (node (lf 10268876933) (lf 116557293076564) (lf 1044946176036126768) (lf 10268876933)) (node (lf 30239992635415) (lf 8855301941074556616748) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531287650685190164) (lf 981896877006602316) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3178801) (lf 1044942875085275148) (lf 3178801) (lf 3178801))) (node (node (lf 1279055281267048460) (lf 8412490000317058220056) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 5033746499) (lf 1026930672914726966) (lf 5033746499) (lf 5033746499)) (node (lf 123709823778976) (lf 128650914381926) (lf 123709823778976) (lf 123709823778976)) (node (lf 3375457) (lf 7453178242589612261398) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7158066364012550996100) (lf 9060139048) (lf 7305676353091263610912) (lf 7158066364012550996100)) (node (lf 11208507526) (lf 1080958476085461032) (lf 11208507526) (lf 11208507526)) (node (lf 58829979623499) (lf 8412697184591615311930) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317723467824) (lf 1044916486537379848) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1695889) (lf 1053944574500093959) (lf 104464745218086) (lf 1695889)) (node (lf 4228243495) (lf 1053962166686400552) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 8855491103254022799424) (lf 16040730831) (lf 16040730831)) (node (lf 3211535) (lf 7453160222693544607756) (lf 3211535) (lf 3211535))) (node (node (lf 83573018345606) (lf 119856096542810) (lf 13557497930) (lf 83573018345606)) (node (lf 105015911211163) (lf 8043735273822407524396) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696389844703002650) (lf 8855419056655101018196) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277119) (lf 6125012668180596998164) (lf 3277119) (lf 3277119))) (node (node (lf 14966595743) (lf 8264979098121896673304) (lf 14966595743) (lf 14966595743)) (node (lf 97926681079912863791333380) (lf 125351037157430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 129757943210180) (lf 10067288086) (lf 129757943210180) (lf 129757943210180)) (node (lf 3539303) (lf 7453232285785140805654) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13221601413) (lf 131950724382760) (lf 7674737335355692335136) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 102260353220648) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226456714) (lf 8855491099955487916090) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 958547) (lf 6272631650169745866760) (lf 958547) (lf 958547))) (node (node (lf 2214731785) (lf 1026926277217255488) (lf 15570616358) (lf 2214731785)) (node (lf 35737416605737) (lf 131949449314344) (lf 35737416605737) (lf 35737416605737)) (node (lf 101553901350691461298487312) (lf 1008916274136924232) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3473689) (lf 7010483400919983849484) (lf 3473689) (lf 3473689))) (node (node (lf 101715094462601) (lf 131950724382822) (lf 130854635290686) (lf 101715094462601)) (node (lf 96111964126363120197550110) (lf 1008900882584829996) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832804045) (lf 119854821228630) (lf 14832804045) (lf 14832804045)) (node (lf 3211591) (lf 7305658332095684329492) (lf 3211591) (lf 3211591))) (node (node (lf 87046201075363972919787536) (lf 900803495203504152) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412670172896167502018) (lf 1080992560946430006) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16108036296) (lf 792724802137096230) (lf 16108036296) (lf 16108036296)) (node (lf 3506545) (lf 1044942875756363798) (lf 3506545) (lf 3506545)))) (node (node (node (lf 40134926082057) (lf 102263641554998) (lf 96768029491236) (lf 40134926082057)) (node (lf 26941055131685) (lf 918844280247222312) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849541) (lf 8855355995265201438784) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007675) (lf 12349145096) (lf 1007675) (lf 1007675))) (node (node (lf 1204243) (lf 1026930675263766600) (lf 111062083518506) (lf 1204243)) (node (lf 132504104607889) (lf 8043618180232095678508) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178546321) (lf 8855464086054305038408) (lf 132505178546321) (lf 132505178546321)) (node (lf 3211559) (lf 93467883945996) (lf 3211559) (lf 3211559))) (node (node (lf 120409073901723) (lf 83568655400984) (lf 122059079008326) (lf 120409073901723)) (node (lf 11806208975238779502624) (lf 1026922976333217846) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1008928926708908190) (lf 1080983764853375066) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391829) (lf 7674737328758622568468) (lf 3391829) (lf 3391829))) (node (node (lf 2885984291) (lf 954846691940007960) (lf 2885984291) (lf 2885984291)) (node (lf 927851487757353094) (lf 8043681238323460374586) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16175177963) (lf 999895882152001584) (lf 16175177963) (lf 16175177963)) (node (lf 3187075) (lf 7305631313796454940698) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 864774700399067160) (lf 122056126218266) (lf 1204357)) (node (lf 15369281699) (lf 94561624227880) (lf 15369281699) (lf 15369281699)) (node (lf 128107132035209) (lf 954865382429720634) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175194347) (lf 127558247997534) (lf 16175194347) (lf 16175194347))) (node (node (lf 5167751181) (lf 864793392096739386) (lf 1044928583178731558) (lf 5167751181)) (node (lf 130304007577741) (lf 116555078336552) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 8855419045659984740416) (lf 5436465223) (lf 5436465223)) (node (lf 3383707) (lf 7231790286609372577804) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 119855827861590) (lf 15570698288) (lf 1237015)) (node (lf 1396146124410372118) (lf 8043681230626878980140) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 14295793812) (lf 1026932873280389196) (lf 14295793812) (lf 14295793812)) (node (lf 3359031) (lf 1044943974596919308) (lf 3359031) (lf 3359031))) (node (node (lf 2214846487) (lf 837753097467379736) (lf 2214846487) (lf 2214846487)) (node (lf 111063963566275) (lf 109959216431158) (lf 111063963566275) (lf 111063963566275)) (node (lf 7181492323) (lf 675616917771436044) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 7305631311597431685142) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 109955994943499) (lf 1044931881311010848) (lf 4630585349)) (node (lf 22542605918217) (lf 109955995058216) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 981886981401952314) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192074417) (lf 5903651732698609958920) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1302663) (lf 102262634921991) (lf 7674728331454972461094) (lf 1302663)) (node (lf 11879702695) (lf 1053965465221333032) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 918844280918343752) (lf 14966972615) (lf 14966972615)) (node (lf 3326223) (lf 6051225687487578062860) (lf 3326223) (lf 3326223))) (node (node (lf 18143619768341) (lf 1053965467436007520) (lf 14899675230) (lf 18143619768341)) (node (lf 12550750362) (lf 981879282807259180) (lf 12550750362) (lf 12550750362)) (node (lf 121510733373595) (lf 1008922872817385556) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375425) (lf 7231817312605183361044) (lf 3375425) (lf 3375425))) (node (node (lf 12819095703) (lf 8855274908481676066840) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 1026940568519524406) (lf 125907571876035) (lf 125907571876035)) (node (lf 1062977070777794724) (lf 101165405528090) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3457387) (lf 93468555034646) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1105927) (lf 837764098019508268) (lf 114359947362336) (lf 1105927)) (node (lf 129204227498147) (lf 102261426962472) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921925) (lf 7822320312737077985344) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 1044925282630533128) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 1053947873035026439) (lf 7231916403891613597738) (lf 5436088337)) (node (lf 35737416572945) (lf 954857684640120876) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178595533) (lf 109959216545864) (lf 132505178595533) (lf 132505178595533)) (node (lf 3277083) (lf 87970325725196) (lf 3277083) (lf 3277083))) (node (node (lf 101715631349897) (lf 128650914381831) (lf 1044946177378304068) (lf 101715631349897)) (node (lf 106115691405471) (lf 1080958476085936172) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690001999) (lf 1053967664244621398) (lf 53332690001999) (lf 53332690001999)) (node (lf 3408201) (lf 93468420816916) (lf 3408201) (lf 3408201))) (node (node (lf 106113677861009) (lf 7822338305145354944536) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670172895966150788) (lf 7527136375461634375738) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13355992209000575549514) (lf 936839989810561062) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3424627) (lf 7674755344256643710998) (lf 3424627) (lf 3424627)))) (node (node (node (lf 110511187435657) (lf 112159246352438) (lf 7305766427282834440228) (lf 110511187435657)) (node (lf 24741897609229) (lf 1026930672914726952) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 8265096213702441074752) (lf 130305886871693) (lf 130305886871693)) (node (lf 1933532) (lf 1044942874816839688) (lf 1933532) (lf 1933532))) (node (node (lf 82814444134824463330082835) (lf 1080973870792310856) (lf 909828291610361904) (lf 82814444134824463330082835)) (node (lf 8855301943827497320592) (lf 8633913990591875072044) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8855378520966094717072) (lf 8855491107652069310536) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3424553) (lf 7674638245168773726220) (lf 3424553) (lf 3424553))) (node (node (lf 981886983952621706) (lf 83569729142808) (lf 15570911306) (lf 981886983952621706)) (node (lf 106115691389089) (lf 102262634922038) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556818464) (lf 1026943867188707424) (lf 193520556818464) (lf 193520556818464)) (node (lf 3539285) (lf 111060607123476) (lf 3539285) (lf 3539285))) (node (node (lf 6644129827) (lf 8634058094784834912280) (lf 6644129827) (lf 6644129827)) (node (lf 113263053914246) (lf 8633977048683239768122) (lf 113263053914246) (lf 113263053914246)) (node (lf 16175177957) (lf 108864000188486) (lf 16175177957) (lf 16175177957)) (node (lf 3416479) (lf 7010501423015074758682) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 981868290710913048) (lf 7305649331493499338784) (lf 1335431)) (node (lf 1026915284114751620) (lf 918828887084204072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044945627757707400) (lf 981886979388653626) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194287) (lf 5903588682303826657288) (lf 16175194287) (lf 16175194287))) (node (node (lf 7527046280383705464964) (lf 900822189384204346) (lf 96768163708966) (lf 7527046280383705464964)) (node (lf 1062944631225090188) (lf 119852807929896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 8634085138372831739968) (lf 6375989323) (lf 6375989323)) (node (lf 3260681) (lf 81373255860236) (lf 3260681) (lf 3260681))) (node (node (lf 47832447000599) (lf 128651921014870) (lf 127556101013566) (lf 47832447000599)) (node (lf 1531963) (lf 8633977040986658373676) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 1080976068808933452) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522871) (lf 122055186694156) (lf 3522871) (lf 3522871))) (node (node (lf 4228112411) (lf 1053925882802389016) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150531) (lf 1053954470104891446) (lf 55530505150531) (lf 55530505150531)) (node (lf 1603345245797105732) (lf 792710508083281932) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3424613) (lf 6125057705276382412822) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630683653) (lf 119855827861544) (lf 127555698163744) (lf 4630683653)) (node (lf 1333088032240467976) (lf 119852807667752) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 129206375243971) (lf 1008908579166224442) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507057660081) (lf 7010456377123196321800) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1695903) (lf 900825487650652224) (lf 7674737338654227218470) (lf 1695903)) (node (lf 12819226795) (lf 1053967664244621352) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 918844283200045128) (lf 1712209) (lf 1712209)) (node (lf 3211543) (lf 7010456379322219577356) (lf 3211543) (lf 3211543))) (node (node (lf 10330320810210796666888) (lf 125353386098788) (lf 130857454469230) (lf 10330320810210796666888)) (node (lf 4362575917) (lf 94566053756972) (lf 4362575917) (lf 4362575917)) (node (lf 999920078253801626) (lf 1053958868151615572) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3506497) (lf 6272613642368306118676) (lf 3506497) (lf 3506497))) (node (node (lf 4362346527) (lf 8633941001194523066392) (lf 4362346527) (lf 4362346527)) (node (lf 117111747322053) (lf 1026943867054456886) (lf 117111747322053) (lf 117111747322053)) (node (lf 1612349146651181094) (lf 891800695404544032) (lf 1612349146651181094) (lf 1612349146651181094)) (node (lf 3244399) (lf 1044931880639922198) (lf 3244399) (lf 3244399)))) (node (node (node (lf 581639) (lf 954857688062918700) (lf 7231871364596804927524) (lf 581639)) (node (lf 129205167055019) (lf 918839882200645672) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495239061920104516) (lf 8412616123096857378880) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 991349) (lf 7305658325498614562824) (lf 991349) (lf 991349))) (node (node (lf 11879456909) (lf 105562176946240) (lf 909828291207708714) (lf 11879456909)) (node (lf 91882494649641645491191824) (lf 1053936877918666796) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709085556937) (lf 8634058121173113978952) (lf 123709085556937) (lf 123709085556937)) (node (lf 3440925) (lf 828753600296828940) (lf 3440925) (lf 3440925))) (node (node (lf 828746454143238280) (lf 131950724448368) (lf 15570862148) (lf 828746454143238280)) (node (lf 12819325103) (lf 1080958476622889004) (lf 12819325103) (lf 12819325103)) (node (lf 105784551419033653416149022) (lf 128650914381910) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293515) (lf 1044931880505704468) (lf 3293515) (lf 3293515))) (node (node (lf 864779649745617040) (lf 918817893713018904) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 47833655337027) (lf 8265006138411358617658) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407546245291) (lf 1071947979034574886) (lf 131407546245291) (lf 131407546245291)) (node (lf 3252619) (lf 15570485270) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900803497552822404) (lf 123154362794038) (lf 8781541981979301953572) (lf 900803497552822404)) (node (lf 33538393350157) (lf 954875276826345512) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301325) (lf 8855392024062220468288) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040845503) (lf 111059801817096) (lf 16040845503) (lf 16040845503))) (node (node (lf 84672462880915) (lf 112159246434380) (lf 7305766433879904206896) (lf 84672462880915)) (node (lf 3691405347) (lf 7527136367765052981292) (lf 3691405347) (lf 3691405347)) (node (lf 5839167571) (lf 8412670172889455689804) (lf 5839167571) (lf 5839167571)) (node (lf 3244331) (lf 909828289194442764) (lf 3244331) (lf 3244331))) (node (node (lf 4093911067) (lf 774702702415675416) (lf 130855843250256) (lf 4093911067)) (node (lf 106115624272048) (lf 105558888153142) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025212113) (lf 123153356210272) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490135) (lf 15570468884) (lf 3490135) (lf 3490135))) (node (node (lf 93469629776035) (lf 1008889886260592664) (lf 93469629776035) (lf 93469629776035)) (node (lf 44535120453641) (lf 918836584336949306) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676909) (lf 15570763899) (lf 15906676909) (lf 15906676909)) (node (lf 3539325) (lf 91269800181786) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 286725) (lf 9060401163) (lf 1044931880908357658) (lf 286725)) (node (lf 55528088969221) (lf 8634103130781108699160) (lf 55528088969221) (lf 55528088969221)) (node (lf 128106595147973) (lf 8633995063081749282874) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856929839) (lf 127556637384774) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 614411) (lf 128651921014838) (lf 122056797306916) (lf 614411)) (node (lf 97318390292645) (lf 1053954470104891432) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 105559962075200) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3227907) (lf 130851011411976) (lf 3227907) (lf 3227907))) (node (node (lf 10182981044251920580612) (lf 112159515148364) (lf 108863462883376) (lf 10182981044251920580612)) (node (lf 1343636) (lf 8412580083304722071596) (lf 1343636) (lf 1343636)) (node (lf 1531287650685304900) (lf 1053954470104973388) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3440941) (lf 7305793435686459179020) (lf 3440941) (lf 3440941))) (node (node (lf 4093812749) (lf 7822194189957278826520) (lf 4093812749) (lf 4093812749)) (node (lf 4765294659) (lf 954873077803057206) (lf 4765294659) (lf 4765294659)) (node (lf 123709958095008) (lf 8855491123045232099428) (lf 123709958095008) (lf 123709958095008)) (node (lf 3490139) (lf 6272586621870053474326) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335443) (lf 1080947482513244184) (lf 7305658338692754096160) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 1026915279751708712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829174317131) (lf 1080966172667199546) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856716849) (lf 5682263782215928414216) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187975) (lf 1008908580441292858) (lf 936849888703545382) (lf 1187975)) (node (lf 3154468903) (lf 8053768232) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 1026926276210622528) (lf 14027448523) (lf 14027448523)) (node (lf 3244301) (lf 6272568601973985820684) (lf 3244301) (lf 3244301))) (node (node (lf 87421443301523) (lf 1026940570868416602) (lf 13289062470) (lf 87421443301523)) (node (lf 94905178124558541550665770) (lf 8633995055385167888428) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 116556286312532) (lf 1794139) (lf 1794139)) (node (lf 3506491) (lf 6124994653782087483412) (lf 3506491) (lf 3506491))) (node (node (lf 10805829787) (lf 7822257240352062128152) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 1026937269984591926) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132901) (lf 720658411603361814) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408231) (lf 6272640665065582018582) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221568645) (lf 128651921014824) (lf 7453367399271520305184) (lf 13221568645)) (node (lf 58827831877675) (lf 900822184887795752) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314768067) (lf 1053944574500454458) (lf 129207314768067) (lf 129207314768067)) (node (lf 1085498367650955440) (lf 828750301493461000) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214731789) (lf 981890280943468608) (lf 114360350015526) (lf 2214731789)) (node (lf 1450033) (lf 8053899304) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 8634031099575349706824) (lf 62128917192777) (lf 62128917192777)) (node (lf 3375385) (lf 6125039685380314759180) (lf 3375385) (lf 3375385))) (node (node (lf 88520954929301) (lf 125353654681700) (lf 114361960628286) (lf 88520954929301)) (node (lf 35738356211759) (lf 981879284820557868) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853197) (lf 1008926169741606998) (lf 14832853197) (lf 14832853197)) (node (lf 3227973) (lf 7453205263087864905748) (lf 3227973) (lf 3227973))) (node (node (lf 6509830161) (lf 900803494129762328) (lf 6509830161) (lf 6509830161)) (node (lf 125908377247941) (lf 125352379449398) (lf 125908377247941) (lf 125908377247941)) (node (lf 16108036324) (lf 1071944680499691552) (lf 16108036324) (lf 16108036324)) (node (lf 3441009) (lf 7453367393773962166294) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1122313) (lf 1053936879865249836) (lf 1044928583044513828) (lf 1122313)) (node (lf 8633913990596238000266) (lf 1026926274868150312) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510062301387) (lf 918839882871832640) (lf 121510062301387) (lf 121510062301387)) (node (lf 25233924212) (lf 828759097586614280) (lf 25233924212) (lf 25233924212))) (node (node (lf 11879587985) (lf 981894675969933323) (lf 107763548586026) (lf 11879587985)) (node (lf 106114751766673) (lf 7527109346167288709164) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178579089) (lf 1008916275747618888) (lf 132505178579089) (lf 132505178579089)) (node (lf 3178789) (lf 828755799320117260) (lf 3178789) (lf 3178789))) (node (node (lf 6107389979) (lf 900803493189976088) (lf 8781560015069509140550) (lf 6107389979)) (node (lf 11806208975238779502624) (lf 102260353220662) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15101321375) (lf 1026940568653824090) (lf 15101321375) (lf 15101321375)) (node (lf 3178833) (lf 107762072190996) (lf 3178833) (lf 3178833))) (node (node (lf 1008911880453030032) (lf 8412670144302153367576) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 98530627489893313900199942) (lf 7527172404258653405242) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071986469458493610) (lf 936845487368699952) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3473785) (lf 828750302701420570) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571943850008) (lf 1044942876024799258) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 83570937610264) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035269) (lf 8043735281518988918842) (lf 128107132035269) (lf 128107132035269)) (node (lf 13503521126143666798638) (lf 1900661) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1663115) (lf 131950724382774) (lf 6494019617145101828134) (lf 1663115)) (node (lf 130303739125925) (lf 981901273039798312) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898083468) (lf 8265123235300205346880) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3482023) (lf 6272559594774731063308) (lf 3482023) (lf 3482023))) (node (node (lf 14295441557) (lf 1080980467862077524) (lf 114361021104176) (lf 14295441557)) (node (lf 34638307581975) (lf 864785694508711980) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510330671253) (lf 8634085144969901506636) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211569) (lf 7453376395475658784780) (lf 3211569) (lf 3211569))) (node (node (lf 1279055281669701644) (lf 774702705636900888) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 13356277955) (lf 109958008471606) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 131949449314406) (lf 6913040483) (lf 6913040483)) (node (lf 3408225) (lf 1044919786011836438) (lf 3408225) (lf 3408225)))) (node (node (node (lf 872488965) (lf 102263909990440) (lf 93469226123296) (lf 872488965)) (node (lf 11678310534) (lf 94566053412904) (lf 11678310534) (lf 11678310534)) (node (lf 99739700883462732043010058) (lf 981886980193992762) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192107241) (lf 5682272789415183171592) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302667) (lf 1053944576446644282) (lf 1044939578295173158) (lf 1302667)) (node (lf 7449468967) (lf 119854821228584) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 1053947873974894656) (lf 13893198023) (lf 13893198023)) (node (lf 3244303) (lf 7674521151578461880332) (lf 3244303) (lf 3244303))) (node (node (lf 86871620378758) (lf 1026943869403299936) (lf 127556906319946) (lf 86871620378758)) (node (lf 12752216234) (lf 8634031084182186917932) (lf 12752216234) (lf 12752216234)) (node (lf 12765696388194831515674) (lf 981901275053113428) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3309887) (lf 6272586620770541846548) (lf 3309887) (lf 3309887))) (node (node (lf 10671579287) (lf 8412553050711841521688) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115941660810297348) (lf 128649974693942) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 129757943210148) (lf 10067337238) (lf 129757943210148) (lf 129757943210148)) (node (lf 3359083) (lf 91269531746326) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074183301) (lf 9060679720) (lf 108862389141536) (lf 11074183301)) (node (lf 96218878664867) (lf 981886979388424232) (lf 96218878664867) (lf 96218878664867)) (node (lf 8634058123378647646346) (lf 1053944575440011322) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1007715) (lf 828752500516749320) (lf 1007715) (lf 1007715))) (node (node (lf 3288473609) (lf 1026926274868150283) (lf 1044957170481479718) (lf 3288473609)) (node (lf 26941055115281) (lf 864785690750533676) (lf 26941055115281) (lf 26941055115281)) (node (lf 101553901350691461298454544) (lf 1026930672914841672) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3490073) (lf 7231844329804901122060) (lf 3490073) (lf 3490073))) (node (node (lf 88520954912905) (lf 9060679782) (lf 108864805060676) (lf 88520954912905)) (node (lf 11732417495893935505438) (lf 8634103141776224976940) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1008927827197329612) (lf 123152148201558) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3227975) (lf 91269397528596) (lf 3227975) (lf 3227975))) (node (node (lf 106113677910169) (lf 8633977029991542095896) (lf 106113677910169) (lf 106113677910169)) (node (lf 7822338331541218279556) (lf 128650914381878) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131957033566408) (lf 101166210834470) (lf 131957033566408) (lf 131957033566408)) (node (lf 3539313) (lf 7674737329858134196246) (lf 3539313) (lf 3539313)))) (node (node (node (lf 79790579942186610048679940) (lf 102263909990454) (lf 1044931881579446308) (lf 79790579942186610048679940)) (node (lf 33538393350187) (lf 954873077803057192) (lf 33538393350187) (lf 33538393350187)) (node (lf 130305886871749) (lf 918839885153534016) (lf 130305886871749) (lf 130305886871749)) (node (lf 1007677) (lf 127555697967112) (lf 1007677) (lf 1007677))) (node (node (lf 1543675923) (lf 109960223309896) (lf 15570649130) (lf 1543675923)) (node (lf 864788446912544912) (lf 8264979109117012951084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 132506252353681) (lf 1026930674257133640) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227943) (lf 1044928581433901068) (lf 3227943) (lf 3227943))) (node (node (lf 120409073868947) (lf 981868287690604568) (lf 15570878534) (lf 120409073868947)) (node (lf 1441187619047604256) (lf 102261426962486) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 119854821326938) (lf 1843297) (lf 1843297)) (node (lf 3424597) (lf 108861583835156) (lf 3424597) (lf 3424597))) (node (node (lf 2886000675) (lf 1080947480969527320) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 8265042167208377647162) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15906726117) (lf 127555160940592) (lf 15906726117) (lf 15906726117)) (node (lf 3219847) (lf 87971265249306) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 900803497418096664) (lf 15570518042) (lf 1335429)) (node (lf 11611185285) (lf 837764092583575592) (lf 11611185285) (lf 11611185285)) (node (lf 1044949476249747652) (lf 8634031091878768312378) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507192090831) (lf 130857453969518) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 81000834017446539126980612) (lf 900822184887795719) (lf 828759099599880230) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 1053958868151468072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 981890279936835648) (lf 6376005711) (lf 6376005711)) (node (lf 3178761) (lf 7305577262904345001996) (lf 3178761) (lf 3178761))) (node (node (lf 30238247673875) (lf 123154362794070) (lf 130853695766576) (lf 30238247673875)) (node (lf 1396149973036613654) (lf 8265042159511796252716) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 120960574849172) (lf 1053954470105104460) (lf 120960574849172) (lf 120960574849172)) (node (lf 3408183) (lf 111060070252556) (lf 3408183) (lf 3408183))) (node (node (lf 4228128799) (lf 900803493190090776) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 954875276826345526) (lf 1613893) (lf 1613893)) (node (lf 6913024067) (lf 720652914045222924) (lf 6913024067) (lf 6913024067)) (node (lf 3539297) (lf 7453205264187376533526) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409392645) (lf 112159246352424) (lf 891813892027105312) (lf 1409392645)) (node (lf 26940786663433) (lf 112155286749224) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813212455107) (lf 8412724206189379584058) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507191877809) (lf 6051225685288554807304) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1433735) (lf 102263642062906) (lf 107763280150566) (lf 1433735)) (node (lf 12819243183) (lf 1080987063388209192) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 8043699260418551283784) (lf 16040714439) (lf 16040714439)) (node (lf 3358995) (lf 6125012663782550487052) (lf 3358995) (lf 3358995))) (node (node (lf 13745439023113) (lf 1080987064931844192) (lf 1900728) (lf 13745439023113)) (node (lf 4362575931) (lf 1008900880974135340) (lf 4362575931) (lf 4362575931)) (node (lf 122610245001371) (lf 1026937270118940756) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408193) (lf 7305604288900155785236) (lf 3408193) (lf 3408193))) (node (node (lf 14966579351) (lf 837753101628162072) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 1053962166686400566) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808365639) (lf 10335772698) (lf 61029808365639) (lf 61029808365639)) (node (lf 3506539) (lf 1044928582104989718) (lf 3506539) (lf 3506539)))) (node (node (node (lf 73735) (lf 864785695515344940) (lf 122056528871456) (lf 73735)) (node (lf 129205167038635) (lf 1053944574500093992) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 900825484362317888) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 6272640657369000624136) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 1053947874981527616) (lf 7305703380186586021930) (lf 5436219409)) (node (lf 62126769446953) (lf 94563771793452) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085573321) (lf 8265123239698251857992) (lf 123709085573321) (lf 123709085573321)) (node (lf 3326235) (lf 90169349013516) (lf 3326235) (lf 3326235))) (node (node (lf 6789122479188201341064) (lf 128650914381835) (lf 114362363281476) (lf 6789122479188201341064)) (node (lf 12953575611) (lf 94566053888044) (lf 12953575611) (lf 12953575611)) (node (lf 53332690001951) (lf 125352379449430) (lf 53332690001951) (lf 53332690001951)) (node (lf 3457353) (lf 7231916391796985692180) (lf 3457353) (lf 3457353))) (node (node (lf 123705863905425) (lf 8043699234030272217112) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172896167501956) (lf 7822284280641524072506) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13355992209000575549482) (lf 936839990213214246) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3473779) (lf 111060741341206) (lf 3473779) (lf 3473779)))) (node (node (node (lf 684626317392527492) (lf 116557292929078) (lf 107763145932836) (lf 684626317392527492)) (node (lf 33538124898317) (lf 109958008471592) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510062301381) (lf 8412670166292385923136) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958111) (lf 108860778528776) (lf 1958111) (lf 1958111))) (node (node (lf 10134659219) (lf 109960223457352) (lf 936849889374634032) (lf 10134659219)) (node (lf 1080969475564880016) (lf 8855274919476792344620) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8855446076609906966672) (lf 1053952272021405768) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3457321) (lf 96766418878476) (lf 3457321) (lf 3457321))) (node (node (lf 981886983751221386) (lf 1053925882802274328) (lf 1071984268219891786) (lf 981886983751221386)) (node (lf 106115691323553) (lf 900825483422728246) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457250336) (lf 8634103170363527299168) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359063) (lf 114359142055956) (lf 3359063) (lf 3359063))) (node (node (lf 11208532131) (lf 8855419023669752184856) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 8855337977568157040698) (lf 1646665) (lf 1646665)) (node (lf 16175177933) (lf 1507445) (lf 16175177933) (lf 16175177933)) (node (lf 3441021) (lf 7305649328194964455450) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597575) (lf 1008889888475185176) (lf 90170691190816) (lf 1597575)) (node (lf 30239724216359) (lf 954857684640038952) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044949476249747592) (lf 1008908577555529786) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943823) (lf 7453115184498247565320) (lf 16040943823) (lf 16040943823))) (node (node (lf 918828891648401546) (lf 918836587893719098) (lf 1044931881713664038) (lf 918828891648401546)) (node (lf 1062946280693858444) (lf 123151745466408) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 1008911877701107776) (lf 7449731147) (lf 7449731147)) (node (lf 3293449) (lf 5682272791614206427148) (lf 3293449) (lf 3293449))) (node (node (lf 84022336846697872777953286) (lf 131950455947350) (lf 909834889216999492) (lf 84022336846697872777953286)) (node (lf 33539064487963) (lf 900814491527741484) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232641372183) (lf 1008922871206690900) (lf 52232641372183) (lf 52232641372183)) (node (lf 3359035) (lf 15570403340) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 1080947480969265176) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021443) (lf 112158239719478) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603345245797105700) (lf 792710508485935116) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3457381) (lf 6272631657866327261206) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630814725) (lf 123154362794024) (lf 7305766425083811184672) (lf 4630814725)) (node (lf 1333091880732491784) (lf 6845546536) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 129207314784459) (lf 1026922976467779642) (lf 129207314784459) (lf 129207314784459)) (node (lf 132506789224625) (lf 84671522357256) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1695919) (lf 918839886160166976) (lf 108862791794726) (lf 1695919)) (node (lf 16040452267) (lf 1080989262411497512) (lf 16040452267) (lf 16040452267)) (node (lf 62127843434569) (lf 954873077937373256) (lf 62127843434569) (lf 62127843434569)) (node (lf 3227927) (lf 7231817308207136849932) (lf 3227927) (lf 3227927))) (node (node (lf 1261025489527685140) (lf 1080989263955099748) (lf 107764890763326) (lf 1261025489527685140)) (node (lf 532541) (lf 8412697176895033917484) (lf 532541) (lf 532541)) (node (lf 120960977551514) (lf 116556286443604) (lf 120960977551514) (lf 120960977551514)) (node (lf 3522881) (lf 828750302298767380) (lf 3522881) (lf 3522881))) (node (node (lf 6509830175) (lf 8855301930079440338968) (lf 6509830175) (lf 6509830175)) (node (lf 125907840344261) (lf 1053965465221333046) (lf 125907840344261) (lf 125907840344261)) (node (lf 1612345298024710182) (lf 936836691678330912) (lf 1612345298024710182) (lf 1612345298024710182)) (node (lf 3285391) (lf 936849887629803542) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122439) (lf 94567060389932) (lf 91270471270436) (lf 1122439)) (node (lf 129205167022243) (lf 954868679756480552) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495239061920104460) (lf 900825485436059712) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 958565) (lf 7674593206973476683784) (lf 958565) (lf 958565))) (node (node (lf 14026940557) (lf 918844284475113544) (lf 936849888971980842) (lf 14026940557)) (node (lf 91882494649641645491159056) (lf 1080958476085542956) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132505178579145) (lf 8855419050058031251528) (lf 132505178579145) (lf 132505178579145)) (node (lf 3490077) (lf 7453232280287582666764) (lf 3490077) (lf 3490077))) (node (node (lf 828750302635278472) (lf 774702701744554008) (lf 130855037943876) (lf 828750302635278472)) (node (lf 12819325087) (lf 864793387331960886) (lf 12819325087) (lf 12819325087)) (node (lf 123710025195727) (lf 131949449314390) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342667) (lf 12349243412) (lf 3342667) (lf 3342667))) (node (node (lf 1008894837821472912) (lf 8633995044390051610648) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 47834058006599) (lf 8412580091001303466042) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307900137643) (lf 101166479269930) (lf 130307900137643) (lf 130307900137643)) (node (lf 3375481) (lf 130851950936086) (lf 3375481) (lf 3375481)))) (node (node (node (lf 900803498022609030) (lf 125353386082358) (lf 111061680865316) (lf 900803498022609030)) (node (lf 11068316686594672508964) (lf 112155958018088) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 130306155323533) (lf 954868682172563520) (lf 130306155323533) (lf 130306155323533)) (node (lf 15973728446) (lf 114358336749576) (lf 15973728446) (lf 15973728446))) (node (node (lf 1220629) (lf 1008918475777507404) (lf 1044939578966261808) (lf 1220629)) (node (lf 3691405331) (lf 7822284272944942678060) (lf 3691405331) (lf 3691405331)) (node (lf 6107603027) (lf 8634031101774372962380) (lf 6107603027) (lf 6107603027)) (node (lf 3260715) (lf 936849886958714892) (lf 3260715) (lf 3260715))) (node (node (lf 1812111373) (lf 6862963498122637312024) (lf 15571075166) (lf 1812111373)) (node (lf 106115624272032) (lf 1026926274868150326) (lf 106115624272032) (lf 106115624272032)) (node (lf 123710025212065) (lf 1053965466160939104) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359067) (lf 130851816718356) (lf 3359067) (lf 3359067))) (node (node (lf 1351717) (lf 8634085116382599184408) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 8043699252721969889338) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906480301) (lf 130854232744046) (lf 15906480301) (lf 15906480301)) (node (lf 3383707) (lf 1044926383350136858) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 123154362793995) (lf 12349292570) (lf 548869)) (node (lf 55528357404677) (lf 1026904285978066968) (lf 55528357404677) (lf 55528357404677)) (node (lf 128107132035271) (lf 8855355991966666555450) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129856897103) (lf 13556998218) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1155211) (lf 128649974431755) (lf 15570599972) (lf 1155211)) (node (lf 97318390292621) (lf 1080976068271767592) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 1053947873035206720) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3318163) (lf 1044957168468213768) (lf 3318163) (lf 3318163))) (node (node (lf 10268876947) (lf 116557292945492) (lf 1044943977012838448) (lf 10268876947)) (node (lf 12349374612) (lf 864785693300752428) (lf 12349374612) (lf 12349374612)) (node (lf 1531287650685304852) (lf 112158239801420) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3457325) (lf 7453367388276404027404) (lf 3457325) (lf 3457325))) (node (node (lf 1279055281669750804) (lf 8043555118842196099096) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 5033730115) (lf 109956934729782) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714698912) (lf 1053967665184194660) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3318163) (lf 6493947550754970746902) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 83571944390680) (lf 91270202834976) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 94564845453352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50032947060803) (lf 102262635151418) (lf 50032947060803) (lf 50032947060803)) (node (lf 202317723713616) (lf 5903624711100845686792) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1302673) (lf 1026922978950807610) (lf 12349390886) (lf 1302673)) (node (lf 4228243499) (lf 1008926169741606952) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 1053947873035337792) (lf 14027448519) (lf 14027448519)) (node (lf 3293453) (lf 6493929530858903093260) (lf 3293453) (lf 3293453))) (node (node (lf 711652314142883974) (lf 1026940568519524363) (lf 127556637884486) (lf 711652314142883974)) (node (lf 94905178124558541550665754) (lf 918828890037256236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909840411) (lf 8412697198885266473044) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522875) (lf 7231799298206673846292) (lf 3522875) (lf 3522875))) (node (node (lf 10805829783) (lf 837753099346460696) (lf 10805829783) (lf 10805829783)) (node (lf 46734412128261) (lf 1053958868151468086) (lf 46734412128261) (lf 46734412128261)) (node (lf 128108474179749) (lf 101165137092630) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424615) (lf 6494001593950499291158) (lf 3424615) (lf 3424615)))) (node (node (node (lf 10000375941) (lf 128652189450280) (lf 107762877497376) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 918836583665713192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 1080966172667330618) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1085497268139327664) (lf 87970057289736) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3288473613) (lf 1008911878707740736) (lf 1044949473899970598) (lf 3288473613)) (node (lf 35737416622121) (lf 1080992560946429992) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192721) (lf 954873080219074632) (lf 62128917192721) (lf 62128917192721)) (node (lf 3408153) (lf 6272613637970259607564) (lf 3408153) (lf 3408153))) (node (node (lf 101715094462613) (lf 128651921014886) (lf 122058542137406) (lf 101715094462613)) (node (lf 35738356211743) (lf 1008900881376870444) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305045) (lf 1026940568519524438) (lf 15101305045) (lf 15101305045)) (node (lf 3293509) (lf 87970862596116) (lf 3293509) (lf 3293509))) (node (node (lf 6510092321) (lf 8043681219631762702360) (lf 6510092321) (lf 6510092321)) (node (lf 117111747289221) (lf 128649974825014) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957033566408) (lf 101166076616740) (lf 131957033566408) (lf 131957033566408)) (node (lf 3457393) (lf 7674728322658879438870) (lf 3457393) (lf 3457393)))) (node (node (node (lf 40133852209157) (lf 94567060668460) (lf 828759099465662500) (lf 40133852209157)) (node (lf 8633913991695749628042) (lf 1053947873035026472) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130306155323595) (lf 8412634137495366893632) (lf 130306155323595) (lf 130306155323595)) (node (lf 1007723) (lf 96766150443016) (lf 1007723) (lf 1007723))) (node (node (lf 14027071633) (lf 981894679258415176) (lf 7674737340853250474026) (lf 14027071633)) (node (lf 132504104607917) (lf 7822257251347178405932) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353737) (lf 1026930673049174088) (lf 132506252353737) (lf 132506252353737)) (node (lf 3195173) (lf 7231889365801174908940) (lf 3195173) (lf 3195173))) (node (node (lf 85232590957989897410068490) (lf 918817891967893528) (lf 114362497499206) (lf 85232590957989897410068490)) (node (lf 1441187619047702576) (lf 981886979388424246) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14967070927) (lf 8634103167064992415834) (lf 14967070927) (lf 14967070927)) (node (lf 3342673) (lf 1044942875622146068) (lf 3342673) (lf 3342673))) (node (node (lf 1335331) (lf 8634031073187070640152) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 7822320309438543102010) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129758144315562) (lf 11812118576) (lf 129758144315562) (lf 129758144315562)) (node (lf 3506553) (lf 7010483408616565243930) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1106053) (lf 837753102634795032) (lf 7674737332057157451802) (lf 1106053)) (node (lf 11611185315) (lf 1053925883742339096) (lf 11611185315) (lf 11611185315)) (node (lf 114912455598217) (lf 8265096210403906191418) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503521126143398363182) (lf 1900667) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1155085) (lf 9060679734) (lf 828755801064947750) (lf 1155085)) (node (lf 97318390243469) (lf 1008922871206674472) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 8412697187890150195264) (lf 1695823) (lf 1695823)) (node (lf 3514795) (lf 828743704692031500) (lf 3514795) (lf 3514795))) (node (node (lf 14295408773) (lf 116557293224020) (lf 1044949474571059248) (lf 14295408773)) (node (lf 1396149973036711974) (lf 7527172396562072010796) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 14765695172) (lf 1008918474770874444) (lf 14765695172) (lf 14765695172)) (node (lf 3244337) (lf 7674737324360576057356) (lf 3244337) (lf 3244337))) (node (node (lf 1302559) (lf 8633850929201975492632) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 1053952271081603126) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1080992561483350122) (lf 7181475939) (lf 7181475939)) (node (lf 3440993) (lf 828750302432985110) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409359877) (lf 105562176487464) (lf 828759099197227040) (lf 1409359877)) (node (lf 95668720124038) (lf 102258474139688) (lf 95668720124038) (lf 95668720124038)) (node (lf 99740291179273090748661770) (lf 8634058113476532584506) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192107185) (lf 7305586267904576503816) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1433739) (lf 1053944576715079738) (lf 7305793449980110340134) (lf 1433739)) (node (lf 7449600047) (lf 1026943867054456872) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 1080969471739166784) (lf 14966972619) (lf 14966972619)) (node (lf 3260687) (lf 82472767504396) (lf 3260687) (lf 3260687))) (node (node (lf 86871553228934) (lf 123154362843232) (lf 13960151120) (lf 86871553228934)) (node (lf 12752216218) (lf 8855392013067104190508) (lf 12752216218) (lf 12752216218)) (node (lf 122610379350219) (lf 8412724220483030745172) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326271) (lf 828747003763834900) (lf 3326271) (lf 3326271))) (node (node (lf 12819095707) (lf 837753100420202520) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 8053768246) (lf 112713432342723) (lf 112713432342723)) (node (lf 127558718357668) (lf 127553416159254) (lf 127558718357668) (lf 127558718357668)) (node (lf 3391851) (lf 1044926383081701398) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221666949) (lf 9329115176) (lf 1044943975939096608) (lf 13221666949)) (node (lf 102816082665643) (lf 1008908577555300392) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478159274122) (lf 1080966173204283450) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1007699) (lf 7231862342004387381256) (lf 1007699) (lf 1007699))) (node (node (lf 5435957257) (lf 1026926277485690944) (lf 1071984265803972646) (lf 5435957257)) (node (lf 62125695672361) (lf 900814488306368556) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858317001) (lf 109958008586312) (lf 114912858317001) (lf 114912858317001)) (node (lf 3522841) (lf 7305631306099873546252) (lf 3522841) (lf 3522841))) (node (node (lf 101715631349909) (lf 9329115238) (lf 1044943978355015748) (lf 101715631349909)) (node (lf 11732412989545260630046) (lf 1026915281094344748) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1826911) (lf 1053965465221333078) (lf 1826911) (lf 1826911)) (node (lf 3260743) (lf 1044926382947483668) (lf 3260743) (lf 3260743))) (node (node (lf 123705863954585) (lf 8855337958876459368472) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412634141899923931268) (lf 131949449314358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 855775196920397862) (lf 1925227) (lf 1925227)) (node (lf 3359091) (lf 108861718052886) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79791760533807327459983364) (lf 105562176487478) (lf 882806693040783396) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 109956934729768) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 954868679890862144) (lf 112713566560397) (lf 112713566560397)) (node (lf 208915397509180) (lf 104462731952136) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 1812111379) (lf 1053952273028038728) (lf 855785096081817648) (lf 1812111379)) (node (lf 1080969475564880044) (lf 8412553061706957799468) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8855446076609906966728) (lf 1053952271081848904) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3309863) (lf 828759097855049740) (lf 3309863) (lf 3309863))) (node (node (lf 837756402512576650) (lf 1008889885857480728) (lf 130855172161606) (lf 837756402512576650)) (node (lf 1441187618913386528) (lf 1053944574500094006) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332689952801) (lf 1053962167626055770) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473749) (lf 1044943975133790228) (lf 3473749) (lf 3473749))) (node (node (lf 3422871587) (lf 83570937479192) (lf 3422871587) (lf 3422871587)) (node (lf 109964519030918) (lf 8412616119798322495546) (lf 109964519030918) (lf 109964519030918)) (node (lf 15906726093) (lf 127555160989744) (lf 15906726093) (lf 15906726093)) (node (lf 3375485) (lf 6125057707475405668378) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597573) (lf 954846692946640920) (lf 6125057710773940551712) (lf 1597573)) (node (lf 15369347237) (lf 864785690750451752) (lf 15369347237) (lf 15369347237)) (node (lf 936859236700815496) (lf 8855392020763685584954) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192090799) (lf 5460866824533992112136) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 774698310208405636) (lf 900822189115768890) (lf 7305703377987562766374) (lf 774698310208405636)) (node (lf 1062946280693907620) (lf 1080980466318344232) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449747535) (lf 8412724209487914467392) (lf 7449747535) (lf 7449747535)) (node (lf 3211529) (lf 7453151215494289850380) (lf 3211529) (lf 3211529))) (node (node (lf 30238650343447) (lf 125353386082390) (lf 1071984266475061296) (lf 30238650343447)) (node (lf 12953526425) (lf 8412616112101741101100) (lf 12953526425) (lf 12953526425)) (node (lf 120960574849172) (lf 112158239932492) (lf 120960574849172) (lf 120960574849172)) (node (lf 3424567) (lf 8781559983183671934988) (lf 3424567) (lf 3424567))) (node (node (lf 6375612447) (lf 918817891968008216) (lf 6375612447) (lf 6375612447)) (node (lf 42336097181763) (lf 1026932871938015286) (lf 42336097181763) (lf 42336097181763)) (node (lf 6913024035) (lf 720652914447876108) (lf 6913024035) (lf 6913024035)) (node (lf 3375461) (lf 87970996813846) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483134469) (lf 116557292929064) (lf 936849888300892192) (lf 2483134469)) (node (lf 26940786647049) (lf 116553870131240) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509478091) (lf 1008908577958264890) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507057856721) (lf 6125012661583527231496) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1695879) (lf 102262634921995) (lf 1044942876830105638) (lf 1695879)) (node (lf 16040468655) (lf 123153356161064) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 8412634141893413404744) (lf 16040845519) (lf 16040845519)) (node (lf 3195157) (lf 6272586616372495335436) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768329) (lf 123154362990688) (lf 15973417070) (lf 18143619768329)) (node (lf 4094124077) (lf 1026915279752052780) (lf 4094124077) (lf 4094124077)) (node (lf 122060556427466) (lf 8634103163766457532500) (lf 122060556427466) (lf 122060556427466)) (node (lf 3440961) (lf 84672327663636) (lf 3440961) (lf 3440961))) (node (node (lf 14966841503) (lf 7379562404179991855128) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 1080983764853276726) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 747685507328426016) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539307) (lf 828759098526138390) (lf 3539307) (lf 3539307)))) (node (node (node (lf 188423) (lf 900814492534374444) (lf 15570567200) (lf 188423)) (node (lf 102816082649251) (lf 1080966172666970152) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 8043681241621995257920) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 828753600028393480) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 1053947873035026443) (lf 96768432144426) (lf 9731940489)) (node (lf 91880723694654925561987088) (lf 981879282806997036) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132505178595529) (lf 8412697192288196706376) (lf 132505178595529) (lf 132505178595529)) (node (lf 3375389) (lf 1044925282898968588) (lf 3375389) (lf 3375389))) (node (node (lf 720660063086346376) (lf 128652189565034) (lf 1044949475913236548) (lf 720660063086346376)) (node (lf 12953575599) (lf 8855491092258906521644) (lf 12953575599) (lf 12953575599)) (node (lf 52232909938767) (lf 128649974825046) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195211) (lf 7305703368091958116372) (lf 3195211) (lf 3195211))) (node (node (lf 123708011454617) (lf 8265060162915189489688) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 864793388808405050) (lf 1630279) (lf 1630279)) (node (lf 13355992207350703931434) (lf 11141079078) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3506547) (lf 114359276273686) (lf 3506547) (lf 3506547)))) (node (node (node (lf 7379382255801213173892) (lf 9060401206) (lf 7674737337554715590692) (lf 7379382255801213173892)) (node (lf 33538393350181) (lf 1053952271081603112) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323589) (lf 954868680964603968) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958079) (lf 1044943974328483848) (lf 1958079) (lf 1958079))) (node (node (lf 10403094675) (lf 109960491892808) (lf 12349472816) (lf 10403094675)) (node (lf 1080969475564863632) (lf 837764096744439852) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8855446076609906933904) (lf 1080973869785677896) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3522857) (lf 1044931879968833548) (lf 3522857) (lf 3522857))) (node (node (lf 2214813717) (lf 1080947480969150488) (lf 122059750096976) (lf 2214813717)) (node (lf 106115288670369) (lf 918839882200645686) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457250336) (lf 1026943868396666976) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424599) (lf 1044949472692011028) (lf 3424599) (lf 3424599))) (node (node (lf 11476967587) (lf 981868289704280088) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 900822188109135930) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177901) (lf 1507451) (lf 16175177901) (lf 16175177901)) (node (lf 3473789) (lf 90170288537626) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204363) (lf 1026904286984699928) (lf 1044925284241145888) (lf 1204363)) (node (lf 56628540153895) (lf 94563771711528) (lf 56628540153895) (lf 56628540153895)) (node (lf 1044949476249731208) (lf 1026922976333447226) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943791) (lf 7674476113383164837896) (lf 16040943791) (lf 16040943791))) (node (node (lf 918828891447050372) (lf 102263641784378) (lf 8781442903887011250214) (lf 918828891447050372)) (node (lf 3288719403) (lf 125351037157416) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1026926275002662976) (lf 6375989319) (lf 6375989319)) (node (lf 3326217) (lf 5903633720499123699724) (lf 3326217) (lf 3326217))) (node (node (lf 84023517438318590189256710) (lf 8053768199) (lf 936856486981271620) (lf 84023517438318590189256710)) (node (lf 34638576115755) (lf 918828887755554860) (lf 34638576115755) (lf 34638576115755)) (node (lf 1540282755446358086) (lf 1026937269984608340) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 3391803) (lf 130851279847436) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 83570937217048) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 116554004594742) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604253569890156580) (lf 9396248588) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3506533) (lf 6493992586751244533782) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9463472261) (lf 125353386082344) (lf 104464342564896) (lf 9463472261)) (node (lf 1400875) (lf 128649974431784) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 8634103149472806371386) (lf 120410416439491) (lf 120410416439491)) (node (lf 1085498367919587536) (lf 6051252706886319079432) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7600842271574581133446) (lf 954868683179196480) (lf 1044943976341749798) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 125352379449384) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 8265096218100487585864) (lf 53331750395977) (lf 53331750395977)) (node (lf 3277079) (lf 7305604284502109274124) (lf 3277079) (lf 3277079))) (node (node (lf 1261021641035644936) (lf 125352379449351) (lf 7674737351848366751806) (lf 1261021641035644936)) (node (lf 499757) (lf 981879283612598316) (lf 499757) (lf 499757)) (node (lf 122060489179290) (lf 8855491114249139077204) (lf 122060489179290) (lf 122060489179290)) (node (lf 3547567) (lf 7010483405318030360596) (lf 3547567) (lf 3547567))) (node (node (lf 2214797329) (lf 864774699392434200) (lf 2214797329) (lf 2214797329)) (node (lf 112713432342661) (lf 123153356161078) (lf 112713432342661) (lf 112713432342661)) (node (lf 1612349146650951718) (lf 10738376736) (lf 1612349146650951718) (lf 1612349146650951718)) (node (lf 3309935) (lf 12349259798) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1237127) (lf 1008900883591462956) (lf 1044926384021225508) (lf 1237127)) (node (lf 6862972516324592599178) (lf 105558888153128) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495237412451287052) (lf 8633977051981774651456) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 958549) (lf 91268592222216) (lf 958549) (lf 958549))) (node (node (lf 10805715081) (lf 954873081225707592) (lf 12349423658) (lf 10805715081)) (node (lf 106114751783085) (lf 94566053494828) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724066449) (lf 981894677983346760) (lf 114912724066449) (lf 114912724066449)) (node (lf 3522845) (lf 91268860657676) (lf 3522845) (lf 3522845))) (node (node (lf 828750302635262088) (lf 83566507917336) (lf 1044957172494745668) (lf 828750302635262088)) (node (lf 864796144299262110) (lf 900822184887795766) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321435) (lf 1008926170144309338) (lf 15101321435) (lf 15101321435)) (node (lf 3391821) (lf 104463537258516) (lf 3391821) (lf 3391821))) (node (node (lf 1008911880453079192) (lf 8855355973274968883224) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 56630151028807) (lf 864793389882146874) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411765419) (lf 101166881873968) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408249) (lf 6125039693076896153626) (lf 3408249) (lf 3408249)))) (node (node (node (lf 106507) (lf 125353654517814) (lf 114360215797796) (lf 106507)) (node (lf 11068316686594672508940) (lf 981896874993221672) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 121509793800333) (lf 981890277923536960) (lf 121509793800333) (lf 121509793800333)) (node (lf 3162371) (lf 1044949471886704648) (lf 3162371) (lf 3162371))) (node (node (lf 5704425491) (lf 112159246565452) (lf 107763951239216) (lf 5704425491)) (node (lf 12416491669) (lf 864785692227010604) (lf 12416491669) (lf 12416491669)) (node (lf 6107619411) (lf 8855392030659290234956) (lf 6107619411) (lf 6107619411)) (node (lf 3309867) (lf 12349177868) (lf 3309867) (lf 3309867))) (node (node (lf 4093861909) (lf 7084324427007554584600) (lf 15973810286) (lf 4093861909)) (node (lf 106115624206496) (lf 1053947873035026486) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025113761) (lf 1080987063925211232) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391835) (lf 5903651740395191353366) (lf 3391835) (lf 3391835))) (node (node (lf 24741763391523) (lf 8855446045267516456984) (lf 24741763391523) (lf 24741763391523)) (node (lf 1477224663142154308) (lf 8265060181606887161914) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8855504637150434525356) (lf 12751691838) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 83571943604235) (lf 7010528444612839030810) (lf 83571943604235) (lf 83571943604235)))))) (node (node (node (node (node (lf 286739) (lf 83571943735320) (lf 104463939911706) (lf 286739)) (node (lf 10773096719422698307588) (lf 1053925882802782232) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 114912455614601) (lf 918836586618650682) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076833839) (lf 13959651408) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1269899) (lf 128652189450294) (lf 130852890460196) (lf 1269899)) (node (lf 130304007577771) (lf 112158239719464) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132620) (lf 1080969471202082880) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3350935) (lf 5534689831825006821388) (lf 3350935) (lf 3350935))) (node (node (lf 14295408787) (lf 1026937272333533268) (lf 111062486171696) (lf 14295408787)) (node (lf 34638307680279) (lf 8633941012189639344172) (lf 34638307680279) (lf 34638307680279)) (node (lf 12544308434414017740820) (lf 8855419052257054507084) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3522861) (lf 107761535320076) (lf 3522861) (lf 3522861))) (node (node (lf 1279055281669750796) (lf 8264916047727113371672) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 6644342851) (lf 981894675969933366) (lf 6644342851) (lf 6644342851)) (node (lf 123709957996704) (lf 1080989262948466788) (lf 123709957996704) (lf 123709957996704)) (node (lf 3342687) (lf 7010456384819777716246) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597603) (lf 83572212826136) (lf 1044926383752790048) (lf 1597603)) (node (lf 95668720124038) (lf 1053936877918584872) (lf 95668720124038) (lf 95668720124038)) (node (lf 58829040083011) (lf 8265123232001670463546) (lf 58829040083011) (lf 58829040083011)) (node (lf 202317723713584) (lf 81372987424776) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433745) (lf 102263910350906) (lf 127555698212902) (lf 1433745)) (node (lf 7449468971) (lf 1026940568519524392) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 105561170165824) (lf 14966989007) (lf 14966989007)) (node (lf 3162383) (lf 7231799293808627335180) (lf 3162383) (lf 3162383))) (node (node (lf 711652314142883974) (lf 119855828107354) (lf 936859785516154954) (lf 711652314142883974)) (node (lf 94905178115550791936065562) (lf 954857684774584364) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696389844703002698) (lf 8634058127770183745620) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162431) (lf 82473304375316) (lf 3162431) (lf 3162431))) (node (node (lf 12819112095) (lf 8043618169236979400728) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021381) (lf 116556286296118) (lf 55531042021381) (lf 55531042021381)) (node (lf 130307497435301) (lf 909809595953266710) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457383) (lf 828753600967917590) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074117765) (lf 131950455947304) (lf 1044942876427452448) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 954865381221548072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634004080183119200394) (lf 102262635282490) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 958563) (lf 1044923083607244808) (lf 958563) (lf 958563))) (node (node (lf 5435957261) (lf 1026926274868150279) (lf 122056931524646) (lf 5435957261)) (node (lf 62125695688745) (lf 128650914381864) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553310987325458780586000) (lf 981894675970048072) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3424537) (lf 828750301761896460) (lf 3424537) (lf 3424537))) (node (node (lf 101715631349911) (lf 128652189450342) (lf 15570812990) (lf 101715631349911)) (node (lf 34638576148527) (lf 8634085127377715462188) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 1080983764853276758) (lf 15101305037) (lf 15101305037)) (node (lf 3162439) (lf 7231871355800711905300) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293657) (lf 8265042148516679974936) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182341) (lf 8053899318) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638233288) (lf 792724801734443046) (lf 15638233288) (lf 15638233288)) (node (lf 3482023) (lf 107762206408726) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40133852274697) (lf 94567329103916) (lf 7231916400593078714404) (lf 40133852274697)) (node (lf 1417261) (lf 105561169854504) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 8633995066380284166208) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007707) (lf 1044931879700398088) (lf 1007707) (lf 1007707))) (node (node (lf 14027202705) (lf 1008916276754251848) (lf 108863060230186) (lf 14027202705)) (node (lf 132503030833297) (lf 837764094462738476) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085524113) (lf 8634103157169387765832) (lf 123709085524113) (lf 123709085524113)) (node (lf 3162407) (lf 7453250294686092181516) (lf 3162407) (lf 3162407))) (node (node (lf 102815008776339) (lf 954846689523728408) (lf 1044949476047454278) (lf 102815008776339)) (node (lf 1441187619047702560) (lf 1008908577555300406) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14967070879) (lf 1026940569861783642) (lf 14967070879) (lf 14967070879)) (node (lf 3375445) (lf 8781532965983954173972) (lf 3375445) (lf 3375445))) (node (node (lf 2617548835) (lf 8855392002071987912728) (lf 2617548835) (lf 2617548835)) (node (lf 113812943986883) (lf 900822185827434554) (lf 113812943986883) (lf 113812943986883)) (node (lf 130857655943338) (lf 11812167728) (lf 130857655943338) (lf 130857655943338)) (node (lf 3539321) (lf 7231844337501482516506) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138821) (lf 837753102903230488) (lf 108861986488346) (lf 1138821)) (node (lf 125905692565667) (lf 1080947481506611224) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595131529) (lf 8412670162993851039802) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503516619794991923246) (lf 15972917358) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5167489029) (lf 9329115190) (lf 93469628776486) (lf 5167489029)) (node (lf 130304007577765) (lf 1026937269984591912) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 8634058116775067467840) (lf 5436465227) (lf 5436465227)) (node (lf 3547567) (lf 7010429357724455305228) (lf 3547567) (lf 3547567))) (node (node (lf 954846693886673028) (lf 116557561659476) (lf 122057602613296) (lf 954846693886673028)) (node (lf 1396149973036711958) (lf 900814489246040108) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 14765695124) (lf 8634103159368411021388) (lf 14765695124) (lf 14765695124)) (node (lf 3309873) (lf 108861046964236) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 774702706844860440) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 1080973869248479286) (lf 13624729795) (lf 13624729795)) (node (lf 6778806307) (lf 9127813128) (lf 6778806307) (lf 6778806307)) (node (lf 3490145) (lf 7010483406417541988374) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483101701) (lf 109960223064104) (lf 7305703374689027883040) (lf 2483101701)) (node (lf 26940786663461) (lf 105557411676200) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233316286277107722) (lf 8855419042361449857082) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132507192074449) (lf 82472499068936) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1695883) (lf 1080966174479351866) (lf 7453367402570055188518) (lf 1695883)) (node (lf 11879702699) (lf 123152148201512) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 7822338331533634011208) (lf 16040714443) (lf 16040714443)) (node (lf 3293455) (lf 1044917586317459468) (lf 3293455) (lf 3293455))) (node (node (lf 1253401) (lf 1053965467167572064) (lf 127557308973136) (lf 1253401)) (node (lf 104466155389082) (lf 954857687056285740) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610379350171) (lf 8634085149367948017748) (lf 122610379350171) (lf 122610379350171)) (node (lf 3350935) (lf 7010456383720266088468) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 8633913979596758794264) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853827) (lf 1008926169741606966) (lf 117111478853827) (lf 117111478853827)) (node (lf 129757741613220) (lf 765696606900404250) (lf 129757741613220) (lf 129757741613220)) (node (lf 3441003) (lf 6494019608349008805910) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221798021) (lf 94567060127788) (lf 111061412429856) (lf 13221798021)) (node (lf 102815948431523) (lf 1026922976333217832) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 7527172407557188288576) (lf 1679437) (lf 1679437)) (node (lf 1007667) (lf 90169080578056) (lf 1007667) (lf 1007667))) (node (node (lf 3288604689) (lf 105562176798784) (lf 828759099868315690) (lf 3288604689)) (node (lf 62126769446957) (lf 918828887084285996) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573325) (lf 1053952271081717832) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195163) (lf 7453205258689818394636) (lf 3195163) (lf 3195163))) (node (node (lf 101715094446217) (lf 1080992562489983082) (lf 111063828348996) (lf 101715094446217)) (node (lf 106115691405487) (lf 1053936877919060012) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034775) (lf 123153356161110) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293511) (lf 7231889370199221420052) (lf 3293511) (lf 3293511))) (node (node (lf 123708011454623) (lf 900803496411463704) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670170696942895236) (lf 7379562422871689527354) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076604459) (lf 891803993939427366) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391859) (lf 1044943975268007958) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79791760605864921497911300) (lf 109960223064118) (lf 127555698196516) (lf 79791760605864921497911300)) (node (lf 33538124898341) (lf 981894675969933352) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793849485) (lf 8043735284817523802176) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941725) (lf 107761266884616) (lf 1941725) (lf 1941725))) (node (node (lf 1812127763) (lf 1053952273296474184) (lf 891813893100847152) (lf 1812127763)) (node (lf 1080961229026328720) (lf 837764095536480300) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8265082710607389065360) (lf 109959216676936) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3408169) (lf 7453277316283856453644) (lf 3408169) (lf 3408169))) (node (node (lf 981871590588432522) (lf 1026904284635398168) (lf 122059347443786) (lf 981871590588432522)) (node (lf 106115691389105) (lf 1080966172666970166) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818512) (lf 1080983765390327898) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490133) (lf 7674755343157132083220) (lf 3490133) (lf 3490133))) (node (node (lf 6644097059) (lf 8412697165899917639704) (lf 6644097059) (lf 6644097059)) (node (lf 113263121064070) (lf 900822186901176378) (lf 113263121064070) (lf 113263121064070)) (node (lf 15906726061) (lf 1071953476190060592) (lf 15906726061) (lf 15906726061)) (node (lf 3391869) (lf 6272631660065350516762) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204359) (lf 83571944112152) (lf 6493992592248802672672) (lf 1204359)) (node (lf 15369281669) (lf 900814488306286632) (lf 15369281669) (lf 15369281669)) (node (lf 8560226109437932765320) (lf 954865383637680186) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175194319) (lf 5682227753418909384712) (lf 16175194319) (lf 16175194319))) (node (node (lf 918813498284261508) (lf 900822184887795723) (lf 7453277330577507614758) (lf 918813498284261508)) (node (lf 1062946280693907596) (lf 116556286296104) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 1008911876493148224) (lf 5302214727) (lf 5302214727)) (node (lf 3227913) (lf 7674512144379207122956) (lf 3227913) (lf 3227913))) (node (node (lf 47830836387863) (lf 9060532310) (lf 12752191550) (lf 47830836387863)) (node (lf 12886417560) (lf 900814490319781932) (lf 12886417560) (lf 12886417560)) (node (lf 52232641470487) (lf 1053954471044661324) (lf 52232641470487) (lf 52232641470487)) (node (lf 3506487) (lf 114358605185036) (lf 3506487) (lf 3506487))) (node (node (lf 2080595991) (lf 1026904284635512856) (lf 2080595991) (lf 2080595991)) (node (lf 46734412128323) (lf 112157031759926) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876069) (lf 747674512212148236) (lf 1876069) (lf 1876069)) (node (lf 3391845) (lf 1044923084546768918) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630618117) (lf 9060401192) (lf 12349341728) (lf 4630618117)) (node (lf 1333091880732508196) (lf 5771804712) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120410282221763) (lf 8634085135074296856634) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507057856689) (lf 6272586614173472079880) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1433759) (lf 102263910498362) (lf 7453376409769309945894) (lf 1433759)) (node (lf 11745452199) (lf 125351171489832) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092566125297862) (lf 918844281992085576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3162391) (lf 828747003226963980) (lf 3162391) (lf 3162391))) (node (node (lf 18143619751945) (lf 123154631426144) (lf 127558248497246) (lf 18143619751945)) (node (lf 499771) (lf 1053936877918928940) (lf 499771) (lf 499771)) (node (lf 122060556427418) (lf 1026937271326900308) (lf 122060556427418) (lf 122060556427418)) (node (lf 3473729) (lf 6125039689778361270292) (lf 3473729) (lf 3473729))) (node (node (lf 1318945) (lf 8412580072309605793816) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 119854821228598) (lf 125908377182403) (lf 125908377182403)) (node (lf 1612349146651181126) (lf 792721503602212896) (lf 1612349146651181126) (lf 1612349146651181126)) (node (lf 3162479) (lf 96767089967126) (lf 3162479) (lf 3162479)))) (node (node (node (lf 319495) (lf 900814492802809900) (lf 828753601907441700) (lf 319495)) (node (lf 129204361715875) (lf 102262634922024) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388872717) (lf 8265042170506912530496) (lf 44535388872717) (lf 44535388872717)) (node (lf 13651140117477859147826) (lf 7231871349203642138632) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 10805715085) (lf 1080969472745799744) (lf 1044931881982099498) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 1008900880973873196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353743) (lf 981894676775387208) (lf 132506252353743) (lf 132506252353743)) (node (lf 3391773) (lf 6494001588452941152268) (lf 3391773) (lf 3391773))) (node (node (lf 828750302635278484) (lf 131950456012912) (lf 122058944790596) (lf 828750302635278484)) (node (lf 12953575583) (lf 1053936878858616876) (lf 12953575583) (lf 12953575583)) (node (lf 52232909938719) (lf 8053899350) (lf 52232909938719) (lf 52232909938719)) (node (lf 3244363) (lf 96766955749396) (lf 3244363) (lf 3244363))) (node (node (lf 123708011454609) (lf 8412634115505134338072) (lf 123708011454609) (lf 123708011454609)) (node (lf 43435608825923) (lf 8043645209526441345082) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407546245323) (lf 127554489901094) (lf 131407546245323) (lf 131407546245323)) (node (lf 3539315) (lf 122055857782806) (lf 3539315) (lf 3539315)))) (node (node (node (lf 900799099506311300) (lf 119855827861558) (lf 108862657576996) (lf 900799099506311300)) (node (lf 26941055082509) (lf 109959216431144) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 8634031095177303195712) (lf 114912724033677) (lf 114912724033677)) (node (lf 1827007) (lf 7674755336560062316552) (lf 1827007) (lf 1827007))) (node (node (lf 10403111059) (lf 954875280248963148) (lf 127555698294832) (lf 10403111059)) (node (lf 3959873587) (lf 7379562415175108132908) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609772716176) (lf 8043735291414593568844) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3162411) (lf 882806691430170636) (lf 3162411) (lf 3162411))) (node (node (lf 2214813709) (lf 83570937102360) (lf 15570960464) (lf 2214813709)) (node (lf 869299194036617376) (lf 954868679756480566) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 193520556703776) (lf 1053965465221382240) (lf 193520556703776) (lf 193520556703776)) (node (lf 3473751) (lf 122055723565076) (lf 3473751) (lf 3473751))) (node (node (lf 11476983971) (lf 8412724187497681911832) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 7822338323837052616762) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676941) (lf 15570763893) (lf 15906676941) (lf 15906676941)) (node (lf 3506557) (lf 6272640667264605274138) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335435) (lf 83571944243224) (lf 6494001599448057430048) (lf 1335435)) (node (lf 30239724199971) (lf 981879282806915112) (lf 30239724199971) (lf 30239724199971)) (node (lf 1663051) (lf 102261427191866) (lf 1663051) (lf 1663051)) (node (lf 1080995317913600174) (lf 76974940848136) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 81605370723245044590002182) (lf 981886982677020730) (lf 882806693175001126) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 128649974693928) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 8634103152771341254720) (lf 7449731143) (lf 7449731143)) (node (lf 3178765) (lf 6051207673089068548108) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279848181766) (lf 9060679766) (lf 13154844740) (lf 84023517546408279848181766)) (node (lf 34638576050203) (lf 8043699245025388494892) (lf 34638576050203) (lf 34638576050203)) (node (lf 1540282755446358038) (lf 1053958868151484500) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 3440955) (lf 5682272796012252938260) (lf 3440955) (lf 3440955))) (node (node (lf 6375596055) (lf 7379535382582227583000) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 981901273039798326) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603345245796859940) (lf 127552745070604) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3539301) (lf 7305649325995941199894) (lf 3539301) (lf 3539301)))) (node (node (node (lf 10000343173) (lf 9060532264) (lf 1044939577892519968) (lf 10000343173)) (node (lf 58827026571307) (lf 8053506088) (lf 58827026571307) (lf 58827026571307)) (node (lf 129206509461699) (lf 8855464078357723643962) (lf 129206509461699) (lf 129206509461699)) (node (lf 1085498367919587504) (lf 6125039683181291503624) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1187857) (lf 954868683447631936) (lf 111061815083046) (lf 1187857)) (node (lf 16040452263) (lf 128649974825000) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418185) (lf 8412670170690432434248) (lf 62127843418185) (lf 62127843418185)) (node (lf 3293463) (lf 7453178237092054122508) (lf 3293463) (lf 3293463))) (node (node (lf 1261025489527685128) (lf 125353386246244) (lf 108864402407486) (lf 1261025489527685128)) (node (lf 1564735) (lf 8634058105779951190060) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 1053958869091172436) (lf 15101305051) (lf 15101305051)) (node (lf 3178821) (lf 7231844334202947633172) (lf 3178821) (lf 3178821))) (node (node (lf 4362346521) (lf 7527172385566955733016) (lf 4362346521) (lf 4362346521)) (node (lf 125908377215173) (lf 125351171489846) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789388489) (lf 10738425888) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342703) (lf 127555698081814) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1368199) (lf 1026915282100977708) (lf 7305676355290286866468) (lf 1368199)) (node (lf 8633859947400709554314) (lf 981890277923356712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920055308) (lf 900825486644019264) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 25233924212) (lf 1044926382142177288) (lf 25233924212) (lf 25233924212))) (node (node (lf 11879456905) (lf 109960223178824) (lf 127555698245674) (lf 11879456905)) (node (lf 132503030849709) (lf 7084387488397454164012) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353741) (lf 8412724213885960978504) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178785) (lf 8191102043237306908684) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 837753097467265048) (lf 111063962566726) (lf 1269787)) (node (lf 1581121) (lf 918836583665713206) (lf 1581121) (lf 1581121)) (node (lf 123710025195679) (lf 8634085152666482901082) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457357) (lf 7453367392674450538516) (lf 3457357) (lf 3457357))) (node (node (lf 1008911880453079184) (lf 918817894920978456) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630687899719) (lf 8633941019886220738618) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857723322570) (lf 101166881923120) (lf 130857723322570) (lf 130857723322570)) (node (lf 3424633) (lf 6272613645666841002010) (lf 3424633) (lf 3424633)))) (node (node (node (lf 221195) (lf 9060532278) (lf 1044949473765752868) (lf 221195)) (node (lf 11068316684945203691532) (lf 1008918473160097832) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130305886822541) (lf 1008911876090413120) (lf 130305886822541) (lf 130305886822541)) (node (lf 3187075) (lf 122054918258696) (lf 3187075) (lf 3187075))) (node (node (lf 5704458261) (lf 1080976069815566412) (lf 1044942877501194288) (lf 5704458261)) (node (lf 1507492) (lf 8043645201829859950636) (lf 1507492) (lf 1507492)) (node (lf 6107586579) (lf 954875279242330188) (lf 6107586579) (lf 6107586579)) (node (lf 3375405) (lf 127555697999884) (lf 3375405) (lf 3375405))) (node (node (lf 2214764557) (lf 7379472332187444281368) (lf 2214764557) (lf 2214764557)) (node (lf 106115221553312) (lf 105561169854518) (lf 106115221553312) (lf 106115221553312)) (node (lf 123709890896033) (lf 1053967664244637796) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440987) (lf 6051225692985136201750) (lf 3440987) (lf 3440987))) (node (node (lf 55528088969251) (lf 1008889887468552216) (lf 55528088969251) (lf 55528088969251)) (node (lf 1477224663142154248) (lf 8412634134196832010298) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1957999) (lf 13154345028) (lf 1957999) (lf 1957999)) (node (lf 9060139019) (lf 828759098794573850) (lf 9060139019) (lf 9060139019)))))))
set_option maxRecDepth 524288 in
private def p36751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c03b416f810e05ba0b6c08702d905ce043817287db01841f643ef80c20fba1f4c38f07d146ce02091b283ef03848de414380be07da092c1a500ba050c09247058f8e1c128cdc0cb23354a3e23d91a8a51b19c42fb82189e873d0c0bb81751d293d0e767817b1e8547162be91c48e5316941e646d180fe1b422aac55502420d3635f872b069915562aa872906990fc603083f08da305943688248a51717bc14b46fb8c2219ea368c6fb0da11cae3c2872a8eb71cbc3ad51d78082475a944c0eb0262046a943c02507a14a1604381af25051ab602d804100ed027e356809ea38301048e0528381ce4a0625380bca4ff146c68046858d0a024a3a3c7470d251f2e3e5873d0e760db2367c6cf0e9148ae151922a8eab1d243f58754a4fb022415780bc8893022c224527b85ce02f293cc0e303b5492e04f924b02391136045844ca4af066403f9256800f0c2c003525781de0c2c92b52778056024a93ac6970df11aae355809ea45f48bc04f46ab8d561a5c03746b18d62027a3b1c56d0ec51a9e353809e8e531ca404f47cf8fe21f3c32b524f8c760bca91ac053046200bc035470d8d2e1c32376c135019208cc14f800780a6493c3c286ed0446001c0019234a49f014c34d86bf249d1ca635687bb0e511b7e04f86df039149ce13382eaa473002c04f92390d011bf63c286fc8e871f643a152718c6246ba342c685013d1aa6354809e8ec7027c26587630d4d49be15a863ca4db498c1b6526b8d2e1a8a934c4fd0a9e14a2911c05f244509160408244a4cf08dc37987e2a4cb0ce4164836c8e3b1fc438e46fb8f761bea146c0d9051a0baa343c08501b20a3434352638fbe1cd233fc67f0ec949860fd8302844f0ac411346618cc2497e33687dd0fe21fba379c7c70de5497618a899880e7029405880728cc7196427d86628d1b1a343b752238562488a3bec7f10ef9487616983648e371c6c3fd921c8fbf1f843ef46af8d5e027a3b4c7f10ed1496e1b286918d221c6a92cc37f2493035c9245227814a02ac91346f78fd21bda375c7d90dd51a5e3ec8696a337015c119919aa4af015404f924b024148c63fd871aa39f00fc8e7519b805a01aa350c7eb0d411c2638482d68e9f195c336919b0f991b9e32b92310f291a1e02380948d0b1a9c3f4869e8cff027c34386b0800b1b9c376867f0d0a1a4c3a78004a4ab1aac04f4005800a01ba3a5c7d90e95494e37687850e9d4946562824314a9493e0358001023546f602091bc85b30b6404f4073807e01ca926d24b013d1af635e809e8d771f6435d524b8d761f6435546bd8d5a1af408d42d98d5e0b64387c6850e1d001600283e4a493021491346b78fd21ada923c055005e032409a806b2453027c9148692a48b0af4921c05f044d49063dd86d0a46748cc373523f8fd21b9a91ec05b00e51b3e3f586ce8e8f1fa43a3523b813e1b3c91cc7eb0d5148be91786ae8dbf48a436f4171810e05c291bc0a505d504960798124a46b046c03586b724671fa434946b58fd61ad2918c7fb0f99472604591c8a45f088c916c6850dd91eb63f887aca45707ac1114709813e1c24914c7e90d4d489e0228094a44b017c15e922383e6089a03cc05b00f11f16313868b8d161f12206c043081948861dc87198a921432347c68f0e31198e282876f0cc61a3634687e4a43f07042b8521d8e620d9a90dc16303091a263ef86890e6a0d9290cc0e503bd485e1ef851ca42b1e3c346873906cd1a463488730a42715c432e84f90f1a1dac282521183ea011c10c520f86ce0c3c906c7310e231fec388520b8982482610e90c2a40f0c54902c10b0601480e2a18670a403046418747d18fa2195a8ffc6d90ed71f843b5477b8ef61fec36a51fd81ca0dfa365c68d0d9547ee0348e2ea3f31e0c3c88722a3ef1d9c8fac7fb0ef547ce07182eaa3e314a432b877f0fc21f428f7c7670ee71fec3b951ed85d20b8405e51eb8232147a8f4c2b904b9479e2f685430876120227bc65f0ade1f7c3f0878c89db13b405484f6a3cb16a4337850ca3c7197427c8502a3c3004401283caa3bf07d419851dd865a0cc48edc08903ea0ae412f51d986a60cb28ebc05b01be01ca8eac54703ba076c0d38378a3570e3c8d551d3811612ac1c7844c8e4f0a8416c834b0e121fa439351d1815202e40ed43eb80c20faa8e7c05b01ba052c03a474d8e9a1af63dd86bca39b196c2cf91cb8cda1e643f087f287d3018425583e8a39312b422651c78a8e121a8e2c4a7238706a42b451c181ba016c0a88072a37f151c24541e3814602c40ef41dd83c602940ee51bd80b6104403b51bb8bf619c28dcc4a709e946de17991b5816e077a8d9c05b01be01da8d8c05b081e01da8d7c0e306ea0bca3b1c7e90ec546b6082820d005146ae04584ab088946a62bf8670a34f15e433851a58352076c2bd8670a347022c1c691a2881b016c070840d00ed468e23084a30889468633683650fde1fc4399519f842e0844014519d8a4e19b43bd919b8ff61fb28ccc6590cc2166c8cbc7dd0f2f1fc43cb519584f6464e33687050f8e1fd28c8c5fb231f151c338518d8cce10a4295518b89a6139c05e518986760cf458442b7859e18a2116c66905ee0d04199832283ef07dc15b822ca30f199c2a784fd0a4d4616167827aa307087411b465f8cb2197a8c0c4bf098634328bfc3df07f9) (ReplayFast.packedGroup 6 0x16348cc53978b3e4e568cb865ea72716342ce5391a6f202f49c7c08706613a4622984511d214e3632c865f0672497a9c5c339059e46829c4c627270f1a2c3f153858ed61eba9c1c58b0b222f027bdd2951ea204cc7ed85cf1f613d467a885cf1ef54e062f385ed08893afe2148ebea6ff0acc1ae537d85660baa9bdc78f0fdd4de604482b901794dde2f685e0a6eb1a0434a524b80aa492a93ad27504894dce0f58244a6e306ac07b812ca49b12c41f7411f8322493408f536f835a0ca415c835ca6db0ca48de42f5847a0caa176c2f5014e0bb29b5c33b17a54da62c5859aa6cf13e428253658f421e529b1c58b0f2e166a9b0c31506014d7e2a28670a6bb1514286535b81ea05b29acd1ff03114d5e2f48670a6ab1e643d743d38be219121e4c3c9002a0f4a9a9c7d50d1618a29a8c0db01314d3e1c683caa69b1dbc3f7534b8ed21e5c2cc86510a054d2610a8302a68f16fc2d45345862a0c129a1c33b0f214d062728588a67f1f543d885d4a67b094c198533b8a8610ec29a53398db61fba99bc76f266b1f9432f53338ed61412998c7dd0cbd4cbe97f878ca65b1eac3eb532b8a7e19c2994c547248d49ee16f927aa64f06dc2c153258c3202f2991d26306cd4c862f58670a63f1f9c32f531d85ca0df298dd2310da94c6612985e0a62f1d7c3c0531585ca1902989c2bb262307d412f530f8cbe4c363ef87aea6174bfc36c530980fe01f4983c33b260b07140c35303a3d24c063bf92ff8fbe197a97ec4a709d602f297dc58d0ba94be627d852aa5ef020c24d86a6a5eb021406b80bca5e7150c29d52f18b724bbe3d386b2a5db012404b51bf889211341c691bea56f039495b47498d421d22778c0cd0182032c778474787ca1d1c03752818352039494052eb818a115401b8684a5d300c41fb83e50e8e01b2821d1031e2b0fdc87e4ecf9d9e115c8214f0b9e2a16d478552e785660dbc927403d807a025a972c2b50c6612a430f52e3810e15842ae80bd25c3005c0b752df835603dc0b652dd8bf6122296dc52f0af215a28d8c0df008646c208dc19d0616046a96cc5a507a24b5e2a0850ea5ab03d4969c1a302d94b46063803708ae024a967c5eb0bc94b3629a8170a45f0bbc05d84f0863f01fc02b82a9033248ba124c2a303d60c7c18582488fe318cc17942498fe20922919c1e7246a48cc111524f81ce493a965c4b107e14b2624986a6a58f17b42f252c581be4a62961c5e9258318442f15299807e4a6295fc2b50c620bba95ec4790ce14aee31c8670a573038c27784f10c7246a295bc57d03bd4ad62a48670a56717cc33852b186a202f2941c2b3036a4a0a957c38307c54ab630980bca55703cc09652a98c421712953c4a507d51fb695280d70fd94a9631a8670a547036c950c479012d4a7e91887d6a53b009c1e6529b8e4a195a94cc14f24794a5e1c583f0a52b3dc40998fd2a527010491e47f18fe21be2947c4a507e14a2639d866ca4ef1394322525789b61912929c38b08060f3a923c5ed0ce148ae2d283cea36f1de43e651ad87160f328c2c0e503b51fee336873b06cd1fe62a381de8fef03740a5803f24791fd63f7878f0add1fce07284ee8fe31bac91547ed89ea4a3c27847eba4a60f922aac1a10aa91a1603e8684800b016400247e98322491a3f0c10923591f6615492568fa3038c8db47c783224a22376c1910dd91efe03e927680df014c037406b80a601aa036c05300d9175633285d48ba719942e945d18cca1742293c6670a4d167632d859c8447015c111409380fa024a123c081048d059603f816487cb01641f2442d810610b21f1c05907c5089602b822482430154090411d80aa047208fc055023d046e02a811a8857020c215442f810610ba3dec4c108b1142632e85088a0f197428345058cba1412124c081049110c60418430864719a4191452b8cce14aa294c6670a510c9e3348326864b19a419245038cba140a3ddc3392309167e32d859e8b33196c2cc459b8cb6166a3dbc7e10fa11e963f087a48eeb1f843ba47158fc21c52378c7e10de11b1e3f086c68f331f843cc47918fe21fb23aec7f10eb91c063f887008daf1fc436b400b8fb2002a353c7e90d4d19f63f4867c8e7b1fa43db473b8e7a1cea392c73d0e491c1e39e87068deb1cf437a46dd8e7a1b72366c73d0d991e3e3c8878e8f071e443c147798f221de23b7c7910edd1d863c887608db71e4436d47b18f8e1ec23d3c7c70f4d1d7e3e3875e8ea71f1c3a9479b8f8e1e6a341c7fb0d0503c63fd80f08f571fec3d547a18ff61e82397c72f0f7d1e1e39787868ecb1cbc3b247858f0a1ef2370c7bb0dc11a063f586808e831fac3a046e58fd61b92336c7f90cd91fbe3fb866c8fdb1fbc33647d78fda19b23eac7f50cd91f4e3f9866c8caf1f5c32b47cd8faa195a359c7d30cad1a0e3e6865681e31acc078400b8d06002a340c681001519f633e800aa5230ae4308835304c948ae02b922aa4d3035401e923c844f017c11351e98cce49a28dec08923d111160458444813b021404e4099810a0262223c08b088d112e045844a8453017c114422b80be08aa132c08904c90976044825c84bf022412f426181120982131c08904c504ae02e812a825b0174096407580b601d203dc05b00f5025e0428096812b021404a409b810a026a094c05d0251049e02e812680ef)) (q (ReplayFast.packedGroup 6 0x8443580ad003e490c415800f043a229a007c851011602140078089003e423476c90a104da09c484990570c6e18ec10c85a5090a428c84f8451113523d62e7909c911f07541bd484d81fe4d9a010c021111e228c4078867109a151c47a8f2b125123d6433833505ee058c9948fe112a921360428087120602447fb88f512510086451880f111e0bdc010884d1d0e24a44338903010a021c04888f582c63ada426c549109a491c4aa484d90ce090c7438929066a058c6d740219146219c19a888f05ee19a4487865d0042213447a8955129a24de2c8874e91eb022c04492c6909b022c04384fb25e624a2010c8a3101e02bc05088f5126e13cc01085bf109900864518867126e02bc05084f31e862554481890f0042090c19a866920da024413f4021914600847a189548043228c481890f10ce203c0428021001e022412189590be218e44a183d10746434413b8ee492b307ec2d5884c926f203c451886711ea24dc045808921b6256442692cf0b7e3a2c4aa506d8cba464a426c84d1206243c4338021001e007c4a183d104320e8c100906ca1b7240c487808b0042003c04484c121b62554967894307a20e8c88e50db8486436a47ac903121e24dc05780a10042003c96088f49f8b08042cf4eab8b16196c3a74ea79f8a3aac2288ea69f8b114c22a8fc4a7db18bc27a53e789821fd29edc2ef06fd4ef69bd8570a58313bc1e584bd073a4472447c8a3111d47be0ea837ea30f13642c44f858bfe19ea7a1c5e925813cee1d185988f9b1f3479cc76f0a053cb63b787cc9d9f17c43384e8f8852461a746c3a30a053a2e12190de9c7319a43f748279e763cb40bb8e8c901f209c451880e9243021404485f927b5228e334889f866e3f5a407c82726623ce4428880f2786209c43580ad010a022400f80870f2e490c415865f0fc61bcc345889f03f6228c14b82c306de0dd411b8e8f1f0a0c2c490817502f63a72452c08501120b949f348a38bde17e44568f3d1149227e045808501120a4c14c82c306de0dd417285ef1d163e1445788ad1e86173c313480fa786209c4358f3910a202b404580850112007c0438e391d0e227c3339243101e228c2a286710bf617bc2fc85f5113622b445282fd115e10a42c682930cbe3f5c161836f06ea1f743f187970d16166431483931d9e115c0bc8eb8901f0214044865f0fca1e3c18a82fd101e0a4c14c81c105ca17ec2bb88af0982226a7fec66f052d3ce64138f39105619640458089067a197c3ee87910cca22b496788a504024f1a7fbc53f1e553fc619e8fd6884b18343c286ae8843108421292389d733a6c759830b1d713e1604280871f0a3a3a7f7c11901fe3c9a7f6c53f03b53f861218dae9e734ef44134f2b8116021c2ae85389d1702247958e8b02ee05ec79c4e8b9e5602140448e8b02ea3b127ebc6590cc13dfe21485269e43153c7eb4e878116021c2a0853a92433c7c74381771e41209e9e180ab014222dc490816312523dfc29f8541126e243c71c8315104e076c07f81c11e893dfe45b93c31242058c494808b010e14ea758c11901fe147c8f785049c7300740078315021d38de7198e3581f60c0a719c4fb0a0938ae2c6824308521752490c08b001e022400f80871c6a099c4908e2b05fa0864967895504863ff41b88f2a9c57248471a80ad003e490c18a884d014202140078089010e209c91e8e2b1d623fc47bf8fef1c6609b41b78371026a3f82715c08b0112021c1008943259e25541218e3704623fda490ce35111e02b4050808b001e022400f80871242490c4268fed0402250c18a92cf247a255471582431fed248618a89209c6b0cdc44782f710ce38e418a8e349fdb3fb41858f7e9c6b219c44780ad014202140078089003e021c413892105260dd491e9243109a38ac7ee8e35026a3e02715c30b1c5608c47bf4921815a007c921888f010a021c17e892106ea3e169f6830b1e3e3df40bf8e9a92432134050800f247a209c043892102323e0471582331f0938e60508085001e022404383250e3e1e6418a88271c720a5c14985f90bde07ec4a18f3d12a938e61b783751f0e48f47f281351c714fbe015806aa7db02140438fdd1e5205fc75953eb8faa1a2c3124daf8cd2022404383271b5e4a7a9f4c5ef0ce14f9e2fa8296a7cb090c19385d327c71ec439047c58f8a1f529f0c7d527bf1e6c2cc4fdf84024da2795c0850112021c75a8fdf02fe3caa9eec7b10ba54f6e10a8298a7134e2432f53bd8cb219a419a8660a65b4cb42e952c1811602249604f3d8b1a166a797c66927793a3e04280871d1e3cba764cf5d02f63c02747ce8f1e7a05ec76453d98e3a1c4a797cf2f1fc94f5e32f868f0fcd4f568d9837ea7a74cdc28253d189ea121a9e7d007207a05dc78053cd805601b493587bea6674ccc3e953cba69a140a9e4c6110c814f1e32c865f0fba4f163cb87910c96166a9e1c01d015604b2797cf2f02fe3ae2747c17502ee3a3a9e0c17b1da14efe5478a79073e29aa9dec2430fae48c419153bba30e153c3be878b0ae14ee607384f2a76f015c0f3867ca76b038c1ba82eaa767020c24c86a6a7630aa40d09254a75f06b4194816ca75b038c9d5c1a701794ea62a3846b0ce14e9e07181a901794e9688f83fb22594e8e25983eea74317a42ef539f855e0a0c9cec1f504b94e6e06e9292a733) (q (ReplayFast.packedGroup 6 0x1c24a0dc92d07be244aa0cc65f0fba1da428454178162028c0a681daa1bf1c240f7860900c2016c73991231eef0bf47bb90768c13018402f90ba83df01847b58f7922b60fdc1f981ef0c123dce1fc8f729eef08c441d41ef87e6456c1fc8f771ee6017402d857d1e4e3d140aa813521bd07b60f781ed0d05505632f93ff8d061f6a8adc05b1c4d388e0db81548e13016c2b587091c4e15ac711870922b61c24907c05b1cd1456e02d82fd1c9d388e3848e2327f1397e9078e5e9edb005c006810e9c4702d405183f30e123db427a863b11fe017c02d8e5d1cca08bc7114f75838a23627b6c8ff00b639ea7b4c0b3014618dc2e585f905dd3d9e05a80a3254a13d2384c8ff09ee1c227a3c58b0b311c2638493ff11fe0fcc05a80a300be3d1c27a90c305fa41f4118884a9ea701747ea80b1014604bc09a81db20a13d1e7a3870927fe23fc7a94f55a2a642348ad4f5380be0bf44258f4f9e9e08c411a90c30c7642627a7d05b20fa08cc31d90689e8f3d1c7a4c06122d53d1e1fb915907e602d405188ff1e8e45da792d2870ce11c2647f83f3016a028c3848f2507ee3dd47b28f4789de4a1c8db4f258e1201847b6470991fe0fcc05a80a300c21c247b484f500be01847a48f690c763d541198e228e1323fc1f983f71ee6182605a80a309de13d431d908d00be50547a38f671ea6032c1198609282e3d7a304c05f1e8e16d4155849f00ba3c9405a80a309de113c27a8621016602c402880170032020c1c486090b9a173c7a7825f04ce1c24947819702de3cc2a0bc4632549505623992a4a7ff23fc1f980b501460184891912d07ee13bc94391b7223d48ae7de8135206d3fa689083f722493af600d800d2455389683290da9c4713dc425493b92763fa40bd8ecc927705fc0ba8ebc91ff02d40588e2327fe15a41f984c3097a3894030916b07f6452ca0a854311fe24ec33848ff816a02c42b4854311fd5056030805f2176006c00683cd0b4a41dc11888328cab195428e48ff8ce217dc2f888fea82701847b55411826a3c9a4a7c06100ba3e440998f40927717cc4a789571276503e2c68ddb9bb6197aa06c5431c61502e21d85de823f0c2c154811ea813016c0308e72a8070dc40f053f980b63a029bac67125c3006c00685f30be20f32215c389085538c605892e09c4b0fe4711ce1927fd109602f805b1cba014474193f90556109270cc05f00b6397402e8e2f0ce619dc9fc94031cd9385e2a086709c2b385c7128e1502ee388a70bce171c3205ec7184e1782fe05d470b47478be617a42234009a6ea01b2001c00900061d1a4a7c5f30bda253aa03c5f10b511d061d487410d295016172837ea7874f0c41a4113822a044c91c5403861621faa00c5f90ce14fd6118823327ea0dd483453ff80c2016c73f83f922d14ba61c192e8a7fb2304169891aa7f708bc1188e64a7f3018402d8e830b6a39ca9fbc70d05ad45e6030805d1faa459418585b5228619e48bc53f580ba016c9f9cfa11c9e04d480d53f180be017402d8e5d27db3eac09a9024a787242410e8872a69f21e4496821d107547c640391f110154c8e2a49246a5e7016c73f52c18466443a947c0b5014613bc9019287816a028c27a85f309dd490e05180b509ea13bc31d91d52549483e1178e66a07f0c2c81f51f1843a207a8dbc4730ce11fc605980a30fe11e163c28e46a2570a0c17550ed86a60df286fc81f10260f7c40b4829900e20dc08c8828a1b7017c02d8e55212608d482b5065846608c483250d18466201a867c21505fd42861188e7ca13f46dc90b509d8ee61e22846c0b501464fb2002c005044941b60cb8199241d3fde90683668eaf0aac11247438e861d5a3c2d0310466409a3acc38d08890a9e01a82a703d209c400586f9048d182621686090f0a1d62357c055033e1aba7f0c37106553cae026841b07993b96991865e9db303942c147238e461e0c2944e8b8f621e026edc7dd0f2e16626d8c66705ee058c8f84daf8a521dee3bd81869b4b1064947841c92b300fc03c494d874225262c68598928f0e7c2cc490f88761222457c7610f39222e2d585a9009e4d3a43ec1070605212630085910ba121161d883c100512106008928690570ce410082c905011b46024809c803f003c452801f1242170a00fc0ad003e490c00788a5101e1b44445884910a22522368c00f114a203c045808910561b4442080af015a211430f8601227120ae00788a5101e02bc056808b011220ac86f912b10fa187c4a385cf227121f604580890da120ae056801f2486003c452880f015e2144415887d0c3d20ae056801f24862144415913890fb20ac045808501124b3c2f7887d052e0a6416181fb0c4e4da4435c7990f8520ae04580890bfe1804415888690a30874853482b8bde178a368c5ef0bc909ce0fd82fe80430e4c288400f804222dc007880f10d64f0c487833f0cbe196404480870fba1f6c38882730f22199c32786651bb636946d8830d054607ac0cb80ef0da109ce4578851015a0284042808910560bbc1668eed04e6433a487c021001e22bc407886b10a24f0c05680a1003e243a4a1c3bf0831243e41582cd24860bbc453cfb521260c2c876400f901e008445b865910a2003c32f87dd114e1e44042808921be09cc77f48a78cca3d0c45645738a9a15ca44dd0df1dfe09b487b400f901e) (ReplayFast.packedGroup 6 0x2040f586809c93006c0068545284d38c631b91ae91f302d4051847b26a213c2401d3870c491fa605a80a30c6a5072384c27701251bae3f1865e8d5f15643c386c08cff169418144c98cfe1322178c6311ced045e121822c807700ec178811707e6018402d8f5b1cd2448ca12868d87ee447a01dc11700c2017c01d853f0a8e151434686af278624241ef90ba8d5f045c01d853f0a8e15141f9801b001a0f2c357868d05fa017c02d84f90a0a1dbc3f2865f1202212c1ce8e6f216608c4839468d920a244448f88f909f6197c1ce868d0a0500ee178811707e602d405184ef08e600ec357c06100b6389c7b583f71ec500ee08b83f305e202d405184ef251e38c423c854908e612e401d805d00b6505c7b683150d5e1bac28d8e2f07ee3f1a375c913123e230499781c50aed1abe030904b1e1e05dc80742f1822e00ec2a680610d321c24357941705e250243049165209615b47bb42f18a9a1abca0b805f00ba0bc41fc90c31faa0bf428d907d046220da357c017001a161c2a2814d021d045e01d854d00be017402d81170dd61a6438487e9281212747328e7b1c5e3974069829f0a36200c17e86af1c9e48b40f3822f04460c2c73685810162028c178814d28051fa634c8e4900c218242a6805d22ca440c7e6849304660a7c17e90770b02505c825856d100a1fa2724c54d00be01741fc90c31faa442c00085811ea51bae08b803b07e602d4051805d00a239248288f671ee60fdc8718f691e4e3edc7e38fd9019608cca1a82fd254a46a47d084f11f2a00bc2278477032a1bac7564f6980763dcc1f981171c920fdc871851b07e650dc7b48f14a1c7017ca1b90b29ee7018402f90bb00c201747e681171c920fcc0308f73286e410a7b9c03b033e045c7248f6707e602d405980a300c2014400c829f1ee604d482591a9286a45ac8a592a50fda508427892dd1e1e457c2f6849904be4bac86fc26d21cd3dce14f8e490466032c01d819f022e41447b3854d000e0fcc0308f6b227e160c338814d06e220447b9863522d53dce05a80a309e217eca1788229ecf0fcc7b38f7280031274028819f0a36200c0658233053e1a9c9258693000201aa7b9c05f00ba3d2488890c91ee63f62828ce4900c2045c01d805f00ba448c7de90a521ea3dce28d8f69846620da724c11700760fcc05a80b30146018402e805b001a00647328e731c5e146c9fc92a509e219c42fd85ed08f6216c12f8e1f251a392208bc05b022e389c08b870907e6504c1fb94371ec51c26030915b1ee63daa08bc03b00b6045c734869907e602d40518061226618ec27a91230d320fcc02e805b07ee3ef488f851b286a46a40ad922b102d1a66030920f22460fe48964117822e00ea0f7c1c927f1047e1fb9158822f15341f980610ce2045c2c19287023e39dc31b916b03920bc208fc3f3250e0dbc0f7811f05e3017402d8e451cf638bc2b6851b1225047e24e805f00ba01441fc905121863f548a180c9026a146c401811e83df0fcc0308f6922d507261fc9176822f19c405a80b30162028c0a6837503c2160495c92bb0bf60bc201dc3f3016607bc86f803b03920fe41fb8699022e1c248a9912d0b124dd48d7470987e60fe41fb8699286e1b8605a80b30146456431d943309e11a66a1491570af2454a08bc03b039207bc86f811707ee0fcc05a80b30146017c02e8051003219c4a1a91571f8e45648598f150afa4a94a1080cb053e4114278914f0322113c2fd85ed08f6125c12f8f072846438a08bc3f707f20fcc02f805d00a2006c00691772186454c8968fd52216162433882fd019608cc0a685a120fa0f34017844f0bf611fc78b8277022e1baa0e4c1ef21be00ec0e4860900c245ac1f980b300ba014400d800d22463f348b283fb019a452ca1482fd0b1241dc0a6802f0ce24b842d091af079a440c22793a90bf611fc14f915f1e1e123ca1541c980c245ac01d805d00c23f3486f81ef22d215f482581350192017c85d91230e12072491a942c839301740308fcd0afa412c0c881350192017c85d80b5016602c4051805100361a4c34c86e103920d7c9279103053e0d8489f86790aba4b8c8b6900f25ee05dc8af8f0f08ce1112a1bc671286b02d4051847525c213c2a19d1bb05dd508e0159422a86311d4338542f859e20228b4c06122d150b617e90768d470674003403ba1be07bc030805b00761a8c739542b84ee045c34246a3a41e016c1f980b300be0174028801b001a38bc72e8e7b1d020fd4737942905fa393c0f38589029a19c497085a1235e0f34732844f08fe17ec069829f045e387c01a82770d46045e404811710b550a600d800d0a16509e2a383ca8077016c73490df25e600eca13470b8dca1c2aa13c0a307e602d4278857900b64a947405351801a4d44729c5f50ce100ee86f81ef25e6509c01d46eb853e079c13b86a38d0a024c1ee86a30dd6089201dc2fd09be113c2be857907e602cc051806100ba016c02880191ce638bc7228e4f1cde064401d8e810ce250842fd85ed08f639e4177825f1c3e125c7328e53018639243424e5380be016c14f829d1ca5509e23a90df234e4bca724c26d04ee3922a12c01b001a11cc28583caa84709b43424e778166028c1794e1d9cee115470e5421816a028c31a846509e1507e00d800d079e17dc1e5541d89e217dc2e550dfa1be)))) (q (q (ReplayFast.packedGroup 6 0x1832178c007019e197c3f2878f07e602d405183dd09ea00ec09983f901f602c41ca842525ae15a4178851b1e3205fc2ba442580be017402d8ebd1e9e201c0aa81b70aed0f7600380cf07f20fdc8a9805f218607bc01d80fb07e602d405882f10a3645d432f85690fca4b5c3c78ebd20fa08c42b7883a85e300ec0678133000e0fe407d805d00b6244c40b865f02aa1f940db878f0aed033e01d800701f6017402d860908ce055406783dd103d033e304805b007603ec02e846702aa1ff4722805f1cba054c00383f305e20c2c7368425019e3a02212c05b007603ec02e81551c8a001c1f98e7b07ea1bdc737881b1c921622067c19100be016c72e80eb016a028c9738e65053e033c925851b25e61a6c27a908d0c42109234dc0b30162028c02d817525c638ea178c7fd0322016c02f8e5d01d60fcc05980a300a21f1c35c82f10d7a034406180cf1cf6387c73283951cde0e0c01c8f531d02398431d828505dd0bc602f805b1cba0a7c15482ab1cca39b4741836f0fe20bc40f7469981661a36718867088cf016c2338e7b000e1a341f983f51cde392470c85808d1b054c0038467007603ac304805b1cf612440f1805f00b63974028837506e23994736829f01a60c2c0ce87ff0d79119e3048153000e00ec2338699062a1a3234cc007014600ec304846707e602d427782451e4915661b685770f1e1ce2233c0eb0162028c02d8017001a15ac2be8e7f033e127428d82910d821e1c2ac852302de38ec0bd85251c3e39e423380968c13016c003803b07e604bc0988e450c1239bc1fa8e7b1d021a343f491a88d1b02c405181da8c13016c01d81311c8a04bc05880a303b60fcc01d80fb1c9219c4287941e82a700ec02d815308fe04cc734447f80ba3ef223dd1b709dd0f6635d811c82a7016c0a98e68872b50d405a80a308ee13bc104ce490ce1054e89981530192032c060800707f20fcc10490f31dda1fb4816420982a6030400383f707e602d405186990c7613c477e8477223d054e34c800707ee447c01d802d02a601ac1f9801b001a50d489982091c4a16948db83cc841350d405a80a30c7646dc2784153a2661a64104815300ba3ef402d8007007603ec1f9805d02b2490c2be9131043f146c40b41538d261adc34a803b005a001c07d83f300be017402d805102a61ff41ca90371f7a429435087c7032203ac89484970712087a1cac05b007603ec02e81530ffa1a4c35b8695000e0fe4016805f00a240d47dd90a30f8e0644075811d07b20f6c10fc21f0d010a460cf851b0239087e10f86a684131a34003c0612246001ca04803b00c211ec88183f3072a00eca04802d00c2006c00680cb08fe04cc07582091e921824119829f23361a5434d86b50dca1c3c3fc907703ce0a441e7859704150a4614880a3001a0f0c04a826725520b5a104c061041245aa350c01b001a11848d192d70795082623f80eb0266032c01683f300c21824119919b0d261a5435b86a10d6a1b943fc90771e1e079c00d800d0d7e09dc22782090b2e0f3235fc0610032024c0bd870904ce09b435f8ff326da417a3fccebd0a02040a3f6c0b50146003495087ec8d7f018402e8f9f20e203ac08d439580c245ac0039409007601841ca86be8e570b3c19c836c872b11ec03080fb07e602d405980a30032410c1ca857f0a2a1cac47c863509e217dc2fd85ed04be1fe442f88590742452a3fcc06121be3c3a395d1a9072b11ec1f99287072a0dc403080b1014646a40ed812f2086032c030805f00ba3f3485d913f0d4708cc14f86a2872b0fcc05a80a323520e54277447b88f602cc7188f488e5345341fd916688f7018407d847b22d60dd40599271249e0fcc05a80610036003430486bf07960f3496b85a5088a41dc2ef8231108620cc41c842922bd1afe8a583fb22c911ee1ba83958ce2091605880a30ff1001ea04803b00c211ec81988ff205e001c12282918146003404b4245872a0a44030867108f211f412243958146003404a43498ce218dc1774245a0820fec824400780c23b34060805d1f2203ac02f902301f6253c01680b30162028c00b893b02da0c641ca903b033a0aa4185811b000e1afc118872b20320d241af82eb04ce0a0c1229028872b005c058816d063202cc051806106de4ebc8149273048b017c030902303d60a8c060807d07e6014400d800d048a1be437e869700161a9491a87bf2032113c1ca904d0e52410247fc03b281211ec03080fb00be408c119894f00b601740aa88068def15ac47f447f80c201747e6447b88f6502401d8137019202c4051806100be017400b800d02fe05d423f90b91f963c348068191012a05b413383190dee1a1c142907521ca48d40f382a324e91bde00b80b102da0c6402e80611f96017c85c91011ece466c11980070d2644f437b93af26e6439223fc03b28120fec23f817f00c23c3c051800d012e02542fd80b1002e480c0b74f6780c2005c14f82a9054643e49d790d288ff05d403080a3001a24ec804809708fa11fc3384f63a3360a7c9144f118ef24cd223dc03b07e602d405880a300c2005c23d84ef09ea3d8c788854302de24ea788c061254a05fc7884f63816a028c1f99287257a13ba23dc03b08f605fc0308f0e88f705d405880171ec605bc051800d012e11ec2338547234e14d27b1c061201d23fe2b688fe9ea7) (ReplayFast.packedGroup 6 0x4fe6164902c9d3b046474e47b586620cb415c825e8f6717cc95a4761817205ba36ec3930a2511763da87b30dba1d8419e845ca7cb150428692d7071a01341e653e181224c1222ec09108ba06241c980fb0a254f2e2a0804f0096144a593c4fd164d4c562fa93148d131a2432f53c19e7225229d8c4f9275f0e844a68f399e721e729d6c16f06614ea627d93a589f235229c3c3a320914a3e9478448a7030e8c979535189464d429bdc7990e694dd611e8330a6e70e8c9a5536b840246629a8c4df08914b8e2a392e2a69b0d4c195533f89f21a0a92bd2570f394ce60b48536a66b1e843ed530f8b164662937d26f0c894bde39d9264a5e719749e552eb89be1612973c7710d9a0502971c4df0b014b8608c87710d9a04ea96ec4df0c794b6e0df9264a5b3196c33052bd88ba22bc4a452b9a51e111a95bc5ff0c814aa6023809ca51f02ec054928ea5431e6437b528f85d6408a946d19304fd4a262d785ab0b7e0f2a943c047012d49d60e287faa4e70b0c14a527189461602936c22f06c9498e06d8096a4af1dbc284524b8bfe0cfc33d420984121422811c4a32045490e0b58536a47f128c223523587460e52919d34d0a1148b61c784ab088d010e2098043083548ae27d84f91a8948a6198832b035a05ba90dc665241f16348fcd1cb0b35466e052919aa3ef47fc9b349f7838a06fc4fb51b78a9e4ef28d7d32f0ae1466e0b780a9004a11328bcc7af0f3225228b4d2d50b05457e1a08ee4a2b7001c47948b9800e22e28abd1f9064d453e0708076a27b1ec497d513b89ba02f2880d26d0cbd43e60af92f8a1e719942c89414a1cb141c7b6c76f0f39194625782bb21c9191e32886470c921754745852a8ca31f5c7b691f50ca1439e0b192f8a1cb0994013844ca1c74c3c42450df835603dc0b750d3872616ba868c0e509e9428e1a98f52a11b05bc1965073a672062a838c58b27c1417e26181eea0a3039c179504d823247ea824c4fb25f247dc28150458e760d92820d34b0fb940ee931865ea06b4e947344789a3ea1e22817c0ff0cc540a62689023895e190239ec73d02b540669448368a01f4cbc2bb500d8b224a6a804c3df0b6d401e99b93669fe71edc3d785d49fdb0e848f14feb8b163cb27e5c4d90b013eee99b85029f3f0eec2d74f91838a3b927bbc4db0b7e0eec20b4f73834602f27b6c665267d3dae0e281ee9ed34d542cd4f6787424e5a7b1c1c1136d237600388dc9eab07140c24f53800a19ea7a4c1c519593c960d181de9e2b1f7c36c4f0d8cca0cdc17b84f9126d0a9e03e82a69d9b013c96c4ec9866a4f92760c05727613af60d792da9d6306bc97147ed81c61fb235fc4b90d7d3a0e19b921a8aeb068c2ba44678bde119a08fc11f22d5243e2a1890e9c930acc9d64e3189f23ac2712c5f324ad1a6e027869a9c3306a495b4a6981ae4a823dfc0c10f7d253e2f585de91ff011495140038b6a000a328c6510a5523e605380a904be009c22344b5896a210e15d80bc8fff13042b747fd86520df23fcd19304f91fc63e0862685630ac411547ed86ea077a0f9c1f304511fa62f585aa8f8f4e042f047878c521d5e9c3865e8e7b04ac955815c8e53036c04d4005895e0aec2ee861e8007000c0024709866e4daa37bc3a32725148627c85208dd33b248034425884a4f047f546e58a8a143a370c0e701c6161a360d3690b36163468946bf87f21ca235dc0df05e51ae6198828323b9072674081c922d51a861d183a114d1035669d83a31a2900f606a803c8d370a0c2d2869983ea0862346c1af26b51836070841100e918262f684390bbd15d67f6816e88f7038c0ec446784a60a52111c1e70446082c37286e887bb012404a407f80fe03bc0cb9238872b162c6ed40cf89e6105201dc5b50ead001e05a80a300ba0fcc00380cf07ba0fdc1fc8fc71faa50d423d80cf000e00ec1f9805d07ba0fdc7e383f91faa0e54756846702fe3e52233c3f307ba01741fc8fd507ee3f1ca1a91a887bb017402d8e2e87b7152428942f18bee463a112c11d0d721ad4081421f89f6140a104c7690f1615da0f7d37b0aed054e23c92a4819f00ec0758153000e03ec1f9805f00ba016c067802d07ee0fe409982f1041207bc86191531c92087c0aa86992216032c8cd8233053e1a4c34a86b7247e1ad43fc907d2466079c112829122f245d210fc3f305e2001c06783f907ee08248a98e4903de00ec0a980b30b12087c346910a843f017c861813321a1082601d80cf026603ec02e805b07ba055440b82f10076033c099800700b603ec02e83dd02aa087c10485790ffa0fdc1f9805f00a20f6c23390b30dc2411478a80c903223d8a233c00705e200ec067813300b603ec02e83dd02aa087c10483f3286a469a212c17f02ea3b02104c3f3000e0fdc8ab943504110f761ee82f10afa15fc01d80cf0266001c1fb83f300be42cc8ab86e100023c521eec2f10afe0fcca1b42f1800e0bc4067803b02660fe40a980fb0162028c02e805b104a05541ee81df00be430c1ba910b0466212a1eec3f307ee02d405184ef250e19c402f824508e60dc4859913b06162232178c00728360fcc1ee8007019e00ec1fc865f0fca1e3c178811f072a3c6c0bf857685e302d405183f307ba13d4310803b019e04cc00383f907ee017c31d82f11e2a42cc7aa919b053e127c2da86930e7a)) (q (ReplayFast.packedGroup 6 0x553c0ea899901fe2eac8038bcaaa9f14fca148b7d067655367eb8bcaaa970d4c5b688a3179547fe27d80ff0a0a47fc741554986ae0d5405e554783ae0df2aa2c55d0b09550e0e285709eb73d6c73481331f79550614d829905ba0992a9fd52b05dd047e08f8e80aa7b44c428d9122aa770edc2d454118be2222ca085539894613ba107c20f0b5554de8428e8104624322a9ac29905360b7c13255338c2a54ac320551d848609eaa8cc3b70a251cb60fa872ca823542ca08472f8be21cba944d0dd21ea09b477e4ee98be216bc0268ee8a1ab022ca8e4ee98be254649444ed39da64354779827120d13b4e769826904ee3ba2769ced304da4182a98c0a1015a0baaa97c0a301660baaa96c2af04c1549605d9524aa570abc15a85e0aa530abc12e552785fa44caa39c0a528e548de05b9236aa4b02a4175552383ea098a0d5c3710659049e0d580f7024d54862778640a58339fc96090c6a9bb3524a6e8d58aa3f42fc73c8233220d54761c68028aa37112ca8cc38d0b5d50464a785f12a021cbe009802725111cb605d825c8c17544c7a294111c4d0d2e1a5860b0e5e1cb2a8bc0eb02395456172829aaa2704c471781371f2904c609881331c895446172829506fa543e15c8264a7a30ce49e8550d9cd243d411990a48ddb415474091111fb21bb4864550b8be2253c2f281f52a014e9621b8480a0cb53249d28d2aa0af408c2244fc18c8a542c31f4f5d9f823d72731c7ab0ba5392e7318e4b20ca415aa80c5e50c2a0972879c65921e5398ea808e62aa1712a42775509894e13baa83d0950a363e92a82c007105d540e25e8576aa0308d41178e54a9ff0d041998ee4a9fb39ac87b8233214d53ee10a829aa9eb30c41168bb69f8353d47e0517f897e45faa7cd11729ef43d41b09036a9eb04cc7364e63a126419473154f389f23062a78c2b505e54ac6261941f19650d3e1a792b0a9df003400d805b00c20f4420a54ed801a006c02d806107a210628e3c4b1083510ce8e391bf08664722a75c4fb28b953a69b8815496e7314c5b981191369010e20d80432479539e5be89b9023232124a3c58d128d421e2e5913290ab001c42a4d1b9a36463283dd06120f6173c84354e587160fb2a71c4d709d64e42a70c58d0ba1537e272841aa9bb10a46825041a082197aa6dc201272d536627c8a98a9af04647de54d5867e3b9263ec4fb09f231f2a68c3a329a140263009008a62f4c5c10f545da8ba1f5aa4ed49d050132f627e8cbca9a71b9c9b454d1874232e2a67d369194d53362b0867aa99713e4a3f4b2789f62c9aa64c4fb09fa348a135c60104d5531e27084cf01793a2e745918ca98b0b2455354c3a3da0dfaa11c665284553062a6867aa97f0ecc28954bd809e0f34a5dc02704314cfe99f8794a9731c043994d458a0a4d9c27d8d44a96f0c0ca5ac0fb26cd52ce1678688a9633db410f521ba3ea510a137d3c703f60c0c07d93d284d7196c13587910fae486c3e087ab0c4e09a4a51426b84d61f043cb87ad1e7a09bca515179a2f2528aa57c20127314a8632d8665254152b632f87dd29571e5c3b48f3d294e1412a54c3170601520e18b82fea807107c97d4d1ba9064e4a65ec11919791bde7b686f6997b500c2944ba193c2346c65e8a8d209a2e8298bcf6d2725116698b8458a94f03ec9304f69898207ba13ac2d30c4d09ae2c6862704d609d47b494a2a94b04cc7db54a38b1a174aa50d49d1e79527e33291cb12915276383879e967f199c3328b3e8f971f2c314549b823201a409f857729331b343c9547586720b3c15b947506c9525e3cc8f3ca92b199c3328d64a7bb1f542c693dca9270b4c5aa54918b221804a47c21d0b71500ea01851ea27712b42b444cd899a44eaa46ce8b0ba15216a428506a5434a843e9548b81f61422a1bc3a3286d52265d189e302323472a43c54f0ae11dd627e8774a90b1db43cd89488eeb153c3ba91e8a90747d43ca547d8cb6486a7b8d47d1ee152061d1821f1eda167aa3fc3a3278151f67e98131209d51ee10e9098a8f30aec12f5477a6ce356aa3ac68b0e6d51ce05c84ee9f7713e47dd547187be45aaa37c2c9230551b605d82bb28d151ae1698786a8d315a433d5467859e0b3452d52f78672071c97b866ca8cb12b4224546389461122a30c4c1059a1e1aa2fc15f065943e620f90f88f8b0b3c3e2545da3ea14a2a2dc21706051f263c787c8a3d713f42a791eaa8b30e4c10f5457908a16a2a2ac4291091514e1678626a8a312b4223544f873a478a9a3c5f1268d513630b84d50c79512e0fa9424a89319f439f83a8a88f17c42d8475f8ebe1db2a22c39d043d510e27d8528a09310a4824544189f646326afc6670cca357aa1fc6670cca349aa1ec2cd26a550ee166827aa8734cdc28353d185920d92841d01b210615b483e40af810a022c05080af27a150de27c92f29027001c4095435a2ee41542b6917a863f0c2c18f54338b2218042e9432f810e022419751458a9e356a81ed03d228615b48a2542f817602a4177542d86a60deaa15c6670cca35b2647c6670cca323aa14c6670cca2ecaa13c2d316fd5096157825ea8471f5c8fa918ca8430e34223541f898212f466d541d88523452a0dc4b307d506d60da832ca82f1e44399836ca8271304048845a8eeb1dfc3ba91eaa8130e3422554038eea1dfa851d0a32699) (q (ReplayFast.packedGroup 6 0x146c82542d1a3c60b442bb4221844216e243cc00711bd21762ee8446907719a433288aa900b058c8f445d385ee0c32168c39309721052162c3f722a909d61df934682270334068813e801320ec49a892d04ea02cc00388e70ba616fc42e85f51226231432f87e30fb61f9c37987110e760024161924f10f24d3c8c18fa503f6228417f83030ce20c5c40d810b067e53bca06832c801324cc13a85d310ba244c32f87db0e2223142fa8879269e3e944508009067e19ec32092a51d7a0cb2004c92d1226231432f87db0e2221e49a78fa511421f8c3d3800711ce09d42e985bf1256162c2dd85b9093e21743ee87e70e761bcc3d686d70f2e17d44028051061a0c4c17d82f9001207ec10182950536119c181823d011a24bc07d92fb1036181c1c482d1067601fc0c440098b3a08e411b838300620b14168811300113e9617b8341061924ce00388e704ea174c2df892b10ba24b432f87dd0bfe17d47128611125d244e13a85d3122617fc42e82e50bea24b400388e70b7e24ac2c58611125e38943d189329c4b1e5c3d6936911f723eca51491390ba09d400388e7262a136c00388e704ea174c2df892b10ba17d4496858b014600348cc81fb012e545247dc1fb047a0a5242ec92d000e239c13a85d30b7e24ac2c5936b10b9174e998800711ce24b413a80a3001a1eb448988fb0bea0b942d98e250bfe184449785910ba608f404b829691f709d43cb800711ce24b4051806100be016c006885d1fbe24ac7bb88fb01324d3c0488ee09227196405980a3118a244c175885d06720b246f68790922724b432f87e30f4e09d448985ff0c2224bc2c88933a69e16e2489c2750bea197c3f3873b118a18fc31e82c310f219c440d833f068222841968ebd0cf5206e19d83648b6717d4172863e860f04647d64275926a24cc18385ff0cbe1f8c34585b304ea23122d9c933125a0c1c32f87db0e221f8c34587a70bfe21e49a785b90ca60c3419f85b306f20b0c31345b3860e24b432f87e30f4e17fc9a785b90fb61c4443c8653062216cc18a881a8b6721e408c8912860f24d49e28933016a02c402f8659125a197c3ee87e30fb61e9c3888879269e4334300892f060e0c3417b88a106a64764a3490ab0cf614cc4a785c2860f24cc300892f10f202d4058833f28d219ec48983070bde19c428cc52d0bbd0c1e49980b30146018402f805d05de217416690951f4a37242d98519060e1f3a866d34f10f224b405a80b100be43342dc85c30ca61644186892f067e253c2f594690cf651162968670a63317bc98c53c59266231449680a301660bcc169805f21320b4c03091030b6a444a919c393082946fe22485f326a246fa7aac33b1ea948762a38fca9d7b129c75e51878a8e461a328c5dd0ca1243e2f6890e841f17e4107506d8a821432089c055022524de33289368843020c210455580aa15523f5c65b27791af602a86bc890b063c8364483890a19bc241403b8b6a1fac01d521787f600c40364f118cb61e42443c6690cba0ccc91948038cb64f123abc2e305ba02f218dc80306360cdc5b6431b9006552c18d877717662f2c3ab833b067a2df456c835306560df41438671205e15145d24803aa9a552c18d85888eef14fcaa244cf809a478408743ff867e487218dc31b1732137c5e484e1099e151c25c954b110e220c5e5865f0fc61a2c31482c307fe55241be43ff9796197c3f1868b2ac62df218dd21717560c6c2728b8d07fe18bc5e283ef28e1147601f807486370c6c5e484b90bfe2f2c401865e87ff552c3ab8bcb07fe158c2c1853f0a8a2ecc8178ba487ff2e34aa58757242e2eac5e584b9025e04ac788867b0a9a15745e283ef17660f7c27e904b1f9a147409a87770ea60ffa788d54b28890c6e25c8bc917962eac32f87e30d1618943ed87730fba1df432c8bc51e2215342ae8677176650a427e851d0a521e442d9815f0d060cb418d8b6c9e232f2425c8bcb0cbe1f8c34586290586552c788837f28d62df2788c67b0eae485c097888711063c442739549062d3c465e284b917962eac3ab865f0fc61d4c5c683df1e21485e25c875709a62e345d58bcb178a0f7c32f87e30ea63c461ff806914791d5e5e5954f0eae2df4ab2854d175615745d984fd1e222f2425c946a9e232eac2728b8d178a3c4490b55658eae2df4aa585830a7e50a4aafc33b1fad511632f87dd0ed2511433b8582a88b14fc2a28bb3288a2e92a35d46b1479497616991a08eaf49743ab52e5a5ca19ea3abcbcb2a961d5ca1688a316d91d5eaa7875709ae13945d58b8d178a0fbc1ef91228eaf2f2c3ab8b7d2a9e12e45e4955f0c51558e5e482b723762b62aa7d54b0b122664aa783152a960decab0c6770b0d553629f94292a99557e1698a3caabb07ec2cf555983ae5522aa8c33b0cc1552eaa58b7d2aa22f2caac8bc91ca62b640db865f0fce1cecaadd265147955665e5954b16fa2f14aa881b70cbe1f9c39d872b15b219c42fc85fb17822e641ca839307464d745d2555586720b3c1b4554baa962eac5e595550a9a15745d9942909fa196432f87dd0efa1e4429483372aaf057c1968b6caaab2f2c0e781d72aa2221c441867b264a197c3ee86712aaa001429a94291fae228c19e8b6d15b24764145816f01ea0c0aaaacbcb0cb20cac5b695538cd20cdc3c853258c2e4c92aa8c545174a) (ReplayFast.packedGroup 6 0x3b5607f933284d3418c77a8ed504d23baa89dc1af2275579e1728378abcb56cc1fd8e72a0e711142ef4d95838a36fc7b54d939b2636548394459885211647bf51b981ce46e2af1d573206d57862858302a51b0cf4048928cabbf180431255dd87720f6aaedc3bf0a2157662fc85aeabaf17ac12d9456abab43241858fd8a1f3094cae990f90661557618183932ab93a3627c8e8caba717bc12985e4a79704349e58302aba310ec96355cf812a029c06d91e704bd1226240848901b60252ae6c66729d71974a7546ff8c02164437f53ab8926068435342c185824eaa93fc52524fd418e83190d704e241aa831c27704da418a964c0d12591572e24185fb23a6150c24555c987160faaae3c52f02dd570e27895c3237556fe15795bea2570abc89554f18c6253c2ae2c40507d2253c2e286350bbd570e278854709e957060ca93b28e9b0cb4132412182421d341c44763832a1d8a92ac495055a49521f2c5b507c94abe1fa92ae9e670ccc799556b819655aaadfc28305dd0f8e06683e2ab7b12cc1f855bb836204b2216c48f070a10b2adcc01528351d8e2498762ab6f016c06f80bc80f7104403d4005857612bc2ee8005088e112401385311ca6097aadac0d3055608cc1fc8002a8431184a1055b3ab6639bc1fc9152ab670fd41fb8e7a9d2f199474b4f9d8096043a75bc65f266a3e72413ceb7104d56c611a90849f3b162c2dd4f6f88d219c2752cf6f04e209a47524f6f9d3e09b47ce4f6198de31847bf8c6c9d2f199c3348c2c9d233a447b04e959d2a3dbc22a8e969d2b115c2288e9481ab03546c046bd81021af2ad7c04f07a14f3606093cc8247048c07c455986761562ad6c16906593dae19d8f6aa0df41bc85382311cd556ae19881ad065555e60e685868aff15fc3f9503f839a160a710cef52af238827cbc1af0a5e05c2530c0db08f254224b0ca6112c13d367cb903f204d29860e081bf14c125864b681c512c138a67ac8e2904663d3228ec0e10a3956a62f4952b0c2a18fa738c3f907ea39c2ad3c88b079156962148eef81223bba797c33305ee0d04797548d898215da80cc7ef0db6061279ac4fb01fe1412456c24311593ad62f8935e915b022c0428089010e02447738eb50852058c4564425884a3cd2731c3332031149e214948d0a4d1af615286bc910f0e8c44346ffa0ea090c73186feab4748c41165417866e19a40e29416ab43537c0ef4e9382f63b0a49dc93b1d2502b605680ab001e0d729c7c089271d567e2fb85aaab3b17dc2d4559b8cca1e42accd597049e0caaacbc02902d60cb23fec7fd052d5656044808b259d119e12984672b270a64ac8c0d9012d563e3328fd6ab1b0bfc180804b2afd562e19e8790ab130e8c4a45587a3ae0dfaac2c0cd25d122be38682da88bf117c457859e8f531a3c3d446e78dce166223bc47725d9485e0669216ab0713a4322558183a61622abfc25304b60862a8ec2bf056218fa88cd0a71f7e0c2c88c54a183464762939c333068208b41b2823d24e54a76a509074a2ab0b0c47d50818ed24d9a139c58d26621e5c139859aa0f30d4c1bc5075866a547282ec0132539397e2e591549ca3011404e4e2d8bf216aa385c549078614320dac1af03690ff61fe8751043d174e10e85d285ab0b5472f8e5085ab0b54119823120d50b5682e823521350166029805500b238b214ec29d20f2125483a429d8922127c840420781960a740f4802f04d208d416a870b040d55b6ab582352ad94e562a784f6a4b714fc0b74743870a10b43a183a89fc74e544a64f7f89fa3dfa75bd25b1fc63adaabec5f70b6155ee07a8536a4b705fc75b4eb382fe05d47594003893e000a3a0c031070a11543a09173818201ba8b0c2bb04c9430610e8fa49fcf12941f74f33845a0d0492d46478cca191a76cced90b013ca632e87909d9743048b085b522e53aee75d817b02ea3b2a75dcebb02fe3f9a749cf331d253a267948e889e6f005403b4f359d323cd40bb8f449e673d040bb8f329e533ca40bb8f369d6f3b1c0ba8eb68077127c01d4fe382f63f8aabcc2331dc155de17e837eaad700bcab5557584663eaaab9ce69026a3ef2473c8e71c9d55c67db81351cc955be2568758aadb1c3416a4f8783263e1aab5c23500d555a633884752576039c2785567805601b2ab2c0a5017213c2a10c4a32841558e2fa85f31636024465c44ab802212aa192c2f7064906ce0d9812aaa9f277caa6cd0502322e6a255c025079901d60958129014a004403a438f89560e3c1f8523b894248ea2b7c4a1092a15baaa5c5eb0bc1551602a8057062151c62fa8294a8d714fc2ae8536a81b05149fbc0f302510afe15f822aa4e306c4095455b8ab649c429a53dd869e0cac93e8378a78b032c9fb806ea6d700a40828300a69f15142728580a60b042c28852ef8d9a1dc2866c4ad088921ae25f839f0c4a21ac2cc50aba5de16da811d0230c26177a84ac4430a6923ee2c6879b0f6223ec2cd46d585ee0cdc98283410daa48c4192504b809e435249ac65b27b91ef633481c1066e07ba3afc7bd0ebe478a07bc05d065a03dc01449338b6a4492355c5f30bf60bb21f1c0530d550e2624b838907c509862ef8260925f184431f492d8c221782495c5410a6d244e10e85bc8ea31da43a848e7826a3e82462d0a50616445a455c54d0ae12286030805d1f2a))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc7388e74ad1b5a345f184c117e55a3625e84c318094f5e02e81588ba318042e88624a6ab0d049eb85d2a4ff25249aa94e09ee7021c7b9510f8e0e41d2883d5352afd43f68ac916b07ea45da800d0011f6d40c627e9638a00740c477a81772005400688190fd221e441c885900108a249fa090c51b02414e1e2149386ad170b241698b58ad13196c32e8d369dcf020403e80831dcd034606380d11da15a1e2fa9276ad0b151428a566989fa31ba8b1c3372cd13f4689a862321e93ebe5e68cad06823132753cea71f5e3aa422b8fd0a1d3020404190e8891f124424a848f22c54eb65648a2b059e299a35ec19d0d79149e2c886010a4d4bb69658414a2e7199c8384fe588fa4bb27c7c0b908893e1e27586409efb356c1ef8d8a83d707ac15182468d5f146c35741998bde09442f0418f831e065c0c8819d1fc9063e7be818f03323e3a7becf871ef901be0379173005a3a62945c25325154abe9d6858490bb024454244af895e21723a4d2af0e924b4225ac08909690b061bc837f03a20b022e8c4510ba14c3632f930d28655a0e02a80571f5944e629b866f0bc124ce89c8933214d556619e8ae49d5f024475741b1836206941bd923689eb0eb49d2442b81ce13d21c4c42b0eaa0e22243c3792ab20dfa1eec54709be191424380d907b9515e2fc85bf28ad41fe19c82c9040241fab40c3a324ae3cea80cc33b20310f7624383dd090159fe27e961b82c6586a84fc4fd0a9e427ab3ec7e92cf70eec2e4520da41a0d9ab3cc1c123fd59de0b1871aaceb058cb2c56738cb6554ab38d6592cdf4f64860566d828e0772b35c65b293d59a627d866926651c6e1a0871b2cb1599e2a6964a8f13510c3c4954281bb037435656658b22523ab31c3410e4559860fb8154a8af083ca2b472382c613ec3918324acbf018420d88b883cf07a40f3908ea7df03049f7565d88a6123c342565b9db207642c1407b81c201eab2cc34106494ef60e293bcac9f130c2ac51758956144a4fdd64f193206fc4fd49bb93fa07144dd4f499e9235f28b7d16f22ea3c6473f965788a64f327e1cfc30a7511662a784bd08b158c62a784c108b151b607296308ab714fc2ad50238bd2408a24bc0b728d910ae24b842a885b11442164eeb89ce3baa957c491255d59562fd9202ac0717c4b01521185124842530c57914c152fe2a494beaacf0304ab3547185ca51c28b9c02b22e524b62f4892caa2b17d4a8a55e58a8214d2a9ac5eb0b5111de06d8476aa2317d4a8855338cba19823e6c65d0f9954062f49500aa2f17d4a9a53e186724f8203fc05500fd09ae332826aa8db0d54a3653ad8a7e4eb29d2c54327494ce62f49532a053159c99c48438be640a2357c6af2a2d12ce2ef85e50966210aae3c0d725d956ce06b8096a27714cc89d446d8a8e1622024c049071a11b41e641af835e03d4ae3514bab6657948a556538a8a1602b28d2610b3d593e0e081c51371593632d94169cc719a4731504187464102b25d32f243d15660e28558ac9315248dd4f6d8b163a347b68f3aa893162c2ca9448ac8f0464af55645a4620c92b21c2e92b0717c42df9582ac831c14140563fa3d205e4a435297883a4a5c20d537b9fbe4dec932563d85ee4802b1dc65d266558e60b1945ca9170e4ca454ed58cba3b52b1bc0ff27a558d62c5948eac670cf43e9563189520b0292ec33b24b958be19d87d2ac5b03fc803562b86663f5a975c54725d542f610e90bcabcb57948b256299db213c42c05627a48a58960a1832aac4702f42b2861b232714d433785de9f370cf40489193050132fe32d865d197d3a961dd93469d473e6c7528ea2ac43087408c8310ac3f050c11582bd065507e612d81f89f4f17c42d54e55a0423e9c09a8e54a637058c19b81bf06823a0c98d8324ac3b15344954da38232368ab0dc4291d161742b0cc1630649585e3c1877d0fde1e2c0c08570a41b48341865615838a1f2ab09c6ef046d58462f585aeac1f19a417b87ceac1b1f0c3d2948e8c5b18b433855cf8b16195a487d5d10bee16bc48781f5008e0a24ae7557d877655f2b05c33d06762c029dfc33d066e2bd27e1c16d02e606bc29a4faf9d4e3f0a350c6a1277e2a027cdc08d1d4a3e6c13b8faeac13004c011810ea77f4efc350839d14e11a8635093beac0f035c04d448b8916150c2268482ac0b0c5417f56038b7e16aab00c0df23ae4d8489555ffa3561054afec4a308890f8e154823107c557ee0d381df014e0d72afcc0a10156077aafbc243286552763e9864b0b31507e1d19484a8170c540ea94048f53174c3d4948ea56317d470b50cb842a5762862c0f502dd42860229262a11303d40d1816ea03f035c0228096a02f08f414b501583ba40da683c0bb056a0abc3e34691a562507c6834369868208b434883689c8317b4a054e3d9c7a40547208231203d405611a822f1c7d38f680b8e3d04664052008c0230022086203cc04100f141fea4e859a853317bc1298298a04f1304312501da4b619c2742c5f3231d391e723901d211215b483f4e47a142391c11890270ada432a723ce470ada3a12850d0a1218957d61a095eca4cf197c1699266a55b17d417286448c2b185495655f3878a0f6aaf8c64b2331388e07d8e22abdf06fc3fd55ed837e3b92af5c65f02761b2c3f255e9809601040ac506380d239aa775c1d30b0d) (ReplayFast.packedGroup 6 0x20ce0f0894b106602cc051805f10960bcca3d483392ae04c4169884a848b20cc4a5886910660912459ce8511910916030805d00b6197c3ee8769116616fc49c88fd09b610541c98933281e05544a2824526ad22ce030805b1166522c20c48b38162028c030805d00b622ca419c86903c220cc48348b3ab420552419c13100be236427284db0012078c41981c51165236628080b10146018402e805b05a210541c9893311b20552499c0fb283124267428008920f21a40f0812f000e04c4051806100be016c4808f7709b617cc49f884b043a10544838e85001207149bd8e3f279a19c47f28ec2920f02c405188d99d0a077a434c1310676140422788c900121974434894b0262197c3f2878f0fba0714acd95431dca153419f86fb1289232627282d090d321a40f048b9867e1bea434c001089e1404030805f00ba016c16884e50012078c0aa80fb05fa21a420c839328323dd442588b3843a4092434c4e503c6002402f805b0b7e18ec4648e3d1096410441e42d180c2016c20d85bf29dd07860f08875111a0b4444481310cb20cec051800d1cee197c3ee87e30d1622cc25c84d9056e025c427959b2aa6220c945886891671f743b4806100b610541c991e3116621ca168c88d00c2016c272841b082a16fc1c9887b072a21fa0f0c1e100ba016c0aa80fb05a221cc416c05b00ba042c0aa42d190ea4d9c3b787e50cbe22320f0c875000205340db8009111a018402d865f0fba1f943b4878f290e21dc96b82d110e5000609888b90002078441288150cb220b4836881911af197c33387df2c5d20b645c81e1104a20b4000881507260efc40e88cf872a207a448c3332cb1078602d805d02b639c4448810b000204c419d887303c206dca6a813091671964b29855d10ee197c333925e91230004429890c800322e4416813100ba016c000882511662244738815b01f606dc19d88cf09f2247a467c8cf06cd234e2c593de919f018402d87330e6e1da434585070726105425c84e509b2255c48082b707462194867893e9123000445c882503c62242459c33f111a0d04459830105fe0cb419580fb02be247c467800923ee3d52467c0b30162028c00b901d1d620a2c33d85d9262123160878300800322e400088c5102d000600080091ce203ec803882d1ce2016c02e815b026202c400b88d3119e0cfc46b88750682227433d832d0656487492d90c5000a14d246bc33f026202cc051887506822274758832c91a70cec09848cf826206dc77240018ad623248d788b90262018402f805d00b6078c7c690332042390c19d8001220123260e28130918b197c27c87dd0ed2141407d83009187199c7eb48c18192032c88048bd918a3ef245cc8b90162028c09781d890db07ec4848859261e0854483482d90da20b245dc30b1dc922e602e805b2bc520b602e805b1059224602e805b02b521b605880a303b2214c46e915b000e197c3ee8769060252d446f4853821639c2416c15b2bc6204a0f0c05d1f7a445c02f830b214904c646788d903c221b42e188d7105a02cc05182f30262018402f805b1c96085442982cd21de424c2da938890db078409880b30146017c02d882d05e653f2408d57f06551ffe02f805b1c95078646781e102620bfa28fc4db0c8107860fd88b903c216fc464930f11b1078609881e100c2017c49941e190da184446985910bfe22e409880a300be003400c882d10a20874a4785bf29e218ac86d87a31192389410c413191b220b40f08009117204c446b88cf016a02c4051800d0cbe1f743cb851f0b7e23247ef88530bea1ffc45e92b51c2e23042b488bb1186025c9ca854f072a115c78c47ff917204c446b88cf105a197c3ee87970a3e16fc4648fdf10a61da4030805b26e622ec26d9655082a5164461451f9172233c32f87dd0ed2018402d841907260e5446483bf117a478c46041e1917204c446b88cf00b61394b2f85bf1192162c46c8061082a0e4c6ed4131905a04c4059862101460bcc448805f00b64b02098c8d91182197c3ed87730fba1da444888b903c215744618131117a1b9418b88b911222364460865f0fba1da43ed877303c215744618131021622f2098c4fd00c2017402d93d323c6147c07d8393082a15f40aa813110210786448800911b2230432f87e50f1e1ffc45d87dd0ed222e402e805b244222f40f084f927a6388c8d7489191b2233c2a6865f0fba1f6c3b487111fb618044698891001217fc436867b067e2304030805d2892204408c83131f9b16d47e65449816602c433d835d2632230445c80b50036006490e88bb289222f474688c92a96253c9b6946b088951262a286e5029a160a448cfdb0c02234c2ff854d1182153c4618e410cbe1f743ae86590146003445d84c10f0e0b0caa9809723262244945841f2826214a8b6c1c12919078646080b10ad6028c0f0881100ba016c45e951326cd3f6e4608fdb0cbe1f8c345854d289245b400454498c4202cc05a861f0a9a409c2a788bb2676230a7edcfdb1181164e2c994489fb7018402e8fdaa2db018445c88c10cbe1f8c34587dd0ed2016c31284b9082a16041c9854523c622f27edd16d0a363f6ab47c2351cb94f5e08592d6a2cf15149a050318cb641c273ec54f20611afe2b2892a858b1afc73e82c522cd39d655a8ac7154629dc5558459150d39c602d93d68d7f)) (q (ReplayFast.packedGroup 6 0x6c27280b30146018402d800d003219c474293571d9e026412f8219052218dc20a83931da6219442f940f10c5006e00d800108fe1f1c44683151016047440f887a823b006c3e3800108fe222418a880b111a208433885ef110616348cc811d018e21fa411c0ff2d01208629f85450a8e21dc439887109f603fc1d19438903f17e4338853f0a8a21dc81788728f8f0bfc459847f002e00343e388c4901b0cdc9e347c780be016c2a28671051e543223fc47f003619c4446884f0a7e0cf446188768b7b13ec76a447f8166028c177800d012a006c444888d109e0b3423f887101223bca23fc84f0bda17dc44194af10f5006e000847f062a20cc2de8001016a02cc051801b0032208c412865f0fc61e9c475855d103220342ff881f292220843e388ed04ba3ac48ec48ed816a006c2f7919120e5203632f87db0e221f8c3d380b100be005c40f91f12922523c41086530b160c3440e833f0bd640741968ff902c62032475c05f23e2431a2dec54d105e209440b865f0fc61f6c3d3871111d217fc40f91f1291e16f4329851b062123a6000867b067e0d4c40f85d31019236641180b30146018402f805d05de202416691f12a0d216e08783029067216c419847f025e028c030805b113a239c2be91a5083610541c985a1123e245432f919711b1239e02f805d00b6182c17e8e3d2ae20474473489d8002017402d837506de4fc430582fd27ea38bc1858e6c90b711fc000805f00ba016c44e483388fe000442d891f023220cc2a2858306ea1e1602e805b0f0a38ba42dc00100be017402d885b113b04647178fab0f0a4fd41ba82fd0c15216e48d865f0fba1f7c3b4885b2ca623a242dc65f0fc61e9c3ee86590146003425c84d9012e1e1caa982c3059a227442d928b1232524448b48e9920a196409780010162005c006810f01fe3cd49e989110c9a14fc29b96330b0a19c40b6885b06e20cac1458302919303fc791447f88fe22cc02f91f1214911fe46488b30166028c030805f00ba016c00b800d1eb611fc08785450ce2197c3ee879711d20efc2fc841905de168c72548e9922a23641c9935c91b325247e289190bde216a464c8b3104a247c23fc11908fd23062c584f90f9922ee04882809167000402e805b03aa056a36cc7990db1225607d936090db17fc76548598a9619c242ac5f30be20b4431a94ec90672234486882f105a2092417c0010162016c0ea83150e7920b602e8017001a04bc0878fee903714fc9ab48018a82144a3ecd4a51ead1e1602f805d2aea3eda35bc5a30ce101463c2817f1c410006028831700011a5e30094528923071419d865f1dca1f743ec86d71ea90a46030805b29bd04c6030805f00ba3f347d5411d80be016c11a822f1cb90146003811d11e6001c08e80512a5e04c432f87dd0ed20bcc18180fb021623749b388de82630474028800710de197c3f186f302620b0c003882f03f6460c4754131800e0474417805f00b654da028c007023a20bc028886f02620a4442a833905921244098805f00ba197c84d8fb90fce0c2c8224491800e20bc0988855016a02cc05880170032197c3f3873b27a20cfc1a0889506560cb42e38ecf04be496c37d852f0ad10a46003811d105e014443780a3001a17d414882f30536025c45d890885e708542e342918bea001c02f805b05aa07ec10a88e90cbe1f743cb8f3d125e23b2063c60127110146063811d000e23c44378131025e02cc051805f00b620bc179865f05a61f743f187e70e021bcc345873b052201442e482d48523001c478882f00c2017c02d801b001a0f3c2e590ff220a426c733878709220874ac240c7823a001c478886f025e04c405980a300c2017c02d80c711d220bc2e582f305a60b54882909b1cce1e1c0fd8491043a03349749396818f047400380c711e1078e33387d2818f001c08e886f025e20bc32f810b0fba1f8c3f387010de61a2c39d830300a304c41698007100201440fd82150476215419c828128a60adc9e880c72ace0d1434b9254823b000408e829103f6206c35b82fd042a20cc42c83bf03c620b242cc131106a242c9e192669067028c05982eb00c2017c02d800d1eee16fcaed88f7013220d442c80911c411ade40d811d106616fc35b890c90370a440fd811d000204c417e881b121a24fc41692d703c6249c1c9866710d30cec8e6481b8522000417e81fb103620b496b81e3072604c49cb89230cce557a0f1d68503c5206e006801905220864133811d10d91ade030805b12850a46059829101460bcc35b811d0262017c416890b106a24349e182d3067637247eb46b78002053405880a303be1b94148811d02620cec48581b7106a0b4c1b687350fbe197c486429182620474148833b121a017c02d8835116600240f181c51c7a0b0c88042918162028c02e805b0216055437281de848b19a4b1541e189e653ba08ec86903c2197c3f3873b023a091473b813100be017484c8fb70616206a08ec869048a017402d811d036e055407d9007052104760f08869117604740044291a7fa20da08ec13106760004097800700c2017c02e805b1dca0d14464814d11b23d2c85d8e5d1f56040407e88c100da1a4c35b8291023a431c7dd857d2465236602e830b1b563f5a464c05f00ba40941858f94917704c419d805f00ba15ac0e281e3204a22ec7ca4869848a) (q (ReplayFast.packedGroup 6 0x127c0dc82ad0122132227bc0010ade199c3328cd902624c6458880b318aa3374472866b067e0d6c28a80bd19b613ac2f484f70c8115be333866519b204c498c8b110166315466e80a90ac219ec19f851519b60bac81145158cd652ca067c0cf0e5513de1618688851f199c0598c5527120b4c53740b380020a3c059855d0cce199466c85610ac604c41a9832f269a2e1c66b8259028602f40eb837d23da29bc2e4821d1bad02ce33380b319ba199466c8cd3051e1534098867323b244ec2ef84f70bda17a434840b382620d4c197828f0aca159c28a856f1c1a02cc2f585c081670a3c0988353016515be00091ed0c2217a41be86411c821fca28ac001051e159c2b2854d02620d4c197866519c233cc8d781b706fa47b42e48e0c869717a44974349826217ac059c0b30ce10a3e09883530cf64e8c8ec93710656050c0b4ce091bfa37547008dab0a360c2c5c2415986a619ec19591d902d605a429f8535203a428c2f98004826305640db86670cd22fa40988beb003714fc00d41318cd21994098828f17ea2fbc5ae862102b2193c325865f0fc61f6c3f287a70e221e3c521821d291e0c34156856f03260d2a147c6690cca2fc43338be9051e0b462f69202851f19a4b46856b09da381a0acc66902b22fd2104c7c9204d0566000866902622f3c3328bf10cce2fa444c82090c2217a44968e410bbe2fbc0a1844107d2056437d954905d219047c387f31b72370c2da8db4841319a43338be9051e08245f381590b8214d429b8e1107d24b7c701851b1b590a3e334866717d214fc2a18beb09da5a3470342098cd219949908bf082b3199c3348be90a9a15748d78bea826319a43338be902622fac2ae853f264e19ac3348bf50cce2fa40988beb263e1cec2ae866517e244041b3833f0df62fcc1698a42826319a40e28a430cd22fd43328bf10cd6197c8808ee50fca0b4c19f878f17e622ac37d40cf8e6e1a2ca2940b5a42a15da058c33b28b9028e2ae8c5680c3199c8ce405f8a361d2202ec3f72161016e2c89008803715742c140198c9a4f4a006c4f92c75002697f8702800f0c544474001800e5414006800710960064000805f01460c54403865f0fba1f943b4878f001212e4030805b08320e4c02e801b1069017602e805b0a1215dc0db95128147001c00c884b001a017c00480b10146017402d80b5051e201a05ac4b910a620d4030805d00b610640ac815b072603ec0db820880bf002425c805d00b6102c02f80b5100e056c0db900e816b002402e805b2ae6403a02fc00900be41b441c9395106d017e000865f0fca1e3c3ee876900120c54403805d00b620d441b88290aee4d9c09b8e2e801b001c425801909720034272882f108e197c3f1868b0c4a20fc41481308033001c006801900c2016c20a805f106a0e4c7dd883680bf0e4c00dc3bf107a197c3ee87971e8e20fa00cc00710950036a828007801a001c8ad40178a7e3b3a003c017001a001c43780070692237a00bc019001a000402e805b002e006c32f88dd0fba13e43b4850501f60c540ac401b801a21e200cc017240e000200bc813001b006c004800d0032017c067865f0fca1e3c16880170a8220643339303290e05e47eb401780320b4440580cf00be006c004865f0fb61c443ee8769001a02d4051806100b620548f18393082a106425c84f7272a153440c88e90a86005a168c0cf00be006c00c865f0fca1e3c168434980ba04647de889d0f090b4600480b10146076c0e088a1243d047632f87e50f1e153c90f40cf80be0064006801b001202d4058805d104a223408c80cf124e15a479040cf904a1504416890c80bf006440b8019003602c4051887500be076c08e40b38a5e0cb202fc0b10146017402d828e8033000418a8e7101f6016c02e815b036e214c006801b00120064486891f26ce1da43c594870aee249c25c854305a22404a4689568033000418a805b00ba056c00d8009036e0004030805f00ba016ca869123214a3ef41b99117235e0c2c28d8874802f18bc279400d801a005c00d80090162028c42980b303b60062059c00d0166005c429801b0162028c02e805b0726033c147c1db2bc5033e40e88cf104902ce767800d219e02cc051805f00b60bbc3ff86b729f90066030805d00b6578c8368415104a205c40c84b92729003600b801b016a028c030805b001a00641df870b019d078608c8ea6803307842e1800d801a078400d86711ca64d5c31b80b30032097c0518001062a0024058805f00b64d3441d81db1c7a07044128ff11011003600b800d05fa1452006c1e1002e0efc00685c283c3005c00d80b50146018402f805b0832106c1df83b909e6003495d82d4801b003400c8e530431005e051801b0162005c0ed8001062a006c05180b500be016c0068019069219c414794fd0b46086472981e0851f02cc051828f10aa0bba1a4c01b0146000405a805f00b61ffc837834928020b9433881e18bf607821a4c0b301460d2200bc01b001202d4051806100ba016c00b800d0f8e043c3058825102a205c7dd83930832105425c92a509e613dc9ca88192caa236223fc54f08fd1f1e000805d00b60c540ad447f866e58e21a3c3370e45047644e88e681330bdc10d83470619006e00d80991ca613942fa935f02390a46948931c8133006c27280990a8a04762a382d08133) (ReplayFast.packedGroup 6 0x13b41e4881484d732fc414826b094120de668882f18a509ae92380b3237620d43e992ff19ea33cc58d826b19dd20d619d833d15ed20ce2ae933a894320a42508cbf105a32fc62f849119e60ceca4f482da5fe4104059962f189d128640988290942331c6298cb1074620b2250c4f9094232e4627882f86760d82250c0b307464bcc19d84a0905b19c465f85ef199a2c3c19c9172905332fc0598ceb2aa23162412cced1ca63f7c58c482183f651f240fc6111c81207637d853726de24b23ffc55d0df624b49b7946a8fe7162ca694539a59a14e2191c3230ffe1fcc5c882f7066e33140598cd109f23aac67748198aba160240bc0b325b1205665c8cf50922338c2608e5e9027157429f855b2c51202e2508c4e901325246794807989e3a3462947ff99d61fce21783228e9717cc901432397ea2fb419187f32caa0b44570874b17e11fce5f68bf517ca41045f147898a9e1e223e3c58b0f8d1f2610e920c8f8f0bdc94d96588f7307d4496479f8b223cb23c2ce530b8e1d6e30885f30ae6118c31e46b79e6a03fc9ac456f8a9e15bc71992130ece05e490d456f82fa585ca21449b85ee02cc216c58d04864a6c1934349868249d2191c49b0ade0d2421686b70eb6337419b8cbf01660c8c67185ed8fde1e0c4028cd0864732fc5c8878516360bdc19b84fb0166151c33885ed19e616341218323067e001c4e786830ece3cd2191c2f701664a6c1914785866e02cc2fd918f19c6058ca75854f19a11d6e65f849f0ade10b419b86b797ea2fa427d86b68e9752bc52146b7a7a6197c07d80ff0fba267c3cb934503f64da45f7456f8d6e15bc65f86b70e960cdc62f80b30cda1c943aad67517211d2e35b83370e9332fc24f47378d16455431346d381663f5c67546b7997e1ada367c2d314ed1ade0598bf50cc20cec5e7438598b233ac1c28bec8d633f7c10082c9221e1e7a348c2f7126d183e17b87b68bb30874864456f99ba0e1462a43218b1a10a427d83a3270e3a343e6876d064244f2264c42924fd127e0598660886313e49e043e585ee43ca1a4ccbf093e0d2421883e50992410467744c987463d1c3cd87e3296215ba1f2c3e506910626048818887cb02cc1f244a198be48d462d434997da0d245f2449f996632e45f18caf196a32dc27d858b0cbe1f74b078b8089372f94218ccc5085f02cc44f442d81662fb41f2c89f19d50e16059962a86c302cc7eb434997ea48d45f741b9866640c20b4c3a320e103b604e86d1008e5842059c66501da33b433280ed19e6132466180b318ba19345c6865f0fba1f8c3b486f30a0a03ec0b48ce706064d240fd8b1928de29d20b4c0fb24c24c3a098d4a7003103b607684c90cca04c4308892d129e0fa47078e01093e050c6ea82ab0b6a183c6778ccd19821ee432f874b0fba0f943b4838323c504c607681b902620d242f58679288a253a098c13106c219ec1958143065a4e8c9b88168832f17242d540ef8b92222a076c4c903721994334866701da10c42b386b10a8614bc29683c91b6638146ff92ab070a36ac077819702ca1b4c3ad842d085e381c22a8a611b39124666294d119d510c600080ed01f617640dc80b302621ac433786910c223d0c33d85df06b20d6c22083e90a62382470780bd25560cc470084a1017e36ac0a1851b1baa314c6688491199103b626481b90cca199c3588543079203b42968e051bfe0e1434886112586383c9268143093638046ea84310eaa0f92076c6b1099206e42a183c90cde19a433386910c22177c1f485311b4237fc7048e0f125a38046d984a102860e0c076819b1baa0f9436781648d634d5c348c5c11c191a260009095005117660dc853f0aba04c49ab867106c20cac2ec867a8c9f02444df44c98372132496b45738c224e82264c1b90a8202cc098810b099214562ae90292cb5132608580b303ba36fc9fb8dab0a2a2dca1b0c0b309920d8462f44c989920d861b0813106b206e405986750cee4cec11585c92632464c17683e90c9e15cc7098dd71bda08bc53985b51c05193e2f58e17111515ce2e495f11bae29c45c4821d19c914560e281bf138d13261b0813106b202cc33a822b19de2e4467a8a772632087416982ed1b910d863328cf119e619940598c5d067e29d433582d30d110a3e0ef873c8373199c3328cd90992336c2f4828f0372334c0598c550c9e1cd43c685150586190425c8691067e0d842b986fa8d23193c39a86670372334c0598c550cd607141b3464f8cce1f7c2b7c65f19b91456333866519b2132466d85e9051e06e40598c55026219ac1b2833f09ef1bec196913b0bbd132614786670372334c0598c550cca33640988cdd0cbe1f9c39d93191622131e0e2872a851f199c66e86670cca0a3c66c40cf838a033a0dcc6670cca336466e81b9051f17fc308828f19b506e6333866519b204c40dc835904b20caa0dcc0010cce199466c813126322c440598c5519ba2e1c66b856b11c62384472866b0ade13dc33d8563017a02fc0dc82cf0a2a0a3c32f8787055a0d1430287dd0fce12e435887010e761d941b684c7036e13243378588899319ac2f0823d012209f20dcc0010ade199c47284f70cf6158c05e80bf07de199466c813126322c4466b8b870ad602cc62a88e311c2336c2f4892d25fa3e1c0a193a701b229bc10e8dd91b9e36d46e68d971ba6)))) (q (q (ReplayFast.packedGroup 6 0x8141cc8113092a066c11f9238814719844788bf5070a334458d883506c21f1c3ff80a317211f1e5fa8385106a334466e84fd17ea317c32d80b319de1f1c5c848f1906a205c33047159d1638aa330c0b30cc2316224dcc5919d6337c5f681c722bd028e478865b05ee15ac62e858d0936090c76484fd064e17fc62a871f01461c5433d833f2c7920e6059883918b1239e0b18774907708747fd92df1f590e160af816310750d861358385240e248c473836119e9248e1c2826b240e239c1c2833717e62e3c2e5893291cf239c49b89cf125e248c5fa492f926e24bc1c249239246196c05987d7172229dc67782f70e220874188811919a124de1b088e7866e0e144738bf5125f172c4998b9091cf0cf44738385269a17044978933a69a0d4c0a1832d024e57548a3428786a60cb49a685450ce20564143828b06fa4224181492f847a2e2c566930d04a62e32473c337067a09ac4cf8ae10cbe1f943c785cb11ce2fac0e085772c925a32473cb5d133e09ac2a2867117ce17bc08c88e703f621f40948fd8924f1e543d594a2924733ac6748659070a02cc32f87dd0fbe1eb4aa9963317da2c549a6823d04a6339ca198ce48d9f2dcc0958f94870b1b3c62c8c5f04d60e143aac10b060607ec9878c5a870b1b3c62c8c5f070a09ac4da875503ba315c0e089268eab02cc2a285150ce2314c62a865f09fa3f5c3ee88350efa1eb48dd85ef189e31748c684290b1a057c9ba85d48da7560405e46cf8da609ac08583030d9e0cec0fd80b300424732369c3850d9e0cec32d8361067602cc3c88733139e06fc1b3833f065a52a40af80fb20311b3e0598661aabe33aa1c2c38518b2196c48c80b30cc2317a1c2c9190da60e1432d875517ea33d43678ce28eab24641b046d384d6248c369865b01661f5c918836117ea1d5466e49278b964152491c54525ae51ac2ae9168923f058c8c646cf8d9e505a48dc0f92be600a248cc33b066e2f3a48bc0a72369245633d81a706b924460d2812a921b449477f9137225e3efc02f9120921702a405c81d892133f547e384511fa52416482890908a6114477b4909a236115c77c49079c3a114422b8e1a920b3bec8938455223902b605688a09203158c47ec61f0cf523ce587897f16222c4c3ba8acc907320e4675459f8dba167a478c3412cb24f64b1e48eb8682071c7fb963c91cf2fb45fa939917e104860cf80eb0241236605c861e8647158c4719547111909ae191826b11b223c4191826b11ce236613583230f0a236465d88d913820c8c13583530b960cb45c18119024e3f6246cc32304d6236447588f186a64d3419687850b8e23cc05b81b503461bec98e88f091e70d4c196934d065e23cc17482e510a6223447488f78aca19ea479c37d0696076c07280a7255a23c6988825f11db582418148eb864609ac47388d891c70ba447148e782b20d4c19685c711ce23a40e7856306fa161c319867a91d305bc86280110605239e2fa931d23524ab2471c853111a533246cc32304d61e1446c48e1a14614d246cc32304d60d4c9a6832d024e172c0a18fd9228e43241858b91132658b45c2478586a60cbc9a6832d062a58149b89079285a0c0414195e903ea0abc0e581d1020a4224014825f0886236225ac1d70b1105662ae81588137036404d44a18b16127e048907e84d709ac6628cbf09423142135c49f18be316413580b32082313c2f986710a86315427d865f0fba52ac62e8785106a3c42000c0010969237e0008f728583000416048dd8002515a243c001090d12ce00084b291b30004b1148d7800251b2467c0012bad18560008614918b000482548b380025662455c0012b2d1d5e000875691430004aa4489d80024f72447c00126d5223600093249113000486a434f80020d3a441c001298d21fe00094e2899b0004266487b8002530a422c001108921e6000927c90ef00049d3487580024de2439c001272121c60008e4890df000493d486580024bd2431c0012501217e000928290ab00049424853800247b23f0c0010fc1213e000919e817b000405e48478002462a014c001005120263089318893f32fc24f84a119a1127e24f826b0be619c42a18809197e02cc4238ce319ba212e0e2833b236d1d260e29486893f1d2465f833b1096127c668484b816613e49c0849f1971211e65f84a0907f03fc41ec58b2d0120ae3d1948e90171eb43d1480984d6202462c8e85101520263a4826b064632fc74283c90942124466884f91012141c07d830314ee2e4467785c703e6087485a48099d0a32e43b687670f361c148fa883d0a7e202458d80911055202666e90f9101120f63828e530ce22c6cab1882b905629da41dd46b19b91d2619d874919d520e69c68b1484d709ac628882f198920de169882d867606fc1b64815867657ba250c33b093d09ae65f80b304d620542508543106e20b462f8ce319ba0cec79481c50f16521a416c83701664bfc3e9833b18ae15bc62a4829838a20869979486902b09ac2a3853f102a32fc059882d18be124419d903119dd205665f8ceb18b2235c66a426b906e20a440a826b197e02cc27c883918be338c19d8f6b1e520714979933309721e2ca43839301f633748f38303104233ca41cccbf102a02cc97f87d3237620d240ac26b094332fc250882d016633a462c8cdf196a071419d8f688943) (ReplayFast.packedGroup 6 0xc0a667c21302120c0a32ac655060127e66a5811913f1333626a86170c85332e2c88ec8999350b483c94a124f12bbe04881631d7d24be497833906662bba663cf6118ed330e5138cc181222a0a65fce891d663a4c7ee4cbb8b2210a412049338cd21994529487b90f624ca65ac3e7096d0c8e33c8322996721149a34cb1a45a508420c4b0386762c0a657c33d066e2bba62dc33b067a2c1248fc4fb123d216e0138025002a086442d41ad835a4d6c1804c5787461f322afc1cf0abd31560b19048989f0bfc988832a97e70bfc18080111f392fc60e28e6284830bdc1204bef838a49925f2c09117c90f1e1e383b700512fb644992d697d70c0c17f810b062d2fa606d92868247059c0914b03867a2c0a5f3c1cd02a92f9607f8e9897c717dc9014bdf9fae19342814bcf867a0cec50a4b8f85ee0d825c6c53f1f8521ee199833915d90d4618a8351069e074443d4b8b8cd219945784b899216161a5c3c56101792e161da959c9707552c9678b738c3611125aec7572a8d2c66520816314bd2c5630b863c962719a43328bde962349445144b0f86f6160c42f8588961b17e4a7d4af7816e02941774ae1814e02ec2794a75a77247f42794a71a0ea1c143b64a618b2259fa2afc55f0b09255e78c901102ee414a4a5c33d15fd251602195bd0c79250e0df81c513f124fea3992189273097c15780a71f81235e2d992ad11ae579a271c4e309a202f249bc0a90172077a499cb03066a2f6a497cb05066a2f72491c33b066e0cf456f4919804e005410c48f3895218cc27488df06f923c60ea93408d9f19a43674897925612b4449415782ae056c01f914e9127150429dcfc301ea14ea41cc4d509d202f2417cf2b082d2096009821306060114a8b4821824e0cb240bc1c900751d5608687548fc30e2ca0d47cf8be64b723e3c66f0c7d12d642384b501791dee07a81728ec71d5c1be4755820e00a2390c4f91da91b4e24d88470da51c5633292748d9f199461e466182c61e2232ac7e105fd183e19d8f288bdb03d408745159d0254dcad88227222113de7e8912c88bb137c236445b8886177a1b0c2430a2909ae2a78db0847f0714089c0911b25028e2a28e528077044c051823f06c20d4c135845b23b200ec58d87b3197202446718cef240e4d344e781271722050c53b85c7038208747a696071dc10e1630885e909ed08fe1b080a304d608fc089c36104d61ecc089419b8a9e13f46d841138076066c6718bf5014609ac90389cf02262e4466e81630eea3342192c3371cf90be698e86110df6471498a419b80762fd4675836104d615147298b9116360bdc1c2833519a215147429357197233cc1218515064e3374390855d0f62066a01dc2f904d60c94059803b08ba41b47eb8393067a0e5458b445d99ae1174588403b84d6028c9038361064a00ec22d8353065a057c05985231fe223ca17cc3250cb202cc17c8b1488b71ecc2a2815923b2116c0b790c522e9116e1a98563294219ec316837c885b10a408c821d1f510c961b080a3007609ac11fc5f526be0d4c98e8e530f66481c8e885c70afe4ab2089c54125ae4f940838fc28077228c01d8beb01460d8413580b3240e267c0e0865f1fae1f9419e878f15c215dc2fa82e50972171c322403b8bda00ec13583610a8a394c19b8e8526ae044c11f832505ee15147299357047e116c121842d19ae117632f87dd0f2e3f7c537445b8a8a4d5c32f87dd0f2e209453a442d8aba51acaf2815f083e0c9c9f192fa864b15145c08b8d170e090c2ae946b2bca057c20f845d25f508fe5888b19159a1574a3595e502be107c32f87dd0e3a1eb4192924b29c1044e7298337022608fc2168cb1199e058c715842908b910b617b8659016613f40b1842d0cb202cc676858b282909061218ff2847f2e145c08b8d037b058c27e8714822719640598b0f161a2c64566816309fa46342c6860f0efd00ee05185ed04d60d842a28e5315c20cf45f38893112e18849038e8526ae267c5ae8be317e20464048858d02262fa42ae946b2bca057c5f7841f08ba4beca70865f048208fc2ff87dd0fb619ec3cb86d70eba1c443b9833f1fbe16640c3845b062648041cc81bd0ec600ec32a41138232224c44b80b302262fba2f6c8a317d9145621484fd02c6455c29540a38a2a33ac32d80a3139e317c13580b302160c0c0fd833b0faa1e6c9b48cee8a2b20bc05189b518b21d54135449b8ac640fa24ac163260510be217899e85f3562c998420582161b92051c36104d6028c10282f919d6317c67181bf0cb602cc24a8cd119c617d44048e17256a33cc66e8cb908524eea17cc205025e028c0ee826b05f2315c0e08c5718a6208462a854120521b3a17cc33b102e06fc0518cdf10720d8413585f51c2e33544108cca840b028c1028ce318be33ac32d80b305f2125658d92f714ed0be6051820519c633ac32d8bf512320d8413580b31ca615042f68cdc840b081448c8816840b2464051849b1711066ea0195e4814719841358545025e0d84729883501463a149af93570336317cab181bf0a2a33cc65c8cd1025e337427e842905f2057c102811917210be63bd852a840b0cb43da9271004e112c75496071f25066e2a28e53106a205a089c4fd0852163432d865f0fba1f943cb875d0efa1eb43e786cb1e7a3d1c22d918d1efe1754a7082f905f6)) (q (ReplayFast.packedGroup 6 0xc0c17f8c6f14b6053c41684db0903150c2408e3f871e1052416c393105a0f5463a821d1d6d20b62fa8415083218ec850829a8043197c3ee877d02164f5caee80211059320e0c0857680431e5c0108948989f093c5e4c3312b5643124f1cb85109e567a403c50113c625344034b1395f652bc52d4947928e31ca46ec137193922fe45f88dd15e331e44fdca5b292231d24dcc7691372278e6398c8118b2513c63249b98ed21e5c4a38fe3100d251e630894718a1266632f87dd0f2e498479e48a798c64dcc6364837a6ce318a416cc65192a32047478c8c899316fcabe436b87461322139c3bf2195071ea488c82824f09cc0938a3d16fa266432f87e70e760dac56c9265038e0c6c5dd436b84e6049c5be836b048a2db21b5c273024e266451e8b7d0cbe1f9c39d831713c620b419f82d317920bfc180832d04263dac2f6412784e60c5c32f87e70e760dac4dc8973106e263416493d1067e0d044d782ff1d7e313c195832d055e049c453483784e60dac18b865f0fba1e5c17f81fb042a280c9b48a0686d7197c3f3873b04e60c5c1b5883713c60cfc1a08af113f62c4c7654af19eee4b6c5784b1386d620dc4f1833f062e27ec7b182ff1d7e0c04627832d020e02dc093901d0b4644624fdc31705fe0c04195804b0d3120de139836b0cbe1f74583883716261964ac5483784e629941b58ddb0cbe1f7458386d7062e0bfc18091dd01f6057c093883713f63bdc1768ca929ce0b347da49fb93f6061241bc27306d6376c18b82ff03f64f1c64f436b8cbe1f9c39d87dd04e60c5c7b9836b1eee20dc8678ea91eea3d8c71f8c1326e63a146014f6384e63d8a41bce3f106e31227bbce3f14a53dd618b82731ed50dae7b9831705fe0c04109836b021e03d4196833f13c53d8e18b8f6286d70c5c1398f73060203ec17f820d042a07ec75f938f1ed60dac7ba8dad0076172c03c90629eeb2ae4af8955e86d7197c3f3873b0fca1b2c4fd81dd1e4257ac0a0902104660c2c1b54f7384e6197c3ee831705fe085464f81fb0f2e4da46524f6b8bea4d7c7b1c9fb20292c169e8949306c920562848c1284e72c0413988151596563a40acb0104e60c5c32f87dd0f2e0bfc0fd82151e7a2dea139cb01102a09cc5824f61877e4d72582c65f0fc61e9c3ee86650cb23be4a48958b1609205640a82732312563a7adc119143909ce79682729e9b0b3487b4f2d862e433a650c5c9226509ce13988151602197c3f187a719413cae4b3904112c93bee8208c009943328477d8a629e4719643c84f2183ba258481b4f1999423beea488c9c902b2c0440a4ef78be24d7c7654b018676563a40ac317102a433c3328b011dee3f5a580c317102a433c75a8b009def248c765cceb05fe0c0476587b49603199418b8ef703ba19947f88b01038240da77cc6650cb2562c50a4ef792fa3f5a765c2170bd93b262c88e63843a0f7c2dd49b785ee588240ac273102a2c0cac7481584e6197c3ee87690cca0c5c2fa89b71cc64d7c40a8d931fad205632c82ff0602394c10980fb0a7e043c07a832d067e205471989ef13c70cecaf648158cca20544f14e6384e60c5c0ee8e629d7f4894b1249b78bea197c3ee8769136e3afc9af8c731e6a3234761c53f1ca53afe18b81dd13ee298c17f8c9d03e608748104eb392463f5a139c31704e53ac64fb903895a32b447198ad49d53280c71f8c3c9d2703fc00c8f289d172d1ca818b229d1330f48208c029cef2c0c7944e718c02409a28ec51d07ee39aa6e6c39d17bd04de27c81368e9b046403a4521825204ac9b89271004602dc3a643099c12373209bc59121e60f7c2dd83090a4101d67ec812b281a01d40d28f791d0204dc82a4389871216da733c7dd18f238046504afd8fba31d464e8e011905181eac58afc8443164430382209cc740dc4fbc9f71ec6325272fcca100b632022b1c4e50ac5059e00e81668abf14fc2af48eb866623aa056c3530159392e199967099b716fc66d4e498cb25a22721c6652659390632d949c87c700bc1f14e3f866657d244ed38f1139233e04488ce926b199449a436986660da2711c65b2b9d22ae0ca92c8865f0cbc45544678bde119a710c0cb2ad9000e155800281ef0cbc07b48b3865e22ca70ed121224a0fd48974e1b866e5562709d3f70601384619e833715e1381e19d8e069c1f38046ff497d867a25f2565c33d1595382619e8afc96b70cdc5ad4e07866e2f52701cc7726ce3212700c4f9295537fe19e8afa9bfb0cec19e8af89bb70cec19e8b069bb30cec19b8bd0912f224c22380b926b6225a1e8c04d07a1375e74b8fd69b5b36b49ae459f83f60bf42cf4dd389fa583a6e7d0131ef205d482a4dcd9e5231b2439c35b06b221ca6e4cd1f023227926dcd66918d936d6334864d0cca304cb1b89ae9b6707047b44dad875e1d543724da1a8c6104a6cec337067a284a6cbc33b18f12bb619b833d15d9364e19b833b17b5352e27c960f0fb933c6640936718e533b619b833d15e533ae10888ec97db4fdc372455ba0da48842ad8bed075e111a674c025088d0bd619f82f504f9339e0ad80f32b7533966fa8fd699c3286c3958a5a99bf1994006415da5ca0df2079c15d01e6056a2b1c5632ca5336e1df944699b30a7c9e24cd79852153c60e4cd590de0a0cad5416786560cb412681670179334e46e8215020a) (q (ReplayFast.packedGroup 6 0x34bc3b4880303f60c0c07d93671a99024e19d865f0fce1cec3ee86d7038a4c241b68ee5067e0d0c196815f030a4c1c07d8033060607ec04982d3152604c455c4093889e099c06280930d4a1c3c34f865f0fca1e3c3f186f305ae15dc8d793ab00ae014c11c421b824e0ffc2a4810b0a1d002e09380cd07fe327c005865f0fba086c63b81319fae04c4401421b8fba1e5c58081268017326446a88d1025e299432f87dd0fc61f6c3f287970ed21bcc388878f160231dc9a583a70736380c07d818101fa0c0c2bb91af03f6124c8cc86530b1e1a040058695242e08ec11c80d304361aa4760819f061d2c062a4810b2aba144a1ffc127019a2c0462983ff0676197c3ee87691fae3164326821506060bfc07d814d21960e4c283801b287d316619d8fd70c9a085432f87dd0ed20c0c17f80fb029a432c1c9850718b10ffe58080cd0cbe1f740938c5306761da41ff8d0f19f6200c0fd830301f64d9c68143ff9602033432f87dd024e314c19d8fd70c961964aa987e70e761e5c6318c6118da14fc7618c650ce20c0c0fd828b2be20cac55c83ff1b0531b63258667287e3cec6b24c6581f61da46328d3526ce3542632c80303f60bfc0a6801a98c7304c79d8c3c98c303340938b0118a6197c3ee833b1fae1f943c787690dae318418181fb2be235cc69a81c50aee3b945ef8457067e517c9834c618676049c67280fb029a006462ccd2f038a36fa629c94b0676042c32f87dd0fbe19640f192d71aca0c0c0fd880298a34cdc4534b0198a20334093894b160231da628c0cd18ce327c066904118ee049c32f87dd0f2e042cb288b1387264c12580c65f15fb1f743b488cc95f3410463b4af18202024a4fdc16b13c6213c2d292a5274926e610e8ee093330d049368fa49297042c9a4494782c62242301c493018a0d1430148bf860603ec8698508914f08544a34837842a24846678303020a432c1da80292caa313a41ac32b105b4c4c33d46858a920f0c289460386861a12184c1c529fd033658080cc838f0594983413787262002066c0cd0c0604dc16c8665024e197c3ee8769105a071c18488371e5220d419e944f05e22be241bc6651bfe3f5a0e3c82d0cbe1f8c3d388bf038d20b632f87e30f4e1f743b4882d0cca2bc47949189114e2f3a416c82d038d04de41b8127019a180c46e865f0fba19944a583090cbe1f6c3b987e30f4e199409b494b8cbe1f743b48ec30c0e22fc636850501f64d2245fc2150fc61e9c3ee8769117e251e8f183932bb123762f884e50b7e120493b926f246e54c4a9288c7ab6e4a5a41bc6030be24d7c0664807aa4a47ccadb873c8c07201c640860318e6197c3ee876926ce1f8c3d380cd0cca196473b8a631e3217d47618c8d231e1df4632959b02fa5102403c58d0c06199432f91990fba07ec4038b13061238d484048078cbe1f7430180cd106e46443b48797100e251a41bc58d233207ec181940f0c06033441b8c6d074646446314837824e0334301865f0fba16348cc81fb106e03ec17f814d230e197c3ee87690cca3f5c9b38d970cbe1f8c34587dd0f5a503c2c68c610ba231d241bc0fb0efa1da42728ec30c0e0bfc0a6845d0b0e1534663941f106d181e63e8db88c07033416cc205024d033606686650cb2197c3ee87e30fb61e9c3b982d90c06231c30381379fae37fc41a813718b5231e32f87dd05b2180c3b488c718da233610a8303119703ec28483932195231e16c85f9042a033432f87dd0c061f8c3d388bf21a63eea45fcc5118ea3b2452d4603824e042c9a4877d0cca19643038fd72692248cb05938f060647740af91e9129615040b59519109d0b66066865f0fba1e5c45f88cb0cca180c16c8fd68c07033445f865f0fba1e5c46587e50f1e1da409388c70076399cac789b90bf6172c3018c9519e2130c6414603a266099c32f87e30fba04bc2c691991c021cdc0fd8c710c06130c1818787029e388474048cb98a632044a68c6c918f22fc06686651fae197c3ed87730fc61e9c3ee89b9118e316446e8c72918f197c3f2878f0fba1df47008c712c7e31bc2a18e52917f03342a9c127021619942a98fd713322c0a2a9c127021622fc2a9810b0076197c3f187a71332397c64e48bf933232022a9c1272b1e042c32f87e50f1e1f743be8999192a58fc9588c8c85b3383c58140cd819a049c32f87e30f4e0b642a988bf038f321c0e38a5c917f197c3f187a70fba19947eb8769105a462477c88a7a922316a416d34901f604149b388be8aa7197c3ee87690cca196424086071fae37fc8f18393268d13d6752854a8903248466942d9819a049c110c10b2bb5033633281270cb2033432f80210fba1f8c1108c81190e181c45385fb0e6e180457e42218042197c3f2878f0fba1df43b48e672b1e088464a88cd19e22c0c6c9963f01f606046678c8d060646bc2bb948d041a153425c8c650bf6150c27a92430051088632f87e30f4e1f7470089fa819b199409386590cbe1f743c880210cbe1f743cb80cd190231b470488a712923cf42fa84db072607eca5582ff060631f40a78480819b008419e865f0fca1e3c3f187a70de61f743b48621105a325446588c719e203ec0c08303235e15dc53181fb0aa6154457e8221043a08e411b80cd05b120b632f87e50f1e1f743be879712923cf4700839303f631c46ff963f0bea) (ReplayFast.packedGroup 6 0x80c0ff8383055a181417d81a1098a48e21ffca0d1af6356447392d71ad90f6619f8f85291d0e9e5038bc5023235521cdc3150602356407d8389a40e34fc27c83450f0a312a1a2c669066e58ea1a1cba51526087469c413f99560bd409f430f862a0754673800685eb0c5465042d9a23e40d40fb8fe705af39a41fb9122827f28346798ac700d204fc740826f92b201e4181413f97962b1c6798a0d1b1a172c1378d3f027e35ec9af85a310fa0c0c0948959209a356209fc069098607042bb878d0d8e04fc08c8d5884df01a40938d170bee05048c78d7a824f12fc0934239866e294a0c5c6ef0475050626181c100d203fc2bb9499028105860f982fe826f58348134127873a03fc20087510a11034e87185d10c020e22066c4df08664b8a049c1631919008622884571e25002e00580210636002c0108b7d1776071409b80930e162e9432f87dd0fce1da439d88cd2ab62b62049c00b019a00840938b7d0676024c5e040cd801600845dd812716fa0cec0e28137178203345d2844f04ce071419d8881110a197c77287dd0fca1f9c19f86d70f1e1cec2bb857106da0a8406993ab0d3e062c0af832d2ce62db2066cbc11776042c5d591af0cbe153c0668bb2826f002c0108b7d1776049c5cc813702c22b640e2833b26163b94aaf93e1067e19a4aab41618cbe252c57e8ba4826f049c005802116fa2f045cc9041174a042c5cc9041174a0cec7eb865f2852033609b81608043002c01080cd04720404332953304dd08e633282392abe31445bc426f8cca08e6aaf8b768437492404a84e10b1107ae27c941e8043563c0f580210016464408041eb8cca3f5c00581eb06762dea0f5c0cd0016197c3ee879706762dd4ac48b76819b0b64010c00b024e033401081eb0202563a0f5c665106e04c47eb418b838a3d5457881868043563c00580210cbe1f740f5833b16f638045bc40cdab1e197c3ee8769031603340058101119a07ae19d8b768317563c066800b024e252c080413186762d6a066c6651fae002c01080cc82030cec56540cd86762dd45bd904116ed008619d81270042154a04fcb6116d241045af400b813e040417881310202002c066818b0cbe376c32c87df0fa607ac176866704360b246f3421b8cbe1f9c39d8aa9158a006c0db872a83d7197c3f3873b16aa2cfc2ae8a27160a0b4c19f8f852711062e00580cd1bb6197c3ef86590fa6192c09380cd0016027c0808ddb040a197c3f187a70fba1da446e80b3031637345418d031cc6344a0c5ca931a3e398c69c413182620404178809e826303340058ddb0202027c7eb8b0718ce0244647853f1d9e299465482ed059a366cb0387290eed040600580cd1bb6027c09881eb03161c2c32f87e30de61f743b48101168e2ac4697821b03f651bc6bb421b8bee22fa080c70b0cbe1f9c39d87dd0ed217dc2278239117e47740af8101271e197c3f3873b1fae199c0e2872b24ca2b1410d8aa88203197c3f3873b0fca1e3c3ee86d710c207147aa9543260e0db477285770202180a11ccb2b17de2a4a0f5c09f0262002c0668127160e376c0f5421b8bee150c4fd41eb94ca197c3f186f30fba1da42fb8fd7191e150c7678ca9059a4f5c6528c77043a22fc0fd82368263002c0668ddb03d604c40c5cfd70cbe1f9c39d8669171630dc0e2926514a504c604f80cd03d6197c3f3873b0fba1c040058ddb1fae04c410d818b1562342c9e882c901220bd20c5c65f0fce1cec3ee86d7031603ec18191dd02be08e20c5c1c524ca33040c5421b9fae197c3f2878f0fba1da45a38b23165607145ef8e8b291a0e4c059934716a904c6093809f019a197c3f3873b0fba1b5c0058beb23ba057c10d82391abe342c04881308473071498392651981086e9eb8b3e83d703340058b0718ce024464c8ddb013e049c532865f1fae1f746478769026231dc00c8dcd28c203ec62e8ca928b616fc04e8d9e8263042c5f593cb100202741db8ecd1b3d027e00580cd024e027c0988ddb03d63f5ca4a93d71696197c3f186f30fba31941818d7f03f651bc55c41eb824e033400581311bb6197c3ee8fd71006199c0fd830305fe05340f5820100362aa20f5c01b167d04c604f865f0fce1cec00580cd024e04c45a58d73038a499455c41319bb6024e32f87dd1006024c0f5820102622a4a0f5c1311655071e3678fd6813f033464f800b013e2c1c0938ddb038e31dc64284f904dd071e08583db14ca0e4ca6d409f819a319c04f8af882c31f743ef87971c81027e066800b024e4f5c6478ddb1fad024e08583031bb607ec9e3400b819a049c1ff85fb001608544a59349106e03ec86583930126197c3ee87e70e3a1da439d92731029024e4a58c77266e232a005c3ff0bf6463c1ff8267019a049c097800b01260cec10d865f0fce1cec3ed87110fba1da438e809f1a5e30dc17b8341112208b47d2830f06ce12140b081eb02ea1be49b383d8813f197c3f3873b0fca1e3c3ee87690dae0714984836d1dca0d141a18341182622a42bb91af01a64eac249869f013e490461081c50aee3eec9b3948725a203f40e3421b8cbe1f9c39d87db0e221f7438e85490216577401d821b297e17ec4988c3705ee0d044489273061e057c10681111235086e32f87e50f1e0714a7f85770986394c6244093801603341ff821b0676197c3ee80931ae6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x279497f8f672c66280c10a898c88671c847bc442f9c22375a1e7c09509150a964f28a0313e252044ed41e9a9760f3a0c9d223244a0de2093c35f027d020617a826f024e0bd42e48e8106be1b1c2cb8ceb085e10cc84282ff1c5a1b14040826321d6081c8888375044e4154a9b8963026a01d2040c2ff1d024214017805306be1b1413190eb0102081c0f4911106de0dd4113914720aa54dc0c982a50192082c58886e30f0e12ec3534433885e1b1c17a85c91d02085c10a85a7094a0bc421984cf23c20f2c04e95a71fb23de41c58f1b22e204cc38795652352407421244a5824e0bd4363842f0b4e19c410a8217072633ac2e48e810cb2199429090eb269a1294899865f0fba1f7c36187690d521c848f189c2894b12945c2847308d207248b8941b09e112961e584ed07160722217c6c70b9216b436382f50b923a0410b8215085e0bc404e8f1b094a44cc17e8f790e42193c4bf442f8d8e085417a8ceb024e172474086cd0a424d3489982fd1ef210bc390c13300e91c3e8bb81c908a626fa290c1430a42097c8ed90c91fb20abc340914706161bb2278c5cf22f912968ac8e81023e0fec8bb92a7094a0094278810f01ca3de437cc17f20a91b3e366803a8d8f049c17a85c900761b3c366839305fe197c3ee87970ed2252436346cf80761b3402783c9079e009c1c58219039211cc8dd46cd9d02456408f83fb1fce45da364c025002a043a363c30301f6503428494891fb11b1618187b5009a17b2361c7dd0ed21f7c28486a99c361f4a352c8a3067a25ea34fd58b12fd1a1685983f721751a0605380b703b5194e18a80dc8c531804313437799ce0dea0d8cce703620dda302cd9d1fad037e18a913280ef0c1401f91cf00ee037c1bf460383b602dc17741b182b606c439e40dd81ba4f521face5b1cae0fd472c405d80ba0fec1fc90ac80bb017485c402d805a00ac74c4583a11623d484b403180623c1a253c3752ad2129c2c144b18b02072425895c888af115c2e545d186de19ea2d0d38f101d154e4bb8aa3147e13dc08c8fce89ef2a8c1ef8ac289c3039c91744c592ee2a8c51f81e1150d1216258858088af1684338445192b201e41824261823e07242768475256904f605d813c846b59cc3f8413d815247449ed41398eaa0c02093c2610272049c6688cc5139e03fc42687710d9a114453b843317220464793813d2c120bf47d08231046a3eac1138fb688a3273c6688e1329ae2e42219c12b24e206cc05b80a50172073c1be85872b860bba1ffc11915450ff608c8bc2861f348c08c8ba6824f0c3c09c812719410c4e54384291555049e2e483ff19d60bc4114881306260ff48648075024e2eb46ab821d1545049e08c812687fb27b450589df13ea0f7c25f839d07f90ffe2e4831307fe01d421981791aa510ce27c8119275e2f0a1ffc9ed27622812189c9e91a461d345d342d785ae447a187ca0f1ab6350407f884d0ee21b345e68ac9023201a409e4127909a1db43d3805b172e28ec034812683df1e843b3417981fe0e8492b894c827305e409c814199a2331467189cf1722070442680ff25c104e61878665062604e41be82c303de050433284f9275e0ffc4ff8ab50802213407f80690ee21b3409e43ff898619749a9862908661f020f7c9e91a6207041ff4139861e06dc1ff814103de27fc55a8401109a03fc03492ef027107be27c93af0cba1994261857703de1e2c219c769289e19742b7884d13ea28145f189de87ff27a46988d23174e2a5c261949a86270c3c19f837124e20d4c18983ff028327b46a7814115450ffe27c83ff13fe2ad420080ff23f6256479343ff8cba130c1ff81410f7a295a1ffc65d1366267419b83450fae417c0ba9644862727a46988c1703820cdc6de905e861f2b2467a8d7d141e356c6a08069038203fc973884c82f3199418783ff02f20dec8e880e303b602dc0d488fc82f30c3c6648357035a0dcc0959005206e3ef42158313198a273c0bc8720885727b40e08d4e86271004261912d062646e4252953c880327fc08c8bbc87ff0de41bf835523a20c4c30f84f6861f283c6ad8e1329ae2f32130c261062a47bc18791b301be0c1408480768737090c597434798822f0c1a38d6684c30c546f98665210e1e14130912d0736338c6988d79177a353c61c8d7d0b22180427c83df05ee42aa1cdcdf30736130c5fa8cd1198a33bc7868b9084c30c5427683130bee433c05d84a30952098489491350b9e43721cdcdf31b162f346ad8d411e1a31321c1d1351cd243d48528efd0556032c45793ee862710ac868837e85f74d9c27c865d05ee1e7a15ac5910c021ea209fccab027e080e1cd8ac7141a35645e581191b1a0ad469f820317da362410e8fab1fb20ac42e18fb704e60b345ab4203873628346ac8bcb056a34fc1018d8c856b04644aa80ff109a38c43b8854d0d9a04ec0db81c11af6161c26984e7114219ec1be82ad856a187a101c203141a35ec0e08d5904e60efc5ab833d055a03ec34288011a2e35b4a46909d23d50ab60e0811902761b1436186cd0dae1dcc3c9818523d6487c0af961d1ad9080e6c68ac71b122f2c10e8a0d1af607046ac811912a625446c285c303fe04ec07d83ff18964d3429081431f5907fe2c5821d03821b1436486c30d9a1e5c3d387110f264da47a3948f0b760c44189921f0aee) (ReplayFast.packedGroup 6 0x1ae040801d006223b403280352a22035ca9b806b02f219142f983c90d4245620bcc0310102007401a80d7031e0f240bc92b2831f00d406b826480d7007401a808105d201aa06bc01d1f4e0202035c03b2a6e017c0e494e503920fa48ac86a10be6120c31e95b90129017e95d806b1fce047a01ac031003a23b402f803501ae0bfc18187b51fc20506844825f02b21a0206bc03500eb017c018801d11da098c03a8375045201640928ed324920c0a034c0d712b500d602f8031003a23b40408075006a43b4033c2e106de097c1954065844e49141be4035835202042e385f1006a0e0c1be405980b24fec727823320d1016684c968f20b500d600e8303006201d404085c71d9e0ba400e805f035223b413185f10c620dbc2d78fe529ca0e4c114859701f6503402684cf021e0bc4901846901d203d40c7867b0a9a00d425281410cbe1f743b485092c962e8201ad0e900b2032c151806903ce00d4092847905e60194033820b0dc64edc35383d7091e459223cce9712ee25c44af896912e625b44ae896b0cb20dce2c882f7213d04960928a270b22289201ac34f006901a6727907d07f241da01ac37300d24fcc73d8e1f1cf2034401a965c86e7262c10e8978869f073c11882f39c3e09c473041cfa0b63b74138908e8353171c00e803101024a9431a85af02f311cc2678302824b28ac50e8a131422286c32c8d4b0cbd035e5118a2702f2286a03ac01d05fd017e018801d11da0204a3885f52a2a017c06b82ff06e2394c03a931522c20c0c19680f50ae901d606d91a90249017e040801d006223b4a8883532639007601880790062020400e805f00ea06a41ba81cf0c860f4c42d941b102d073e00e805f00ea00c404081cf280e00c402f801d00ea02040e782659fce07a608f803a839f013c0f485f11d9e036c8d4847328e502b60d380e5015a076a0d4c05f226501d602f801d0062020417292ad041a084c2fa82651ca5017e00e803101020bcc23c805f0cde17c42f9885b079201d41a740b38b1a208a03ac3eb090a474202fc47906e6020401882f300ea007432085c719d6017ca3c8fe080bf020423c80750c824e8c1b9803105e6171c2d2914b042e0afc17e85a1003a06dca918653014a073c0d281a9012a129402f80b30c72480c3274653810219049d1914b006204ac32984a50d0a02ce9d1914b2c0e02cc0a0867300be18e4302468583ae2232329d14b006206dc178920323a21a048e184a510ca017c31c864f948629bc8ff8a6a80bf39ec7328e6f1c5e387c7308e7300be39fa31cc52104661f62290cf4b02663eaa23cc01d06e60dc401880810c6a18bc072802a86e7020401882f306e617c45f94373810200c400e807506f2069c1b983838cea19021b9c63501b50d3e8a5803a84cb46a453480e501b647443408ffd09de068c13281ab23a9036e8d4918480eb0074018808105d20dcc31b86310057469433d401d8062020400e83830b4200ac03a837d24e2182c06d834f07a6190c42d941b055502b626b80ac869f0204018801d07061684015807506fa49c430580db1fce129408f804f03d217c433a863e81b70df4956820d042617d472985b30952036ca8792a3052d036e2fa834f01b6194a092c47928e501d60158075002a013c10b811180760fb408f4075805600c41c1801d00ea044404082e5005600c409285f10c7a4e8c155c1c9094904461c1836f0102007401580310c7218cc95d8111234e19ea088cfe70c660dbc17482e50556047c252807580ea044430542ab88e6542433d402b8c9e0204018801d0a420df4938860b05e60bd401585c70be219049d1914b094900ae0408031003a14841be922524e2182c17982f50c420d7c0a984a51fce0aac0158e451c3e05fc71346538ffa10920a9c15324c514860188383003a0204172836f0c6218ec290864f842e171a290c5210c1606cc33d452185ea12948a5924d0cf51296059897f1fe2273a1c1c301003b020401880fb05fa012cabb8e13280a0dec0878bf3004a3b2c1c1801d244a578c22e84cf07da047c290401d810200c407d82fd009655dc709940517e6043c0128ecb070603d400e837b2bc63b3c91283ed094a0724290c963139221444c944a585d2217c03b853d0a9613440564383858607ec31d82f507da578c8a589cb138627044bf8521133d06c62c6967e82b710f429e412583d21b3a018c315006244ca06ec8a511ad01de231953880630c5401880dd00ed01ae23983c880630c5417f831506020c54092837900621e140d6403180960204092831506f20dfc91282f305ea4924a8691dd126636740188fd714ed00c618a812f06be40d4a8686210c5e0e0a015d043053e01ac0158030824b0c54180808105ca0c540ad81250361056e04082e5094a488c18a815b01660dcc45e8b911fe22b32290ca7126cd12ee47788db1132215c45688e4894b020431d82e500960bd418a903485eb16940f4426d81861b7a02fc26d00bd0b6e10e8cb685571a1472e40cb9cba42ec1fc90c280d7032c11982db0e1a01aa151c2a305560aa4870408181020bd413743f5862a194c03b42f5862a020403b86530101017602e83f4810302041af82f5094a23b42e48e81226604fc28a8973147a2a7c03a81350e42591a252c08105ea0d7c0fd85c91c163834740913305fa04fc7bc87211396)) (q (ReplayFast.packedGroup 6 0x47640ac88e880b7154c32f87e30ea61f743cb805b0bde36740ca85990c964b620cacab715762a048bf8a9c80b71f8c3d387dd0f2e016c7a38949157d016e55b8abb153a016c55c406581be007403583b70b421d541e180e3240e1b94276817900ca45da071c5a10b9616941db87550605037e06f85c90b5a00ec06ec01d0e3200749ae84ed01b9037e03580ad85fa144400e406b803a481c228806a80cb01944fe84bf13a901ae17f806b003a32849ab80e3003a02b4650801d00d617a49af87b3240e037c0ca93390b8e08444968cc904b9069e1f493a3129d065690387b30bd24d7c06f8611262905060a182bf2a9501ae03582fe819b120c0a040af85de0d541bd40a39d4e301c5928d090486058c7c1406b80d606540d4801d015e069c051804f0a8a52f4180821b0be6385c06641ab920a345a0d4c06b003a069c0ca80a300d6007405781a70a8a52f42e5867108ea12c401d41a7803a4d740574195a71e003a0c7c25f04c6029c05b80bb113906363439258815f02bc17f4153931e2d0c56e8af51692239c59c4141920a2e6a06ec5c922b23a041fd9176815f037400e87b300d602bca5e8ecf01c7142c18040af815e02b400e40af81ba007490387b300d6037c2e385f10b4a385c288810701c60fb4427914b015d038e00e92070b8e169406e87b300d617c470b80df1c26038c1f791d12bc60b6425240e3a2960e4422491d12bc6129206fc6350c7651cc06d837e81bb007403585c9015a539484382110e160edc276813903923a1c057d38f097502b68f286ce814708441db813880d70bfc00e806b01460854843406b841a0074903806b05ca17d4a0295e7034e1a048e881db10ca039414b92910c8101ae1068215003a171436794e50076072427685fb0a920ecc057813880cb12f426189dc80bf40947d590bb217e431c7fc856d0a3614946a140359f323e8c1388ea0803b007413783f5003900be8bd94351e3644448bb90c920aa0654249807d053e015c136401d803a00bc01a834b005e019401a806b05fe1684476801d0fd217a4174822706de017c31e93a30c2a07240c68e810a2a42148b591772192451c536883114e60f841f1406b806a007401793570bd201ac05683750f8e19143098fe70afe11cca9a81e8815b01ac01a8065003a00bc2f480dd01be1914056837881bf01ac01a806501c600bc06e801d26ae17a49cf85e1274618cc0e480de80d700d400e802f26ae01ac3e380778cea0df2035c035003a00bc17282e100d60dbc308807681bf00eca9a941108d2542a03bc5e90c7a01dc19688550df501de9ce954b00bf017c01d406b805e0074308802f003a17a42f0942d273d00d600e802f006a01ac03b4035805e00743088065003a00bc01a88ed00d60df49ab85e90c82047c18188ff2a2a0d4c8de406b80ca0074017803511da0bfc9ab82e50c620dbc08f952906060cb40d786fa806b00bc00e806b006a0dd403bc61126ae17a432080e5235201dc4a785c6806b0c040358065005e00742f4803506f2069c06d93c8806b0b9401a406b805e00743088065003a00bc06f82fd00d60df42f4811f0c8207d42e38215042e4db40a9842480d7019400e802f01be0bf49ab86310c760dbc08f939f0d3601ac196860b02be171c4a7841f07d214c48a589c5139e270427d93010a55047eaa585c681bf50141bf8301006b0ba4b04804b0432043c01a80f523b24e7a032c0df003a00bcb0283150bd2047c0e881cb0602012c03283790b8e565430a85e1204621d2032c3150bd20b9431885e1011207d434c887900ca223a08fc3150bd24d84a02837f06f6012c31885e1011207d49cf8699111e0d44032c43f129d012634c85e0805f0d7c024806511da17247408515210a00bc08f905519420dc41ba914722220a8410390eb028643240a0830b12223f620a0c223146228fc51a8a3707423eea08fc0650b92012400e87e91d0223b428a8e0d023e0c147bc817912ee25bc0c092d8823f03ec9fb8fd9026a25a44b3900712ed035eae38b0c80cb5814024c01d0092172406b80651d7e038c17e806b1fc20dc41ba81412a6a539402480d70b920194071801d1d7e0bf40358fe106e20dd40a085eb0356068c06d81c9023e05e62198e80828348448648e811fb23de478d9111228e1c8406286a281c70c04025810f01ea476206bc5c90092007406b82fd01c60fa40a095350fc2253a0a0d0551ef205fc78d804724224b1cae9809c823f00ec10a84a481c7007402485c900ca035c17e806b0c1643b41b7832b04a656fc07382aa81af50b402440818cba3e6a035d271104101963c28049803a17240248ca1062a01ac10882150bd6019412e82bb0d02177c994888a80d71724650831500920dd417e81fb1d0244447bc872100d608cc0f990c880eb038ca9f406b92ee257c406896e8093172400e8ca105fa0124108821500ca54a48de837c80cb54d42f592cf1ede569a024c03b20aa3de40bf8f1b008e484402485e5258e17bc04e404987d2012408f4035842a4afcaa54031843a32fa00ec01d006200d44ac8302806b00c400e88ed010200d4032806b05fe0c0c7f081ab02f20502035c07500c901a65088f5b12b50196018801d006a23b4040806500d60bfc18181790f6a019c06b80f506fa0b540878329008a3b4c0348a1682f34ab4a8a88ff1ca5) (q (ReplayFast.packedGroup 6 0x4cc74c43b7876e1d5242dc857170646f412e861d0cf5215e33990cd0bbd10ce222956f0865215674b813488b74cd432f40898bc2022422d8028891f17a4308848f10631904a94892c90470d6c43a44d189be13444968821a73a46f405b88178ad21bea247d5fd091d205686684450cf602e41ae43fb87f61d521e2d1cb07891e863d087d6901f0774758865f278e1f743cb887b26d224ba3c3c6690f0e30fa406d2d528d5131e759903b098d20066fa8eb28ffb2ec44028ba88e43248c791422d8e4208b2263c6690cce0f5c5748bd7098e309a3fccc0b20822fea3f0c34117711f66619954317b51f165ec8bd128262b7a3d4c5e90c220d2c31e9529004e57f23cfc2f70b164ffa3c9cc150d0a14123c6d0412c6e26823c3cc05208230523a9c55d0a7e143c344475198b637f4581923509e11d364c28e3313051ca64f5900713cd1c8e57a898f11d62ce2390c23d2ba11c6619e833b16151c3e3da86ed21891c3627089bc8ddb02dc12f95aa8dc7227c5ee46df8746439479d46d58cbe3f5c3ee8b0326c6316a368c3390f8914962e585248d8f55ec08746c59a7e2cbc60b8ba7022e31ea360c0910ff114567ae85148d4f0ebc3aa46a39b0e4e2c65146a1859e3cca259c7090966364a342cc1501fe26c225dc4bb141d172e19d8caa866b0cd42e54653a7463f9c31e45bd8faa234c2de464f9cda45248548003227d190e27385888c6b058c65e46159882090c5a645c58b8a301a19ac33506722f82309cd41001a356a2eec3392329172e57a8333161517166358b9b164a045c68b45bd925e16deb358d888b37162c2db93650b350e6e69f839b182d16ce07084f28b5b177413140018cf200041954599836a55e22bfc4430721117e56e8b9b177a2f0c04884c108bd15d66988d41098233fa2b6c1630da9145678091432282595c7364295ab260a521cfc39f0a2a34da2a4c89102c634aa292cd3f1a2e50dc6ac4515873a0e84688439f873e0e8467f405ba302016a287c53f248513c619d8dfe89c307040df8c9a897f162c25344bb979a04646ad44b3a0823762258cc071736342498d8c6a894f196c8fc44a5867625f2247c5e92a02177a242cf3d26d2362223cca0d13da27d44d98a0513be06f44c74475982e2cbc67f8d2b061e02440b18e9a88af4ea4b1d44338c3619ea1ffce111fad056e2b2815a87f7110c44943f787e21052179c65f05e61f7433586670cd2200c61443f587ae09821a3c3471a6d0f8e333866918610f86333866918510f5e3338669185d0e2679e83891ab10f1e6c6947d1b0d0f16a3e91cd0d824da41d18d38878734ac60b8cff2cfe348a179c65f1fae1f743cb82f286a335045e68d6f0e463132189c0a3120a046468242f395da4da465742a18542345a174d5fd2356104a170c66725190b6e5058d3b1ad60cf42de42d99a32361c6c5883d1a810afe1d18d40855735ac7198d3a854735046b78c4d141e59e46be42a19a7e362441e8d84849343248758fd9202609248a34291871e3682143cd5b141e2f346268d7d11ce35ba137c601199509b65a78b2b107a2c8a132c1c1134504d609a8fd684c333b47eb4231909e54ec3379518844f265410e89d8844b45c427890ea84472a5c5158be5150d072e3ee87e30e021bcc11b821b03960cf445d421b962e0874566420f86262b1a105ce3b1c3e05dc7224207a7e608c49f641e99c4e38ec0bd8e1e83a317ac25941cb85b62e02028c0511c5107264b78f2b12ed037e49d8e1507ee3aec74c80df02ee3cc20d4c0eb044905e674a8e911ebd037e79f83f71e8102b605684bd09862a12056cab3097e29fa035ce6522160fe4881405b99ea32e42608ce2803b0074903826f035201ac17e801d0a1e01ac0d482fd003a02b406f805b240e19bc2a481d1076e08540e581e9039205e425241e9803a02b403581a9240e016c06f82fd25ae15142a481d10cde0edc2d0884f042a0844a3995fd025603e40b8857312724d320e8d05d297a16cc95682e5095211dc7fe857f052106a600e920700d621f409480ad01be016c2d087b3035207442878ecf1ca61d54368838b102e4aec03441d1803a5784056c06b015a07420f3c3e926a20b120e8c05b01ba037c36741cba54e506c31e40df80d6007406f82fd035f171c2d28510826b38449cc8aec81bf037c02d801d026a06a63d9905d0606142c767413581be007443e806b0b420f1c2e340e392ee0ffc51f40df80b6171c06ec5f10b5d016e02d80dd01c6172406f80dd003a481c035805b0076008c0948013041e0f0c04e8e811fb201a41ba9055026a1292071c2110075037600e806b00b6038c10882fd01ba41740cac5490a1d05768a395d50dd9038e00e805b06060374285815d01c650c482e40e381ba057423b80e3003a016c90380230252083c1e184e100d33c6c88890851d023f6413b95b100d1057606e80e329ca0722071c01d06060374285845680cb22840ae405b80b600ec00e806b01be016c03282fd01c6481c1e186e509da05e48bb89cd137e13044e34065803a01ac2d0887d078e00ea02dc01d00d6037c071806500b6013c17e86e50a1e15248d6826080b7007403580df01c6168443e94e50392016c3aa80290dca0f14276405b803a01ac06f80e329ca0724114920710fa04a40328393076613b4ab28545094e19c416a805b050e) (ReplayFast.packedGroup 6 0xc5c01d85c700f20fb473583dd297a3fa2268c48f09a224b499c939c95531364afe4a739a620e8c6864a7186b656b2537c33b18f529b61f191cd188129ae18d89471ad929a6625831b141a4c6c6b64a6586760cdc5f045498a92305a258c4b113bd1a8e5a685c10d4524be635892f13bd290e333963a937706fc4dd4a3d82c61ada1b4c1c506d11f863f08c329477199c33489a6880310046a74a35865a431405c81b511f91de63f784570ef22e9c4f48d231a6247ac6954a279a7634fc2c88a26946319746d4830f13d1289e69d8d411a7e0cec3008e42944b491c234894e938335ac6188b431ada0b3c37f48f59b0e185447a46a1982e2e9c63d8b2f1a820e6c350494d994625349f189c0942f2d6425d8d8d04863ec2226c3e308ad0f762f9844d07b9245672488db182e2e9c63d839b133d11368e4844d25d602ec30b891493f70f8c7248ca31882360469b8bc3129a36149d482f7201917062e08ca28a9315245d348d393f60cec4698be093f70f8c3e989fb0fdd0d1e6b38d53068e153c6ba49d987c61f54336879b0e4a2762503cd571ad620146bc49eb9ace354c4028d74845b392449187d50f3627ac72489230faa1e6c4f8866d0e4a08b450393691b15281e9b48bc716a635e41a082cf17e108b65e1822d137d27c66239369188125ee72489230faa1f4c336868b0ed61cec392897b19124d9c63d497b93e225eca3b8a07038a4d9c59c8bad06825552503cd7916922ef434b822d1af525ee5d3822d12f527ee3b5878313e227ec8b193671a9127ee6918d2b100a34c24f8cc1726ce30924bfc3e31b16356c6268d411b0e2f344f284f912fd27664ec89eba99e328a4f2cc4d1f5e2f34b0c8d6e868f328c2e0834693b700ec72483e30faa1f4c336879b0ed61c944ec8ca319123fb463d49d993864da46208bc3128e359a137c2f702c609ba283d3a90a0d147689291210a3a3872452c8db0cba1f5c3d5800d1aae3094afb8d588e471c8c58546d18c021b4242fc923066a229442f4875924621d40df833493ab157400d965b034614da4aed1c7252d2446198895d065516f638c8d1912222d6229dc53b088e514405c935b0a6d124632d85bc873f0e7c24849958c962652362c92311b61f5c29292310b8a4a84362436186c2311a4e6cc471aae35ac5e38d15171e2d4a4e5cbdb038a30ca4e4cc47184a301c6208f6d182d271e6ab8d3b1d1a34524e2cd5326ce34da0a5c03b073e052a4e1cc471ad659d45e342bf857e34623f9c2f70fe5170662083411785052e2e08f09201605dc823814b0d9927066c28d871b021854a1946478852191a4dfcca31b0a31045e18f2f1699185630a8d84937b25eca278d59137a2eb24a6c94d178526f659c8117184925566888d8518822f0c6b38b4d171e354a1b0cd571ad634541b08b52929b3614620811716990f0e69d8591078524a61e4803b0b820e7c7b2900b02f63c22481c6670cd22f5a45bcca3194e31ac6448f6d18f515b66888c41178635d46b38b4d012215b22f2c5e50bbe18749ce48ad83ba2532433c955116e219c48188ad1251267e19d95a30fad265633386690c9a0f845fd86df1815264e2f08b730bc908fe0ee8885022608fa0dcc3a3037126364d98c47180e305c41f8c40931758243874335866a1fec44e8fae930b197493a49838cba25cc4f4496b933a26cc17b896a92ff0bdc3928e2292fb0f8c5858b7f194e31ac63d8be10c0e324c655865d197525ee5d38d3f165e045c60b49738cba34ac69f830f19fe10a46d3459d8b3a4e4c2c58d8892d7277c50589ed13d225a62c584f918ad257619486750bcd254e50789df141627b44fa89ff141a13f42a7852692a30cac43f92ae8e1b07745858b7f0e1a31aa4a6c23f13791c36644870d01223a72391cadd0e462d22089c4b103ba06fc089493b8746346a49ccd0d173634143ba8d08926b19a493a493199d24b4a3d4c5730f5224b2497cd0d180e2e6c4758d0492371c645858b7f18d632245f08c93171e32aa46cc12b0cf602dc46c423f931e277c11f89fe91df06fc6e088ee910b077438c888492233d2408943fd87fa354a482cd8d1a322f346ad8b591ade2e3c62648ff8c0259fa47acd851a6e359c6c08e33270a50ca2dbc2a1067616dc49a860101a9188e3328dc31b7636dc3118d8c91df06fc3fd833f065a057c80c48e5a03e42842c445b7a06216da46ecbb7178e2f2c04884291e15236e33486651895235e5ab966b169902d64de89ff13be071425e80b491ab359c6209677178521d64ff887524e9182e094860a91a7324c8b18c7a899f30e41a08bbc876f0edc2674885910a2c2a41ecb2516a62cbc41e8b4c90bf4e2c42f87fa91a313042ac48cd83ba196c6a989f7140a368c5e148af9aea359c6a98a050eea2f0a454cc4d141e32b45e68d5b11d635f2452c1bf10e9227633687fb0e761cac44ccaf506822b72442cc6b0e1a044a440cb0b15ea263c56e931b16850d467d7835090f7005442b887b0bbe178443ec2b90cf521ee00a80130c3a186c12e84450bc90ae68de82b906ba009c7c7487593660d044ce485f837e263a233c09110bd10fe21f861b0bbd0a6623380450531219605483f680d717bc14a85e50bc200545b94003a2263994881806b21323bc400148619e3a3bcc70f8f171e1e56d476e485f82c63ae2099ce1f1d5a)))) (q (q (ReplayFast.packedGroup 6 0x21c05181b317c605e400e82032a464aa410b821103e607ec2d18671015603e47cb82750cf60dc47b88f51043e0b640e080ff073640aa16ccacd169109d633a8171285e47441be40ab810a00a41c883e7081202aa130c9df141e25dc505899d13fe08963008591026d07660428095062e0c0c96b8087014606cc0bc801d0406548c10885a7108a169433880f91f2e076210fca170d0907a6ade8171015212a402141d983663f64112840102e24744254943482f3196432f87dd0fc61f7c3b487a71b6a1aa47eb8261195e38446ce86010b2216e410e80c7059a25e44268ad282e3187c33a82ad02531a041be40ab862e182c09983750d024b4c30f81e91ef618e466140a38606084422f85eb0c3a19d4338939d259e110c298884f01f204ac05281a501430bbc1be408797c600742ae853f265651ac29a85a30b4e17ac1c788c902da009491f87772736105a042c087010a0284055801f03b20c5c413409586020c0c18b81fb03e6007413a817102f20b6400889190252028c410817309b624b43dc87930fe2087c1c9804701291fc63f889e8812b17cc04a421f843e4c5c421c767188247d44f547f19a62305c5d388e71a451e4e3c989f48f7335ec56c8a0c82e724640fd87b90f55028e0088173025224640f981fb1d0a139495487b92b5e548c22584790f26532423a93bf12aa1fc4051947f2a991fc623a8793277e2554a408d168ba32d5c45d8d16806336245e58031158d0f0e1e18d3e854b2aac5db8d6b18622d0c6b6821d048642420bcc317003a07ec16c8011123204a40bc8821125a215204ac48b0906210c30b84ad0ba1011e934804710ca02520bcc1fb1d0a139495487b9089656bc74b86590cbe1f743cb876902f2119c27d8f35054a3cf44eb8a01132e262465d89aa89eb1644120446784463cf416dd4891d4e33e2111c31b19f6372475341798cbe1f743cb82db02f20a944f7958913a505e632f87dd0ed21e5c16d80ff0a120e4c0bc822285b7349c79e8d2485b30c5c00e9643042e3b3c91e84f5062e00742f885bf289a139494b42a395aa087459e422399ee4d9c680417184ea0c0418b830303f60b644108171277e0f8c0a982231c920b6c3e987d70f3247d44f8936913d5088e1808317060607ec13a82d9104205c4151846704450a8e151815307c64efc00e81b3040628c4566826f15e20b6c3c882cd0c021fc2233c301062e17dc338801d07760c0c967954b071e118c20a91c123ae01da111c2a3277e00740f981fb0a964aa433885a30b4e17ac14881b30406254c4b98793044653240af9423127105c60fd831705e6007410b84670bee19c41fa842f07764b3c1c7846308de10548e0923d014a05c421244678a964c841ff42d984ea0c0418b835f060607cc0fd84670022170c094817305b24ca442a813f13ba27ce6268d6f0976279e0b18f8a93bb3a5c1378793299224064808f3501fe1db447a879b090924067248c17174e34ec3f98d3685b30c0c0fd827508ce00440b992a905e60f8c09489b108ea240407f82d8936325ac5024901a55205cc0f981fb0445119e13a8301062e0d7c18181f303f60bc4954846703660ffc9df813f120a23240b8822304df282c4d9899d13ea09bc4c748d981223452464c0b701720d5c4804793919234aa1ffce970cbe1f743b4877d085e1e4c46c83ff13e610a44ee48d996023cd469e842919f910be32f87e30d161e9c3ee87691d2e10bc5598fd71c3632bca48860111b225e479a8ad488cf09d4180831705e20c0c108801d08be17fc30e939d17064b3c012838d083e0e3c09481730cea4aa40f981fb1362119c23a82231192313425d816301fe3c7a233c9df136626744fa8467131d088e23a88c904462b745a98af5167228ac10e811902c63e02111c22301fe3cd41668e990eda02443798d1523062e6a464caab176e35ac6a4821d023223224d8c65f0fba1f8c3b4877d0d162c0c3c9c79313ce27cc87389b09607189c31282c309720df49cd84148f272c043c98f351a411e4e27e879302c614aa580cd47109a34a246cc627059a2aca22fc5eb2a964e749cf91bd014e19ec8d2837c84eb0c0418b801d060607ec372845f11b21ecc13a87aa837b06f45a447ab90aa4efc0a9847912aa06f45788ad90f561e5479e47ab8e221eac5db8d6b186226dc6a447ab8f561dcc5808e2b173647ac6824b0196e247ac6124ad9989635645e588e71ad906f66a78c391ac235ec0de8d0c91b30c0418b801d2bba117c1808317060607ec56c82f31d2e00749df820312aa163425341b3a4e206cc46c4afd82e23e5c57cc0b701720d5c47e4af195562a8c51f88e714ad2b3655a8d7918720b3437f49939d2e098432f87e30f4e3a5c5598fd7085e32bc06394910c020b344bc8acd03822b2a22fc30306020c5c3728821125a0c0c180831726461b9441081fb15b2246422f866f132529b605492928dbb0f8c6a78d6109fa29b222fc2f30dba117a536cbbd1af230e46ba82f71d55117e14383e3277e29b422f91cd140a35d46b388e71aa52b6618083172bb60072104c20929192b3632f87e50f1e1f8c34593890c4a2acc1668acb098215c458f854f16392b2e4518aea956736747eb86670cd2292a410c4972739134630882112a96134421f88208f731ee4247485f9bba217a558c2d322010f766708a9480f3) (ReplayFast.packedGroup 6 0x311c5b88c250eef0f7c85e46d395562ad455e8aa30cb6212a2b6c5f30c2212b42e384db0c82549491b856926fe1bea256c611069618f4a92923701ce4df440b41bd9246127c0058e97123615b418e865b037a1bfc336873b17dd127e2f48611125a177c15c86fb095a43342b48027016e09721b0c05b1d0a01dc18a805b00460d84005892312360c7437f86e513f61166312858d04020b2494e849f180d0d867a185e90c220d842a384df0f9e19042e395252a561b4a1b0c5e910f624b434c83028047016c03b831512460d84011800b1d2e11643858ea506e71ddc6498c7b16fe329c6448be11936317c655865d06e51dde18e84c305923a5c254865d0e5a505c6b08bbd094635e2396cc31184a30e42a793bc8c4b189462544c395562ad4551854f098511661b0807700b6008c22c872b8a963b3a22cc3152bb6116428846ff95562b1c5518a3f14ae2e3c54344598016246c18e83931cea116400586fe88b330c46038c25189630e422c8bf48dff0b2431282431e662ef45c88b9b175a11645db46258c4a2f2a011c5f1062a184426887e92c22552c4a791a3267219049da825d246e46c4011812d02a90d8617883608df3189462544c395562a5c51f966314ad0d8603b805b09860c5415b886712363ad4043c31d0b8a021a08bc36103e6045a1b0c5f10e5e546c1148117863a0b2425485db0dba0bdc31281172cde0d8236ecb9117362edc5e5864b873a3152312cd6d094636222edcc4716e230c46038c4b043a10a4048909701363b6a2e2c5f109ca16fc322926f289a48dc463431d8abe28aa043c91b07c616cc1648923095219749d487d50cda1fbc8d087050e4a1dbc04389c30b8a16444de80910e9e2fd418e827c8b672b1c54b8a3f14ae090c32e899e89870c5400582f1056f18444a7954b0be20ae437d956f0b5e4e740bfd1a72671016e03b83151246016c0bf83e3056e1b742ed846d098600ecaee8e49068e10cc4ec82010abd11b61f18c931946299c5858b7f194e32245f084fd0cb611b2261c4c31592362c5ac8f4926f6361a261c4c30b661704a3a8b4c8bb70f8c2ed8ca314ce2c2c635865b04023e6c1668cac8bb70f8c2b685b38cb6071419a446d84021fca15bc077062a05fc02d86e51c92248c93089d882ff01dc18a84c700ee0c54491817f056e0d461eb8fd6856f1964491865f0fba0adc4818790856f197c3f3873b0fc61a2c49182b71fae199c3348ae8856f1cac15b81b7097211b20bfc077062a016c49186e500c3197c7eb87dd0cce192c33483e10f2e302c79d8bfa80b701dc18a8923060607ec030805b0e16131c0bf8d6f06a245146be417f88fe10cc169855f07c6248c254865d11a61f5444e817f2c81157e56e8b5315ea128c5a14433956a2a5c52b93ad0cba505a110cbb5168251bc6b4405b862a07ec17689230abe0f8c219891b120a27042ed805b0d4216cc32e866d066a1c9404a84290b89016e077822109da016c2c245db958e2b0c5158a57275a1bfa2c2c2d3221910ce2af8315124617ac21985e5083e161423fc3e3192631ec6448be11936181c32e847e8b67248c2c2c3e3095219749d484570fae0cd40ba91f5038a14ac6b0455f862a131a219c5eb0bca03bca9a953b0eb21cb45c140ef8b4a4c12030c30303f601dc18a892305e201840058e97123624144e086e50d4219743ea866d0f621c942e289c328aa021e5358c4a80c30c0c1788077062a17ac2f2935f071e03bc043816d086601846b78cad1592362c62684a31799018617885eb0bca4d7c0778087255207cc176892300c2299c5858b7f194e31ac2a4c2cd088f08740488ed680c30bc41f195350bd617949af80ef071e107c22381f70b0e1534339954b047a12a432e93a90cda018439294f4895334ac5d38d3b152e305c251c1631c95111e1f1935f02aa1054aff84b9234e0094add867b0bfe4fac312865d0f821c742a440878762021c5c14433862a07ec491865f1fae1f8c333866912061bcc5258c2b16ca51bc574421f8122087476e416d82a246a420a4095838a35ea043c2b9086501de03b8300810b0b349c44077810a025418b801d06064b5c04380ab1232087c3a595af00ee0e3c91f844714da105203bd2d7010a0c5c00e80ab123256bc03b8da523ae0104666923d07e213a42094077a5524b5c0428317003a0b64055801100ee3f0c3378455084a3e5c0b683570cf511561ba83710d021904431867a80ef2464ad7801d0c5e56f43188415238201da16cc55d0a7e13942c2855f03ae0dc4446867a843f206c49681d9a73a4e7c1aa812881570074b218211042e2f8c2f88ecf0b7e48f4a2688a1252e02ac65881d9016e159c33d88f30a79076644688530f8d02ae308845e810f025418b830325ae07ec00e80871232170c7bc8e0d01560b44a9190eb026a4efc101947d0c2902ae95495af1e3636948e086f881474cac05188c902da51aa051cb8d0aba176c2eb867b22720d5c0b64087810a025418b8303003a2f8c04380a301560e3c0ec821f04eb104c20c84a30b65087e18b8303010a02545f18087014602ac95485a30ce209d4298852d0cf60dc421241d987621694a108447008702a402140ab83b2021404a831706064b5c5f18087014605e400e820303664aa413080ab22b23f6478d917108aa5532055c1d9010a025418b830325ae)) (q (ReplayFast.packedGroup 6 0x5041c982ed033e248c120408780260bf41788087003a581415b86c9098613d429dc5f12c8613942df894489eb582411486c9003a3944a0680fb11924d6c29d844b07fe260c9df8203120a09bc23a802305570aac5a98af516722d0c592859111fd0aae9d4826f277e3a5c16685db048619843b6884d05562eb4a6e84f48cc31c143d8827d28662362011d3bf004514ee29f853a8987582436482f10bd64cac42d42b79ec20072043c01305e20c5c0a6810b0036130c15b800b1236219c04344c380260bc418b814d0036042c49182fd0932002c46d891b0d42241418e865d0dfe1f5c3ea862524621a2c34b89c28933006c2f596110fd217241d8840b10ae161a009c0130601005e00588db002e07f2213ce490016130a17ac077161508b672481fb0b860bd440089d91bf208b217ac5c303e607ec95483eb116e0bd4211ca97150e2b0c55e8f6d15450fae6fc86d487a719845db43cb95ba2e9c5cd82c901010d262e482ed275a444217ac2ed088d0b2e32f8fd70fba19a43ae87c504e30b4c6ef42418cbe3f5c3ee86690c9a1da42818a4680b72a547dd8aa080471bfc51540138046016c3a5801280ef2dfc6538c8917c20bdc2c5933f1fbd005e1648241038a505c9bd8c46802b2b1cb358abc8027005402d80770046005c18a93d71c92022c009800b11b626fc0fe82010d89090661c87cf1af507f64918add15ea2c2c1a48b488027008c02d80150ae60c0c30885e900924d5c00985310a5a1bec8de913881a3050c496408b8b66248c0458abd1546295c5438a9709f219a49c0408b9246022c32f87e50fce1e3c39d809b14b2298c8208a5a8137550c0e2854d11720d9a045caad14fe4104546401580b6008c2f89203004601dc00b805b0fe21e4c2ac84ef0be20c54491807f0136022c1c792b9004e009400a838d087a027465986af1d9e14c421281512bf6452c3748b9106822fd203fc8db18f62c2c5bf8ca719122f846358cab0cba090c17b821d0b2213e404882410cae1f3421384230e0e1a3c39283a504fe09f404c8311064e07f4165807e813701dc011801700b61fc43c9855909de236c18a8923025e026c0f992a92a463b3c13891c1029210940af8f970fe60714827902b204a3d147ca8dbd20a60e6c07e8d9524ea1264068830b0d7909c603b83150046005c02d87f10f261564277809b25521ffc02d821700ee008c00b87f10f26156418a95f92cda24dc48b93b504e2057c96988df004a560c07283eb0796452c6778b911c962fd2138c217042203e429e884f1966493470c839105ea0f4a04dc72f0452098c04d803d02a210940af87f3038a40ac812901b1da236f41178271282e2bd204dc059246e1fb404d87ffa9d21092277c6112a96253c3c3844109dd1fce5de8d791c9630e23f8c3150fe21c2c40f85b3801624cc53385b314551fc600b831512461e4c55a8a67147e295c334834124ea197496b8a968f270c5400586112a96253c22085590f0e13be05393392b5216fc2774787a73a1cbc12e46af927e13bc21280e129d115662f88e1680b701dc011801700b615642e1831505da248c357867f25ae1c846518c7b16fe329c6448be109f20bdc3348eaa8e4339243c386a3066a08b47a4820105a62bd4a0b8b488d5f0c54357865f0fba1e5c2e1872111462f6c5ee8fdf15bd1c8617687210f0f19a46f682d30da70b2457946af8b860bb475986691bda295452082cf1425156618a89230ab219fc96b8e49116e272433487910fa61a8c38987990ed6271c8608fdf15b919fe55a8abd14ce295c9d6964c8ab3170c32f87dd0ab2196418a82ed12464b5c3c895530f0e37b416982cd15bd156632f87dd0cb24b5caa984f3948a293c5238a511eda292202dc0770046005c02d83150016236c49193d70d4210cc26fc65d0f221e8c24e84cf80162dfc6538cad292232aa24ec00b11b60cd47a481c5099e4972056cab514ce4eb453b80ad0ab1016e01185eb00b610ee21d890f0bca59f2076c43305da03b40fd81f3088e126e63d8b0b17c231ac656865d059a19a47cd4447888e35047d78c4d1afa197449a444785a6111c0e2855906da15d426087330cba554c60340ed85da03b2223cb49177a35e42238d0c886710cc53340ed8fd205040cf405b80ee008c00b80ed00b5067eb08840f00b103b607685eb2b2a067c2d487e90762179442786710a6203e40a38424833f067c2f5840b2c22179433884410a6213cc0728424833f17acaca867f2c221794338838f088614c442780f90292105202dc5eb004617243f485e525ae222a00bc523062a04bc2b5855d25ae016c3ff800b0922137ca359371002e13947f383c9073e171c8a68f6522ba3f2424e819f0d5d124629f881880b74b5c29f855d062a016c24d883307423f2c01d43a180161a84491800b129a0e8446d84908937170c96b88130a7e157400d849b02a214e4a35838f25a6210420c405b80b60bc41b0c53f0aba204c00d849b0b0214e4269893128d5016e2f5932a804701dc18a805b00460d840de85f30ada002c36995dd1c92130e1a389152752130c6498b7f194e32245f08c9b0eef162c13544c38016248c18e84c3040251f431246d38016248c01d85c72a3a194c3698a6716fe329c3bb8c888da73a5c18e86d3059218943c987cf282e071432d88d48f9f35e43588d748f27) (q (ReplayFast.packedGroup 6 0x136cb048e4900be3a5c0a993bf0ef1080e4578d6702c631020a9ce970cbe1f743cb876902a6080c1038ad10e9a3f5c13b8e1b2c8e198c598420784023f7c7d08f3d074d054e32f87dd0ed23a5c6ce8f111a8a2a3a02fc611106100860348077003a0bf402f86c92c12152c247867102a60084111803f024a18dc02c405f80d2007402f82ad02a7054c18f802304021eaa02fc10d00d20bf403b801d055a00861118e510ef6503409287ab0cbe1f74101820100be0dd41b792c50c6219ec105854d28ca3d3c10382a50042260202fc0590fee183491e8409081e01cc05484490ad24004117805f21850ab62f4861126ae177c2f0850b092e097401384452bfe4b1481142779fae2b2c0e086a484db0dc48e891c30cf5080e74b820284473a5c30241e58026000c03f806905fa581403b940d0b863f6409280c501c5049686490852a6e08bc9629110818b36740cf408ba85e0dbc1568af728d101de158822b057a04a2034c2fd062e05340a781090216041403480770be619c42a180878ada109a03bce4901f60bb42e180770cfe234c390897b0cd22f8203bc00b05a2131a034ce4901f6394403480870116031403b8af50cd207f203bc12501f63944043808b00d2248c03b857301a24d5c1c784430a5a0f4437d84151b4a0794159924e83cb38f40bc820103ca19a411184bf01a9088e8339059046639320f2cc47180e12845f041799aea071465140779c92245446d89bf002e01da092c03b0b8e0f2436640c5801617a4308857301a24d5c2f080890a5a095c37d835d246e0162043ce4912460bb42e1819f116e272421185bd0cd20b4c0fe86a3040241aa034c1bd010d000e03f801305fa503407d81790b420074b0280691d0a0b642728e510ef6000c364960907a2123c74b844b018a11e4011831f08ea07943b6879b024a2bd459c8b57164a0c845a141e5a6ce141c1d18d04824b080422c859c818b392432f87dd0f2e1da43d680c5024a07941368ad10b1a088c5938e332c1e2b92111cb1f20822ca20f2c2011f8a3f7c79e84670746344a092cd4505b5031609280c526ce2a3c53c8223148e38ac545400382f2168400e82d90ef63a1472884e507e60bf4a0680fb021a15146d6934f0ac6459c0e79357004e07942a68561064643349658853036e0dc420a8393000611e4011831f04ee0adc56e8af516ae2c945a1811902c610a47c443958122342218fd3bf12a9000e0018277054a4cc215bcb3716622b9c74186d912910a963cb877d054a25247a38b4e854b2d2c5908b3b1efe2cd214ec21d0852024476d427780b2050c76940038006256c50e8a11143e18d450940c595322a7c53d8aef1491000e76981430006218406282770c9e416c7d08ff5053a0c7a034c01305fa01fc0bc9605003a0d7ca0680fb0b860e843bd806926524884b048e490452098c15b88f5027e27cc152858d29920e542178add16a62bd4b0787a3292110bea64826f1d2e0804480439581c628ac52b82431f650ade42a8e970cbe1f743b482b7072a08041014395885e2aec5628a951c022a8215bc74d085e0e54580420395da3f5a034c01300fe05e42d083a10ef6170c17e9605281a03ec7288069040609044ca89b1107a11d49d485050eda1e6c15b8fc508b33f7c06a43a18aba14fcabd80a28407004c03f80fb05e6265432f87dd0ed2080c7eb8aed1c3608049b38e3316610e567198b2c8407265430240699ca2170c00e810d0a8a36b401381cf1b4a080c0348240856f359c62083fd13cd09060718a871d5e28aa101c393033e2bb41ca8cae80d354dc1588068839f1fdc321923c833f38347eb4179862e05340a7810b003605e422e819f001625f44fd802308b20c720cfc5e90c2215cc3d485e1071e0ae42e386fb09ca55bc20a41798216021c9949187074200ea043c5c305da1dec4918e5100c225fc236831d059e400a03fc01305fa021c03f801d2c0a073cb019609003a0bf4a0680fb033e098c0bc93bf0406236c51882b70a7a09045f187788a7b4d6c3468af8856f285c6264241a81a394415b96090452098427a8ed306ea4b14103820a833f5824114801d05fa503407d96110fd20e4c026840f077617b47288241277e0adc0cf83752a52082c9678207083e27fc50789df13da1d7c4f442b792ee038c6d582b684831fa4b0883bb081e0e4c32f87dd0fc61da434585091c3609040cf83752a52082caa582070bfe1ca44e8902713c1073e00982fd00fe581400e8087281a1c2c66d83bf1ca258440e793bf0406236c13082b720da132227acadd16a62d241128b2489bf180409b44c9a77e241426185910c020f2c56e8b49026e2c92261d3bf13990f2e16686010c4e1f043e187ad0f4a57dca488b7086e71a2c33086270486180462342b781c62b245438ab5145602440e08d911ed1073e0e78ced195e38446ce865f0c021f8c04287a70d165244aef8acf09822b5a0e7d06d1bad03b608c8035843a00d203fc08700260bf418b8923021603b476782b70016236c03f854309920dca03fc01305fa0c5c085808701da3b3c15b872f04c608a42a58e510b66053c0a68923281a016491b935b1dd214f433b800b11b64f3c03f8899069e073c7d0830b07950ade2b9961108d23ba2076c92301da002c2d986a111b6137a076c9232c221fa42e483bb1ca203b4b0887e90b92) (ReplayFast.packedGroup 6 0x4c07d8079018a03b4089c00b11b62dfc6538c8917c231ec17d8caa81db002c2d9892301f6044c16480ec822f084465941138016236c597865d03f903b646d80ed0cba00348d08bad06823092076cd31182e2e9c1cd8368818b207c277407981f601e406280ed0b66044c6538b0b195a0f2c65541138d42197424e40ed8bee10ea062c0fb00f2248c0768c8917c2031463d40ed81f6394403c816108660bb4491844680f3248c03c8fd70cd200645e9407985da01e2062c669001901e603c8fd70cd2377c13886d280f3197c7eb87dd0cd219343b48505148d017e01a80210006004c085805f00f21ecc040408783ba25840718f8c81031c8c0ee93f7124603ec728892f115a1c340df80911d8d01e60098003004200d4449805f0ab2042c7438541021a248c005881f0c2217a440e83fb125a4f94024856704ae20e432082c300f201fe7eb86691b8a29045ed820115bd01e6491865f0fba1f6c3f387970e221cec1b6896113ee250c7ef81c502a5017e08582ed00be170c03c88a90e463d3433f407982160bfc0fd880e80bf0bb4085805f0016236c45487230e1603ec728888510ea0b3c6ee405f9d0e0fec10887e92c220efc2e44035804200d402f8079010e06f203cc05f006a248c0108003002603ec03f8081001601e2051c00b17961be465540818be218442b984d12c2212b449684612672190412e923723e646c439e960880ff008402f872b0069017e01a80210026042c3d9892301f6394424f800b1236220408988ac806b00d4010801301f6017c469847f0cba12a203cc44d095211fa02fc021098d00d600180350b8644ca01ac70b0026000c0108ca1077e042c49180fb1ca200d42f596110bca107c02f823f0e45017e17689231e420b2c1fa40218006008402f801d05fe004403c855d0a7e028c9a788f117e501e6010800300be003c00e807909ca01fc5f981d52ac2001a03fd34f0ac61584429848680f3017c0078021000601e45f981d5000e03b48f740798042170c009800300be0bfc0258919031a064c007801d240e1514910935f27ee073c2fe807929fa03141204079961e341c0eb82ee80bf004c08b8021002601e4084810b00be07cc48c869900fe3a14496800b089627ec011891b063a0b242ed86250d62130a03fc05f002607ec03c810b0042000c2e1807f0102151c0e340818ef639440bf846d01020c7203fc10b124601fc4ed93290015071e8c384d90fee25742c0417f9246018203fc77b124639441e48061029501e60108003002603ec02f891917e64d7c0bf8e850bd23944005844b00f212c4440891b0046158c8b38a69059211ec03f417f8026017c001802117e64d7c2a2804b0d3224640f993f70ef60bb42e1817f2442073c2fe94fd038e179c1c78aa90835071e2e685c30cea09220bfc0210b860bb4009805f000624640f9804b27ee00ec4ac83ed29fa154c0059329079a147202fc00305fd008600180130042007400782ff009608446d6817f0bda51ac02f417f803a04140ea800723de32cc076c37706aa0d5ca1795b680bf004c3bd8021003a003c00182ff042236b40c682f1032603ec9fb86c900be112c29d83ff277e008c4c18905024e09bc155847480bf17ac22f85e5095e2e0a010c2f100260084085805f01da045e406801a81db002c46d892310ce246c011831d0952197431280ed120a17c42e2928f022d03b616483730fa9017e2f5932b0bd6004c010810b00060bfc2f2805f125a0ae43c3817f0df5017e009800300420bfc0fd877b1ca2042c02f83e300d202042af8b0a81030f8c03482ed09360b247768fff1bba05dc19a4069952e2a1c9d680811455017e010801300060bfc2f585e505da07ec085877b1ca2248c07d805f00d2197c3ed871101da3f5c138890281db2c245798b5121822b6a034c92300d2552c2ff8fd7010a0f5a034c65f0fba1c0411e943b06a1017e02f8a1b0cc6287a02fc5eb0ce20bb494482ed0ca20ae433d857b200a53e458c402185e2000c00980fb1ca2008402f85f12656002c258891b004622049478a69059201fc158952d00d2090c2ed40699dc601a486c407fa1e23bb4034c4290729017e01a853f13a900d6176800b11b6248c48d890500460b4c42f40218bd64cac2f5800300260bfc2f2935f0d922e0c42b865110f9000e00982fd00fe000c03485a1003a581403b81e500421d2c02f81c71ca20bf4b02940d01f600d4b048263040e088c0768b2f164a2ce40f58b5681db08040769061048608ba01ace5105fa5814a0680fb1126225c20f802704c6081c111803504ee2b745a98af51672263c17b821d03820464188813b0d961c5a13bc201045e163407682430baa525c3d740ed988e2dc44d980ed184908be6ac8bcb141a345c04881191d3d00d65a48bbd1af2100401a42239b02354c5e18a050c2a087408c8fa2840f038c5638a87156a28ac52b89771d46024412181c106ea3b120e3c06900421d2c2d0801d00be0bf4a0682230cbe1f743cb822f038e081c5c58fd71c36228c8208ae2838f2bb40e3422f9b3a24cc7eb422380d2168400e80210e96017c2a08893112e0e34286420b836e0dc4a60857082a7261c5a28b3315ae26dc575405f8bd2184470b84550d9258241e8805f09aa13a41f888a125320df431d8418804301a400e82fd281a03ec01087b30be6))))) (q (q (q (ReplayFast.packedGroup 6 0x17bc70b800e81274f5c18b408185fe083409c400f8006008c2f7935f0b9a02041f180930cb602c400e801f240e02bcb2480770b860a1c09d813d001e05f41928bac82fb196c007819b05ee196c007833702c61f4c3f787d70f321b6c3c19231100a281c193891d1a0a10ac2c590711d564da409b8187073213fc153400f93ea003c684413d9ac22ad45de8d790802058c41d413b8cb60f8c6238a5716e230c461288b5116230e44d98c070a9e070408c877527ce07fc0be813a8163196c1f1813d02e6064c5d68bb716fe13f42a781630161064e5328173031b063432d81630356329c0c98c888357071438d419b8cb62b0c55181938b16066a0c6c2f71ad6324c555821d068205fe0e2920c82e7326c6b08ab502c61fca09eca65188e295c5b88be11872162c10e81c5027a042c18181fb094d04f618b81dd05fe07cc81040939ace2af46208d811786080c0b192071c96328a040c003004617bc9af80810126007400f9207015e592403b85c3027a03144518b6516de2d8c5af84c1272903165d780c516cd04f6b24865926be04f432f87dd0fca1df43c7955302a7054c3338fd72c7e26945fc916d1845054e4d38bfb22da30ba09ec107026a03142ec8c34826b228c6134107954a2934062c667066e4b62049c5ef26be024c098865f0fba230cb398b648127024c45180c50cbe1f9c39d87e50f1e1f743be80cd0cce034c5ea80edac7e3f5a069c66706764b62066cbd70676071404d8ab1185d031632c865f0fba1f6c38e8711018a03344a38c9718fe162c6e940cd991643046ae40c58cb2309c5ec86672685024e04980c5149629044148a48818b031433480cd06664b62066cb1926062972062c30914bd024e32c8aa5149a2a6c557865f0cce13f43cf40818006008c2f7935f07c201fc90380810cbe1f743be80930ffa2da2057c2f90c2202ae1aa835710724c52049c3e10cbe1f6c3b98081113e30a460e91eb1355020644f8c3280ff364c02f807f0126020417b8bdb13963b92049cb7b01262ee2040cd930102197c3ed8711061a08747c88c9c810332546b89355186501fe03f808116f6024e5d888291751020632f87db0e2202040498c8106823072049c7e50f1e1f743be854f23d21f641a080928103358c61490c1191901fe3f08c9480f30c5c899405f954e293c54e84951559008e139894b042a0074a414017802e25ba010ca87158620fc54b40199a8a006427d86831e6a280c2c88a00803303fc4f74017951e3cd45534013956a2a1c52b800f89821ef2001c01301f6000c0108017003a0bfc0fd8023001e1ecc3a588211d4a39244968e9700324efc024920f1ab22f2c6bd8d3f1b12312c6b684f90eed012642189c4806b2ad45618a3f14ae2a8c54b8ac71556164427c826a801f008c00b800300260bfc02581fb001e008407d803500921a644968019277e236c02f407589f2341202fce490fde1f543b7879b138a4da44e34049803a3b3c08b854b020a02aa01ac003002e0bfc00e800f0026008c08381171232008490381d9125a225c0b940238026000c00b82ff0092008c01a8bf300be4efc02585c30d3207ec07d80752ba2236c72487d30f321dac1c489c480eb007407d807900e9017e02585c30d3207ec07d805f2ba2006600c813480bf00741f980fb00be01e692392c708d20e3c2318412806b008c02480130006005c17f801d07e6008407d8be3104200d402f8075a77e01e474b84570c262cbc69d83cb1a7d017e32c8e970cbe1f743f187df0ed21eb43d3868b1fae1b0c3548ced195e3844719936700fd008e0248003002e0bfc00e801300462fcc48c85c307a236943fb8071015e0dfa011c0490042005c001801301f6017c9df802300ea01e446d80811ab2003469f408191b6184c27a83cb114a34ea03ccac91456229454b4023a77e152c33885eb004613242268d3e80bf01240098003002e00741f980fb00be148c03a86590cbe1f743f187ad0f4e1a2c03c866b19da386c6578e110d86401c03fc59101a501e67eb80198cd2199400c8c1280eb0bfc10885eb0ce2179401a852d0b5a46f433d405f8092008400182ff0a9619c42d191328093000c00b82ff001e00740108013240e04f403a80490e160ee448c85c300be0fc426e84168093004c001801705fe481c03a8021027a007453a80491232170c1f8882e8093012400b80210006481c09e8a7500260bfc03a81d927ee063400e83bf006a14f403c88931c2e0e3c2d1841680f311244a981ab0626033203ac7f72b0d017e09e88a106f2180c1bd4049802e000c0109207027a004c17f81fb001e012448c82f30a82224c70b88970bae017c1bc837b0cf61a0443b405f8cee06b429b4049802e00840019207027a29d417f81d9002600741df8035132614f44498e1712560e3c2d18677082e1fdc1bd40358bd6552c33a837900ea0dea00bc0210006004c07d803500be01e472480c500fe0204024881f002e16ca024c05f00f2004c07d80030042031403f80811c9203b40248017802e26fa040ce491946299c5f08c7b0cd20bd2024c5e90c220204084804905fd03b65438a57157a221c54b407f924603b432f87dd0ed233c440181fb00fd03b60058573071e034430889231fae09146fd8dcb1be216d400c8c10818b01e402f89230042000c11682fe80f3017c01a80210006) (ReplayFast.packedGroup 6 0xbdc07e866905ee03fc0ba81811a1a3454635821d02fd06061d1938120e213e46ab41759a62046693a8c7a81ff2b0c5518a9712d22a1a07ecabd1b0205e43e48ca2813729946208c39182e301c5f093730e661e2c04d40c39146030a055c0ab0039034630885190df5030e001800f00c200e440f85ef265603fc07e80af013e034432f90410fba1f943f38bfd148a2fe460087690f1e1cec10e884d018603346ec809b17a103fe001800f0bde00e49958061103e02bc04f80d10c22291c6088c0d043a197c3f2878f01fe1c2498a80cd097209942bb40ff9baa3f5a07ec0af013e03446078c33149e307461d865f043a401c3ee87e50fce03fc3c7873b018603345ed8d930135033618a90a4815f184410a894f1dd24d22030c0cd0cd202bc00185ef00724cac007806101fa2f0c5d38bad178e13e42c58337068a529c25340fd8bde4cacb2a807585ee19a47248423023203f419b80748263362c6ad82bf118101d63ea87d30f361dac4e3858b1d563cec03a40fd8cd235d449e8d811aa625046c38d11066e13e426092f31ed24f9c006874f26a60e5c1d281bb0386154407e8595058e48e208cc2f70cd2392469d8d311a4615d469b858b043a0cdcaa987f50e9e1c4c28b8310819b000c2f780392656003c05780612caa2722057c8a30006003c01c85ef265601840579655013d02be001800f0bde00e49958061015e197c3ee9655019a401c60e937317f1033607f80fb0cbe1f742e180c3019a37e41828fd70426060c0c08eff2b6640e2066c5c3062a12cc0cf40c393564dcc4d040af8cbe1f8c3d385c3181e291c608821d0b1616e42ff819904524322030c5ef124208540a080af2c221fa41c985c90782433c20582950606094407d940d108a04140308a3101860334284876f066e38e2066cd3b174e15d49048a968187311c52b8b71187231349058c0680c3197c3f2878f0fba1da428488a317ee30546068265291900e6007800300c2033408c80390133012403fce4900be41941f1833700fe1c4c3d18099175a2edc73e8bbc81330cdc1f182f70132030c0988eab1aad04c61f1833705ee39f404c40c385ee2ad46bc8d4f043a162c2dd83110a3636c204cceab1ad501fe3be8a070b16583c5d68bb7100a2ef2035d0651a7634c45d38d230eee34aa024c049068e2254101405f87c639246188c25188230e460b854f0ade11343f581752b9900e6001800f00c2033408c806b00fe064c2f786710a96113c00e83f30b9a099c32c865f00be1f743ed87690efa1c440618d450ed248ac28180390efa03f404c87fd1771026617b80992a8a0bdc19b87690e3a140cb07838707521d1437e813102c60c9c0f882468263358c4928592818734b469288051a3901fe03f865f0fba19a406186690cb24b647038131066613e4b07858b0dc504662f780af10b10336030800f000617bc72986110a961d6c06685c709b6190449685df05060e3c23482ff06064b1420a40cd842a253c234961080d70184007800300d602bc2e180cd01a7034c078c65f0fba1f943b4877d0f1e03c40d5850501fe046451d83151bf104660d5811925b106ae27d94f28233197c3f2878f27a658dc07d818126c226a44d39487134903c66058c09181a199c07640d3981e30cc6148c1d09f2335c8d793d302ea4c0a066c00300d602bc030800f00fe197c3ee87e50fce1e3c39d80f101a64c3c0fd81190cce309c0668a4a82331da496c94b71c0d034e61580d317b903c6605866701871c2496c40af842a59f4b08406b801e018400185ef10b101860078003265201ac0308e49015e007c003898d01ae0086010808f974e2f1c5cd883f1339008617b906507c625ac0d580c3011e0082061cd091a2a3fac79a408f85ee0e8c9b986e70a061c4c2c5858f0ece551404c8d571ad647d419b816301fe38c435b811923fe4be40788557011e030c21041ab9a762a5c1878e23043a1a3c18840d79a6e2af46c08d531786281410e82f7109a0ff43b38711062102be030806b2652003c05780d702a604ec532906507c639244bf81ab178e2dfc0dc8b9a835729941f182f703560e8c373858b035b329c94f89c2835731ac543834124b9054e2548c7a815f0184532800f07c601ac7249329188e310460b8169180d01860358003001e018400e801f015e170c0a94007803a0754003831523de0d541ab8757108e15842c3419b952a2a847b68ac08327197cb3987dc82a7228c994815303262d845b18b6b1eda2d7a0c9d3290ff2197c3ee87692652064c27d8505112a1e320c9c7e30f4e1f743cb8a47182230242c5821d26d2523c0fd85ff06060bfcb028199281a268c114830682a7303c1f08c2909f658dc7eb93d3135606040ea905481af01ac00185ef2652003c30880d70076171c1e48573069618f436682e71e6e57f2030c06b2652003c03040d78c224ca42f784e50c820b7c49685df05060e3c40a830305fe0e34364814f08290186259806080d7000c99485ef042a58443f4806b04a2054c00e90cf0762102c42b858706ea035a0bec8450b91054e10a961126524d2417f804d062e04140a68499111215ca09ac65f0fba1f943be878f02a5041e08380c5026a05cc0b18ffb1f1608744fc4173986a306c4d4821d060d04f651f819b155504ee6b38abd1b022f0c2518ca2827305cc61c400f8006)) (q (ReplayFast.packedGroup 6 0x197c03b8ceb0fba1f8caa087690f4e49a4024806100b2229c1618c1f018e308a089c59107b2174a051c003001e004c0118039003e001c45180a281fb0d0c6e483108147464405180c3019603b45b1962d132103b632f87dd0fc61e9c0768c3b26e63002076c59129221a146029681187d032e22d80608187304c61e8c0318863db461040a38bf20854995865f0fba1f8c3b487a7009201844538e371831018660a8b6129223042024cc13114e308201cc013001e00e452b833700c100e600780030cb200e432f87dd0fca1df43c780490bf6480caa98933149a29240768a4a8093197c3f1868b114629545268a5314a239c45224039801e24cc01c889f145900e600180232322003c009801f000e00e445184f28073028c49985f9265600e417b804901620f944b883371da902c627d94d8814724cc11c8fd680932a4c5458a91151213f48794039948e257c0d596368047004c00780030016008c01c80a300922e9c5d68b71177a2dfc058965507a502c60058ba7175a13e446d8a6501622e6c9c08bc28093000c0078013004600e4051800b11b62994061965502a604e40658049031a1974532872d17c1032e001800f0026008c01c800b1ca6028c061965502a617d453282151e5a3a949a490cf01f6053c465811321961d9c3b894e508e611f4918873b161a49cc4e182b117ea087406540c38016299405880c301fa0d042e08c7b18d63224a658caa818730946258c41182e532c60340b1842a1cbca8b8229007a016441295908147002c53280608073002c8c88ec302a6419432e80b10146047401c80c316e22e6c5db8163270d030ea3f80c2823b002c83281530cba02c405185f511b60854796872f2a361204114811d0dba2dc208ec0c3023a04f46b5864b19dd04f617b865d0b22583c3db87130efe430448f8c92823b311c6128c3117ea0874214839d07be42bca7290b68187301c68a8c6b09463422058c00b11b62b1c5618a3f14ae299c555859105ee058c32b87251121008e007800b11b6299400980030046018408e8e4901861e443d187c1099e02c45e38bcb179a0b4c31440b18016236c5328169016104760058a6500c2236c2fc82151e5a041c08e8ba7177a2f345bf8b9b0cba07147b4411d8016236c53280b1023a197463d8d411a6215d41699614823b1e443eb87330f4648c493984ce820f24849a48105219659ec4f140b1982e197408e406191b62b1c5618a3f14ae2a8c54b859105ee13e432e874e8047004c00780032322008c2ae853f06c20c5c17f830104261b1a011c00b11b629940a990650cba008c05180b10b2201845d68b71015f2f345cd88ff176d0186532806105ee02ba058ca65035902be532821d0b224bc43db86010e3e2792030c107188d008e0058ac7158628fc3488a568027003c001802300c2004c72985f50f664d7c2a080af003e481c172802b040617fc058813702762eb45e38bcb17362edc9c1967e827704dc3dc80c511f61e045034137988e2dc40628c4a81632ad409e8a56815f000c0098e530a8217d49af8061004602c401cc13b1881004e007806111b6000c01185c3007202bc1af92072c9201dc0d98013026a196c09b8b71177a2f344ce8175173504de32d88db02e604fc13081371a2a35e46c58175866e36ca09bc58b043a3eb420084bb0c0204dcaa64173988e312c61c8c4d180e162c26f41359b0a361c6ba8d81178608946884013957a2b244bb865b002502be01180af018605cc5e38b71026a2f2a0b9c0c30cb6299446d811d02d3196c3c887d30e261ccc3d18799099e2664242411d91b6311c6258107989a1e84a4840c3820e3102057ca6500462ad400a8a3f14ae2a8c55e8a67027a0e4c47585410a26042c4bb40398006008c00780af003e00e2057c0032322008c2e18061001e236c05780c3020e196c102811d06362f1c09acbcd16fe18041698234823b0c5c0d98fbf09760584853810d843a0c2c92e8ca6820f36146c38d811786170415a40c394ca236c6238b711896310462694910cb61e82057cac71586295c5518abd15922a1c2c686012cfe21ac555855b007501860018023001e002c00f92072c9200e403b80610bea4ac41729057018600ac2ff88a3015d034647d86ea818b1634712882a815f026c05780c516ce2d8c4c8811d16c90316062865f0fc61f6c47d8773185a30848f589ae805717d400e9315015613a4015931c818b309c61b89a9186a306c2168bfc818749c409581a5263902be5268a4912be0474525409b986630744d5811d18510186001800f0016008c00f80390b86228c00592070366592403b801f013602bc33780c3018a2db45b38b6b16de2d7c0308990818b481cb2480c502e6197c3ee87e30fca1e5c3d3878f2c92481c0688c45135a45b460040d18b162144a47859f0bfe0c0c105853d12561afc2b386770ec503165268a5314a229544af80611489030e09a80c502e62932057c00b240e592404d81b300ee19c470b8afd026a041a04dcc33187e30f461d8bff1356018630081c1041100e6b249207003a4d7c2a285f50dca239446485c3021a36b40e78027041a020401c82930496211c4ae965280730b741ba88470b11003e00185ef001e00e499580611ca63d0c308881f015e034419f80ab1c92030c532809b0cd203f45e18ba7178e05a45cd40fd9c92) (q (ReplayFast.packedGroup 6 0xc0c2d1803701de010c42c4063a4ce1eec1518b270a55010e00183010606170c01b80ef042216942d185c9255207cc0fd82ed271e19c402186ed23ba002c86f925b0e32419405780250896027c0aa80630822161c2a6807501622d646c68cad1a3235bc16495a48163002c057942b01620b4c307818a813f112c0058671036e15ec0b695bd0cf60cfc194809f16b236346568bcd1b160b2410e8582813f002ca15809f0163329c051ccab16fe01ec051409f85a61fec3e5865d1bc236642298cfe80f731ac65584291925010e021807b02aa4dc4198832d04b20d6c33b88470b0d01ee03884110b32161c04c85612a96096405e4043839a074c0b691ab03a100de03c8003062e0c045e480370086094c00593f705fe08542e383011792094c145828320ae394c02581fb271e01ec0ee854b0102142c1c883d5080a102432095e30bfe282c2cd8a0480f74d7c27285ed00af190433a832c8087000c18b82ff06022f240fa804b0d321c3c2f88611129e010c88391a30c79010e001831705fe0c045e481f50e1e012c34c8611129e46ac2f893f70b7e1694228804303ba0e14af1833f094a015c05a89ce80af196432f87dd1bea0b5c34f4043a6be1b2442b84452bfa2e2201bc003062e0c049fb8bc902c20bfc01b821504a60a0c2e1800b285637dc87b8fbf214e038c25d810d284d00de001831705fe0c045e4804b0d3207d4387809f0bd64e3c01b9107119e1a9c1d880f5065a19d4338894f0a962aa48d580430eb100de001831705fe0c045e481f50e1e012c34c85eb016221640588003062e0c045e482ff00961a642d281f50e1e027c1f985eb0b2e02740b0938f0a021d541c0843f03ba0bb4790950d206e447c8528efd21ea01ec03980370756015c03e829f225a15a439f88ab226102c6001831706022f2417f804b0d3207d4387809f04b217ac9c7935f0d9217b442b832d06b619d4423894f17121112057caab0cce01a2055c0ab01624f4a055c4f112ce57b452d409f83ea012c9c785c9076e441a04dcb9b043a345204cc61d0c3602f2047cd311aea35ec6a78a73086102361308a0c802f2e9c6a08d3b002e34fa03fcb5909ea2d5a03bc5751a8234ec03b82cd043a371c6e8942f277101de2ba943d1a8101d66958d411a7633fc2938d3e80d72aec0cd8a8480bf288c50c9041143500e65648a87156a2aac5519631158d00d60058118804701c420a401f87a256bc1814019957a2a1c10792bc802f10a4051401395862b1c55e86010cb61cdc3ea400f820e3cb2003ce8720da1a9c96b40038006003c0098023003e001c72985f505ca006401585ff0c2e017c00b8e4911b601dc01a803901ae01d43a587b900d623ec09d876d00fd01d603a8ba7175a2f2ca658b9a80eb392417b807511f603143b689c680eb34fc6ac8d8909f201d201ac8db1c922af401a8a3f14ae595417b80fe80ef005c00788db0026000c01180071ca60064724801f05ca00ac30b805f0bfe17d48c88ec320ca008401c80d7078601dc47d858d0eda1acc17b807f975a21344ce40778636362417b8075843a162c9784039826e3102010ca8715562af4563836b152d005e0118003000e004c00780170042228c00f8e5305ca00ac30b805f0bfe00642fa801d00ea01dc01c874b013606aca5640398072027a015c0ab00560c54af340779ca6006417285f5003e303c5b08c112732087406281fb0bfe51c40158143019901d66098c3d18862db4820865f18061f8c26d87a7262a17fcb1a4021802e003c0018023000e394c00c80131266227c010405f862a0b02010c9330cb2293c5238a4d14923f5c820856f148a1d2c525401985ca17d400e82152c8616fc5868fe50b61005e0078003000e008c17285f5003e007400991911d86502c93b8e97005616fc2ff83230042005c02f801900ea03449158b95177e2ec42c8961a80eb2e8c5cf8b9303622e7200cc65905ee197c3ee87e30fb601d43b488fb003101d63f187db0f4e23ec38881131a65017e32c831b05ee197c3ee87e30fb61da43d3871101fa0064b1a90411a25005e024805f0162018400b82f7146628dcb3f8a38802f196400b40618b1a164455b40178d061acc3b388fb002d017e5488a8914f22984545404995262ae45418abf1eda2a7a010c02100720c6c5b18b6116d2532c5af40398cbe1f8c3d3803911f6599461d40399d12304a010ca4f148e294c4af80b31489001e00980030092001c0308021174e2eb45e38bc31eda01fcb2a8b9a8043000c0098049000e018401080750bf6480c04c40219392595402f40078092003c46d80390046007c009800323222324003812b024e01dc0468e4901ae00842ae853f0a72107c04782f7015e04c40518d5701aa10c2057cd3b1a82028e424880b2921023603b88db0bf20854675932b2a3655048328983011a028c0638591018602bc5d640c7941635ac19b8a3c81870bdc10e859125e2583c300871309760c42051cd3b1a8218041e14077988e2dc46128c17189a26cca4881ef1099012600780130072028c001802311460122030c0390046004c00780030bf208548679401062a01dc675954124d201641718fe50b5d012602485c300c2030c06385fb2406034a063c09f01da0c540b088511df630ea061c0490b8630f4061965501e101860658c12809317e410a90cf062a) (ReplayFast.packedGroup 6 0x24410e8eda80bb1b9402e4083800600bc18180cd0162002495481f3006e184404180b30a960e1402d832918d6329c5bf8b0b1912324c64d8091043a153c65f8edf126e470a066cecf26ae02bc8ee81f501371bb4474405d81621c64004800306064aa40f981fb005e00dc9c780d1246e549404191dd089223a40b782110b8a4784a1283ef23660cac1ac887f0586026c162863100b9026e65c8b91163633bc66e829d19e5017602e80d30136024406640d396a6087456e40cd85022374381821d0ed634eca278d568107000c0689525060607cc9c785e90c2202cc895960109d6074c31e80830d360ca406685c5129e0fa406f8cbf1722087467740d181a2034c19595ab015e0d6443f80c681a70c0c8ee938f03ea476c12f86ed11d2029c30c85f10b8a1ab432091a901050346031935680b702c438c800900060c0c0fd86e500b60b0c91b80d306620cac057815f02de0cfc0128b832856032c8d087330c921c043be80d1050202441ca8d0523d23432069c02f0dca016c18181f5284a17a4256869b0a21016e001802f0dca02c438c800906064aa40f9805b06620cacad580af02be05bc19f85f12bb6031c012893f170657f40698fc101c20142069c1fb0c5e50ac06587330e021df43c8864901a20b246f78de104f6173c2e840d196ae2d0c8c68b2481974f441b381c51691016e001802f0dca0c0c0fa805b23ba097c37688e9014e02ec30c85f12bb6548202dc003271e1b9418185e90c220e141a582590c820d6c02d40b18012000c18192a903e607ec180802f006e4e3c00593570bd2184405982590196152c0319525225658049da84eb010618f4194869b019a02c432f40cd92320fdc2e340b18b8a069c058405f8cbe1f8c3f386f30e76017a065c003001600bc30880b304b217a40048303006e4e3c3728385095a0d6c19480cb0c821a6c98240cb80164aa40f981fb03ee571441c893f0b8e169432f80b181be32fc70a82330395017e1b282370202087462d400980060c0c95481fb005e4e3c004871914562aac5438a6715462b0c048805f156a1b9454b80b1066256ac057816f0b8a00948f083ed14ee0e741ef8f02818f17c41c140b1952e28ac5438ac3154607ec9c7823d04fe1c0c3cc876b289e29dc2e293691579017e27e81c50a9e36bc0af8331065a08f419f827f29720d9a004c003005e00dc00593570c22017c2a58063058602cc11e80b114b228545e78091001209f2059d54b015d02c6161830106060964b0093b50cbe1f9c39d8083067e2f3c1b24083865a01ae86f815480c718442f4834b0c823e1c26b84e50af2047c41186fa80bf18442f486e5095a0e141ad835900be1904a9285df0eb2144202fc303271e016e41c81ae805f00dc00182ed005e2f240858e51047a050c02d806300ea017c0fd82fd00d501d66358ca7195a2dfc2a48b0a80d71c64b458ddd1bbe19b48ca86f516a6460c56e405f800600dc017810b179208f402d80630e32050c176805f0e1e028c12a968b002e1974a1591a1067e28d200bcd2b002e33fa02fc109020a4e3c12d805f0051018e38c8a2b152e2aac54393ad0cba199c360405b9792050c11e8109020a042c07d82ed271e002c12d802900b6017c17e81fb05da018c32c865f0fba1f7c380806b192231a41708b0880d7181c32c80b327a613c2031c6590cbe1f743f187df0de6018c8c482210cce1e42031c65904e258ba02fc2ff029e0b542e185c90bd60ec42d7405ba71e002c12d8029047a02c4021805f03f6441c1c9805a80bf0bb43f4875100d6017c0318fd68087002c2e185c9076258440fd93310e021da402183390f76217413f4043943a4d9c50d402f85da000c18181fb03e64aa40218075042200bc37691dd0016437c0b7942b004a112c04180a301875a2c38c80c3047a0cac19f80b59bd64682051c00b194e028c656408385da083c5158a87275a3bba03ac04300060c0c95481f303f60bb40088075010602bc11e80c326e256ec19640af866256ac474408385da28ac54393ad01223bd203ac1fb05da1b543338ded2be22ceca628c8c80c70b3c6f6402f805e018c2f58858805f018c02185eb0b52000c181821128b60c0401b938f04620efca9d81a71706215c11e802f065203e4b368dce805f0c0c95481f303f60c04176832d01ee057c01780c3015900be17686590cbe1f7403a808309da04bc01790c9222205441198e808107197c3f186f30fba1c0427682ed01060b4c93387bb0b0a441411d83f90435018e00183010bd64d7c02185a907260c0c10892a903e607ec1768037016a0cb4195806321be08f405780c3818631ac6538b7f161602444dc40c381862d645e68d8b0592087484d40c38e320b4c7dc8ded213637ac8ca810d15b902d62f585a90cea19dcaa5894f065223148d180f9028e161a031c303255207ec18c832d0656057c86f823d00b6018c05a8c691612024478d40b58c0e196432f87dd0fbe1c043b480b30a0613c2059d43b03c62bfa031c05b05da197c3f186f300c6020e8c488c30441018e32f87e30de61f743be870105a6499c03187bb1f723d6477a90fb04760a8c0418b2701d60aa418580c10aaa14a202dc05b0163297c5e788c280b7197c02d87dd0e021da43dd8a1d23c6286a04fc54f2b9901d636b8bcf0f22199c52f8a7d143e4f8455240438b86)))) (q (q (ReplayFast.packedGroup 6 0xa0c0318013012e016e6538cad00b632aa04bd11101070b4c19d83c680d71334ae5841280273924a158ac915562a8c55a856f0025016e5bf805b1945018e5138c7a80b718040624051832a000201cc003000200841298038807b0144533402380760fb436790fd01c21ab2010c0030606008405785c312321a6402780411b4a1b3a010c02100060c0c180831700020bc42fb82110046002c3da942b0e32057c02d8063007a16a2028ca9715562a8c3c48ab4807b0bc438c830304221ed40af803d2856016c376816f004a437c2fb945b05da014401b806b04be0cac19f86772d16468432e8de91a56348c2a78d3080d7029c05d83ce806f2b1c5648ac30c0200da031c2ed0b920d24888968b0079016e832871907260eec9798b2f1a8231ec6988cc528ce593a028c4dd08223c940aa403d9912324c63d809f193500de01e8a2a8047000401b959d0b92000c1808023062d00f65648a67019e2ad2011c303271e00e412c803d00a2009409184cd00b6253c21a838f004602f202dd5bd00460262028d0df2b3a213c0b7843903460e442048154807b00e412c8301271e0cb401e835b0cea05242668e3f129d00f6181938f065a03e433a8609109d00e6195867526ed00de000800305da0c0418b8303271e0ed442780e90b4a0844a2d812f1d7e4324888829f006e0c6407b91471fb20c2c0ce834d023500de33a8a248043000c18180010e1602bcaf986988033249c79e4017ac221c3a004c09b0f690006001938f006e002466780011792042c0828c4f0286094c014800b002e394c2fa854b0032008401e85c70076194c1cf914d09ee014401c915126a22c548df403d979209342728599218a0cb433b8eeb0b0e02f43fb83e708290086a0483c9071613942cc90c5065a19d433b86410b0e12dc43840198216394c2a585f5199e4e3c10a90cb0b560bfc0a680190c7616642c3856110dd00662fa8b0d012e11dc7c386730b0d005e01b8001021600240018bc904a6002c832942b189e333c9c78105005209340a1823d01f600542e18021002e028c01c8019026a0a84a4285b7057d00662e1810b17924e3c51a835b065200640a58847082610741f38071017900e601e959124220b5200cc35b02164e3c1e4838b108e19dc20d87f70b0d00562fc821521960ec40cb4001800600dc00480391ca600042a580150a220c0c1068ccf271e394c2a585f526920064a2683af19aa00a431f8645024613a4446401990124e3c255801919aa1d8435c40198bea18fc322867528e6423200ac00306060834667938f1ca6152c40481fb26920c042e39305075e0e4c207840b0052048c00a87ed00d61ae200ac0031012002c00a85f50c8217fc33a832d0656057c11e80570032172c8bc833b1945015e68b8b9b1a2a03146884019a85647346b386471b090056533833b0029000600180090072202400585f526920c0c3728001003200ec1e48653073e4534028915120ae46cc0f34051a9ba0f7c6b5941d1b1100662fa938f2d0e513466a400180064e3c01b80390dca0024404800b20ca17d4181820d03f64d241808ccf0b8e13942cc805100320004204805b004a0f9c0b78cd500ad016e40491d309ca0fcc8328e490ad617d431081fb04ce04bc01495bd25960fc403180e90c8219ec24681b70586564414186b9067e3b9c0af805b18d632ac6498c7b1276328a02dd42b06760d8c39987350e621b5c3788187030a08ec11b803300a603049e6956703da1a4c34a869d0cfa1ad43b2810309960e5c8a9400189ca16642fa938f02da10542c380710ac2000466a864080332b1c0308a9715562a1c55e86df074600640bd8d1a80a321040b7832d0d720e0a01cc30303f600249a4805b00a2152c9f4800b285600e445b842301aa04d42c5807b8676129a028c05b000600249a485c3060608340f98301006e333c03d800b00a200840518083052202c4059802507ce0334038840710e6166484640cd883a139c439832d21be2f9c0b740b39b4a4b2c0a884070b0d02c6667938f0832104c03884d310e6059c1c8802881070e7c85a808307de0fb405480b9004a025c0b78928810700ec19d839f285639240fd8083229a24a47be90df078a49747e4830b178500865638021159218045614051a6922104a04801f07920e2c058922906060c049c7824d05160a0c1448051081a05440388599170e161a028c41b23520142058c20f004221b4561407ba6920c0c667938f04a64cf42f788112b5605bc1ac8025108201ec01d83ed01064a2c35d90510589020e01e8be9058901ee423841305d256f42f1405b800600249a4830303f600dc372805b162600e6005942b0072028c434813480b70c0c66786e52692094c99e85ef1022437c1ac805b00bb1f4435d815480b70a5c017c03d2b660552004c037000600bc0048bc9021639440a1805b0a9619c47679357019a1c3c00582ff004e05340a7844b07a2017402c92372a4a4aec31b856907e243f4723929719c5016e01b80090216000c5e4802f00b61c3c01381f505fe1cbc0a6814f07a2018c2e3811080c71394976858680bb2a5c5158a87041e2af404883a31e09016e0018009179200bc9ab825900c648dca92887923e643142759561065900260178003060607cc9548009016203343378083251e01742a5805b18d6329c5bf8b0b00f6) (ReplayFast.packedGroup 6 0x96411e8ebf14e2018407d92ab05fa015c02a8105111e022446780990cea01c417688bd2a1a010c5174055a55617ac70b87530a460c6408786c90bda0774074832f0cea19dc4a78441017a02fc77e8fbd214a43d48029037226a44c403e805503220a7c91d816480c3000c00a8217042200049c78753042a02742f58e1706020c5c02b8301042a085c04e938f04221d4c030816b00ef03e4b36842480c34e3c1f98215042e08442f58e170ea63afc2cb8a71109e04b40448845088617fc04c86750cbe15fc038832d0fc60f540aa815f0f4e06dc03080770cbe1f7432c82ed00d61e4203bc1011226316a035cde71b1e08cc6ea40618cbe1f9c39d87e30d161f743b486d707ba003c19e81871fae2f7c6c787411c09015e32c84ed0b92222c8bb8e0d0cbe3c6c8b884530fba37f43c8401580060004538938f05fe0c0c5f58317029a053c08281090036015c41b85f90532432c71682950016050c127802911122114a72801500c2016443786310c76159425b4061950e2a5c5338ab514ee12f432e8d9480af000c18182ff062e04240828001029a006c07d814f17d6015c76785f11f4e150c04e872f1dd2589c02e800b0e3200e402c94250c62017c1a7907b20360254655405f96ae2ce466f8b2e80bb1844044405780064e3c18182ff062e041402b800b0e3203ec0a78beb0072587c176805880732b1c3328038806f002c1768059006d015e3f49611028207e40be404f826a07ec1458283009e03541d182bf1a2e180402b404f9e721672011c5c31b4a008a01dc32b0cea552a01ac3392d16177432e8077174d008632e85751bc5004e2e49110801f286451490271441000601080fb0006000400787b300262f2401a800b2856003401d8c4f047a013c0fd82fd05063a143d990650be619c402884db0c8217fc02d86750a0a01ac3b68cab11f6328a028c5c72265013e0a1938f05fe0c5c0a78105021200a402c8285007a136c1d695cb082900f62e39536801b2a5c5338aa30676003201dc0010006003c3d980211792004c01a800b285639242f98143047a03ec004898b0e32009c12a81f505fe053c01c8059058648dca9282eb01ce0364862848b065a0e4c19f88d7234246541008ca280732a5c0068aa2806b000c9c7861104b656343048317020a042401440138002000c00988371e59004e001800f000217cc33887b31d0a00845e481430026002ca15870f13161c6483281f501ba0bfc1c9847d029a053c01a8059246e54948628569065a0cfc01c8c891926326c2a7895680731c6406587330e721da43c788bf1a56348c3a48d30806b4bcc54b401380064e3c00780010be619c47428021179218441c284ad04b2253c304833f06b616fc2318469071e4aac3209611058647cc8d981fb05fa213caf180f3229626d44b1805f139d003e0078003004200042e180350bf6463ca938bc904a6002c2fd85c3028608f417f8beb062e053c72480632a6e004a01ac00f0b86000c0108bc9028600041768035001650ac00481f505fe2fac476814f1c920b545638ac314562b243688a66806b0bb42e1814300064e3c12d958d062e0bf40a2814d029e04bc08281092d0600a43048439210a41548888e8102ba43248b880c92ad619e414f86932b8245ea007c001000600845e480fb001e00d40fa870f264600e483287190076324c5218c7a807700040078039000600845e4803503ea1c3c17e804b05e24e3c01d82ed27ee021cb4590f480730004001800f00422f2401a81f50e1e4c8c0fd823d01f600e4303865f0fba1c043b4850509e22bec63c943b14b500e600180210002003c5e4803503ea1c3c178932305fa012c07d938f007200ee082888f13c60ed430484390b9219d419690c5244e120c202839080730bb40ee94f721ea40dc05582d3137500d62fb938f05fe0c5c08289e31f3e1722010c00306020c5c097830303f60004227938f00423a142f987b30ce200e4027826704262024005906500760cc419595ab02be0cfc1ac84e3007a19dc33a863d0c82171c161868719aa0fcc0288483083e00d46538cab16fe31ec65194ab043a584a01ac00b007a4194a158e4900c200d402e8f3d29561e543ce86ef23ea1b6c11d852b279a4c1c6b04035801629bc01a8d3080c335d46a980611a6d01469298469096d00ee0018303009e0a0c126823d000200843d9880900164194a1580390be607ec028807b194e32ac5bf8c7b194603149d785ff0a3e00ea03dc7b31d0a17cc338938f00d60d6c271838280d72024196815f00d617fc33d8ebd0c8101ae02d805d003235d46a980618f12359a02ecd6d1ab21e246bd405b9a7e006469b4051958e0184533807b1579013e0008003004200e474285f306064e3c05781f524221a64004804f00820e14256825906b6171c2718e3f090500e60018001004217cc3388e8506020c5c181938f106e084401c87b50dda3a9486f805106560d6427180c723e646cc0aa4051a3b64c4405d861928d100e62f98611070a4ddc4a783590652118c237864123e61092010c003060607ec180831700024e3c010800f0bf6170c8c78039001650ac028809706620cacad5815f21be0cfc1ac816f007a009433a91bb00ba008c035828d08de016c04180b521ae445488485cf0b9501762fd847d00ba0a5a04bce490016170c2fd81fb047a)) (q (ReplayFast.packedGroup 6 0x1e8a01cc5251b09008600d800d05fa0c5c0098015001607ec00f80350022000c2e188b7010600841ac91110fa21aeca7486b8804307ec0058035116e020c2e18e491d7e0cb41959371047a0a0c7dc8063213643ec027830b09f22eb200fc011001a0004001938f0042007c04083b320d9008600880010a82394c00d80150016004c010920503ba170c81c84e1011900860498000803f0bf496b401b80064e3c008800d04260004106855d265614fc2878535051600a421e8056801b00440009655003e000c17f8317060604140848011000229c49c7800d0bea0a5412783290052056c437829b21420e0a006c003003e0d64009801500162fac18180fb05fe0034115801a803f000c9c782ff062e0c0c00080110656050c009801500162fac07d800d029e29c400f8e530046185c4378058803f002c07d800d0286006e2e18124801b2b1c332800c8023005400580130002000c00f8021003607ec01c8011067e392438c805d00aa01da008c003003e000400a8013004200ec00d803914e20044096832b26221a6448b804b008100e62a18a71271e157441a83591106160200dc01f0002150c9598013004200ec724801500161c6417f830301f6053400d8039007a0cfc02e80430402015202fc6650ff5010e5ab8b0b16b2199492e403d8002000c009802100760bfc181801f0a864acc00a800b0e3203ec01c814f05da0cac0a180588043007c0098003000229c45f593cb00221a64096832b0cee385c3d995e50d56170c232846b08e20e3c1ed82fd1136243200fc013002a002c0008003003e07ec010803d006a010c180804b0d32017c195404380260054005801f03f600840018001007600f401a8a71002204b4021805f867e392402a805d80ba35d2021c2fd00860caa02ec71919461c546c240558e3251f44018cab0e66032a021d3110d32245c020c04102a900f6538855d265617f4034832b06b221fc248403b862e2fca01acac7150e2af454b8aa30dee3a32010c003000229c4009801f002204b495489191d7e005400587192796024c34c8301240a0cac07d83590cee385caf285fd0e8e02a4a92890b247a254404388ad1caa1c340df93f901a5007e001961f0042005400587190026000c18180fb17d6000417f83170072053c538938f007a0164a92801f252e4aec41c86330069007e00980150016000c5f5830305fe0c5c0a6814f01f6000400d871900720164a92803d0042394431b86310c7619c40118359003e009c3da825f0a5e023c02f834f2105007e00f83f6806f29c49c786710c8220e401ac35900470cb4297867a804300540058013060603ec5f5800105fe0c5c0a6801b1ca2053c2de82ed00161c6401c82a10b8613d401b814304d100560098001000600542f782d10046084c010402385320c0a00ac00105a2004c001800114e200540fd8ebf00224aa409680230bd200d402182ed0b8622dc01d84228087005400980230bd2170c0fd8e0d0da900eeb458ded018500d601185e90cde000c0008a7100260054008812d255207ec9e5957f12220cac2e1844110e600d40498301240a03ec0ee83eb119a1c6444288ef115900d6000800300264f2c10c91df0a663b62011c003000229c40098015002204b49c7932b0042012c0208301062e008c1c28359006a47cc0aa40358c220d2c32088390b8d008e0098001002a00840208e171232007c48c80228043000cabf8020802b004c000800305fe0c0c5f58317029e005433785e905da00d419583590b8608ac01d82d5084500ee2e18751033d00d6001938f0606042408282ff029a053c0a2814304b61a2433b85c302b90056001830305fe0c5c08481050002008412d805d05da0052010c32b0cea178200ac00306060bfc0a68109020a053c0a2814304b602242e1867502b9004e0008003271e005410a8217007647740b5884f0026150c2fb8437076a1222009c003271e000400a8217042a00ec8ee816b109e4dc40058ebf03f6027402180210cde168c2f885a705da018402a8075006a0cac33b8535245a002c13a80128043010c001938f0002005410a803b23ba05ac9b88a7100423b3c08b8e170a5e01a419583590cea01ec765807d100e190203ec93f02ad01ee00183591d9e08549c7831705fa01eca9291f32b6e055203dc0c70f8e24fcb304077958e2a5c5338ab50cca2612034d1db1059008600a82150076002c0fd8001000647749b8938f02d6213c021806100aa0bb410b8211013a3afc03a968b0e32004c42285a9006a0cac19f80cb0ce21ccc298870107221744202866500421e4201ac1fb0016015403f82ed047a4c4401a8ae1122e0aec33280950c45018610a82ed042e027438c85412a3203ec17e810b115a22140ee80872d1606fc81640438076005410a8003271e00048ee816b109e1574995853f0be214d421e804300af0cac76c887280ab2b1c33280688087476c7a9403b80020b44001938f0002005401d8217042217ac3a98215013a010c1c2805d0652015417e810503ba40dc77e81772009015603b83008087000c00a8217042200049c787530076010c75f8215042e027411e81fb0e320bb402a80752d16379c84c8de5232a034a02aca871592299c55a93ad11a1004e17680ad00ea5a2c0094043802a08541768003042e0844000938f0ea617ac70b809d0076) (q (ReplayFast.packedGroup 6 0xd7c9c7831906020c0c144828306fa52848e091d104da470c46f816f099a05c405f919b004a188428a83f1003200248b793cd03421c9c7794009803204cc00a87bf24d601ba003c78506a64d3400387b31d0a1d2c1c2849713164c4418140078f0a476400e800700120c0c47685ed0d920ef401f8da50b862f8c00b400986a61e148ec934d003a07d4004800b0022003c988944b0251003e9c782d104b223a41dd800e80230d4c05294a12b7e0df2007c16f099a00940238482801744ec851400985e24ca40ac8008800f488400e4005800600048ec9371269a050c00e83f30f0a0d4c1af938f0632002c1338253000e07ec10a828b05120a0c338907906fa0bf4a5091c101b6003c310802b0c2e00144468b5d017e00442a5852f0a2a0064029802d002601b40e4916f0d26547c0d093b30e4e0aa484c40138c72004c01a40199cca38bc0ce872680270124009939915010046001938f0002002c0038215269a0a2c141907906a60df48e0800f294200ac44680bf0c2e2d743c280db23b20074002862105fa0a24133937102be050c1f9835f06321404958816f23860094ade80110a2a45bc0d087271cca3edc7ab9103005a146c0d440118a2a00540098011150d0056a8f86391c4e39cc7328e2f1cfe048408a872680230044009c133002639ec2298e78802700b494a852108a63364885401194fa29fc9818a7a801f1e14a5080db0ce24d34126825306a6476400780110a96474429788fc80235284338835323b2007492d857b004a210433d95bd0829003e9af8e1723a2187c13640078016000c00083530606001c98e901f2a29001e001830300024d34005824f049a094c8ec937102861e141a9801d271e00340ac8a71000e17b43648045007e0134aec80110aca14cc3ab837d00b2218c00784c480230d4c33d85c303d1003e0ac865f0fba1da414d80590cde07244709667002500369a6824d04a60d4c51a400b800600043c291d9269a002c0fa800d00960bf434c85ed285a063c2f58e172111003600592a903f60004001835323b24dc49a681430f0a0074180800d05860dd48eb944b001e0e14a1793b9252e170c2d28415071e0fc44a780250bfe19cc3058011098a00644ef899d043e282a008c65f0fc61bcc3458011003608dc81e82271212409c185899a80234e244ba400f800600049a6800b001a512c1a9938f001e1bec0da88e2801f05649a682af2896476400e938f2b7e50bc05286e1096a05bc337802510ad0036001830100164aa4000934d03ea0d4c8ec9371028600741f9878506fa06dca5091c1001a474434081db04be03942e68385252e170c2d28597082a0f541c7894f0a2217fc339800f098a005431c8010802b39bc71789072a9d003e32f87dd0fc61f943d3868b0f1e003c00a801b0aee007c50489131335007e04284c11301006e4fe8085130d00564ba8965291a25b2007c133001e547c31c8e271cde39ec73f89070066124c3a1400f8ed2003c0098577002a2a544268aa0802b4e2426082791d2629e2009ca9b109a2a32008ca0f13be08244ff400da9421e148ec801d02b2075c474800d0afa46942d1895c801b0d4c9c78835013219ea005c00300021e141a9934d003a0bfc181800b001a0e1400888ed00ce04a412f401180060004006801306a600743c2830300160e1472880fb23b2057c9a68143271e005453885411c2e006c1be81b723a21a043fb88df01ca41b494b88f9080618acaf2854d002201644308a87012228aa008c0590cbe3c54008401b90a618b447b401995ba2ce459281e1131d00561a9801d0f0a002c1c291d9271e43148448009014a02e40da807306fa009c1f8867b00ca18c420d4013ac060072006c003000200743c2830300160d4c8ec934d001a17b447686c9007e01346d285c32c22097ca128128801b000c000801d0f0a0c0c0058353269a003400985fd1c2e125c51a4013801a000c1818001003a1e1400582ff077e004c836808a8027000c00091d9060600741df835306fa41b48444011a35e0042006c0030606000400e91d906a64d3412c825b000e0032008ca2114fe0cf40c4400da18a422405280a080170d4c8ec8159218a422405b80a5036a0df433d82ef0c224d3c4c5400180020044b2a80110016394c00c801b001a0054001800114e24e3c010865500260b7c17386b919aa22342978531006246cc147401380220064001938f0042002c2fa83010026005400681fb003e000475f8a7100a200dc2ff888d00e21cf401c901f202d0086008800b0bea000c00c8301003e003410980150026000436485ed00f222cc35c8675006e171a005c019060203ec0098015003600340fd801f001600d445b813505420ceca3e40198006008c1ac8011004217d4729800d05fa0c5c00d8213041a0004538938f00320cc40b593710a5e14c4014802f052e0b9c3f68cd5111a05548d98031907232d200cc013002a002c00d801f1c92008c19f803b002200842fa8e53001a0bf418b80031d7e07ec0008a71047a0a241418329007a00c400c85ff006e171c3e3403d83be039495b8038807705e46518d850676017a011c0110042394c18b801f0006003475f81fb002a004c0008a71271e0cac011823d050617fc4468039801600d401c8e0d00d601c42e340398016016c01c80191b022f0cb328ca30c1e) (ReplayFast.packedGroup 1 0x1800123b24dc49a6814306a60014003965500120034844931c801346449a6824d2caa094c133844f003a0fcc3c2835323b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36751 : (runProg 6 (evenMask 217) (s36751,get4 s36751 0) p36751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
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
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6693 := (m.poolC false [43, 51] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h44 h46 h52 h54 h64 h84 h90 h94 h108 h123 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36751 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3927,(R (R Z7349 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z877,(R Z4889 u115 115),Z877,Z877⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5537 u115 115),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2826,(R (R Z6639 u44 44) u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4353 u91 91),Z7560,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1102 u54 54),(R Z5142 u84 84),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1971,(R Z5619 u107 107),Z1971,Z1971⟩,⟨Z3319,(R (R (R Z6879 u44 44) u52 52) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z458 14),(R Z4546 u124 124),Z7713,(R u14 Z458 14)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5240,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2136,(R Z5717 u107 107),Z2136,Z2136⟩,⟨Z3528,(R (R Z7005 u44 44) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u14 Z664 14),Z4773,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1659,(R Z5443 u91 91),Z1659,Z1659⟩,⟨(R (R Z2501 u108 108) u128 128),(R (R Z5855 u115 115) u124 124),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3738,Z7175,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4034,(R Z7413 u28 28),(R u65 Z30 65)⟩,⟨Z935,(R Z5066 u84 84),Z935,Z935⟩,⟨Z1873,(R Z5555 u107 107),Z1873,Z1873⟩,⟨Z2878,(R Z6729 u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),Z4394,(R Z7591 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R (R Z5162 u84 84) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z5640,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3373,Z6904,Z3373,Z3373⟩⟩,⟨⟨Z519,(R (R Z4616 u107 107) u124 124),(R (R Z7746 u28 28) u52 52),Z519⟩,⟨Z1464,Z5262,Z1464,Z1464⟩,⟨(R (R Z2213 u44 44) u59 59),(R Z5758 u107 107),(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,⟨Z3594,Z7038,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z725 7),Z4815,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R Z5466 u91 91),Z1726,Z1726⟩,⟨Z2598,(R (R Z6155 u44 44) u108 108),Z2598,Z2598⟩,⟨Z3784,(R (R Z7211 u44 44) u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4172 u84 84) u115 115),Z7461,(R u65 Z64 65)⟩,⟨Z1030,(R Z5102 u84 84),Z1030,Z1030⟩,⟨Z1911,(R Z5575 u124 124),Z1911,Z1911⟩,⟨(R Z2928 u128 128),Z6782,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4434 u107 107),(R Z7621 u52 52),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R (R Z5184 u84 84) u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2044,(R Z5667 u115 115),Z2044,Z2044⟩,⟨Z3430,(R (R Z6928 u44 44) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4687 u124 124),(R (R Z7783 u44 44) u108 108),(R (R Z572 u28 28) u44 44)⟩,⟨Z1554,Z5289,Z1554,Z1554⟩,⟨(R u126 Z2380 126),(R Z5786 u124 124),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3633,Z7075,Z3633,Z3633⟩⟩,⟨⟨(R u14 Z771 14),Z4839,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1754,(R Z5495 u91 91),Z1754,Z1754⟩,⟨(R (R Z2713 u115 115) u124 124),(R Z6343 u52 52),(R (R Z2713 u115 115) u124 124),(R (R Z2713 u115 115) u124 124)⟩,⟨Z3827,(R (R Z7261 u44 44) u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4237,(R (R Z7508 u44 44) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1073,(R Z5120 u84 84),Z1073,Z1073⟩,⟨Z1951,Z5598,Z1951,Z1951⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64),(R (R Z6825 u44 44) u108 108),(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4481,Z7659,(R u71 Z367 71)⟩,⟨Z1217,Z5223,Z1217,Z1217⟩,⟨Z2071,Z5689,Z2071,Z2071⟩,⟨Z3472,(R Z6969 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u14 Z605 14),(R Z4755 u84 84),(R Z7821 u52 52),(R u14 Z605 14)⟩,⟨Z1614,(R Z5421 u91 91),Z1614,Z1614⟩,⟨(R u127 Z2435 127),(R Z5821 u124 124),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3677,Z7147,Z3677,Z3677⟩⟩,⟨⟨Z809,Z4861,Z809,Z809⟩,⟨Z1782,(R Z5519 u124 124),Z1782,Z1782⟩,⟨(R (R Z2767 u113 113) u125 125),Z6509,(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩,⟨Z3861,Z7296,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3982,Z7370,(R u1 Z17 1)⟩,⟨Z887,(R Z4895 u115 115),Z887,Z887⟩,⟨Z1854,(R Z5542 u107 107),Z1854,Z1854⟩,⟨Z2848,(R (R Z6691 u44 44) u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4358 u91 91),(R Z7564 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R Z5148 u84 84) u107 107),Z1108,Z1108⟩,⟨Z1975,(R (R Z5623 u107 107) u124 124),Z1975,Z1975⟩,⟨Z3333,Z6888,Z3333,Z3333⟩⟩,⟨⟨(R u90 Z480 90),(R Z4570 u115 115),(R Z7721 u52 52),(R u90 Z480 90)⟩,⟨Z1355,Z5244,Z1355,Z1355⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5730 u124 124),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3545,(R Z7014 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4778,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u1 Z1672 1),(R Z5448 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2506 u108 108) u128 128),(R (R Z5864 u115 115) u124 124),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3758,Z7182,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4130 u84 84) u91 91),Z7427,(R u65 Z34 65)⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R Z5070 u84 84),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨Z1879,Z5560,Z1879,Z1879⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6746 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4405,(R (R Z7601 u44 44) u108 108),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z5168 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),Z5647,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3384,Z6911,Z3384,Z3384⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4644 u124 124),(R (R (R Z7755 u28 28) u44 44) u108 108),(R (R Z543 u91 91) u107 107)⟩,⟨Z1487,Z5269,Z1487,Z1487⟩,⟨(R Z2318 u46 46),Z5765,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3610,Z7055,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z740 71),Z4819,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1735,(R (R Z5475 u91 91) u107 107),Z1735,Z1735⟩,⟨(R (R Z2607 u113 113) u122 122),(R (R Z6217 u44 44) u108 108),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,⟨Z3792,Z7221,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4180 u84 84),Z7469,(R u65 Z68 65)⟩,⟨Z1049,(R (R Z5106 u84 84) u107 107),Z1049,Z1049⟩,⟨Z1921,Z5581,Z1921,Z1921⟩,⟨(R u57 Z2936 57),Z6794,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4446,(R (R (R Z7628 u44 44) u52 52) u108 108),(R u7 Z339 7)⟩,⟨Z1193,(R (R Z5190 u84 84) u124 124),Z1193,Z1193⟩,⟨Z2054,(R Z5673 u107 107),Z2054,Z2054⟩,⟨Z3436,Z6937,Z3436,Z3436⟩⟩,⟨⟨Z580,(R Z4700 u115 115),(R (R Z7793 u44 44) u108 108),Z580⟩,⟨Z1574,(R Z5296 u124 124),Z1574,Z1574⟩,⟨(R u126 Z2391 126),(R (R Z5794 u107 107) u124 124),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3644,Z7100,Z3644,Z3644⟩⟩,⟨⟨Z783,(R Z4844 u115 115),Z783,Z783⟩,⟨Z1759,(R Z5503 u91 91),Z1759,Z1759⟩,⟨(R (R (R Z2717 u84 84) u115 115) u124 124),Z6407,(R (R (R Z2717 u84 84) u115 115) u124 124),(R (R (R Z2717 u84 84) u115 115) u124 124)⟩,⟨Z3831,(R Z7270 u52 52),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z161,(R Z4314 u91 91),(R (R Z7518 u44 44) u108 108),Z161⟩,⟨Z1077,(R Z5127 u84 84),Z1077,Z1077⟩,⟨Z1955,Z5605,Z1955,Z1955⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z387,Z4490,(R (R Z7674 u44 44) u108 108),Z387⟩,⟨Z1228,Z5227,Z1228,Z1228⟩,⟨Z2075,Z5695,Z2075,Z2075⟩,⟨Z3500,(R (R Z6978 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z641,(R (R Z4759 u84 84) u107 107),(R (R Z7827 u44 44) u108 108),Z641⟩,⟨(R Z1630 u64 64),(R Z5425 u91 91),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2449 u107 107),(R Z5829 u115 115),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3708,Z7153,Z3708,Z3708⟩⟩,⟨⟨(R u1 Z817 1),(R Z4866 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1813 u107 107),Z5524,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2800 126),Z6521,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3866,Z7300,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R (R Z7392 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u90 Z899 90),(R (R Z5058 u84 84) u91 91),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1863,(R Z5546 u115 115),Z1863,Z1863⟩,⟨(R u127 Z2853 127),(R Z6703 u52 52),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u14 Z267 14),Z4370,(R Z7576 u52 52),(R u14 Z267 14)⟩,⟨Z1118,(R (R Z5152 u84 84) u115 115),Z1118,Z1118⟩,⟨(R u7 Z1984 7),Z5629,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3341,Z6893,Z3341,Z3341⟩⟩,⟨⟨Z493,(R Z4590 u107 107),(R (R (R Z7728 u44 44) u52 52) u108 108),Z493⟩,⟨(R (R Z1365 u28 28) u59 59),Z5250,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),(R Z5741 u124 124),(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,⟨Z3572,(R Z7020 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z710 7),(R Z4799 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5452 u91 91) u124 124),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u57 Z2518 57),Z6033,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3763,Z7195,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4143 u84 84),(R Z7442 u52 52),(R u1 Z39 1)⟩,⟨Z973,(R (R Z5090 u84 84) u91 91),Z973,Z973⟩,⟨Z1897,(R Z5564 u124 124),Z1897,Z1897⟩,⟨Z2911,Z6764,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z327 71),(R Z4413 u124 124),Z7607,(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R Z5174 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),(R Z5654 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3390,Z6918,Z3390,Z3390⟩⟩,⟨⟨Z547,Z4660,(R (R (R Z7763 u28 28) u44 44) u108 108),Z547⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z5277 u107 107),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2330,(R Z5772 u124 124),Z2330,Z2330⟩,⟨Z3614,Z7060,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z748 71),Z4823,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,(R Z5482 u91 91),Z1741,Z1741⟩,⟨(R Z2612 u122 122),(R Z6255 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3806,(R (R Z7234 u44 44) u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z88,Z4200,(R (R Z7479 u44 44) u108 108),Z88⟩,⟨Z1056,(R (R Z5110 u84 84) u115 115),Z1056,Z1056⟩,⟨Z1925,Z5588,Z1925,Z1925⟩,⟨(R u57 Z2945 57),(R Z6804 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4453,Z7635,(R u7 Z343 7)⟩,⟨Z1199,(R Z5212 u91 91),Z1199,Z1199⟩,⟨Z2059,(R (R Z5678 u107 107) u124 124),Z2059,Z2059⟩,⟨Z3446,(R (R Z6942 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z589,(R Z4713 u124 124),(R Z7806 u52 52),Z589⟩,⟨Z1582,(R Z5304 u115 115),Z1582,Z1582⟩,⟨Z2406,(R Z5803 u107 107),Z2406,Z2406⟩,⟨Z3653,(R (R Z7114 u44 44) u108 108),Z3653,Z3653⟩⟩,⟨⟨Z801,Z4849,Z801,Z801⟩,⟨Z1763,Z5510,Z1763,Z1763⟩,⟨(R Z2740 u54 54),Z6429,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3837,Z7278,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z185,(R Z4326 u91 91),Z7532,Z185⟩,⟨Z1082,(R Z5132 u84 84),Z1082,Z1082⟩,⟨Z1960,Z5610,Z1960,Z1960⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z6861 u52 52),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z410,Z4502,(R Z7691 u28 28),Z410⟩,⟨Z1232,Z5231,Z1232,Z1232⟩,⟨Z2079,Z5702,Z2079,Z2079⟩,⟨Z3510,Z6987,Z3510,Z3510⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4763 u84 84) u115 115),(R (R (R Z7838 u44 44) u52 52) u108 108),(R Z649 u78 78)⟩,⟨Z1638,(R (R Z5429 u91 91) u124 124),Z1638,Z1638⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5838 u115 115),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3715,(R (R Z7159 u44 44) u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u1 Z830 1),Z4879,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1817 u107 107) u115 115),Z5528,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u126 Z2809 126),(R Z6543 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3875,Z7311,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4018,Z7404,(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R Z5062 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1868 u108 108),(R Z5551 u107 107),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2860 127),Z6716,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z296,Z4376,(R (R Z7584 u44 44) u108 108),Z296⟩,⟨(R Z1127 u94 94),(R (R Z5157 u84 84) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),Z5634,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3355,(R (R Z6897 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z503,(R Z4606 u107 107),(R (R Z7739 u28 28) u52 52),Z503⟩,⟨Z1447,Z5254,Z1447,Z1447⟩,⟨Z2204,(R Z5750 u124 124),Z2204,Z2204⟩,⟨Z3579,(R (R Z7031 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z719 7),(R Z4809 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1718,(R Z5460 u91 91),Z1718,Z1718⟩,⟨(R (R Z2581 u52 52) u54 54),Z6057,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3778,Z7202,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4158 u84 84),(R (R Z7451 u28 28) u52 52),(R u1 Z44 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5094 u84 84) u91 91),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1903,(R Z5570 u124 124),Z1903,Z1903⟩,⟨Z2920,Z6770,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z331 71),Z4422,Z7613,(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R Z5179 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,(R Z5661 u124 124),Z2030,Z2030⟩,⟨Z3424,Z6923,Z3424,Z3424⟩⟩,⟨⟨(R Z568 u44 44),(R Z4674 u115 115),(R (R Z7768 u28 28) u52 52),(R Z568 u44 44)⟩,⟨(R u62 Z1515 62),(R (R Z5283 u107 107) u124 124),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2345 u125 125),(R Z5779 u115 115),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3618,Z7070,Z3618,Z3618⟩⟩,⟨⟨(R u14 Z761 14),Z4834,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1749,(R Z5488 u91 91),Z1749,Z1749⟩,⟨(R (R Z2635 u52 52) u59 59),Z6323,(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,⟨Z3821,(R Z7246 u52 52),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4214,Z7493,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1064,(R Z5116 u84 84),Z1064,Z1064⟩,⟨(R (R Z1945 u46 46) u54 54),Z5592,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6811,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4462 u124 124),(R Z7646 u28 28),(R u71 Z363 71)⟩,⟨Z1206,(R Z5218 u91 91),Z1206,Z1206⟩,⟨Z2067,Z5683,Z2067,Z2067⟩,⟨Z3454,(R Z6961 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z596 u108 108),(R Z4724 u124 124),(R (R (R Z7813 u44 44) u52 52) u108 108),(R Z596 u108 108)⟩,⟨(R u127 Z1594 127),(R Z5310 u124 124),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2423,(R (R Z5812 u107 107) u124 124),Z2423,Z2423⟩,⟨Z3668,(R Z7126 u52 52),Z3668,Z3668⟩⟩,⟨⟨(R Z805 u78 78),(R Z4854 u115 115),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1767,Z5514,Z1767,Z1767⟩,⟨Z2749,Z6447,Z2749,Z2749⟩,⟨Z3854,(R (R (R Z7288 u44 44) u52 52) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4342 u91 91),Z7551,(R Z191 u84 84)⟩,⟨Z1090,(R Z5138 u84 84),Z1090,Z1090⟩,⟨Z1965,Z5614,Z1965,Z1965⟩,⟨(R u127 Z3257 127),(R (R Z6870 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4518 u107 107),Z7698,(R (R Z436 u89 89) u105 105)⟩,⟨(R u57 Z1250 57),Z5236,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2086 57),Z5711,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3521,(R Z6995 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u14 Z655 14),(R Z4769 u91 91),(R (R Z7845 u44 44) u108 108),(R u14 Z655 14)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5434 u91 91) u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2482,(R (R Z5845 u115 115) u124 124),Z2482,Z2482⟩,⟨Z3722,(R (R (R Z7168 u44 44) u52 52) u108 108),Z3722,Z3722⟩⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R Z4884 u115 115),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1825,(R Z5533 u107 107),Z1825,Z1825⟩,⟨(R u126 Z2816 126),(R (R Z6563 u28 28) u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3879,(R (R Z7328 u44 44) u108 108),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3939 u107 107),(R Z7351 u52 52),(R u1 Z6 1)⟩,⟨Z880,Z4890,Z880,Z880⟩,⟨Z1847,Z5538,Z1847,Z1847⟩,⟨Z2829,(R Z6647 u52 52),Z2829,Z2829⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4354 u91 91),(R (R Z7561 u44 44) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5144 u84 84),Z1103,Z1103⟩,⟨Z1972,(R (R Z5620 u107 107) u115 115),Z1972,Z1972⟩,⟨Z3321,(R (R Z6880 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z464 u26 26),(R Z4548 u124 124),(R (R Z7714 u44 44) u108 108),(R Z464 u26 26)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5241,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5721 u107 107),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3530,Z7009,Z3530,Z3530⟩⟩,⟨⟨(R u14 Z669 14),Z4774,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u1 Z1663 1),(R Z5444 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2503 u108 108) u128 128),Z5857,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3739,Z7176,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4038,Z7416,(R u65 Z31 65)⟩,⟨Z938,(R Z5067 u84 84),Z938,Z938⟩,⟨Z1874,(R Z5556 u107 107),Z1874,Z1874⟩,⟨Z2888,Z6732,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z319 71),Z4396,(R Z7592 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),(R Z5641 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3375,Z6905,Z3375,Z3375⟩⟩,⟨⟨Z520,Z4626,(R (R (R Z7750 u28 28) u44 44) u108 108),Z520⟩,⟨Z1469,Z5264,Z1469,Z1469⟩,⟨Z2295,(R (R Z5759 u107 107) u124 124),Z2295,Z2295⟩,⟨Z3595,Z7040,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z733 71),Z4816,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,(R Z5467 u91 91),Z1729,Z1729⟩,⟨Z2599,Z6173,Z2599,Z2599⟩,⟨Z3786,Z7215,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4174 u84 84),Z7462,(R u65 Z65 65)⟩,⟨Z1032,(R Z5103 u84 84),Z1032,Z1032⟩,⟨Z1914,(R Z5577 u115 115),Z1914,Z1914⟩,⟨(R Z2929 u128 128),(R Z6783 u28 28),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4438,(R (R Z7623 u44 44) u108 108),(R u7 Z336 7)⟩,⟨Z1182,(R (R (R Z5185 u84 84) u115 115) u124 124),Z1182,Z1182⟩,⟨Z2047,Z5668,Z2047,Z2047⟩,⟨Z3432,Z6933,Z3432,Z3432⟩⟩,⟨⟨Z573,(R Z4688 u124 124),(R (R Z7787 u44 44) u108 108),Z573⟩,⟨Z1558,(R Z5290 u124 124),Z1558,Z1558⟩,⟨(R u126 Z2382 126),(R Z5789 u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3635,Z7076,Z3635,Z3635⟩⟩,⟨⟨(R u14 Z773 14),(R Z4840 u107 107),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1755,(R (R Z5497 u91 91) u124 124),Z1755,Z1755⟩,⟨(R (R (R Z2714 u84 84) u115 115) u124 124),Z6347,(R (R (R Z2714 u84 84) u115 115) u124 124),(R (R (R Z2714 u84 84) u115 115) u124 124)⟩,⟨Z3828,Z7266,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z141,Z4238,(R Z7510 u52 52),Z141⟩,⟨Z1074,(R Z5121 u84 84),Z1074,Z1074⟩,⟨Z1952,(R Z5599 u107 107),Z1952,Z1952⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64),(R Z6829 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4483,(R (R Z7663 u44 44) u108 108),(R u71 Z368 71)⟩,⟨Z1222,Z5224,Z1222,Z1222⟩,⟨Z2072,(R Z5691 u124 124),Z2072,Z2072⟩,⟨Z3488,(R Z6972 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u14 Z609 14),(R Z4756 u84 84),Z7822,(R u14 Z609 14)⟩,⟨(R Z1627 u28 28),(R (R Z5422 u91 91) u107 107),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u127 Z2437 127),(R Z5823 u115 115),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3689,(R (R Z7148 u44 44) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R Z810 u78 78),Z4862,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1787,Z5521,Z1787,Z1787⟩,⟨(R Z2769 u125 125),Z6513,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3862,(R Z7297 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3990 u91 91),(R Z7375 u52 52),(R u1 Z18 1)⟩,⟨(R Z888 u26 26),(R (R Z4896 u115 115) u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1856,Z5543,Z1856,Z1856⟩,⟨(R Z2849 u63 63),(R (R (R Z6693 u44 44) u52 52) u108 108),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4360 u91 91),Z7567,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1109,(R Z5149 u84 84),Z1109,Z1109⟩,⟨Z1976,Z5625,Z1976,Z1976⟩,⟨Z3335,Z6889,Z3335,Z3335⟩⟩,⟨⟨(R u90 Z482 90),Z4578,(R (R Z7723 u44 44) u108 108),(R u90 Z482 90)⟩,⟨Z1358,(R Z5245 u124 124),Z1358,Z1358⟩,⟨Z2180,Z5734,Z2180,Z2180⟩,⟨Z3546,Z7016,Z3546,Z3546⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R Z4779 u115 115),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u65 Z1689 65),(R (R Z5449 u91 91) u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),(R (R Z5866 u115 115) u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3759,(R Z7186 u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4136 u84 84),(R (R Z7430 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R (R Z5071 u84 84) u124 124),(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨Z1893,(R Z5561 u115 115),Z1893,Z1893⟩,⟨Z2905,Z6748,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z324 71),Z4406,(R Z7603 u52 52),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R (R Z5170 u84 84) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),(R Z5648 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3385,Z6912,Z3385,Z3385⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4650,(R (R Z7757 u28 28) u52 52),(R (R Z544 u91 91) u107 107)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5273,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R Z2320 u46 46),(R Z5766 u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3611,Z7056,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z742 71),Z4820,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1736,(R (R Z5477 u91 91) u107 107),Z1736,Z1736⟩,⟨(R (R Z2608 u113 113) u122 122),(R (R Z6219 u44 44) u108 108),(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,⟨Z3801,(R (R Z7223 u44 44) u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4182 u84 84) u124 124),(R (R Z7470 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z1050,(R Z5107 u84 84),Z1050,Z1050⟩,⟨Z1922,(R Z5582 u124 124),Z1922,Z1922⟩,⟨(R u57 Z2942 57),(R Z6796 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4447,(R Z7630 u52 52),(R u7 Z340 7)⟩,⟨Z1194,(R Z5209 u91 91),Z1194,Z1194⟩,⟨Z2055,(R Z5674 u107 107),Z2055,Z2055⟩,⟨Z3437,Z6938,Z3437,Z3437⟩⟩,⟨⟨Z583,(R (R Z4702 u115 115) u124 124),(R (R Z7799 u44 44) u108 108),Z583⟩,⟨(R Z1577 u63 63),Z5299,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2396 u78 78),(R (R Z5797 u107 107) u115 115),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3645,(R (R Z7103 u44 44) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z790,Z4845,Z790,Z790⟩,⟨Z1760,(R (R Z5504 u91 91) u124 124),Z1760,Z1760⟩,⟨(R (R Z2718 u84 84) u124 124),(R Z6411 u28 28),(R (R Z2718 u84 84) u124 124),(R (R Z2718 u84 84) u124 124)⟩,⟨Z3832,Z7273,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z162,(R Z4316 u91 91),(R Z7520 u52 52),Z162⟩,⟨Z1078,(R Z5128 u84 84),Z1078,Z1078⟩,⟨Z1956,(R Z5606 u124 124),Z1956,Z1956⟩,⟨(R u62 Z3183 62),(R (R Z6846 u28 28) u52 52),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4494 u115 115),(R (R (R Z7683 u44 44) u52 52) u108 108),(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),Z5228,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2076,(R Z5696 u124 124),Z2076,Z2076⟩,⟨Z3501,(R Z6980 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z644,(R Z4760 u84 84),(R (R (R Z7828 u44 44) u52 52) u108 108),Z644⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5426 u91 91) u115 115),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2454,(R (R Z5830 u115 115) u124 124),Z2454,Z2454⟩,⟨Z3710,(R (R Z7154 u44 44) u108 108),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z823 1),(R Z4873 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1814 u115 115),Z5525,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u126 Z2803 126),(R Z6525 u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3868,(R (R Z7303 u44 44) u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R (R (R Z7393 u44 44) u52 52) u108 108),(R u65 Z22 65)⟩,⟨(R u90 Z907 90),(R Z5059 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1865 u108 108),Z5547,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2854,(R Z6711 u52 52),Z2854,Z2854⟩⟩,⟨⟨Z270,Z4373,(R Z7578 u28 28),Z270⟩,⟨(R Z1123 u94 94),(R Z5153 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),(R Z5630 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3351,Z6894,Z3351,Z3351⟩⟩,⟨⟨Z496,(R Z4594 u107 107),(R (R Z7729 u44 44) u108 108),Z496⟩,⟨(R (R Z1366 u28 28) u59 59),Z5251,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R (R Z2187 u105 105) u122 122),(R Z5743 u115 115),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨Z3574,(R (R Z7023 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z713 7),(R Z4801 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,(R Z5454 u91 91),Z1712,Z1712⟩,⟨(R u57 Z2521 57),Z6041,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3764,Z7196,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4146 u84 84),(R Z7446 u28 28),(R u1 Z40 1)⟩,⟨Z976,(R (R Z5091 u84 84) u91 91),Z976,Z976⟩,⟨Z1898,Z5566,Z1898,Z1898⟩,⟨Z2914,Z6765,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z328 71),(R Z4414 u124 124),(R (R Z7608 u44 44) u108 108),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R Z5175 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z5655,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3401,Z6919,Z3401,Z3401⟩⟩,⟨⟨Z548,Z4662,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),Z548⟩,⟨(R u62 Z1504 62),(R Z5278 u107 107),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2336,(R Z5774 u115 115),Z2336,Z2336⟩,⟨Z3615,Z7061,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z749 71),(R Z4824 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,(R Z5484 u91 91),Z1743,Z1743⟩,⟨Z2625,(R (R Z6279 u44 44) u108 108),Z2625,Z2625⟩,⟨Z3808,(R Z7236 u52 52),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4202,(R (R Z7483 u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1058,(R Z5111 u84 84),Z1058,Z1058⟩,⟨Z1928,(R Z5589 u107 107),Z1928,Z1928⟩,⟨(R u57 Z2946 57),Z6806,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4454,Z7636,(R u7 Z344 7)⟩,⟨Z1200,(R (R Z5213 u91 91) u107 107),Z1200,Z1200⟩,⟨Z2061,Z5680,Z2061,Z2061⟩,⟨Z3449,(R (R Z6955 u44 44) u108 108),Z3449,Z3449⟩⟩,⟨⟨Z593,(R Z4715 u124 124),(R (R Z7808 u44 44) u108 108),Z593⟩,⟨(R u127 Z1583 127),(R (R Z5305 u115 115) u124 124),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2408,(R (R Z5805 u107 107) u124 124),Z2408,Z2408⟩,⟨Z3656,Z7120,Z3656,Z3656⟩⟩,⟨⟨Z802,Z4851,Z802,Z802⟩,⟨Z1764,Z5511,Z1764,Z1764⟩,⟨(R Z2741 u54 54),Z6431,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3839,(R (R Z7279 u44 44) u108 108),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4330 u91 91),(R (R Z7542 u44 44) u108 108),(R Z188 u84 84)⟩,⟨Z1084,(R (R Z5133 u84 84) u115 115),Z1084,Z1084⟩,⟨Z1961,Z5611,Z1961,Z1961⟩,⟨(R u127 (R u123 Z3254 123) 127),(R (R Z6865 u44 44) u108 108),(R u127 (R u123 Z3254 123) 127),(R u127 (R u123 Z3254 123) 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4506 u124 124),(R Z7692 u28 28),(R u65 Z415 65)⟩,⟨(R Z1233 u84 84),Z5232,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2080,(R Z5703 u124 124),Z2080,Z2080⟩,⟨Z3512,(R (R Z6988 u44 44) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R Z650 u78 78),(R Z4764 u84 84),(R Z7842 u52 52),(R Z650 u78 78)⟩,⟨Z1640,(R Z5431 u91 91),Z1640,Z1640⟩,⟨(R (R Z2478 u46 46) u64 64),Z5839,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3716,(R (R Z7163 u44 44) u108 108),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z840 65),Z4880,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z5529,Z1818,Z1818⟩,⟨(R u126 Z2812 126),(R (R (R Z6553 u28 28) u44 44) u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3876,Z7313,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4022,(R (R Z7407 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z922,(R Z5063 u84 84),Z922,Z922⟩,⟨(R Z1869 u108 108),(R Z5552 u107 107),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u127 Z2865 127),Z6725,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z297 u78 78),Z4380,(R Z7586 u52 52),(R Z297 u78 78)⟩,⟨(R Z1128 u94 94),(R (R Z5158 u84 84) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5636 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3357,Z6901,Z3357,Z3357⟩⟩,⟨⟨Z514,(R Z4610 u107 107),(R Z7742 u28 28),Z514⟩,⟨Z1453,(R Z5256 u124 124),Z1453,Z1453⟩,⟨Z2207,(R Z5754 u107 107),Z2207,Z2207⟩,⟨Z3589,(R (R (R Z7032 u44 44) u52 52) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),(R Z4810 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1720,(R (R Z5462 u91 91) u124 124),Z1720,Z1720⟩,⟨(R (R Z2582 u52 52) u54 54),Z6059,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3780,Z7203,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4162 u84 84),Z7454,(R u1 Z45 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5097 u84 84) u91 91) u115 115),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1905,(R Z5572 u115 115),Z1905,Z1905⟩,⟨Z2923,(R (R Z6775 u44 44) u108 108),Z2923,Z2923⟩⟩,⟨⟨(R u71 Z332 71),Z4426,(R (R Z7614 u44 44) u108 108),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R Z5180 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2036,(R Z5663 u107 107),Z2036,Z2036⟩,⟨Z3425,Z6924,Z3425,Z3425⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4682,(R (R Z7772 u44 44) u108 108),(R (R Z569 u28 28) u44 44)⟩,⟨(R u62 (R u14 Z1516 14) 62),Z5286,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨(R (R Z2346 u105 105) u125 125),(R (R Z5781 u115 115) u124 124),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3619,(R Z7072 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u14 Z762 14),Z4835,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1750,(R Z5490 u91 91),Z1750,Z1750⟩,⟨(R (R Z2637 u52 52) u59 59),Z6331,(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,⟨Z3823,(R Z7252 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4218 u107 107),(R (R Z7497 u44 44) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1067,(R Z5117 u84 84),Z1067,Z1067⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5593 u115 115),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6813,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4472,(R Z7647 u28 28),(R u71 Z364 71)⟩,⟨Z1207,(R Z5219 u91 91),Z1207,Z1207⟩,⟨Z2068,Z5684,Z2068,Z2068⟩,⟨Z3456,Z6965,Z3456,Z3456⟩⟩,⟨⟨(R Z597 u108 108),(R Z4751 u84 84),(R (R Z7814 u44 44) u108 108),(R Z597 u108 108)⟩,⟨(R u127 Z1595 127),(R Z5418 u91 91),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2429,(R (R Z5814 u107 107) u124 124),Z2429,Z2429⟩,⟨Z3670,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3670,Z3670⟩⟩,⟨⟨(R Z806 u78 78),Z4855,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1770,Z5515,Z1770,Z1770⟩,⟨Z2755,(R Z6455 u28 28),Z2755,Z2755⟩,⟨Z3858,(R (R Z7289 u44 44) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4346 u91 91),(R (R Z7553 u44 44) u108 108),(R Z192 u84 84)⟩,⟨(R Z1098 u54 54),(R (R Z5139 u84 84) u107 107),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1966,(R Z5615 u124 124),Z1966,Z1966⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z6874 u44 44) u108 108),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z440,Z4526,(R Z7703 u52 52),Z440⟩,⟨(R u57 Z1251 57),Z5237,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2089 57),Z5713,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3522,(R Z6996 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u14 Z657 14),Z4770,(R (R (R Z7849 u44 44) u52 52) u108 108),(R u14 Z657 14)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5437 u91 91),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2484,(R Z5848 u124 124),Z2484,Z2484⟩,⟨Z3733,(R (R Z7169 u44 44) u108 108),Z3733,Z3733⟩⟩,⟨⟨Z864,Z4885,Z864,Z864⟩,⟨Z1831,Z5534,Z1831,Z1831⟩,⟨(R u126 Z2818 126),(R Z6567 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3881,(R Z7330 u52 52),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3947,(R (R (R Z7358 u28 28) u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z883,(R Z4892 u124 124),Z883,Z883⟩,⟨Z1850,Z5539,Z1850,Z1850⟩,⟨Z2831,(R (R Z6659 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4355 u91 91),(R (R (R Z7562 u44 44) u52 52) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R Z5145 u84 84),Z1105,Z1105⟩,⟨Z1973,(R Z5621 u107 107),Z1973,Z1973⟩,⟨Z3326,(R Z6881 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u90 Z469 90),(R Z4554 u107 107),(R Z7716 u52 52),(R u90 Z469 90)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5242 u115 115),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5723 u107 107) u124 124),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3531,Z7010,Z3531,Z3531⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4776,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R u1 Z1666 1),(R (R Z5445 u91 91) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2504 u128 128),(R Z5858 u124 124),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3756,Z7177,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4042 u124 124),(R (R Z7419 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z940,(R (R Z5068 u84 84) u115 115),Z940,Z940⟩,⟨Z1876,(R (R Z5557 u107 107) u124 124),Z1876,Z1876⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6733,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4400,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z5165 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),(R Z5643 u115 115),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3378,Z6906,Z3378,Z3378⟩⟩,⟨⟨(R Z540 u91 91),Z4627,(R (R Z7752 u28 28) u52 52),(R Z540 u91 91)⟩,⟨Z1470,(R Z5266 u124 124),Z1470,Z1470⟩,⟨Z2310,Z5762,Z2310,Z2310⟩,⟨Z3596,Z7045,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z736 71),(R Z4817 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1730,(R Z5469 u91 91),Z1730,Z1730⟩,⟨Z2602,(R Z6195 u28 28),Z2602,Z2602⟩,⟨Z3787,Z7216,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4176 u84 84),(R (R Z7464 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z1044,(R Z5104 u84 84),Z1044,Z1044⟩,⟨Z1919,(R Z5578 u115 115),Z1919,Z1919⟩,⟨(R Z2930 u128 128),(R (R Z6789 u44 44) u108 108),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4442,(R Z7625 u52 52),(R u7 Z337 7)⟩,⟨Z1187,(R Z5187 u84 84),Z1187,Z1187⟩,⟨Z2050,(R Z5670 u124 124),Z2050,Z2050⟩,⟨Z3433,Z6934,Z3433,Z3433⟩⟩,⟨⟨Z575,(R Z4694 u115 115),(R (R Z7791 u44 44) u108 108),Z575⟩,⟨Z1559,(R Z5293 u115 115),Z1559,Z1559⟩,⟨(R u126 Z2386 126),(R Z5790 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3639,(R (R Z7078 u44 44) u108 108),Z3639,Z3639⟩⟩,⟨⟨(R u14 Z774 14),Z4841,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1756,(R (R Z5499 u91 91) u115 115),Z1756,Z1756⟩,⟨(R (R Z2715 u84 84) u115 115),(R Z6363 u28 28),(R (R Z2715 u84 84) u115 115),(R (R Z2715 u84 84) u115 115)⟩,⟨Z3829,Z7267,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z156,(R Z4246 u124 124),(R Z7512 u28 28),Z156⟩,⟨Z1075,(R Z5123 u84 84),Z1075,Z1075⟩,⟨Z1953,Z5602,Z1953,Z1953⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6835 u44 44) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4484,Z7668,(R u71 Z369 71)⟩,⟨Z1223,Z5225,Z1223,Z1223⟩,⟨Z2073,(R Z5693 u115 115),Z2073,Z2073⟩,⟨Z3489,Z6974,Z3489,Z3489⟩⟩,⟨⟨Z625,(R Z4757 u84 84),(R (R Z7823 u44 44) u108 108),Z625⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5423 u91 91),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u127 Z2441 127),Z5824,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3696,(R Z7150 u52 52),Z3696,Z3696⟩⟩,⟨⟨Z811,Z4864,Z811,Z811⟩,⟨Z1788,Z5522,Z1788,Z1788⟩,⟨(R (R Z2770 u113 113) u125 125),(R (R Z6517 u44 44) u108 108),(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩,⟨Z3863,Z7298,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3994,Z7378,(R u65 Z19 65)⟩,⟨(R u90 Z895 90),(R Z4899 u124 124),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1857,Z5544,Z1857,Z1857⟩,⟨(R Z2850 u63 63),(R (R (R Z6695 u44 44) u52 52) u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z247,(R (R Z4362 u91 91) u124 124),(R Z7568 u28 28),Z247⟩,⟨Z1114,(R Z5150 u84 84),Z1114,Z1114⟩,⟨Z1977,Z5626,Z1977,Z1977⟩,⟨Z3337,(R Z6891 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u90 Z486 90),(R Z4582 u124 124),(R Z7725 u52 52),(R u90 Z486 90)⟩,⟨(R (R Z1363 u28 28) u59 59),Z5247,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R (R (R Z2183 u105 105) u108 108) u122 122),(R Z5736 u124 124),(R (R (R Z2183 u105 105) u108 108) u122 122),(R (R (R Z2183 u105 105) u108 108) u122 122)⟩,⟨Z3547,Z7017,Z3547,Z3547⟩⟩,⟨⟨Z705,Z4780,Z705,Z705⟩,⟨(R u65 Z1692 65),(R Z5450 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),(R Z5869 u124 124),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3760,(R Z7192 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4138 u84 84),(R Z7434 u28 28),(R u1 Z37 1)⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z5088 u84 84) u91 91),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1894,Z5562,Z1894,Z1894⟩,⟨Z2908,Z6757,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z325 71),Z4408,Z7605,(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R Z5172 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),(R Z5650 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3386,(R (R Z6913 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4654 u115 115),(R (R (R Z7759 u28 28) u44 44) u108 108),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5274,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2323,Z5768,Z2323,Z2323⟩,⟨Z3612,(R Z7058 u28 28),Z3612,Z3612⟩⟩,⟨⟨(R u71 Z745 71),(R Z4821 u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,(R (R (R Z5479 u91 91) u107 107) u124 124),Z1739,Z1739⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z6227 u52 52),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,⟨Z3803,(R Z7225 u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4184 u84 84) u124 124),(R Z7472 u52 52),(R u65 Z70 65)⟩,⟨Z1051,(R Z5108 u84 84),Z1051,Z1051⟩,⟨Z1923,(R Z5584 u124 124),Z1923,Z1923⟩,⟨(R u57 Z2943 57),Z6798,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4448,(R Z7632 u52 52),(R u7 Z341 7)⟩,⟨Z1195,(R Z5210 u91 91),Z1195,Z1195⟩,⟨Z2057,(R (R Z5675 u107 107) u115 115),Z2057,Z2057⟩,⟨Z3439,Z6939,Z3439,Z3439⟩⟩,⟨⟨Z584,(R (R Z4704 u115 115) u124 124),(R Z7801 u52 52),Z584⟩,⟨(R Z1579 u63 63),(R Z5301 u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2401,(R Z5798 u107 107),Z2401,Z2401⟩,⟨Z3647,(R Z7105 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z791,Z4846,Z791,Z791⟩,⟨Z1761,(R (R Z5506 u91 91) u124 124),Z1761,Z1761⟩,⟨Z2719,Z6415,Z2719,Z2719⟩,⟨Z3833,(R (R Z7274 u44 44) u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z163,(R Z4318 u91 91),(R Z7523 u28 28),Z163⟩,⟨Z1079,(R (R Z5129 u84 84) u107 107),Z1079,Z1079⟩,⟨Z1957,(R Z5608 u107 107),Z1957,Z1957⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R Z6852 u44 44) u108 108),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4498,(R Z7688 u28 28),(R u1 Z392 1)⟩,⟨(R Z1230 u84 84),Z5229,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2077,(R Z5698 u115 115),Z2077,Z2077⟩,⟨Z3505,(R Z6982 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z646 u78 78),(R Z4761 u84 84),(R (R Z7829 u44 44) u108 108),(R Z646 u78 78)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5427 u91 91),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2463,(R Z5833 u124 124),Z2463,Z2463⟩,⟨Z3712,(R Z7156 u52 52),Z3712,Z3712⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4874 u107 107) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1815 u107 107) u115 115),Z5526,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R u126 Z2806 126),(R Z6527 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3873,Z7307,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4010,Z7398,(R u65 Z23 65)⟩,⟨(R u90 Z908 90),(R Z5060 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1866 u108 108),Z5548,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2855,Z6713,Z2855,Z2855⟩⟩,⟨⟨(R Z294 u78 78),Z4374,Z7581,(R Z294 u78 78)⟩,⟨(R Z1124 u94 94),(R Z5154 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1987 7),Z5632,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3352,Z6895,Z3352,Z3352⟩⟩,⟨⟨Z499,(R Z4598 u107 107),(R Z7732 u52 52),Z499⟩,⟨(R u90 Z1432 90),Z5252,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z5745 u115 115) u124 124),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3575,Z7026,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z714 7),(R Z4802 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1713,(R Z5458 u91 91),Z1713,Z1713⟩,⟨(R u57 Z2522 57),Z6043,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3775,(R (R Z7198 u44 44) u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4150 u84 84),(R Z7448 u28 28),(R u1 Z41 1)⟩,⟨Z982,(R (R Z5092 u84 84) u91 91),Z982,Z982⟩,⟨Z1900,(R Z5567 u115 115),Z1900,Z1900⟩,⟨Z2916,Z6766,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z329 71),(R Z4415 u124 124),(R Z7610 u52 52),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R (R Z5176 u84 84) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z5657,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3413,Z6920,Z3413,Z3413⟩⟩,⟨⟨Z551,(R Z4666 u124 124),(R (R (R Z7765 u28 28) u44 44) u108 108),Z551⟩,⟨(R u62 Z1509 62),(R Z5279 u107 107),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2342 u105 105) u125 125),Z5775,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3616,(R (R Z7064 u44 44) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z751 71),Z4826,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,(R Z5485 u91 91),Z1744,Z1744⟩,⟨Z2632,Z6299,Z2632,Z2632⟩,⟨Z3809,(R Z7238 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4206,(R (R (R Z7484 u44 44) u52 52) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,(R Z5112 u84 84),Z1060,Z1060⟩,⟨Z1931,Z5590,Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R Z6808 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4455,(R (R Z7639 u44 44) u108 108),(R u71 Z361 71)⟩,⟨Z1203,(R Z5214 u91 91),Z1203,Z1203⟩,⟨Z2062,Z5681,Z2062,Z2062⟩,⟨Z3451,(R Z6957 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R Z594 u108 108),(R Z4716 u124 124),(R Z7810 u52 52),(R Z594 u108 108)⟩,⟨(R u127 Z1588 127),Z5307,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2412,(R (R Z5807 u107 107) u115 115),Z2412,Z2412⟩,⟨Z3663,Z7121,Z3663,Z3663⟩⟩,⟨⟨Z803,Z4852,Z803,Z803⟩,⟨Z1765,(R Z5512 u107 107),Z1765,Z1765⟩,⟨(R Z2744 u54 54),(R (R Z6435 u44 44) u108 108),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3840,(R (R Z7283 u44 44) u108 108),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4334 u91 91) u107 107),Z7547,Z189⟩,⟨Z1087,(R Z5134 u84 84),Z1087,Z1087⟩,⟨Z1962,(R Z5612 u115 115),Z1962,Z1962⟩,⟨(R u127 (R u123 Z3255 123) 127),(R Z6867 u52 52),(R u127 (R u123 Z3255 123) 127),(R u127 (R u123 Z3255 123) 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4508 u124 124),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u65 Z418 65)⟩,⟨(R Z1234 u84 84),(R Z5233 u124 124),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2081,(R Z5705 u124 124),Z2081,Z2081⟩,⟨Z3515,(R Z6990 u52 52),Z3515,Z3515⟩⟩,⟨⟨(R u14 Z653 14),(R Z4765 u84 84),(R (R Z7843 u44 44) u108 108),(R u14 Z653 14)⟩,⟨Z1649,(R Z5432 u91 91),Z1649,Z1649⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5841 u124 124),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3719,(R Z7165 u52 52),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z843 65),(R Z4881 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,(R Z5530 u124 124),Z1819,Z1819⟩,⟨(R u126 Z2813 126),(R (R (R Z6555 u28 28) u44 44) u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3877,(R (R Z7316 u44 44) u108 108),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4026,(R Z7409 u52 52),(R u65 Z28 65)⟩,⟨Z926,(R (R Z5064 u84 84) u107 107),Z926,Z926⟩,⟨(R Z1870 u108 108),(R Z5553 u107 107),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u127 Z2866 127),Z6726,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4386 u107 107),Z7587,(R Z298 u78 78)⟩,⟨(R u7 Z1132 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z5638 u115 115),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3359,Z6902,Z3359,Z3359⟩⟩,⟨⟨Z515,(R (R Z4613 u107 107) u124 124),(R Z7743 u28 28),Z515⟩,⟨Z1458,(R Z5259 u107 107),Z1458,Z1458⟩,⟨(R (R Z2210 u44 44) u59 59),(R Z5755 u107 107),(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,⟨Z3591,(R (R Z7033 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4811 u91 91) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,(R (R Z5464 u91 91) u107 107),Z1723,Z1723⟩,⟨(R Z2585 u54 54),(R (R Z6087 u44 44) u108 108),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3782,Z7204,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4166 u84 84),(R (R Z7457 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5098 u84 84) u91 91),Z1023,Z1023⟩,⟨Z1908,Z5573,Z1908,Z1908⟩,⟨(R Z2925 u128 128),Z6779,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4430,(R Z7616 u52 52),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),(R (R Z5181 u84 84) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,Z5665,Z2041,Z2041⟩,⟨Z3427,Z6925,Z3427,Z3427⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4685 u124 124),Z7777,(R (R Z570 u28 28) u44 44)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z5287 u115 115),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R (R Z2347 u105 105) u125 125),Z5783,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3620,Z7073,Z3620,Z3620⟩⟩,⟨⟨(R u14 Z769 14),(R Z4836 u124 124),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨Z1751,(R (R Z5492 u91 91) u124 124),Z1751,Z1751⟩,⟨(R (R Z2638 u52 52) u59 59),(R (R Z6333 u44 44) u108 108),(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,⟨Z3824,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4226,(R Z7499 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R (R Z5118 u84 84) u107 107),Z1070,Z1070⟩,⟨(R (R Z1949 u46 46) u54 54),Z5594,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6814 u44 44) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4474,(R (R (R Z7648 u28 28) u44 44) u108 108),(R u71 Z365 71)⟩,⟨Z1210,(R (R Z5220 u91 91) u124 124),Z1210,Z1210⟩,⟨Z2069,(R Z5685 u124 124),Z2069,Z2069⟩,⟨Z3458,(R (R Z6967 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4753 u84 84) u91 91),(R Z7815 u52 52),(R Z598 u108 108)⟩,⟨(R Z1600 u91 91),(R Z5419 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u127 Z2430 127),(R Z5818 u115 115),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3672,(R (R Z7141 u44 44) u108 108),Z3672,Z3672⟩⟩,⟨⟨(R Z807 u78 78),Z4856,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1771,(R Z5516 u115 115),Z1771,Z1771⟩,⟨Z2761,(R Z6493 u28 28),Z2761,Z2761⟩,⟨Z3859,Z7294,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4348 u91 91),(R (R Z7557 u44 44) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1100 u54 54),(R Z5140 u84 84),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1968,(R Z5617 u107 107),Z1968,Z1968⟩,⟨Z3317,(R Z6876 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u14 Z447 14),(R Z4534 u115 115),(R (R Z7708 u44 44) u108 108),(R u14 Z447 14)⟩,⟨(R u90 Z1328 90),(R Z5238 u107 107),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u57 Z2095 57),Z5714,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3524,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u14 Z658 14),Z4771,(R (R (R Z7851 u44 44) u52 52) u108 108),(R u14 Z658 14)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5439 u91 91),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2489,(R Z5850 u124 124),Z2489,Z2489⟩,⟨Z3735,Z7173,Z3735,Z3735⟩⟩,⟨⟨Z865,Z4886,Z865,Z865⟩,⟨(R (R Z1839 u44 44) u52 52),Z5535,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2821,(R (R Z6587 u44 44) u108 108),Z2821,Z2821⟩,⟨Z3895,Z7334,Z3895,Z3895⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3978 u84 84),(R (R Z7366 u44 44) u108 108),(R u1 Z15 1)⟩,⟨(R Z885 u26 26),(R Z4894 u115 115),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1851,(R Z5540 u124 124),Z1851,Z1851⟩,⟨Z2838,(R (R Z6675 u44 44) u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4356 u91 91),(R (R Z7563 u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,(R (R Z5146 u84 84) u124 124),Z1106,Z1106⟩,⟨Z1974,(R Z5622 u107 107),Z1974,Z1974⟩,⟨Z3328,Z6884,Z3328,Z3328⟩⟩,⟨⟨(R u90 Z476 90),Z4566,(R (R Z7719 u44 44) u108 108),(R u90 Z476 90)⟩,⟨Z1353,Z5243,Z1353,Z1353⟩,⟨(R Z2161 u46 46),Z5729,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3534,(R (R Z7012 u44 44) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z4777,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u1 Z1669 1),(R Z5446 u91 91),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z5860 u124 124),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3757,Z7179,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4044 u124 124),(R Z7421 u52 52),(R u65 Z33 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5069 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1877,Z5559,Z1877,Z1877⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6744 u44 44) u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4404 u115 115),(R (R Z7595 u28 28) u52 52),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z5166 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),(R (R Z5645 u115 115) u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3382,Z6909,Z3382,Z3382⟩⟩,⟨⟨(R Z541 u107 107),(R Z4642 u124 124),(R Z7754 u28 28),(R Z541 u107 107)⟩,⟨Z1472,(R Z5268 u107 107),Z1472,Z1472⟩,⟨(R Z2316 u46 46),Z5764,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3606,(R (R Z7049 u44 44) u108 108),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z739 71),Z4818,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1732,(R (R Z5471 u91 91) u124 124),Z1732,Z1732⟩,⟨Z2605,Z6209,Z2605,Z2605⟩,⟨Z3789,(R Z7217 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4178 u84 84),(R Z7466 u52 52),(R u65 Z67 65)⟩,⟨Z1046,(R Z5105 u84 84),Z1046,Z1046⟩,⟨Z1920,(R (R Z5579 u115 115) u124 124),Z1920,Z1920⟩,⟨(R u57 Z2935 57),(R Z6791 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4445,(R (R Z7627 u44 44) u108 108),(R u7 Z338 7)⟩,⟨Z1189,(R (R Z5188 u84 84) u124 124),Z1189,Z1189⟩,⟨Z2052,(R Z5672 u107 107),Z2052,Z2052⟩,⟨Z3434,(R Z6936 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z578,(R Z4696 u115 115),(R (R (R Z7792 u44 44) u52 52) u108 108),Z578⟩,⟨Z1564,Z5294,Z1564,Z1564⟩,⟨(R u126 Z2388 126),(R Z5793 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3642,Z7099,Z3642,Z3642⟩⟩,⟨⟨Z777,Z4842,Z777,Z777⟩,⟨Z1758,(R (R (R Z5501 u91 91) u115 115) u124 124),Z1758,Z1758⟩,⟨(R (R (R Z2716 u84 84) u115 115) u124 124),Z6405,(R (R (R Z2716 u84 84) u115 115) u124 124),(R (R (R Z2716 u84 84) u115 115) u124 124)⟩,⟨Z3830,(R (R Z7268 u44 44) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z159,(R Z4248 u124 124),Z7514,Z159⟩,⟨Z1076,(R (R Z5125 u84 84) u124 124),Z1076,Z1076⟩,⟨Z1954,Z5604,Z1954,Z1954⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6837 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4486,(R (R Z7669 u44 44) u108 108),(R u71 Z370 71)⟩,⟨Z1224,(R Z5226 u107 107),Z1224,Z1224⟩,⟨Z2074,Z5694,Z2074,Z2074⟩,⟨Z3498,Z6976,Z3498,Z3498⟩⟩,⟨⟨Z637,(R Z4758 u84 84),(R Z7825 u52 52),Z637⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5424 u91 91),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u127 Z2443 127),(R Z5826 u124 124),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3707,Z7151,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z814 1),Z4865,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1792,(R Z5523 u107 107),Z1792,Z1792⟩,⟨(R (R Z2771 u113 113) u125 125),(R (R Z6519 u44 44) u108 108),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,⟨Z3864,Z7299,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3996,(R (R Z7379 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z897,(R Z4901 u124 124),Z897,Z897⟩,⟨Z1860,Z5545,Z1860,Z1860⟩,⟨(R Z2851 u63 63),(R (R Z6699 u44 44) u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4364 u91 91) u124 124),(R (R Z7574 u44 44) u108 108),(R u14 Z265 14)⟩,⟨Z1115,(R Z5151 u84 84),Z1115,Z1115⟩,⟨(R u7 Z1981 7),Z5628,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3339,Z6892,Z3339,Z3339⟩⟩,⟨⟨(R Z488 u78 78),(R Z4584 u124 124),(R (R Z7727 u44 44) u108 108),(R Z488 u78 78)⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z5249 u107 107),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R (R (R Z2185 u105 105) u108 108) u122 122),Z5739,(R (R (R Z2185 u105 105) u108 108) u122 122),(R (R (R Z2185 u105 105) u108 108) u122 122)⟩,⟨Z3550,(R (R Z7018 u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),(R Z4782 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R Z5451 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2516 57),(R (R Z6015 u44 44) u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3762,Z7193,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4142 u84 84),Z7437,(R u1 Z38 1)⟩,⟨Z971,(R (R Z5089 u84 84) u91 91),Z971,Z971⟩,⟨Z1896,Z5563,Z1896,Z1896⟩,⟨Z2910,(R (R Z6760 u44 44) u108 108),Z2910,Z2910⟩⟩,⟨⟨(R u71 Z326 71),Z4412,Z7606,(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R (R Z5173 u84 84) u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z5653,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3388,(R Z6915 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z546,Z4658,(R (R Z7761 u28 28) u52 52),Z546⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5275 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2325,Z5770,Z2325,Z2325⟩,⟨Z3613,Z7059,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z746 71),Z4822,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1740,(R Z5481 u91 91),Z1740,Z1740⟩,⟨(R (R Z2611 u113 113) u122 122),Z6245,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,⟨Z3805,Z7227,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4194 u91 91),(R (R Z7475 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z1054,(R Z5109 u84 84),Z1054,Z1054⟩,⟨Z1924,Z5587,Z1924,Z1924⟩,⟨(R u57 Z2944 57),(R (R Z6802 u44 44) u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4450 u115 115),(R Z7633 u28 28),(R u7 Z342 7)⟩,⟨Z1197,(R Z5211 u91 91),Z1197,Z1197⟩,⟨Z2058,(R Z5676 u107 107),Z2058,Z2058⟩,⟨Z3443,Z6940,Z3443,Z3443⟩⟩,⟨⟨Z586,Z4710,(R (R Z7804 u44 44) u108 108),Z586⟩,⟨Z1581,(R Z5303 u115 115),Z1581,Z1581⟩,⟨Z2402,(R (R Z5800 u107 107) u124 124),Z2402,Z2402⟩,⟨Z3649,Z7110,Z3649,Z3649⟩⟩,⟨⟨Z794,(R Z4847 u124 124),Z794,Z794⟩,⟨Z1762,Z5509,Z1762,Z1762⟩,⟨Z2735,Z6423,Z2735,Z2735⟩,⟨Z3835,(R Z7276 u52 52),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z164,(R Z4322 u91 91),(R (R Z7529 u28 28) u52 52),Z164⟩,⟨Z1081,(R Z5130 u84 84),Z1081,Z1081⟩,⟨Z1959,Z5609,Z1959,Z1959⟩,⟨(R u126 Z3207 126),(R (R Z6859 u44 44) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4500,(R Z7690 u28 28),(R u1 Z398 1)⟩,⟨(R Z1231 u84 84),(R Z5230 u115 115),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2078,(R (R Z5700 u115 115) u124 124),Z2078,Z2078⟩,⟨Z3509,Z6986,Z3509,Z3509⟩⟩,⟨⟨(R Z647 u78 78),(R Z4762 u84 84),(R (R Z7837 u44 44) u108 108),(R Z647 u78 78)⟩,⟨Z1637,(R Z5428 u91 91),Z1637,Z1637⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5835 u124 124),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3713,Z7158,Z3713,Z3713⟩⟩,⟨⟨(R u1 Z827 1),Z4877,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z5527 u115 115),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R u126 Z2807 126),Z6529,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3874,Z7308,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4014 u107 107),Z7400,(R u65 Z25 65)⟩,⟨(R u90 Z910 90),(R Z5061 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1867,(R Z5549 u124 124),Z1867,Z1867⟩,⟨(R u127 Z2859 127),Z6715,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z295 u78 78),Z4375,Z7582,(R Z295 u78 78)⟩,⟨(R Z1126 u94 94),(R (R Z5155 u84 84) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),(R Z5633 u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3353,Z6896,Z3353,Z3353⟩⟩,⟨⟨Z500,(R (R Z4602 u107 107) u115 115),(R (R (R Z7737 u28 28) u44 44) u108 108),Z500⟩,⟨(R (R (R Z1445 u84 84) u91 91) u124 124),(R Z5253 u115 115),(R (R (R Z1445 u84 84) u91 91) u124 124),(R (R (R Z1445 u84 84) u91 91) u124 124)⟩,⟨Z2202,(R Z5748 u124 124),Z2202,Z2202⟩,⟨Z3578,(R (R Z7027 u44 44) u108 108),Z3578,Z3578⟩⟩,⟨⟨(R u7 Z716 7),(R Z4807 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1717,(R (R Z5459 u91 91) u115 115),Z1717,Z1717⟩,⟨Z2560,Z6051,Z2560,Z2560⟩,⟨Z3776,(R Z7200 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4154 u84 84) u107 107),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5093 u84 84) u91 91) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1902,Z5568,Z1902,Z1902⟩,⟨Z2917,Z6767,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z330 71),(R Z4416 u124 124),Z7612,(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R (R Z5178 u84 84) u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2024,(R Z5658 u115 115),Z2024,Z2024⟩,⟨Z3422,(R Z6922 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z557,(R Z4668 u124 124),(R (R Z7766 u28 28) u52 52),Z557⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z5281 u107 107),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R (R Z2344 u105 105) u125 125),(R Z5777 u124 124),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3617,Z7069,Z3617,Z3617⟩⟩,⟨⟨Z758,Z4832,Z758,Z758⟩,⟨Z1746,(R (R Z5486 u91 91) u124 124),Z1746,Z1746⟩,⟨(R (R Z2634 u52 52) u59 59),Z6307,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,⟨Z3818,(R (R Z7244 u44 44) u108 108),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4208,(R Z7491 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1062,(R (R Z5113 u84 84) u124 124),Z1062,Z1062⟩,⟨Z1937,Z5591,Z1937,Z1937⟩,⟨(R (R u57 Z2948 57) u59 59),Z6810,(R (R u57 Z2948 57) u59 59),(R (R u57 Z2948 57) u59 59)⟩⟩,⟨⟨(R u71 Z362 71),Z4458,(R Z7641 u52 52),(R u71 Z362 71)⟩,⟨Z1205,(R Z5215 u91 91),Z1205,Z1205⟩,⟨Z2064,(R Z5682 u115 115),Z2064,Z2064⟩,⟨Z3452,Z6960,Z3452,Z3452⟩⟩,⟨⟨(R Z595 u108 108),(R Z4722 u124 124),(R (R Z7812 u44 44) u108 108),(R Z595 u108 108)⟩,⟨(R u127 Z1589 127),(R Z5308 u124 124),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2414,(R (R (R Z5809 u107 107) u115 115) u124 124),Z2414,Z2414⟩,⟨Z3665,(R (R Z7124 u44 44) u108 108),Z3665,Z3665⟩⟩,⟨⟨Z804,Z4853,Z804,Z804⟩,⟨Z1766,Z5513,Z1766,Z1766⟩,⟨Z2748,(R Z6443 u52 52),Z2748,Z2748⟩,⟨Z3841,(R (R Z7287 u44 44) u108 108),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4338 u91 91),(R (R Z7548 u44 44) u108 108),(R Z190 u84 84)⟩,⟨Z1088,(R (R Z5136 u84 84) u124 124),Z1088,Z1088⟩,⟨Z1963,Z5613,Z1963,Z1963⟩,⟨(R u127 (R u123 Z3256 123) 127),Z6869,(R u127 (R u123 Z3256 123) 127),(R u127 (R u123 Z3256 123) 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4514,(R (R Z7695 u28 28) u52 52),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),Z5235,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2082,Z5709,Z2082,Z2082⟩,⟨Z3517,(R Z6993 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4766 u84 84) u124 124),(R (R (R Z7844 u44 44) u52 52) u108 108),(R u14 Z654 14)⟩,⟨(R Z1653 u94 94),(R Z5433 u91 91),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5843 u115 115),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3721,(R (R Z7167 u44 44) u108 108),Z3721,Z3721⟩⟩,⟨⟨(R u65 Z849 65),Z4883,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z5532,Z1822,Z1822⟩,⟨(R u126 Z2815 126),(R (R Z6561 u28 28) u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3878,Z7320,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4030 u115 115),Z7412,(R u65 Z29 65)⟩,⟨Z928,(R Z5065 u84 84),Z928,Z928⟩,⟨Z1871,(R (R Z5554 u107 107) u115 115),Z1871,Z1871⟩,⟨(R Z2874 u115 115),(R (R Z6727 u44 44) u108 108),(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u7 Z317 7),Z4392,(R Z7589 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R (R Z5161 u84 84) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z5639,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3372,Z6903,Z3372,Z3372⟩⟩,⟨⟨Z518,(R (R Z4614 u107 107) u124 124),(R (R (R Z7744 u28 28) u44 44) u108 108),Z518⟩,⟨Z1461,Z5260,Z1461,Z1461⟩,⟨(R (R Z2212 u44 44) u59 59),(R Z5757 u107 107),(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,⟨Z3593,Z7037,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z723 7),Z4814,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,(R Z5465 u91 91),Z1724,Z1724⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6095 u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3783,Z7208,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4170 u84 84) u115 115),(R Z7459 u52 52),(R u65 Z63 65)⟩,⟨Z1027,(R (R (R Z5100 u84 84) u91 91) u124 124),Z1027,Z1027⟩,⟨Z1909,Z5574,Z1909,Z1909⟩,⟨(R Z2926 u128 128),Z6780,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z334,Z4432,(R (R Z7619 u44 44) u108 108),Z334⟩,⟨(R u71 Z1174 71),(R (R Z5183 u84 84) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2042,Z5666,Z2042,Z2042⟩,⟨Z3428,Z6926,Z3428,Z3428⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4686 u124 124),(R (R Z7778 u44 44) u108 108),(R (R Z571 u28 28) u44 44)⟩,⟨Z1553,Z5288,Z1553,Z1553⟩,⟨(R u126 Z2377 126),(R Z5784 u124 124),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3632,Z7074,Z3632,Z3632⟩⟩,⟨⟨(R u14 Z770 14),Z4838,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1752,(R (R Z5494 u91 91) u115 115),Z1752,Z1752⟩,⟨Z2704,(R (R Z6335 u44 44) u108 108),Z2704,Z2704⟩,⟨Z3825,(R (R Z7255 u28 28) u52 52),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4230,Z7505,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,(R Z5119 u84 84),Z1072,Z1072⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5596 u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u59 59) u64 64),(R Z6816 u52 52),(R (R (R (R Z3092 u44 44) u52 52) u59 59) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4478 u107 107),(R (R Z7650 u28 28) u52 52),(R u71 Z366 71)⟩,⟨Z1212,Z5222,Z1212,Z1212⟩,⟨Z2070,Z5687,Z2070,Z2070⟩,⟨Z3469,Z6968,Z3469,Z3469⟩⟩,⟨⟨Z599,(R Z4754 u84 84),(R (R Z7819 u44 44) u108 108),Z599⟩,⟨Z1606,(R Z5420 u91 91),Z1606,Z1606⟩,⟨Z2431,Z5819,Z2431,Z2431⟩,⟨Z3675,Z7146,Z3675,Z3675⟩⟩,⟨⟨(R Z808 u78 78),(R Z4857 u124 124),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1773,Z5517,Z1773,Z1773⟩,⟨(R (R Z2766 u113 113) u125 125),(R Z6495 u28 28),(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩,⟨Z3860,Z7295,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4350 u91 91) u115 115),(R Z7559 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u54 54),(R Z5141 u84 84),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1969,(R Z5618 u107 107),Z1969,Z1969⟩,⟨Z3318,(R (R Z6878 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u14 Z453 14),Z4542,(R Z7710 u52 52),(R u14 Z453 14)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5239,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u57 Z2102 57),(R Z5715 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3527,(R (R Z6999 u28 28) u52 52),Z3527,Z3527⟩⟩,⟨⟨(R u14 Z663 14),Z4772,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5441 u91 91) u124 124),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2495,(R Z5853 u115 115),Z2495,Z2495⟩,⟨Z3737,Z7174,Z3737,Z3737⟩⟩,⟨⟨Z868,(R Z4887 u124 124),Z868,Z868⟩,⟨(R (R Z1843 u44 44) u52 52),Z5536,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2825,(R (R Z6615 u44 44) u108 108),Z2825,Z2825⟩,⟨(R Z3915 u91 91),(R Z7343 u28 28),(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36751 ok36751)
