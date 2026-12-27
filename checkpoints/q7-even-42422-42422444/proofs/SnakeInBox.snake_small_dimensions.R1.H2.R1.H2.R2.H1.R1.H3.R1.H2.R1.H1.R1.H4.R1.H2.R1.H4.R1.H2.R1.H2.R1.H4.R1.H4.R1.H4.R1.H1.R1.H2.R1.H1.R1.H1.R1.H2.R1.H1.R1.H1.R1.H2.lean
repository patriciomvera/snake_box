import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s37642 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522845) (lf 747682203089190934) (lf 90117)) (node (lf 87046200935750735069642768) (lf 126452897726564) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4362592289) (lf 8265006130714777223212) (lf 4362592289) (lf 4362592289)) (node (lf 999920078253867210) (lf 1080980466318524500) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 92919001391241) (lf 3424597) (lf 8560172046994641551398) (lf 92919001391241)) (node (lf 100616656707747) (lf 7084387477402337886232) (lf 100616656707747) (lf 100616656707747)) (node (lf 57729259986953) (lf 1035926877187407924) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731139264549) (lf 1103512759985618956) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1204243) (lf 83572212662296) (lf 1204243) (lf 1204243)) (node (lf 95119165653132) (lf 864776895194464284) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027448523) (lf 954863183674900534) (lf 14027448523) (lf 14027448523)) (node (lf 131957033582760) (lf 134705073340464) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 5972893705) (lf 864791188308672523) (lf 5972893705) (lf 5972893705)) (node (lf 34638307581975) (lf 837761896781660200) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 105560230625344) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 882780298319101960) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1204359) (lf 3244331) (lf 1044939574134423574) (lf 1204359)) (node (lf 1008911880453062808) (lf 6346382606463792283672) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 13624729795) (lf 8855355984270085161004) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 1035947769116541018) (lf 1826911) (lf 1826911))) (node (node (lf 42334217805837) (lf 3342687) (lf 1044942872669356080) (lf 42334217805837)) (node (lf 22542605918217) (lf 1035911484024619032) (lf 22542605918217) (lf 22542605918217)) (node (lf 50032947060803) (lf 963869283015376948) (lf 50032947060803) (lf 50032947060803)) (node (lf 128108608643271) (lf 134702925594646) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 46731190509573) (lf 819747500218302504) (lf 46731190509573) (lf 46731190509573)) (node (lf 11745452199) (lf 8486466129995403804700) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 100063612010550) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 827437) (lf 1103496271203270726) (lf 827437) (lf 827437))) (node (node (lf 85232590957989897410068490) (lf 100064618807350) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3691323417) (lf 963862685005971496) (lf 3691323417) (lf 3691323417)) (node (lf 9076798002144061571270) (lf 116556286296136) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577847519) (lf 8560262102494514708488) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 2483134469) (lf 3309881) (lf 7969930273233320935450) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 7895963151853741735960) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112163408068740) (lf 1080958476085968940) (lf 112163408068740) (lf 112163408068740)) (node (lf 1008928926708973774) (lf 131949449314410) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 647179) (lf 3285391) (lf 8560226106682844512324) (lf 647179)) (node (lf 57727649128457) (lf 963853891194765336) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 1035926878395613236) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394278) (lf 1103509462792863776) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 6641530511650192507012) (lf 819749699241558060) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91882494649641645491159056) (lf 774711499716657192) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1080987069898653840) (lf 954868679756546112) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16040911023) (lf 1103512765488545886) (lf 16040911023) (lf 16040911023))) (node (node (lf 1279039888305635340) (lf 105562445267008) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 34638576050203) (lf 8265105207707556298792) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882073) (lf 8053882952) (lf 66526426882073) (lf 66526426882073)) (node (lf 3514795) (lf 8781316788803793485836) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 3227975) (lf 8560054952304818077732) (lf 188423)) (node (lf 99517413499013) (lf 7896017195049270280216) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044291) (lf 837768493851426868) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709890961617) (lf 1103503963624030216) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1140957193) (lf 3187075) (lf 1140957193) (lf 1140957193)) (node (lf 90068884532267569981440010) (lf 7895963154052764991516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990906280989769924) (lf 8855301946572114755638) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 66528037642341) (lf 1103490771497566246) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 18143619768341) (lf 954862086109429812) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824083) (lf 8264952085320225423400) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 954868681233039424) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 972852292208476168) (lf 974931) (lf 974931))) (node (node (lf 2214846487) (lf 963886877818667092) (lf 2214846487) (lf 2214846487)) (node (lf 34638576148511) (lf 7822230229749414133804) (lf 34638576148511) (lf 34638576148511)) (node (lf 1008925627905638552) (lf 112158239965260) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3326223) (lf 8560226075896518934540) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 155659) (lf 3293473) (lf 1044923081459761174) (lf 155659)) (node (lf 88521223381137) (lf 131950724382820) (lf 88521223381137) (lf 88521223381137)) (node (lf 1581246) (lf 864785694508711980) (lf 1581246) (lf 1581246)) (node (lf 999919527894007962) (lf 1008923970986836054) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 756688309476966532) (lf 3359063) (lf 8560262118987189125158) (lf 756688309476966532)) (node (lf 127005875314855) (lf 7896071238244798824472) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745221) (lf 7822338320538517733428) (lf 57730333745221) (lf 57730333745221)) (node (lf 13134550210374361710628) (lf 1103473178103300116) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 3422740499) (lf 756690508365234204) (lf 3422740499) (lf 3422740499)) (node (lf 11611177100) (lf 8855301932278463594524) (lf 11611177100) (lf 11611177100)) (node (lf 13893198023) (lf 8486466144289054965814) (lf 13893198023) (lf 13893198023)) (node (lf 7449960491) (lf 1103490773108179006) (lf 7449960491) (lf 7449960491))) (node (node (lf 119307817394313) (lf 954863185621057590) (lf 119307817394313) (lf 119307817394313)) (node (lf 1107989974220161190) (lf 7527136365566029725736) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 47834326425623) (lf 1080969471202246720) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 1044909887320358920) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335435) (lf 3211569) (lf 972886377069330454) (lf 1335435)) (node (lf 2617548835) (lf 7895909108658213191704) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 954857686116761644) (lf 15235375299) (lf 15235375299)) (node (lf 52232909938767) (lf 1080987063388242016) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 95118293082253) (lf 3490145) (lf 1044949469739221040) (lf 95118293082253)) (node (lf 57727649128487) (lf 918817893578801176) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291179273090748661770) (lf 963869284357554228) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407277777063) (lf 134704133701654) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 99516071190675) (lf 92368037019688) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 8486511165991677591580) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 100063612059702) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856929871) (lf 1103512763877933126) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 120409073868947) (lf 102263642062906) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362510361) (lf 92366090862632) (lf 4362510361) (lf 4362510361)) (node (lf 1108007568621101254) (lf 117655797940296) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 16510730462) (lf 6051198665889813790732) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 7305793446681575456800) (lf 4630814725)) (node (lf 55528357437477) (lf 6641602569237720039448) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 819754093060210740) (lf 1630279) (lf 1630279)) (node (lf 53332689952801) (lf 1103466580228128776) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81605370723245044590002182) (lf 3359091) (lf 8560262136579375169606) (lf 81605370723245044590002182)) (node (lf 128104447402121) (lf 1008889886529028120) (lf 128104447402121) (lf 128104447402121)) (node (lf 5167996941) (lf 837769592960401462) (lf 5167996941) (lf 5167996941)) (node (lf 9076870067985174806694) (lf 1103489671851704356) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7822230220957683957892) (lf 1035922481624170540) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959857203) (lf 8043555127638289121320) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 1035933474257174592) (lf 6107619411) (lf 6107619411)) (node (lf 62129856913489) (lf 7674476113383164837896) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88521223397517) (lf 112155286896647) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414162721943142426) (lf 1035920280117870632) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426865737) (lf 131948912394312) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 7969714092754625363980) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1368199) (lf 3457353) (lf 8560172045895129923620) (lf 1368199)) (node (lf 810740302977712260) (lf 8486313005409049673752) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1035945575395639430) (lf 7896071253637961613364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1013431976714764496) (lf 134699569823756) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3288473609) (lf 9060286475) (lf 3288473609) (lf 3288473609)) (node (lf 6862972516324592599178) (lf 7822194192156302082076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 990906280989720716) (lf 1008906378532159542) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 66527500738601) (lf 1103512761730449446) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214797335) (lf 981883683873701940) (lf 2214797335) (lf 2214797335)) (node (lf 1387137825643986964) (lf 810740299956912168) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522401300) (lf 963875880085143616) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007251) (lf 7305631303900850290696) (lf 2007251) (lf 2007251))) (node (node (lf 4228112411) (lf 1035944471588290644) (lf 4228112411) (lf 4228112411)) (node (lf 11732412989545260630046) (lf 810742498040643628) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123159866671256) (lf 8486466160781729382484) (lf 123159866671256) (lf 123159866671256)) (node (lf 3227927) (lf 936830091722407956) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 972868784883023894) (lf 548883)) (node (lf 123705863938193) (lf 126450951569419) (lf 123705863938193) (lf 123705863938193)) (node (lf 1597507) (lf 94564711465004) (lf 1597507) (lf 1597507)) (node (lf 14832853149) (lf 117655798054998) (lf 14832853149) (lf 14832853149))) (node (node (lf 352267) (lf 3359067) (lf 8560172049193664806954) (lf 352267)) (node (lf 6715398561535624495238) (lf 8486367048604578218008) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852041) (lf 8855355988668131672116) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029942616103) (lf 1103496267847827476) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 12013756563) (lf 864776899690758172) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 1080949679992668188) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 981884781439172662) (lf 16040714439) (lf 16040714439)) (node (lf 925803) (lf 1103490773510832196) (lf 925803) (lf 925803))) (node (node (lf 118757524668552) (lf 100062269456395) (lf 118757524668552) (lf 118757524668552)) (node (lf 1107989974220161190) (lf 8265006128515753967656) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103367511405016791359471638) (lf 112157300195400) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023607) (lf 7969876220142187741192) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1597603) (lf 3326257) (lf 1071978764487606294) (lf 1597603)) (node (lf 11476967587) (lf 702645111867277336) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 8265123224305089069100) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025195727) (lf 126450951569508) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 112711552966797) (lf 3457383) (lf 7969885257028256448574) (lf 112711552966797)) (node (lf 3288670245) (lf 954846690597830680) (lf 3288670245) (lf 3288670245)) (node (lf 120410416455883) (lf 1008905279289163828) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143526599) (lf 1103492969715548186) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 99516339658901) (lf 92368037249064) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695672361) (lf 1080949679992897564) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085556881) (lf 102261695512634) (lf 123709085556881) (lf 123709085556881)) (node (lf 13503521126143666798638) (lf 1103500669920936016) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 8043618171440365453450) (lf 954868683179196480) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120606745) (lf 918826689671823400) (lf 8120606745) (lf 8120606745)) (node (lf 48934106603593) (lf 123152013983816) (lf 48934106603593) (lf 48934106603593)) (node (lf 135255903944894) (lf 7010429357724455305228) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 13221568645) (lf 3277119) (lf 7969885240535582031904) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 774702705502683160) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687883331) (lf 8043600170231632674868) (lf 56630687883331) (lf 56630687883331)) (node (lf 12986944728738332016672) (lf 1103475376321282056) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1695889) (lf 3539315) (lf 8781695132953935151192) (lf 1695889)) (node (lf 1044928033423917192) (lf 83570937593880) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724082829) (lf 7527136373262611120182) (lf 114912724082829) (lf 114912724082829)) (node (lf 57731273498697) (lf 1103500666968145956) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 47832447000599) (lf 94567329103916) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282405043) (lf 774711502937882664) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 7822338327135587500096) (lf 14295916691) (lf 14295916691)) (node (lf 62129454063665) (lf 7231790284410349322248) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 121506840682645) (lf 126452897726536) (lf 121506840682645) (lf 121506840682645)) (node (lf 104466155454634) (lf 8855473075661373751336) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332287234073) (lf 963882478497087564) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195149) (lf 7969759128750899150860) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40133852209157) (lf 3342667) (lf 972868784883105830) (lf 40133852209157)) (node (lf 56627600613411) (lf 7084369463003828371480) (lf 56627600613411) (lf 56627600613411)) (node (lf 48933166964805) (lf 8486367063997741006900) (lf 48933166964805) (lf 48933166964805)) (node (lf 1013430876934635680) (lf 134699570036748) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 5436219409) (lf 810731504870522904) (lf 5436219409) (lf 5436219409)) (node (lf 837765199679471754) (lf 810733701544968220) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6376005711) (lf 1080963973643829302) (lf 6376005711) (lf 6376005711)) (node (lf 62129453998121) (lf 1103496269324222506) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5972893719) (lf 1035926879402246196) (lf 5972893719) (lf 5972893719)) (node (lf 1098977826827436180) (lf 7822239234749645635624) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 121510599237781) (lf 963875881427320896) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023603) (lf 6125057697579801018376) (lf 2023603) (lf 2023603))) (node (node (lf 6375858207) (lf 1008923973335646294) (lf 6375858207) (lf 6375858207)) (node (lf 12953575607) (lf 7527091331768779194412) (lf 12953575607) (lf 12953575607)) (node (lf 1558297154224275482) (lf 1008922871475208276) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195163) (lf 6272613642368306118676) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 891817184522125334) (lf 1138821)) (node (lf 123708011454617) (lf 9060679786) (lf 123708011454617) (lf 123708011454617)) (node (lf 13356277955) (lf 94566053642284) (lf 13356277955) (lf 13356277955)) (node (lf 14832804045) (lf 1080981566367072342) (lf 14832804045) (lf 14832804045))) (node (node (lf 1400971) (lf 3490139) (lf 972881979022753840) (lf 1400971)) (node (lf 8486322024707295297670) (lf 954846689523990552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135754527527676485877768) (lf 954862083760619572) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108203214782563847118798918) (lf 134700912082966) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 46732801122323) (lf 963856091224653852) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 954848890023739420) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 1008906380142968886) (lf 53331750395977) (lf 53331750395977)) (node (lf 925797) (lf 1103503967650562116) (lf 925797) (lf 925797))) (node (node (lf 32437673631771) (lf 100064618692662) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120623157) (lf 8855301938875533361192) (lf 8120623157) (lf 8120623157)) (node (lf 122610110881991) (lf 1008922871206674504) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121032793) (lf 8560181037701221892104) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1409359877) (lf 3522869) (lf 8781370839695903424538) (lf 1409359877)) (node (lf 12013854883) (lf 6715371531134182948888) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 1035922479141126188) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321423) (lf 8053932132) (lf 15101321423) (lf 15101321423))) (node (node (lf 253969) (lf 3342697) (lf 8560181070686570725444) (lf 253969)) (node (lf 7046766629) (lf 8265105198911463276568) (lf 7046766629) (lf 7046766629)) (node (lf 927853687049044106) (lf 98963160858676) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 135805726941351) (lf 1103489671583268896) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 117110136316053) (lf 1080956277062172679) (lf 117110136316053) (lf 117110136316053)) (node (lf 91880723694654925561987088) (lf 1080949680529866780) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008921229322190992) (lf 102262635266106) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507192058031) (lf 1103503968992739416) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143888236557) (lf 105562176782400) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120508441) (lf 7896161319033439420456) (lf 8120508441) (lf 8120508441)) (node (lf 66526963769431) (lf 123153356161096) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260675) (lf 7674512144379207122956) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 7231871364596804927524) (lf 11074183301)) (node (lf 99517413499043) (lf 7084360455804573614104) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768226848774) (lf 819754095341912116) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025212065) (lf 1103490769484300296) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1695879) (lf 3424633) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 6346436651858344083484) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 8265006136212335362102) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454243881) (lf 1103475378334548006) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 84023517546404981246148614) (lf 864790093561856052) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550856883) (lf 7527082322370501181480) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 918839885153534016) (lf 14698569923) (lf 14698569923)) (node (lf 16175186128) (lf 720650709317632008) (lf 16175186128) (lf 16175186128))) (node (node (lf 990879889489084556) (lf 1035940073810214988) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 855786745484361882) (lf 1080956277599633448) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 119311441764505) (lf 1080976068271964236) (lf 119311441764505) (lf 119311441764505)) (node (lf 3211535) (lf 1044912086343614476) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760605864921497911300) (lf 3293521) (lf 7674701309857208188966) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 7896026202248525037592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 954862082686779444) (lf 57729796874311) (lf 57729796874311)) (node (lf 15504007363) (lf 1103496267310956556) (lf 15504007363) (lf 15504007363))) (node (node (lf 10805715081) (lf 83571943997464) (lf 10805715081) (lf 10805715081)) (node (lf 24741897609229) (lf 7896026204447548293148) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 918834387595395126) (lf 7449731147) (lf 7449731147)) (node (lf 108807751488355205353373736) (lf 134703462531120) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5972893717) (lf 98965107179572) (lf 5972893717) (lf 5972893717)) (node (lf 4228309031) (lf 819747497869492264) (lf 4228309031) (lf 4228309031)) (node (lf 9003002018649834406036) (lf 1008911876358930496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1108019663920054450) (lf 7010510420318724866056) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 53328528777241) (lf 119856096542810) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819292335) (lf 819749697295401004) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 116555346903124) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375389) (lf 7674728321559367811092) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 1071941381091704854) (lf 155653)) (node (lf 87046201075363972919820304) (lf 126450683117579) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356162593) (lf 864785693166534700) (lf 35738356162593) (lf 35738356162593)) (node (lf 999920078253867162) (lf 116556286476372) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 6198790635083801870468) (lf 3473749) (lf 7969885243834116915238) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 864774696171208728) (lf 127004935774371) (lf 127004935774371)) (node (lf 48933703852101) (lf 98963160629300) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778806341) (lf 134700106694676) (lf 6778806341) (lf 6778806341))) (node (node (lf 1543675923) (lf 1035911486507892760) (lf 1543675923) (lf 1543675923)) (node (lf 11611226276) (lf 7896071240443822080028) (lf 11611226276) (lf 11611226276)) (node (lf 14027448519) (lf 954863184614424630) (lf 14027448519) (lf 14027448519)) (node (lf 15638249640) (lf 134705744511024) (lf 15638249640) (lf 15638249640))) (node (node (lf 88520954912905) (lf 100064618414134) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642841255) (lf 8855274917277769089064) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775721031) (lf 1080969471202197568) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 891787497708060680) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1335431) (lf 3309867) (lf 1071961172301299734) (lf 1335431)) (node (lf 1008911880453062800) (lf 6641530511643681980440) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14161600707) (lf 918828890037256236) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034775) (lf 1080983764853407834) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 80999653353768227677749252) (lf 3375457) (lf 936857579513495600) (lf 80999653353768227677749252)) (node (lf 57727112241189) (lf 83569997840408) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979623499) (lf 8486466143189543338036) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608643239) (lf 134703328296982) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 46732801187861) (lf 819747494782369803) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226795) (lf 963856090218020892) (lf 12819226795) (lf 12819226795)) (node (lf 101553901283135817486237712) (lf 1035927976967716918) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 630829) (lf 1103500669249847366) (lf 630829) (lf 630829))) (node (node (lf 102814874558611) (lf 100064887242806) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120623145) (lf 1008898681950765096) (lf 8120623145) (lf 8120623145)) (node (lf 999917878962176198) (lf 1008923970718318664) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16577847487) (lf 666609712141336588) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 8560262112390119358490) (lf 4630618117)) (node (lf 1351717) (lf 756688306993168408) (lf 1351717) (lf 1351717)) (node (lf 116561454579844) (lf 94566053920812) (lf 116561454579844) (lf 116561454579844)) (node (lf 1843297) (lf 1103458883646619656) (lf 1843297) (lf 1843297))) (node (node (lf 385055) (lf 3309935) (lf 8560262135479863541828) (lf 385055)) (node (lf 7046766601) (lf 981868288362102808) (lf 7046766601) (lf 7046766601)) (node (lf 44535388921925) (lf 1080962874132480052) (lf 44535388921925) (lf 44535388921925)) (node (lf 8781695141208057757862) (lf 1103473179177041956) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7822122132367603810436) (lf 864785690750451719) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91882494649641645356941328) (lf 7527046293573482151976) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1728595) (lf 963875879145504832) (lf 1728595) (lf 1728595)) (node (lf 1080995317645164718) (lf 1103512766159634536) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1279038238836817932) (lf 1080969472745799744) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414164371814629418) (lf 963862687287787560) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287332425) (lf 126450951569480) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 6272586616372495335436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3260743) (lf 972867685371478052) (lf 319495)) (node (lf 6641602578041397330052) (lf 8043591147639215128600) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023109831) (lf 864790089333997620) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709890961569) (lf 1103509461182251016) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 3288473613) (lf 3219847) (lf 3288473613) (lf 3288473613)) (node (lf 102816082665643) (lf 756690506016423964) (lf 102816082665643) (lf 102816082665643)) (node (lf 936861435992506508) (lf 864791192066850870) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129454227529) (lf 1103496269055787046) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13745439023113) (lf 954862086377865268) (lf 13745439023113) (lf 13745439023113)) (node (lf 6863008549520194945170) (lf 810740298614734888) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531272257522516036) (lf 8855392024062220468288) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1666396739890462770) (lf 1044909887320145928) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 4228128799) (lf 981901276059746388) (lf 4228128799) (lf 4228128799)) (node (lf 96111964126363120197550110) (lf 8043591158634331406380) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008925627905638552) (lf 1080976068808933452) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3227925) (lf 8560262104693537964044) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286731) (lf 3326241) (lf 1071944679626637334) (lf 286731)) (node (lf 106113677893785) (lf 9060679780) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953567392) (lf 918828887084433452) (lf 12953567392) (lf 12953567392)) (node (lf 15101305051) (lf 1008923972329013334) (lf 15101305051) (lf 15101305051))) (node (node (lf 756688309946753158) (lf 3408215) (lf 972870983906361386) (lf 756688309946753158)) (node (lf 127005338427555) (lf 8043645190834743672856) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933166948361) (lf 8043699249423435006004) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 134700106907668) (lf 1892455) (lf 1892455))) (node (node (lf 10403094675) (lf 810733703893778460) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 864776898415689756) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 963870382929657910) (lf 14966972619) (lf 14966972619)) (node (lf 61030076604459) (lf 1103496270666399806) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 87971199090824) (lf 963870384875814966) (lf 87971199090824) (lf 87971199090824)) (node (lf 135252682399922) (lf 7822284270745919422504) (lf 135252682399922) (lf 135252682399922)) (node (lf 52232641372183) (lf 105561170198592) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 7969849198544423469064) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597579) (lf 3244337) (lf 999907975236206614) (lf 1597579)) (node (lf 2885984291) (lf 8043483061248158040088) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 954857687056285740) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105784551419033653416149022) (lf 123153356193888) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 112710479126669) (lf 3514795) (lf 999917870841004080) (lf 112710479126669)) (node (lf 2751782921) (lf 918817894920978456) (lf 2751782921) (lf 2751782921)) (node (lf 99740291233317385855918090) (lf 981883681524891700) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805324288199) (lf 134704670638102) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 117108257235091) (lf 918826692020633640) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 1008892085552283676) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595533) (lf 1080963974181027894) (lf 132505178595533) (lf 132505178595533)) (node (lf 61030076833871) (lf 1103496271471706186) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 837755303000948874) (lf 102263910498362) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 8120705077) (lf 1080956277062434856) (lf 8120705077) (lf 8120705077)) (node (lf 1108007568553951430) (lf 119853479051336) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16510730430) (lf 6124985642184786214924) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 7674728328156437577760) (lf 9463472261)) (node (lf 55528894308389) (lf 774702703623634968) (lf 55528894308389) (lf 55528894308389)) (node (lf 47834058006599) (lf 7527091336166825705524) (lf 47834058006599) (lf 47834058006599)) (node (lf 53332287299617) (lf 1103469878763061256) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1187979) (lf 3391859) (lf 8560262142076933308496) (lf 1187979)) (node (lf 128104447385737) (lf 1008889887468552216) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 837769593363054646) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 1103490771363348516) (lf 1908841) (lf 1908841))) (node (node (lf 7822230220957885309060) (lf 94567060553772) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959873587) (lf 8264916056523206393896) (lf 3959873587) (lf 3959873587)) (node (lf 14430150867) (lf 105560230395968) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913457) (lf 666607513118081032) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 121506840682651) (lf 116557292929096) (lf 121506840682651) (lf 121506840682651)) (node (lf 105015911276715) (lf 92366091092008) (lf 105015911276715) (lf 105015911276715)) (node (lf 48933972287513) (lf 8053932104) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293449) (lf 7969732107153134878732) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1630343) (lf 3162443) (lf 8560226089090658467876) (lf 1630343)) (node (lf 810742502000967812) (lf 810731502924365848) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035945575865442438) (lf 8043645206227906461748) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1013431976714764448) (lf 1103469879031496716) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 5435957257) (lf 702645113813434392) (lf 5435957257) (lf 5435957257)) (node (lf 783720904639398026) (lf 774704904525938716) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 100062269603894) (lf 1695823) (lf 1695823)) (node (lf 57731139051561) (lf 134701583302698) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 48930482233367) (lf 98965107015732) (lf 48930482233367) (lf 48930482233367)) (node (lf 99517816152213) (lf 7084369471799921393704) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530389) (lf 8486466149786613104704) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007219) (lf 7674566185375712411656) (lf 2007219) (lf 2007219))) (node (node (lf 6375596059) (lf 116557561544788) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405495) (lf 8855247897879028072492) (lf 106115691405495) (lf 106115691405495)) (node (lf 1794139) (lf 963886875604074580) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 972858889278242836) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548899) (lf 3211559) (lf 1071947978161569814) (lf 548899)) (node (lf 123708011454621) (lf 126453166194790) (lf 123708011454621) (lf 123708011454621)) (node (lf 4765294659) (lf 1035922479140896812) (lf 4765294659) (lf 4765294659)) (node (lf 15101305045) (lf 1035945569153761366) (lf 15101305045) (lf 15101305045))) (node (node (lf 614411) (lf 3391835) (lf 7969885246033140170794) (lf 614411)) (node (lf 8486285992611741450374) (lf 864774698452910104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874249) (lf 918833288083767348) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273252903) (lf 1103500665894404116) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161240211) (lf 918820094950866972) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 85769960620060) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 981884782378696758) (lf 16040845519) (lf 16040845519)) (node (lf 876645) (lf 1103492972534120516) (lf 876645) (lf 876645))) (node (node (lf 118757994471560) (lf 100064887078966) (lf 118757994471560) (lf 118757994471560)) (node (lf 4362526773) (lf 864783494143279144) (lf 4362526773) (lf 4362526773)) (node (lf 103367511432038939215052822) (lf 1080976068271767624) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 8560172030501967134728) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 6125039693076896153626) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 702645112806801432) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 981879283881033772) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321435) (lf 1080990361923141732) (lf 15101321435) (lf 15101321435))) (node (node (lf 6346382602072256233604) (lf 3178857) (lf 8560262132181328658494) (lf 6346382602072256233604)) (node (lf 26940786647049) (lf 954846691000483864) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 1008905279691817012) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143526567) (lf 1103472079396962336) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117108525703317) (lf 92368305684520) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446957) (lf 85769960849436) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579089) (lf 1080966172667084858) (lf 132505178579089) (lf 132505178579089)) (node (lf 13503521126143398363182) (lf 1103503968455868496) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 981886983751221386) (lf 954868683447631936) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4362412057) (lf 918826690074476584) (lf 4362412057) (lf 4362412057)) (node (lf 66526426882133) (lf 1035951066443415624) (lf 66526426882133) (lf 66526426882133)) (node (lf 3187075) (lf 7231790286609372577804) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3309887) (lf 7969930276531855818784) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 774702705905336344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 8264961099116549947444) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401054597152) (lf 134699301601288) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1433739) (lf 3252619) (lf 1433739) (lf 1433739)) (node (lf 1044928033423917192) (lf 1080947480969691160) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121509793849541) (lf 7822284278442500816950) (lf 121509793849541) (lf 121509793849541)) (node (lf 57731273498665) (lf 1103503965503078436) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 47832446984211) (lf 819754097288069172) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550840499) (lf 6715425583125804515368) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 918839883811356736) (lf 14698602707) (lf 14698602707)) (node (lf 132507192074449) (lf 7305577260705321746440) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 121506572181645) (lf 9060565064) (lf 121506572181645) (lf 121506572181645)) (node (lf 104466155454618) (lf 1035920281325846568) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526963769369) (lf 8486511192379956658252) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244301) (lf 8560054939110678544396) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134926082057) (lf 3178833) (lf 1044926379994775590) (lf 40134926082057)) (node (lf 56628540137507) (lf 819738699897421848) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729259987013) (lf 864790091615698996) (lf 57729259987013) (lf 57729259987013)) (node (lf 6913040483) (lf 1103486371706159116) (lf 6913040483) (lf 6913040483))) (node (node (lf 9731940489) (lf 810731505138958360) (lf 9731940489) (lf 9731940489)) (node (lf 1417261) (lf 810733701947621404) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 100063611781174) (lf 7449747535) (lf 7449747535)) (node (lf 66527500509225) (lf 1103509463463952426) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 18143619751945) (lf 98963160465415) (lf 18143619751945) (lf 18143619751945)) (node (lf 134152566636692) (lf 7896026211044618059816) (lf 134152566636692) (lf 134152566636692)) (node (lf 119311307415701) (lf 981890278594658368) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859795) (lf 738665108900970504) (lf 1859795) (lf 1859795))) (node (node (lf 1318945) (lf 117656804851798) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 8043600165833586163756) (lf 12953575599) (lf 12953575599)) (node (lf 1558295504352788506) (lf 1008922871877861460) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 7969714097152671875092) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 936853181466918934) (lf 1204357)) (node (lf 123708011454609) (lf 8053932043) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 8265060173910305767468) (lf 13624713411) (lf 13624713411)) (node (lf 14832803997) (lf 119853881786458) (lf 14832803997) (lf 14832803997))) (node (node (lf 1663115) (lf 3539291) (lf 891820483057057840) (lf 1663115)) (node (lf 1384489) (lf 963853888912949272) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 954862084163272756) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108203214782563847118798886) (lf 134701180551190) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 29139004497941) (lf 85770967646236) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 954848890963263516) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 1035927976699265078) (lf 62127843418185) (lf 62127843418185)) (node (lf 925773) (lf 1103509465208782916) (lf 925773) (lf 925773))) (node (node (lf 50031738724379) (lf 100062672109579) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362526761) (lf 864783495485456424) (lf 4362526761) (lf 4362526761)) (node (lf 135804250415303) (lf 116554944118856) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693419988264484952) (lf 7674755336560062316552) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 2483101701) (lf 3178809) (lf 7969849208440028119066) (lf 2483101701)) (node (lf 15235080355) (lf 7084306412609045069848) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 94565114347564) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070935) (lf 131949449314404) (lf 14967070935) (lf 14967070935))) (node (node (lf 385041) (lf 3457387) (lf 7969903274725300846660) (lf 385041)) (node (lf 57727112224777) (lf 963853889852588056) (lf 57727112224777) (lf 57727112224777)) (node (lf 981897982156300426) (lf 1080962874132430900) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131407143297191) (lf 1103490771094913056) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 99516339626117) (lf 1080956277062172683) (lf 99516339626117) (lf 99516339626117)) (node (lf 91882494649641645491191848) (lf 6715389554328785485864) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1080978823360118928) (lf 1080966172667363386) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16175194319) (lf 1103509466550960216) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944730714125) (lf 105562445217856) (lf 15944730714125) (lf 15944730714125)) (node (lf 11511056562061215858712) (lf 8265096200508301541416) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 53332287348761) (lf 126450683117640) (lf 53332287348761) (lf 53332287348761)) (node (lf 3318163) (lf 7969660049559096819724) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 8560036937906308562980) (lf 13221666949)) (node (lf 99517413531813) (lf 810731500642664472) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768159698950) (lf 8855256909476329340980) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025179345) (lf 1103492968507588616) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1695919) (lf 3449251) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 6641584557038233780252) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 864791190724673590) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500755017) (lf 134701314867238) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 84023517546408279848181766) (lf 864790088797028363) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388643) (lf 7822230227550390878248) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 7896161332227578953792) (lf 14698569875) (lf 14698569875)) (node (lf 132507124957392) (lf 765686706262425608) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 990878240020267148) (lf 112159246712908) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 6715425585324827770924) (lf 1564735) (lf 1564735)) (node (lf 123709622509721) (lf 112158239916108) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244303) (lf 7969876222341210996748) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760605869319544422404) (lf 3342673) (lf 7969849215037097885734) (lf 79791760605869319544422404)) (node (lf 88859811120682653817520134) (lf 819738701776470040) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 963869282075738164) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007331) (lf 1103500665357533196) (lf 15504007331) (lf 15504007331))) (node (node (lf 14026940553) (lf 954846692946640920) (lf 14026940553) (lf 14026940553)) (node (lf 26941055082509) (lf 819740900799725596) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 7896161326730020814902) (lf 6375989319) (lf 6375989319)) (node (lf 132506789404841) (lf 134703730999344) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2214797321) (lf 98965375615028) (lf 2214797321) (lf 2214797321)) (node (lf 4228309015) (lf 819747498272145448) (lf 4228309015) (lf 4228309015)) (node (lf 9002984002601856041108) (lf 1008911876761583680) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007253) (lf 7674593206973476683784) (lf 2007253) (lf 2007253))) (node (node (lf 53330676293661) (lf 123154362826848) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144299327662) (lf 819749698234925100) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 122610245066907) (lf 1080980466318475348) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391773) (lf 7674737328758622568468) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 286725) (lf 3244321) (lf 747685501624123414) (lf 286725)) (node (lf 87046201075363972919787536) (lf 9060565092) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4362477601) (lf 8486367059599694495788) (lf 4362477601) (lf 4362477601)) (node (lf 999920078253801626) (lf 1080980466855444564) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 684626317392527492) (lf 3490133) (lf 8191246172719034187814) (lf 684626317392527492)) (node (lf 100617059377319) (lf 7527136356769936703512) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874309) (lf 1080962874132201524) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 1103469879568367636) (lf 7047258181) (lf 7047258181))) (node (node (lf 1812111379) (lf 83572212711448) (lf 1812111379) (lf 1812111379)) (node (lf 11611226252) (lf 864776897073512476) (lf 11611226252) (lf 11611226252)) (node (lf 14966989007) (lf 8265105215404137693238) (lf 14966989007) (lf 14966989007)) (node (lf 131957033582760) (lf 134706147213360) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 119307817394325) (lf 100060390408203) (lf 119307817394325) (lf 119307817394325)) (node (lf 135802505322663) (lf 837761897721184296) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232775720983) (lf 105561170149440) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 936823494652854280) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597575) (lf 3326251) (lf 972885277557686294) (lf 1597575)) (node (lf 1008911880453030032) (lf 6715317487938654404632) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15235342531) (lf 8265096202707324796972) (lf 15235342531) (lf 15235342531)) (node (lf 53332690034767) (lf 119854821359706) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 972886377069330480) (lf 81000833945388945089052676)) (node (lf 3288670247) (lf 1080947480969412632) (lf 3288670247) (lf 3288670247)) (node (lf 58829979639883) (lf 963869283418030132) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805726957799) (lf 134703462531094) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 46732801122309) (lf 864783496492089384) (lf 46732801122309) (lf 46732801122309)) (node (lf 16040452267) (lf 981870488727535644) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298487312) (lf 1035927977907241014) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1957999) (lf 1103503967784779846) (lf 1957999) (lf 1957999))) (node (node (lf 120407060603027) (lf 864793392096739386) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120623129) (lf 92365688209448) (lf 8120623129) (lf 8120623129)) (node (lf 1108007568621101266) (lf 117654455763016) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16577716415) (lf 5682263784414951669772) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 972865486348222496) (lf 2483200005)) (node (lf 55528894275619) (lf 756688307395821592) (lf 55528894275619) (lf 55528894275619)) (node (lf 954875284410613892) (lf 1080958476622889004) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 53332690018385) (lf 1103463281693196296) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 647199) (lf 3342703) (lf 7969930297422576746566) (lf 647199)) (node (lf 92919941079177) (lf 1008889886126374936) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921869) (lf 98964100431924) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076843046387410583718) (lf 134701180649508) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7822230220957885309074) (lf 94567060504620) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466419) (lf 7822194198753371848744) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1008911876090298432) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 5460866824533992112136) (lf 1974385) (lf 1974385))) (node (node (lf 1279039888305586188) (lf 105562176946240) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414164371814629402) (lf 981877085797302312) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769429) (lf 1080990361923141704) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 7969687071156861091852) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3293511) (lf 1044925280483147812) (lf 581639)) (node (lf 810742502202319010) (lf 8264952076524132401176) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 963883583311200390) (lf 7527136372163099492404) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 123709890896033) (lf 1103512759717183496) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5435957261) (lf 3416479) (lf 5435957261) (lf 5435957261)) (node (lf 102815948431523) (lf 756690507358601244) (lf 102815948431523) (lf 102815948431523)) (node (lf 990906280989769868) (lf 954863182198407222) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129454227497) (lf 1103500667102363686) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1677910037) (lf 963869285364187188) (lf 1677910037) (lf 1677910037)) (node (lf 1482805) (lf 810740299017388072) (lf 1482805) (lf 1482805)) (node (lf 1531272257522515988) (lf 954868682172563520) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023669) (lf 6272586614173472079880) (lf 2023669) (lf 2023669))) (node (node (lf 6375612447) (lf 1008922873824018516) (lf 6375612447) (lf 6375612447)) (node (lf 11732417495893935570974) (lf 8264952087519248678956) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 119311374647448) (lf 8265105231896812109908) (lf 119311374647448) (lf 119311374647448)) (node (lf 3162391) (lf 720657306387398676) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548875) (lf 3195173) (lf 882795691481792534) (lf 548875)) (node (lf 123705863938201) (lf 8053882891) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953567392) (lf 954857684640268332) (lf 12953567392) (lf 12953567392)) (node (lf 14832853205) (lf 1035945568885309526) (lf 14832853205) (lf 14832853205))) (node (node (lf 106507) (lf 3473751) (lf 1044928579018031146) (lf 106507)) (node (lf 127005875298467) (lf 8265006119719660945432) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259970569) (lf 918833286741590068) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273482311) (lf 1103489670777962516) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 12013707411) (lf 810733704162213916) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 85768618442780) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 963870383869182006) (lf 16040714443) (lf 16040714443)) (node (lf 58830516477995) (lf 1103500668712976446) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 972865490711117960) (lf 981884783385329718) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 135252212596902) (lf 7896071247040891846696) (lf 135252212596902) (lf 135252212596902)) (node (lf 65426780905495) (lf 1080969471739166784) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023655) (lf 7305793433487435923464) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1335443) (lf 3260721) (lf 972891874627551254) (lf 1335443)) (node (lf 2886000675) (lf 702645111464624152) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 963864884968865836) (lf 1613893) (lf 1613893)) (node (lf 12913153249393488019486) (lf 123153356243040) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 112711552868493) (lf 3391845) (lf 1044953867785797680) (lf 112711552868493)) (node (lf 7046766631) (lf 7896161310237346398232) (lf 7046766631) (lf 7046766631)) (node (lf 99740291233317385788735498) (lf 981883681927544884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805324288167) (lf 134705744510998) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 99516339626131) (lf 954855489039663144) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416605737) (lf 1008892086491807772) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353743) (lf 864793390150582330) (lf 132506252353743) (lf 132506252353743)) (node (lf 13503521126143666995246) (lf 1103509465611436106) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 981870491076804746) (lf 105562176553024) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 3557105689) (lf 92367030386728) (lf 3557105689) (lf 3557105689)) (node (lf 1777753) (lf 119853881704520) (lf 1777753) (lf 1777753)) (node (lf 16510599358) (lf 6272559594774731063308) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 10000343173) (lf 3162431) (lf 8560172043696106668064) (lf 10000343173)) (node (lf 55528894341157) (lf 7527046284777389129752) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 7822239241346715402292) (lf 56630151028807) (lf 56630151028807)) (node (lf 1585320401457315920) (lf 1103472077786349576) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1187975) (lf 3424627) (lf 8781623070961850581072) (lf 1187975)) (node (lf 92919873962120) (lf 83569998069784) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912724082885) (lf 837769594302578742) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454243941) (lf 1103492970386636836) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 30238650343447) (lf 94567328989228) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959840803) (lf 774711501595705384) (lf 3959840803) (lf 3959840803)) (node (lf 14698586323) (lf 1080969471201968192) (lf 14698586323) (lf 14698586323)) (node (lf 62129856716849) (lf 5903624711100845686792) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86322065875085) (lf 117656804573256) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276699) (lf 1080956277062664232) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865689) (lf 131949449314376) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326217) (lf 8560027917512914272268) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3195211) (lf 8560262117887677497380) (lf 1122313)) (node (lf 810742502202318980) (lf 8855247886883911794712) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486466157489704943750) (lf 8265006135112823734324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1013431976714698912) (lf 1103472078054785036) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 3288604689) (lf 702645114081869848) (lf 3288604689) (lf 3288604689)) (node (lf 837765199746654346) (lf 774704905868115996) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465227) (lf 1035927976699035702) (lf 5436465227) (lf 5436465227)) (node (lf 66528037642313) (lf 1103489672254357546) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1677910025) (lf 98962757812235) (lf 1677910025) (lf 1677910025)) (node (lf 134152566751396) (lf 819747495990444072) (lf 134152566751396) (lf 134152566751396)) (node (lf 117112149942421) (lf 963875880487796800) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023651) (lf 7969714090555602108424) (lf 2023651) (lf 2023651))) (node (node (lf 4228112407) (lf 116557293224020) (lf 4228112407) (lf 4228112407)) (node (lf 12953575611) (lf 810742498980167724) (lf 12953575611) (lf 12953575611)) (node (lf 52232909840411) (lf 963886876543598676) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 6272586620770541846548) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 118753161773078) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 126452897874022) (lf 106113677861009) (lf 106113677861009)) (node (lf 5033730115) (lf 94565114118188) (lf 5033730115) (lf 5033730115)) (node (lf 15101305037) (lf 1035945570093285462) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155211) (lf 3440987) (lf 8560226092389193351210) (lf 1155211)) (node (lf 8486322021408760414342) (lf 8855301930079440338968) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333745161) (lf 7896161325630509187124) (lf 57730333745161) (lf 57730333745161)) (node (lf 56631493189671) (lf 1103509461987557396) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 945853788618653843) (lf 954848891969896476) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 3154468903) (lf 918820093944234012) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 1008906378800791606) (lf 1712209) (lf 1712209)) (node (lf 876621) (lf 1103496271069052996) (lf 876621) (lf 876621))) (node (node (lf 972865490711117960) (lf 1035927978913873974) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3691421737) (lf 8486367057400671240232) (lf 3691421737) (lf 3691421737)) (node (lf 122610110882003) (lf 112158239719496) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577781943) (lf 7674737322161552801800) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1089541) (lf 3391797) (lf 6272613645666841002010) (lf 1089541)) (node (lf 15235063971) (lf 6346436649659320827928) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 1008900881645305900) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025162959) (lf 126451891093604) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 7526974222789667537028) (lf 3228009) (lf 7674737355146901635140) (lf 7526974222789667537028)) (node (lf 57727649128485) (lf 8855392002071987912728) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416439491) (lf 1008905280631341108) (lf 120410416439491) (lf 120410416439491)) (node (lf 127008828350631) (lf 134700912214048) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 99516071190661) (lf 1035920282332479528) (lf 99516071190661) (lf 99516071190661)) (node (lf 62125695672337) (lf 1080949679992946716) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353681) (lf 102261695742010) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 1103509466014089296) (lf 16175194343) (lf 16175194343))) (node (node (lf 1286173) (lf 963875882433953856) (lf 1286173) (lf 1286173)) (node (lf 8120705065) (lf 8855355982071061905448) (lf 8120705065) (lf 8120705065)) (node (lf 48934106603545) (lf 123152416637000) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195139) (lf 7305577262904345001996) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 8560262115688654241824) (lf 11074117765)) (node (lf 95119098552483) (lf 774702706844860440) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217785703672605851654) (lf 819754094939258932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025212121) (lf 1103486371437723656) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1695883) (lf 3375481) (lf 1695883) (lf 1695883)) (node (lf 127554691580040) (lf 83570937643032) (lf 127554691580040) (lf 127554691580040)) (node (lf 112713566560397) (lf 7896071254737473241142) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642343) (lf 1103509463061299236) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 84022336846697872777953286) (lf 819754091852234763) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170915) (lf 7084360464600666636328) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 918839884214009920) (lf 14430134467) (lf 14430134467)) (node (lf 132507124957392) (lf 7674512142180183867400) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 720662262378037388) (lf 9060679752) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 104466155389082) (lf 1080956277062713384) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426767385) (lf 1008918474770874444) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326221) (lf 936825693676109836) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79790579942186610048679940) (lf 3211601) (lf 7231979452087373643814) (lf 79790579942186610048679940)) (node (lf 56628540203047) (lf 7527091320773662916632) (lf 56628540203047) (lf 56628540203047)) (node (lf 40136939708425) (lf 8855301945472603127860) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181475939) (lf 1103489670241091596) (lf 7181475939) (lf 7181475939))) (node (node (lf 10805715085) (lf 819738704125280280) (lf 10805715085) (lf 10805715085)) (node (lf 26941055131685) (lf 810733702887145500) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 918834386253217846) (lf 5302214727) (lf 5302214727)) (node (lf 108807456308923179341512744) (lf 134702925594672) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2214797333) (lf 98965107064884) (lf 2214797333) (lf 2214797333)) (node (lf 1499191) (lf 8043600163634562908200) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 981890278997311552) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859763) (lf 8560027915313891016712) (lf 1859763) (lf 1859763))) (node (node (lf 18144022470681) (lf 117657073287254) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819325111) (lf 8264961094718503436332) (lf 12819325111) (lf 12819325111)) (node (lf 122610379350171) (lf 1008922872817385556) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 7674701299961603538964) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 972881979022753814) (lf 1335429)) (node (lf 864779649611399312) (lf 9329115242) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 14161584323) (lf 918828888695078956) (lf 14161584323) (lf 14161584323)) (node (lf 14832738461) (lf 1080983764853358682) (lf 14832738461) (lf 14832738461))) (node (node (lf 1155085) (lf 3277151) (lf 936856480001851440) (lf 1155085)) (node (lf 26940786663461) (lf 1008889885857742872) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 954862085102796852) (lf 1663051) (lf 1663051)) (node (lf 108203214755541699262988326) (lf 134701314785302) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 46731190542357) (lf 85771236081692) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 8265105201110486532124) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 100062672486454) (lf 62128917192781) (lf 62128917192781)) (node (lf 925741) (lf 1103512763743715396) (lf 925741) (lf 925741))) (node (node (lf 50031738740763) (lf 100064887128118) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362526745) (lf 918826688061177896) (lf 4362526745) (lf 4362526745)) (node (lf 122609976631495) (lf 116555346772040) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007261) (lf 7969930263337716285448) (lf 2007261) (lf 2007261)))) (node (node (node (lf 4630585349) (lf 3227961) (lf 7969876230037792391194) (lf 4630585349)) (node (lf 12013887651) (lf 756688305114120216) (lf 12013887651) (lf 12013887651)) (node (lf 116561924366530) (lf 1080958476085919788) (lf 116561924366530) (lf 116561924366530)) (node (lf 14967070927) (lf 126451891126374) (lf 14967070927) (lf 14967070927))) (node (node (lf 647185) (lf 3162479) (lf 8560199085085080240196) (lf 647185)) (node (lf 3288670217) (lf 963853890255241240) (lf 3288670217) (lf 3288670217)) (node (lf 981896882577490058) (lf 98964100382772) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 135805189808295) (lf 1103496268653133856) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 117110136348821) (lf 92368037412904) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494582086001678942224) (lf 6862963506918730334248) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8855446076609906966672) (lf 102262635315258) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194287) (lf 1103512765085892696) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143888187405) (lf 1035933476472012864) (lf 18143888187405) (lf 18143888187405)) (node (lf 11511308769138040963096) (lf 954855486690852904) (lf 11511308769138040963096) (lf 11511308769138040963096)) (node (lf 66526426882121) (lf 7114358856) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326211) (lf 8191020978444014092300) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 7231889378995314442276) (lf 13221798021)) (node (lf 95119098552453) (lf 7527082313574408159256) (lf 95119098552453) (lf 95119098552453)) (node (lf 118211393151171) (lf 819754096281436212) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025179297) (lf 1103496267042521096) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 927837190414745734) (lf 3473785) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 90067113590792198824411146) (lf 7084306414808068325404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301325) (lf 8486367065097252634678) (lf 121510062301325) (lf 121510062301325)) (node (lf 66527500754985) (lf 1103486373450989606) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 84023517546408279781031942) (lf 98965106786356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 7896017203845363302440) (lf 12282388627) (lf 12282388627)) (node (lf 8043744303020015894674) (lf 8265096213702441074752) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175136976) (lf 855758700152012808) (lf 16175136976) (lf 16175136976))) (node (node (lf 990879889489035404) (lf 112159515148364) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 35738356244535) (lf 7084360466799689891884) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622493337) (lf 1035940072535146572) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260687) (lf 8560172032700990390284) (lf 3260687) (lf 3260687)))) (node (node (node (lf 79791760605869320014209030) (lf 3375445) (lf 8560145025396877279270) (lf 79791760605869320014209030)) (node (lf 88859811120685952419553286) (lf 819738702179123224) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57730333745223) (lf 1008905279020531764) (lf 57730333745223) (lf 57730333745223)) (node (lf 126459072495778) (lf 1103503963892465676) (lf 126459072495778) (lf 126459072495778))) (node (node (lf 14027071633) (lf 954846693215076376) (lf 14027071633) (lf 14027071633)) (node (lf 3288703013) (lf 819740901202378780) (lf 3288703013) (lf 3288703013)) (node (lf 7449731143) (lf 8265096208204882935862) (lf 7449731143) (lf 7449731143)) (node (lf 16108036326) (lf 134704133701680) (lf 16108036326) (lf 16108036326))) (node (node (lf 48930482233353) (lf 837769595309211702) (lf 48930482233353) (lf 48930482233353)) (node (lf 3691307031) (lf 8855256902879259574312) (lf 3691307031) (lf 3691307031)) (node (lf 9003002017000365523092) (lf 1008911877701107776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007221) (lf 7969741112153366380552) (lf 2007221) (lf 2007221))) (node (node (lf 53330676293657) (lf 123154362876000) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 864785691287486508) (lf 1581121) (lf 1581121)) (node (lf 122610245001371) (lf 116556286427220) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440925) (lf 7674755343157132083220) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 548869) (lf 3277089) (lf 972865486348091414) (lf 548869)) (node (lf 87046201075363972785569808) (lf 9329000548) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12953567392) (lf 864785693569187884) (lf 12953567392) (lf 12953567392)) (node (lf 990912328639266970) (lf 981902374564741206) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 756683911430455428) (lf 3539285) (lf 7969930279830390702118) (lf 756683911430455428)) (node (lf 127005338443943) (lf 7822284261949826400280) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120437257) (lf 98964100153396) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731139018789) (lf 1103472078591655956) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812127763) (lf 83571944390680) (lf 1812127763) (lf 1812127763)) (node (lf 95119165653132) (lf 8486367050803601473564) (lf 95119165653132) (lf 95119165653132)) (node (lf 16040730831) (lf 963870382527004726) (lf 16040730831) (lf 16040730831)) (node (lf 16108036264) (lf 1103489673596534846) (lf 16108036264) (lf 16108036264))) (node (node (lf 119307280490633) (lf 918834388602028086) (lf 119307280490633) (lf 119307280490633)) (node (lf 104465887019174) (lf 864783492264230952) (lf 104465887019174) (lf 104465887019174)) (node (lf 48934106488855) (lf 1035933475465379904) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 972852292208689160) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1204363) (lf 3178801) (lf 1044942872669356054) (lf 1204363)) (node (lf 1335331) (lf 7084252369413516525592) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 954857685714108460) (lf 14161633475) (lf 14161633475)) (node (lf 53332690001951) (lf 1080983765390327898) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 81000834017446539126980612) (lf 3440993) (lf 972891874627551280) (lf 81000834017446539126980612)) (node (lf 26940786663433) (lf 83570937364504) (lf 26940786663433) (lf 26940786663433)) (node (lf 99739700883462732043010058) (lf 8855401024664405458996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407277777095) (lf 134703730999318) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 83417800140907063963435012) (lf 864783491727163403) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226791) (lf 1008892085149630492) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298454544) (lf 1080963973644107830) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856929895) (lf 1103509465343000646) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 120409073885339) (lf 102263910383674) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362510377) (lf 1035920280117641256) (lf 4362510377) (lf 4362510377)) (node (lf 1108004270019068102) (lf 117654858416200) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16040845503) (lf 5903624713299868942348) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 7969849211738563002400) (lf 4630683653)) (node (lf 29140078370853) (lf 756688308335345688) (lf 29140078370853) (lf 29140078370853)) (node (lf 116561924366468) (lf 7084369478396991160372) (lf 116561924366468) (lf 116561924366468)) (node (lf 53332690018337) (lf 134699301388296) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 647215) (lf 3482023) (lf 8560226107782356140102) (lf 647215)) (node (lf 128104447402149) (lf 8486511163792654336024) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 1080962874669400116) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 1103486373316771876) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230218758660702340) (lf 94567328940076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691421747) (lf 7895981175048344272936) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 105559827742784) (lf 6107603027) (lf 6107603027)) (node (lf 7584210993) (lf 7453115184498247565320) (lf 7584210993) (lf 7584210993))) (node (node (lf 88521223397525) (lf 105562445381696) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414164371814563866) (lf 1008898683561574440) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332287332377) (lf 126451891093576) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227913) (lf 6272613637970259607564) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122439) (lf 3342663) (lf 7969849213937586257956) (lf 1122439)) (node (lf 774711505958748292) (lf 810731502521712664) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1035941177349128326) (lf 7822284277342989189172) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123709622460577) (lf 1103463281961631756) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 2214731785) (lf 3383707) (lf 2214731785) (lf 2214731785)) (node (lf 102816082649251) (lf 6641602571436743295004) (lf 102816082649251) (lf 102816082649251)) (node (lf 990904631520952460) (lf 963870381587365942) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66527500738633) (lf 1103509463195516966) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 18143619768329) (lf 963869285632622644) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557072917) (lf 8855247895680004816936) (lf 3557072917) (lf 3557072917)) (node (lf 1531270608053633044) (lf 8265105220901695832128) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007267) (lf 7231844327605877866504) (lf 2007267) (lf 2007267))) (node (node (lf 2080595991) (lf 116557561495636) (lf 2080595991) (lf 2080595991)) (node (lf 11732417495893667069982) (lf 810742497637990444) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123159866687640) (lf 963886875201421396) (lf 123159866687640) (lf 123159866687640)) (node (lf 3211543) (lf 765693303332192276) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286739) (lf 3227941) (lf 891803990382395414) (lf 286739)) (node (lf 106113677893777) (lf 9329115236) (lf 106113677893777) (lf 106113677893777)) (node (lf 1581216) (lf 1008900880974020652) (lf 1581216) (lf 1581216)) (node (lf 14832853197) (lf 117654858530902) (lf 14832853197) (lf 14832853197))) (node (node (lf 221195) (lf 3490135) (lf 7969876238833885413418) (lf 221195)) (node (lf 127005875364007) (lf 864774698050256920) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333810761) (lf 918833287144243252) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616135) (lf 1103490770289606676) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14161191059) (lf 819740903148535836) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 85769021095964) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 981884781036519478) (lf 14966972615) (lf 14966972615)) (node (lf 13355938164155175485482) (lf 1103509464806129726) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 118757994471572) (lf 100064618643510) (lf 118757994471572) (lf 118757994471572)) (node (lf 135252682399910) (lf 8043645199630836695080) (lf 135252682399910) (lf 135252682399910)) (node (lf 103367511432038939215151174) (lf 112156897542216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023639) (lf 7674728314962298044424) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1597587) (lf 3309873) (lf 1044953867785797654) (lf 1597587)) (node (lf 11208532131) (lf 8486204919017992585240) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 963864885371519020) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025195735) (lf 1080987063925211232) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 112711552835717) (lf 3457381) (lf 1071975465952673840) (lf 112711552835717)) (node (lf 57727112241161) (lf 8265096191712208519192) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813212455107) (lf 981883682867068980) (lf 113813212455107) (lf 113813212455107)) (node (lf 128108608413863) (lf 1103489671180615706) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117110136283283) (lf 981877086803935272) (lf 117110136283283) (lf 117110136283283)) (node (lf 26941055115281) (lf 85769021325340) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353741) (lf 102261292859450) (lf 132506252353741) (lf 132506252353741)) (node (lf 110620845065368920025317422) (lf 1103512764146368586) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 981886983818403978) (lf 918839886428602432) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8120606761) (lf 7822338313941447966760) (lf 8120606761) (lf 8120606761)) (node (lf 53332287348821) (lf 1080983764853276744) (lf 53332287348821) (lf 53332287348821)) (node (lf 15973728446) (lf 666609713886167052) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 11074084997) (lf 3244351) (lf 7674737335355692335136) (lf 11074084997)) (node (lf 55528894275589) (lf 7822194189957278826520) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687899719) (lf 7896026217641687826484) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585320401457315872) (lf 1103473177297993736) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1433745) (lf 3506547) (lf 8560289168072744091736) (lf 1433745)) (node (lf 127554691580068) (lf 1080947480969642008) (lf 127554691580068) (lf 127554691580068)) (node (lf 121510062301387) (lf 864791188845625398) (lf 121510062301387) (lf 121510062301387)) (node (lf 66527500755045) (lf 1103496268921569316) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 47830836387863) (lf 94567060668460) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959840787) (lf 774711501998358568) (lf 3959840787) (lf 3959840787)) (node (lf 14295916739) (lf 105561169920064) (lf 14295916739) (lf 14295916739)) (node (lf 7584161873) (lf 6272559592575707807752) (lf 7584161873) (lf 7584161873))) (node (node (lf 88521223348365) (lf 9060515912) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911211163) (lf 92367030616104) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769417) (lf 954875279242330188) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 7453250294686092181516) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541666164741) (lf 3244363) (lf 936839987327270950) (lf 22541666164741)) (node (lf 1368103) (lf 810731503863889944) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 864790091213045812) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976446263456) (lf 1103473177566429196) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 5436088337) (lf 756688309610414104) (lf 5436088337) (lf 5436088337)) (node (lf 837764100167843978) (lf 6715425576528734748700) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465223) (lf 100062672257078) (lf 5436465223) (lf 5436465223)) (node (lf 66528037642281) (lf 1103490771766001706) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 48929945346057) (lf 98965375451188) (lf 48929945346057) (lf 48929945346057)) (node (lf 134152566751380) (lf 7527091329569755938856) (lf 134152566751380) (lf 134152566751380)) (node (lf 121510599237829) (lf 8855401031261475225664) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023635) (lf 8560009900915381501960) (lf 2023635) (lf 2023635))) (node (node (lf 6375596055) (lf 116557561659476) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372719) (lf 7084369473998944649260) (lf 106115691372719) (lf 106115691372719)) (node (lf 1558297154224275530) (lf 981901275053113428) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326231) (lf 7969687075554907602964) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 882809985133166614) (lf 1106053)) (node (lf 123705863905425) (lf 131950724382826) (lf 123705863905425) (lf 123705863905425)) (node (lf 5033746499) (lf 1080958476085690412) (lf 5033746499) (lf 5033746499)) (node (lf 15101304989) (lf 117655798104150) (lf 15101304989) (lf 15101304989))) (node (node (lf 1269899) (lf 3473755) (lf 8560262121186212380714) (lf 1269899)) (node (lf 8486322024707362447494) (lf 864774699392434200) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 99135754527527676485877828) (lf 8265096207105371308084) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 61029808136231) (lf 1103512760522489876) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1220629) (lf 954848892238331932) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 954848889621086236) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192783) (lf 1008906379203444790) (lf 62128917192783) (lf 62128917192783)) (node (lf 876589) (lf 1103500669115629636) (lf 876589) (lf 876589))) (node (node (lf 1269787) (lf 100062672109575) (lf 1269787) (lf 1269787)) (node (lf 3691421721) (lf 864783494545932328) (lf 3691421721) (lf 3691421721)) (node (lf 119311441748167) (lf 963886874261880904) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 7969885227341442498568) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 872488965) (lf 3506485) (lf 7969714100451206758426) (lf 872488965)) (node (lf 11476983971) (lf 6641584554839210524696) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 1008900882584829996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321431) (lf 131948912394340) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046280383705464964) (lf 3309929) (lf 7969885260326791331908) (lf 7527046280383705464964)) (node (lf 2751766537) (lf 954846691940007960) (lf 2751766537) (lf 2751766537)) (node (lf 8043708269824413548682) (lf 1035926877187637300) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805726941383) (lf 1103486373048336416) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 117108257235077) (lf 92368305733672) (lf 117108257235077) (lf 117108257235077)) (node (lf 62125695639569) (lf 85769960898588) (lf 62125695639569) (lf 62125695639569)) (node (lf 1080987069898670284) (lf 1080966172667314234) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192058063) (lf 1103512764549021776) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 18143888236565) (lf 981890280943468608) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120705049) (lf 918826691014000680) (lf 8120705049) (lf 8120705049)) (node (lf 53332287348809) (lf 1080987063388209224) (lf 53332287348809) (lf 53332287348809)) (node (lf 3252619) (lf 7453151215494289850380) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 747687701318516772) (lf 13221601413)) (node (lf 99517145063587) (lf 6715425574329711493144) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821732469624815622) (lf 8486322028001467220020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025212113) (lf 1103489669972656136) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1433735) (lf 3408249) (lf 1433735) (lf 1433735)) (node (lf 127554691563656) (lf 1080947481506611224) (lf 127554691563656) (lf 127554691563656)) (node (lf 121509793849485) (lf 8043645207327418089526) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129454243913) (lf 1103512761596231716) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 84023517438318590189256710) (lf 837768495797583924) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170899) (lf 810740296735686696) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 8855355995265201438784) (lf 14430134419) (lf 14430134419)) (node (lf 16175186152) (lf 7969660047360073564168) (lf 16175186152) (lf 16175186152))) (node (node (lf 990879889489084564) (lf 9329115208) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 102816283967642) (lf 92367030665256) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709622509781) (lf 112157300392012) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162383) (lf 972854491231944716) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760533807327459983364) (lf 3244369) (lf 7305766428382346068006) (lf 79791760533807327459983364)) (node (lf 88858040197222780681601030) (lf 7822239225953552613400) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852103) (lf 864790092555223092) (lf 48933703852103) (lf 48933703852103)) (node (lf 7181492323) (lf 1103490769752735756) (lf 7181492323) (lf 7181492323))) (node (node (lf 14026940557) (lf 864774700399067160) (lf 14026940557) (lf 14026940557)) (node (lf 26941055131661) (lf 819740898920677404) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 918834386655871030) (lf 6375989323) (lf 6375989323)) (node (lf 108807751488355205487591464) (lf 134703328297008) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1677893641) (lf 98965375500340) (lf 1677893641) (lf 1677893641)) (node (lf 3691405335) (lf 8264961092519480180776) (lf 3691405335) (lf 3691405335)) (node (lf 9003002018649834406084) (lf 981890279936835648) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1728691) (lf 747672308155727880) (lf 1728691) (lf 1728691))) (node (node (lf 35736342732825) (lf 119855828107354) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325103) (lf 819749696892747820) (lf 12819325103) (lf 12819325103)) (node (lf 121510733373595) (lf 1035944469373681748) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293467) (lf 7305793440084505690132) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 999903577189629974) (lf 1597573)) (node (lf 1008894837687255184) (lf 131950456012912) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15235326147) (lf 918828889097732140) (lf 15235326147) (lf 15235326147)) (node (lf 8265136760400524181660) (lf 119854821310554) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 42333143932933) (lf 3318163) (lf 972885277557686320) (lf 42333143932933)) (node (lf 2751782949) (lf 83569595187224) (lf 2751782949) (lf 2751782949)) (node (lf 50033081294923) (lf 8265105214304626065460) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407277777123) (lf 16442064918) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 46732801155093) (lf 810740300963545128) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 963856088875843612) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 1080963973644058678) (lf 62128917192777) (lf 62128917192777)) (node (lf 827469) (lf 1103492972668338246) (lf 827469) (lf 827469))) (node (node (lf 85231410240267290920763402) (lf 1080963975187660854) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120705079) (lf 954855485617012776) (lf 8120705079) (lf 8120705079)) (node (lf 135804653068487) (lf 1080980466318344264) (lf 135804653068487) (lf 135804653068487)) (node (lf 1999068) (lf 8560226073697495678984) (lf 1999068) (lf 1999068)))) (node (node (node (lf 1409392645) (lf 3277113) (lf 8560172040397571784730) (lf 1409392645)) (node (lf 15235113123) (lf 7822176175558769311768) (lf 15235113123) (lf 15235113123)) (node (lf 954875284410613892) (lf 94566053871660) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14967038159) (lf 1080990362460094566) (lf 14967038159) (lf 14967038159))) (node (node (lf 253963) (lf 3244399) (lf 7969930296323065118788) (lf 253963)) (node (lf 7046832169) (lf 8855401009271242670104) (lf 7046832169) (lf 7046832169)) (node (lf 981897982089117834) (lf 1035926877456089140) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9076870068535266394310) (lf 1103500666699710496) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 117110136283269) (lf 810742499986800684) (lf 117110136283269) (lf 117110136283269)) (node (lf 91882494649641645491191824) (lf 7084324435803647606824) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1080987069898670224) (lf 1080966173204283450) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040911055) (lf 1103509466953613406) (lf 16040911055) (lf 16040911055))) (node (node (lf 1279039888305635348) (lf 105562176831552) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1531963) (lf 954855488033030184) (lf 1531963) (lf 1531963)) (node (lf 48934106505241) (lf 131948912345160) (lf 48934106505241) (lf 48934106505241)) (node (lf 3350935) (lf 8559955859918876213260) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3211591) (lf 7969759141945038684196) (lf 73735)) (node (lf 99517145063557) (lf 7822230218754297856024) (lf 99517145063557) (lf 99517145063557)) (node (lf 127007486173379) (lf 837768493448773684) (lf 127007486173379) (lf 127007486173379)) (node (lf 123710025113761) (lf 1103500665089097736) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (node (lf 90068884478223274941366282) (lf 756690504137375772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793800333) (lf 864791191127326774) (lf 121509793800333) (lf 121509793800333)) (node (lf 57731273269289) (lf 1103489671985922086) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1253401) (lf 918833289090400308) (lf 1253401) (lf 1253401)) (node (lf 12550824099) (lf 8043591156435308150824) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 954868680830386240) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 936823494652641288) (lf 974947) (lf 974947))) (node (node (lf 2214846491) (lf 963886877550231636) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244511) (lf 7527082324569524437036) (lf 35738356244511) (lf 35738356244511)) (node (lf 123159866687700) (lf 1080976068272013388) (lf 123159866687700) (lf 123159866687700)) (node (lf 3293455) (lf 8191264172823892541452) (lf 3293455) (lf 3293455)))) (node (node (node (lf 92919001325701) (lf 3391829) (lf 7969876236634862157862) (lf 92919001325701)) (node (lf 88859811120685952352403462) (lf 819738703118647320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 98962757976116) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258211) (lf 1103509461450686476) (lf 7047258211) (lf 7047258211))) (node (node (lf 936836693155217544) (lf 963853892201398296) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 95119232770189) (lf 819740902141902876) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 954863183272247350) (lf 7449862223) (lf 7449862223)) (node (lf 131957033582760) (lf 134704670638128) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 5972959257) (lf 864791193073483830) (lf 5972959257) (lf 5972959257)) (node (lf 30239992635415) (lf 819747499211669544) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834291348) (lf 1035933474257403968) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023543) (lf 8560036922513145774088) (lf 2023543) (lf 2023543))) (node (node (lf 87045020344130017658339344) (lf 123154362990688) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4362592305) (lf 7527136367765052981292) (lf 4362592305) (lf 4362592305)) (node (lf 120410684874907) (lf 8855473099850629562452) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 8560262109091584475156) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p37642 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14cc06e52438fb61f1c03c47e18fc20322920c05f02ce055a91fc70b0959441e3249106a47b0b0424087b780be1eda90dc167243548ee3eb80c8a47303243eb88e1246f209c2028340a46b469413c523382da2062913d2270191232e47288cb0ec548c61188308a45f0f041f1522d8f8e20aa915c16701ce0a9c1878818a453100c1a051ad8c92149a40cc05f23b2227c40c8277001e00148d651d980be1f2c3f691d8a38b471413e52278fba214646088509047227c41151b5813246d242dc8d310b54896118830490cf215443347cf8f9e0322131c05505fe08c413147d98fb20322883c0c90a4e441c3eb5223a3fa07fa910c7c70fa50b761e082dca43f152431185f0a43b024416e484591ca211290dc05f01ce07840ff81552433472c402521790f621543ea52158d5e11aa58cc2190ce11eee3dd887a946328c45358c9b023a2bca518ca310236047c58c4a319566048c518521383e6102a3e0c7c1110948462a0864e912723944494821a396208246cc8db11b11f7e3ef80c890ff239443f520f86920f1240ec81d22760ce2906c2850711482e2978758a4130f6c204520794fa0ec462c519b81ea466a902c84b10ae226c2f852038a0e03728d8c04d011120460798810903f0b7c06491b1103d4806470881ca28f013c8a351ff91a620528fec8050f8f234c3e351f180c60a9c8f851fb82ce07fa8fcc0610192471c0ae51f7904e0d028fac0f10191210e4738842a3e703f43338224a3a3207c8e8833ca3e300e403a47d191c61f428f7d19f067947860488063045a478416f881323db238c40f51c5a38a20528f5c213081d47a603191e08f9f1f5c47087cea383038c17d833c9023025402580b28f7f219c3ddc0c90f7e1f823d9c81110321ecc3dd87c310ca47028f3c7db01911ede06487d70fb61ecc3db87c310c247068e08078a3cb234c43051e39032227c43251e1845a09e28efc4170b16116a8eec16d233944ce0269132a3b7018407482bd02da03243eb87db0f661edc3e187e923b301d40018154a3af013c88451d581460ce48e9c7d123a3238c41451cf8136140406e51cda38e03228e1d1c30191472e46987e8a39303b420291a0a38f1fa48e2c8d30fb5470e3ee912f02a920be3dd882ea383001c22a519b812a073c8cd47e591c21f928dfc0610076039c0b3919d80ea03248ce87c28feb23043fa51a9a35220428dec1e702a902160338084a377101419c51b991c22042041c06701051fc647187f0a36f026419191b584620bc28d9c8e110b946c647187d884031ecc4018200a35f018c152840504ee07fc40888e1100506be04b81ae8fd71fac4608816a35b055403a91ab8fca46a647087c284db02641365125813644928d3c7bb1031469640c80c90f761f7a136c32305d90996132801d04d9468e1168276a3430ce48cfc0c9104e467647087d6a337014c059519980d20c9c11782908113019c044519780d20c9c1178292a1ef014487b41b3812e06ca8cac7350f55464e2e7851f0dda454a8c8c23904761de28acc61d22b11f063e088dea31f1dec3cf518d86a20e328c5c7810db61e6a8c4c19b037d459e8b38842906b239441a51838efa460a8c3c1f3081d46163c3844f0b1d460e1a8836ea30308cc019517f80aa099a8bec77b0a96176430d81330af145ee3bd835302720dba8bcc5470ac945de2a28564a2eb183c3cf48cd919a1d8a8b9c5330eb145c63fe888191b62202448c89111ce1fe28b7c0fd081d45b644c88ab109145ae43e916991ce22428b3c8e711a945962f88763112a236c46651638b1e21f4444c8e7111145861e983d506be0baa8afc77922bb00b4017867ca2b708fc19282eaa2b3083c05581d8a2af0c8c174515586420baa8a9c79b0c9a150646c88db114d14de29b80d10a8145462d8914f8a8a158a8a6c3d307ae452e04c823106460baa8a4c3ed07a5451e03382cb0111451630a821ea207108488151438136142421084be86db1df41b65141a2823e7423c8f96a28344dc7cf847d1f2944fe19e913d902244ee4708826909b2384426513981a2087a89bc48f08ee3e6289ac06b08ce1e4c232513380ce03e40c18084a263218c897c8c10fd544b623386a10d561de2895c35306d944a606a80d9006508ce11982350ef1168e3c985a300d61424233512780d6142423251258a1612fa88ac06701fa4452891c51301b94486087855ca23f1854272511d8eda1dcc2d2511b89da149288cc02f083a107c0a4836b0ef1445e07c8067222b06240425113830a17a2888c61509d1443e0668222a21b197c885c5050a7d442603382cb010d441e4708872a20b04a412c8032a207026c28484b68b5316a43b785a2a20319943cf50ff8cae1e7a878c09b083643c287ec50321f701ac20c8466a1f3140c29f50f780ce03ec04350f580ce140c23350f380ce03ec04250f1899a140425b50ef8a061192876c76921d718743cf50e9864a0bb2873c23705d122b646b88e5115943963b490e38c2a1e7a870c7770ede437e144838ca1bb1aec86c50db822606b22a8c54f0aa200ca86cc23706420a6286bc6230bdf15242f74d679ace16e42de8d449acf350c2e78d66a1ab434c67385cf1a09434e2dc85bd19d137566ea839f076a2ddc2dc8b729bab37541d18cd50b7233626eacb8d0b722e4228dc51b0a3e375224bc44f092d) (ReplayFast.packedGroup 6 0x19a2974c42508461de2973c61509c14b961c0810324aa1fac0aa52e385564952970c41d087d4b7e28184669043208417052dd8e761ea296dc51108cd4b661a8836ca5af1e3c31b87aca5ab0df492a52d38c2e1e7a968c019010d4b3e32f8222a59b18643cf52cb878207a40cf52c98286052c086836ca58f013c0435123883a110a1c7c82f071d1f8e20c8464824f0cac89140a38146049c3f187d2a58b0df48de92c38fd609f2960c3ef01b94afe2878464a5334a6492a52bd86920f0a380c7450e014aee30c8578a573140c29c52b78832166423252b580621102958c8ab0fc21f0c43392b0a56708cc13352b180f2001c229513f861e1a443a5913f04f14abe2c5815ca48f22ac923476390961d8a956c5810c814a7e94f83faa557106423652a98ae6110a953c581254b1a2c23652a38f8e01e2950c51121f54a7e19587a8a53b104c22a529b8f1e1ea294cc817107e0eea94bc51101b9474618691d105bd4a561be9293a4aa1fac8de529186560372447c88f11914a3e3f291bca51b03cc043528b877e0ff41fd52898f8e01f2943c41908854a1627788aa903b024417a822b10394a0e0bb8074a4eb013c3ee526781fa087a20fc6150445107620f841d0ef1499603a91ab237949661fd832b249b1e3c31b87a8a49713743cf51d581c6010417d91d4a48303f429c523f8a8e10bc2b1523d809e021291dc16723790e3e1a0871d06710e1e1c38771071d48d613e922ba3c61152914c79907791f6e03487da8c5307c431451af81da46ba40ec30d1039478600f9274a3ab02348ea47cf811a1f3a8efc0632469471603191c4a25b01ac896511980b644628dfc04d010946b6049923ca28b13d492c47b380ca1eca8a0c1e1237d168e2d185a4a20b04d488242dd81220b7289bc4f12359239e188922891cb024c91f48e389ee477a470c6cb2281236e30e914491a7019c93348d180ce4992467c1e1248123360f0922a918f13bc92548c5811a4932461c31523c12306248913680f3017c03c407580be01d203dc05f00f501de02f807680fb017c03e419f811e067a13bc06304ed029e04680a685bf024416f41a1811e068222bc06508ad115603284548147023405144a9812612a2229c06508a5116e032845a88b3019422c427b80c609ea13fc06304fd09e6031827884fb018c13e415d80c205720abc06102ad0566030815882b701840ad415580c20552253c093094d12ae04984aa814b023405242e181220b82256c093095922f646d88cc8ff723943fd48b591a622d241ec8d31079203e469880e8fc7234c3f148ab91c248ea435c8e11179215e470886a9097215c425483990ae20e2400c857100122a645588a8913322ac44c488f9156223a442c8ab11091ffe45587fe9177231c45d48b1918e22c2434c8c710d122be46388ae8f7b239c3de485590aa231245cc8551171228642a88a090f7215443d489f913e230a45bc89f116d210644f8840913b230444e483f918220fa403c8c1100d1ed647187b490b3238c42c480d91c620323b1c8d10ec5232646787628f7b23243b140158f7a00523dcc7b900291ed63da8014a447039c02f9222a5030f040f4831707c549fe19183ed05e149560319254a37b041c03091bca42b140c90a515b8132456a8aac09922a9455e04c9156a213017488450ef80d643ba87cc0fb21f1443607e910c896f026c25b40b7812a02da1b8c77d06e1437603490dc852301a414844b9813612e225ec09b09790a660348298852b01a414a429380d20a4a14bc069052d0bc604c82f085d3026417442eb81320baa176c09905d9439e04c90e685df026417745798ef615e2233c06b08cd022e033808a816b025405a40b3812a02ca2bfc77b0afd15ee3bd857a8aef1dec2bb457d8ef615f21b7c77d06dd0dce3be8372a1b7025c86d41ad812e06b20d5c097035506c604b81b088d301ac234446b80d611aa232c06b08c944ae3be912aa24f1084893527d81f6475a93dc051222d436603490d8a4f3012c0798084903b207416f5223a44601d28f8c0e923e149de18880ed08060ce240ac379102949d6018826aa44f008401784668c5318a40ae87ed10a60fa2314c629244e0fa2939c6670a7d49c632e821ea4df1974110446d80d611b28d1c2a7234548ce8e5884ea45f03f429d4853913e214a8d1c0e92465205618d806303d248bc40a91a2a3eb0df440c4815902a234c427487190aa21c23ebc08d01c60bec02080a2840303b404991f50c9608043eb526d805e006c221408780ce021a935c22f04cd43a604c90e8a4d3014487952678096499637d80868fbb03e404240c98fba03228fac4ed23e9497e28180dc8fd3141406e47cf8f9e029a3edc05f0192017c3eb87db11c2234c3e187e900ea497c0aa52638e9a148a930c65d0b4d497e14d83750521497604891f8a4b746cc3e1525980be024c3df924890bf1fc442f525781fa037290ac0692429486690c8204a47f105c91f51c5a38a032292ac3152345494e42f886d91c621b225dc09b0975471e02f80c90fae23843e18079000a48d289dc0c9238e055a430c0c90fae1f6c47088d30f86218403b800708a5217689d885c897f026c25f525187022062927c38123f1493601b80a6a47b03a427a923ca49313b402f84172491492e02f924988f61152921d2430191491e4398522a48b)) (q (ReplayFast.packedGroup 6 0x513e209847108a55136114944b863a09e2951d2a310ed51260288088a88f216c4375445a252119a513c6af24a5288e5198a270756288aa21c7910f5551068c88290a87f0ffc15f8340a87b17b40d0543b83e20c7c1f4410783ce041c0ae543980c207bc3ef543781ea07240594fed8aaa0cde2148778866b17f48814331862a09fa197c1ed02b90b7e049870b045a0b7c8ef82791186206c19a88550e5d0b7e19782df104a47b442a87d9066e1cba197c331065e3fb4397543587660ea45b45433843614c433654318e2a1c4c6ec542f83b24c54a16c10b036550ae9d380dca81f143421484b8962f175ca074a2d8422506a47dc8fb285628b408f8b16a857046c0918ab091f7299c578811d193123ae47588fb024623c248ad42b1216047c48a542b823a046c4b0542980d20a4c01480dc91230d2c0cd9164838317c444881c0a84f1cd4a12c78d0f51508e3c0879aa843152ca0fc7970ef150763cb9416a837185c33654198f220fc43d654178aa6180422385aaa82b07640eb8053016d504e0588304a8230dcc811c183081d404e8118379202546563c69194a0b325ec091891ca01b40341be90589f8f18547e3540f8a9618dca06c78f0b49500604d809500560064a00540b886a502646488850ac5501e44288c8a80b18742725403a60e1eba4b1c60b12c5500622184e6921b025404b890ca7f3184c2eb93689fdb227c3ef4fc78136025429784e492c7026c04b86330c09245e04c8fed122e06e40dd8ff0922f3fb404a80991f5a06dc7e3490d8c2e084c0ec48fd8136025c30693f891e7243448b88f3024623f248bc11d0236258a486c8ed121a047c48b53ff8ec215929fec5450b6a15929fdc839110d4fe62a68606a7ef00dc03a53f584860b3281ac69f0ef13fb604a8099012e3f0c81a81bd1fd94fce04a8304942f025404c83049427154c31d86089293284c38b8948928f025404c8305128e25343908a06928f1c4c38b89469413282438c8713142d2826503871114114fc612d8306a7df18dc33553ed8a7e13929f5c02700321df43bd8148a7d3026c04b85530c0d4f9e105840a938f025404b8617041a07624d1c9a3138e0e4c4bd53e58f8215927e4c1bb1f914f8e3c787aca7c30c8411b8292975f2ef45d78431173d4f7e2a585770b4a169c28790fa847b08f411f8778a7bb024418687dea4a708bc1638292895b13d420b845b24a612b29edc4f9082e1a5c22d53d9820e44ea9ebc4b9097e183c9c153d5812613dc45553d3826a0dca9e8c16f02b54f3e1e781aaa79b144423553cb805e4ea42a88142a7934f247c482ab20e54f2615f82a5057a3dfa6e2c6e70dc237129e3c6d50db61b3c6df535d8aa64d729e2d3af01ba025c1eb53c3898a130c7d953c18ce619dc68e5311a622114a9dfcfbb02de3e8a9dec06b0b514eee28887a8a77303f407a8fb8a4b713bc23d925b08b14ede2cc84250f521ac423353b58e1647429d9c6bb05314ec63858730a75f026419180dca75b040c0838fa4a277018489d53ab80ba00ca9d4c6790f2a1de29d3c0ad06094e96186822b05ea0b7a9d1c4fd0d1e11529d0c0db01a20a4c00e8086a73f1d341a0539d8b32143c23544478a12111a8e6c1e1239a056a9cdc3cf06460fea9ccc3cf22ad4e5e1f5835907a14e5630e80b103b94e4e37786e116c54e465b386e919754e3e10c840ea0230dec808538d8a8a16bc2b2538b82620dba9c4c13906dd4e1e309879ea70b184c2bb53838aa6180a0a5c10b035505160a5801b02894e06308879ea6ff15342bb44478842119a21ec43d003e111a9bec05709ab135420d843ea6f718342a68578a6f30d4c1eb537790fe158a9bac54d0af94dce1a98370a6e30d4c1b7536f8f2e16aa9b6c35126c94dae2a5857aa6d3152c2bc536786a20dc29b2c79707154d8e4408846a6c318449ae535f8f2e17642d2535d834e180a9adc85910e94d6612d92d8a6af17142b28563022e10b40ee84e903e6145432953558a9a18029a9c76f0c01284699b87589407280c50853518f524d3e3b2879e94071c4c501534d8a6a19b29a5c73d01b9084610880dca69304f41b85347826615e29a2c32b0e854d0e370879a87930f249a0c8430ff14cfe1a983d0a67b0d241e4533b827a0dca90fc623243e4ce644988a52427484c32753378a0a14d406e45f38a8e17ca99ac78f0f614cce031886523ca469c8f39331801609e2997c09309f222aa996c09501ea0372995c61d22b2037404a81d8a653183c303532780ae02d2992c3c107d14c8e25d84bf08364442967c0fd259d3f5607580e101d23f52984c45524b7496c03c45fb8a1e167498485fb04221902990c0fd0fd14c7e030858b11c644c40ae531d8622100c1f1531b8efa09a298cc03d01d20b042468078a62f0c4420187df10a60f8a98ac61703b94c4e01e847508aa4c4692d8076a13f427c852848b2135427e23a847f213d4c3e02580b4a61b141c3a1530b8aa61802984c5fb21b54c1e32093058f1e1eaa981c37b02a94c06088835303554bfe20181e324454bf62a9860b0c5e18020e3c10b038e06aa97dc26504ce0d541b7404381ca010c26580a6a5f3123c3cc86f6a5ef06ac0d781130c01474617a822b23a14aa602d92a8a5eb00ec03c46b78d621adc3bc52f38efa1e7a978c619231d4bbe30d879ea5db1e443d452eb8c6e) (q (ReplayFast.packedGroup 6 0x16bc6d4555398e63314aa8c39f18b1553e63a8c5b073e331aaa6c7111b05552e30783cf2a931e7c3b287acaa8f048c4f6954587322622aa1cdf10e2637caaa0ccb10e2632ca4fec2e301b927ee4fd871313f954fe19193cf00420372700ce010e3237e2a9ecc990e26326aa9dca6f14b20e7c52b43c986920f240e155398756282aa9bc39919bd54d672087191c7154b6a968f30aa6732f43898cc4aa6331cc3898c6eaa5f25644bc839f12a554b675f86491e7154ae2e185c5190d54a6a948cb90e2232eaa94c7190e26330aa6bc96b0e2625d2a17c617285d4ede2cd93b6a8b303aca2c54578622515a8fac2ab23e950fe188943ea73f03c49cf525b81d6496a9efc5d927bd46ee07691baa63f07bc98f5325862e4c92972c1ed25c944fe154913ea3470c3c8d154a581f646fa8a2c0eb2289521628a9484a50700e494140a78082029aa4bc063294952062409480a92b5254a4b543d83d650f2a1ac3b7286950863bd94209b8b1b3c6e2530383da4c0a16ec31705b944de077913691cf03b447348e589ea2392471c06511c5534627694d6a8f30624a6853b38c3a51e29aec61528014a3619493b291a718449ae40f381e6234a462c0e11189012e025928ca1cf0c84873552780ba1102a92c05504d5548e37d8466aa431a5c3d9551f834e180c3bb83d6aa3b144ca8dc32501b94ade28792b6aa331dc41e855178426506aa8ac7712291544e08f93fcaa231e0c3cd550f87e2510aa86c3db2885542e016801b04d121864308001001a4c42a84c22f0529541e1be94f6aa0b1e541c695038eea1b12a80c0e90f6553fe1be816d0556040c01c94ff02aa030c05c827d235201d2a7fc03905561fb489791a70f9209f405d9282a9fb1ddc1c654fb86a60f4a22bc41308ad53e617a9276a8ef143419287428f6751dc3d954f784520a7c13b4331845a0cc2a18c78f0aa618ec2d050378c764e0a7e4c0590291377e7e48ddf0e361c646eb4ddf9f9238dc38f8dde9f931c44a18497b92f6283c48e89dd024610d47464fc59f8a3f2481b54f58c2615e27a5c1791e9553ae37194ea8daf1b8c36b86ed1c69521623d94aa8db31b6436a86ef174d1b665d686d91b8d2386a4288e0a9e753cc63183b1150553ce1d583b714b52306a428f9f11823e82a48cc7f1b36048c5865485a9225212a78c3b5176153be3cb838ca9db53ac6e086ef174953ae37886ed179d2e7621a843317391b3636686e30dc2371aa74cdc1278e36eaa73c0c7018a09dca72c7eb02b5538e114831b04ed4c3e079930ea9c308c413354df8a9a180aa6ec779083a536e33d8032a9b3106487754d7882a130c25354d58d4e4b6a8aac23722a9534e18d83792389534607c808aa5db05ec073807495d701242428687086d2b8e97683fa95b72b6c5718ae704962baa571c24704922bc256dcad915c6093456d54cf807203a403a54cd845e0a62a65c05701653d5e7ab816d1fd553262da85bb0b8237d24f8c051010927964f889e50b72277a4f8c5c50b6627c2a25c6972895531e30e81dca98b1da43b285aaa987151c2b154c190fe229432954878452521aa5fc81304f152f60da93cea97717f40d646618cc21e7aa5cc1e101da44eaa5bc375273552d62c088cea96725942278970921324b44848123123d3f160de81b71f8952c60f98652a95f07bc2c58156a95b1334878937b087d52aea558487091a431aa55d0b5092642e2a54c1ed0d8d107e066861d083d529e2468f10a94b024411687b4a91b009400b86132919528e34982a9061e03b4999845b001a004ca2a4f6b8bd2179c7b4c6190a9615f27b3cf671ed611bc7b454a180d601a43c986c4a90311e4a40549f8042005c0a485dd02811eee1c088cc814f0bec05345258f7614923e0c7c10f3552763bb87710b55526e07482a7061e22ac89d87c3000601d2a4cc47d09123e32a4bd497216e125485c549789161234864549588ea120423f90c2a9273c842438f10a92311fc23d84812195523e11691dea3d30c548f453df8f2e4f7aa46c615087d20a64068828a9173e642388f92a913004422d5487853a5152a33c77b08853e6e7cd84c71e9151460d39450a0971e44a335049a09211ec8255485a90a124424990c8a90b431424a90c6a907218c8f2912f23ce00240ab548188e63e3a7c4c7730eda169a7bfcf891efd49463be90ea8d8f0c6c92846c38d8e1db4361547f9f4e51f60f08fa2a0670784819547b806e4672a3cc0b109d14f660f393d89fcb1e3c7f2547780260014984547583e6062a7fbc54523093d4e30792f29ea301ac7a8847b090e3fda7a8c06b00ce3d4c2378f509e9b019c7a654738c324bcaa38c025002e110aa37c193032204c4887531388264c4aa36d22d06793f96035854b0b4d3d660b88f589e9b3f947a6817502d23d2a7a6cfe500ce3d640b28f4c9fcb05ec0bb816d1fc951ae13f87eb02b9518606c80cd28c151a62b8879ea05701ac034902b06fa42127c4c29d1f1124561f6840c91d72454475546780d20fd41c8c35907215196306879ea8c701a48c65461a2ea14e2a2fc06928be0af415b9056a8bf01a40338f7705623dc2447c787111e4612a2ec06907e20e1aa2dc01d052151663e4886308f6114c0038076a63b078c98e545787fe0a941a05455861e477a8fac16d23e91ece3d98278a8a70bc4a28c35907a5) (ReplayFast.packedGroup 6 0xeacae055f7813a0c12afad5d91c71577eaef8d80abe71c543898ddaabe303dc05a55d58e26575269dd5371a7557be1c98cf8abdb0e8c5aa5569875655a2ae9c3a7176d571e1d78b88aa3f0ed45ac50ed8a0243b26f0d5ed2a3e574cae387130e3e3784af5839919ed57b6ae995c72bda57ac68e83991c7157b6ae995c72a3e1c546ed95eb073233d2af5c3eb081157a628084b8abcf0fd43c887acabcb323438a8cb8abc70eac6aa55dd8756354aae9d5c72a3e5774ae955e18b6617246d355dd8e265774aefc71f1aa9577638983ab2bb31c7c6f055d3ab8e547cae995d8abb738ac2d78e10abb33604aebc3ab1c71574eae995d58e2a354aae9c3ab0e2a376aae8ccb90dce320aae3d51f2b8d573e3898c72ab8f571cae6ccb92b971c7c64755c98842142425c55c78e2a1c4c646551f8c1e0f1ca8f84d6ab870e4c68155c1874e2f1aaa4c3931a2554665b4839b18b950aea8c87ac89af0f1ca1584d6aa7f1c4c71544d7860a54fc26b879f097e1dac01781ad07ad50ae30784b1078e026caa483f707da10a4a1555b38f1e1de2ad5c0cf01a2570aad3c6f30db62f22accc5010cd156461cf8dc0ab1f0e641d78b7cab0b1b843738c84aafb12fc28084e8aaf3386cac15575ab56362a2a0c64f0a821e6aaadd55b1b15557e70d8e38aaa31b843718dcaaa730e6468f552f873e33aaa6bc6d10ce6563a69dd55118e5212ea979591138a0e644bf4429a9ae5584abc87132a710f1e69d83c70852212aa9ec213285d4d46017801f028d212e425861d26a1495ea9e92571c02380aaa6c7131b09225e00f826888530f1c69d8897085122ee1d583b1150d1ec61d5839919a510a6aa688bb0f6256cc2144e1b8756557a69ac39919ad22eeab687b1885254d4aa695a72afa151c21495352a9a02c470d87b1117655d42e28d352b0a5664370959b9b020e7c68e55998f361e141d58cdeab0b36241cf8d26aafb54d4214954d2b81556e1d48ad4aa1b155401948979a760f1c17188969c031c4c6fe48979c02225ca9f8025097d4d5e3898e1ea4af0eacaa55245873e31c28b6cc67073e3132711d57d18dd38761cf8c509c370b8c058861d0136143425f802508364ecc70d83cf2ab5386e92b81d89c03026c28684bf004a106c92293b29a6f08240a3475f8ebe1e6a3d8c3f50f6134d630e88d711be21fc454935696630edc5334b2f876e29aa44bc0b10c3a026c3ac953f099a566a214d4d7112e10a4a9448bba1c6226e3b287a888531874acc84290eb1225ea6b861d0a1a12fc20d93b32a5210a6ac29548878f34ec21482d9093a0f1c44b88bb165e1c4c3888dfb1662226c69b4b2f8e261c4470e48bb9a7610a41e3889711762cbc44b8d348f631e443d84d3585b2127469a819b267a212444c85f31c0122ee69d8429112e386c711489b833617cc8b6933c912f212c3d7832305e200c447084be9097143419295c2878f10a469d83c68e1f1e3436443c785b21274a9e9529284e571c3898c5f197a32ac5788cb70336151c33b87810be6225444b889b117a22ec425834b0e1e0f1c62a87252a19571e6308cb9198a32b45798cbf0336151c33987810be6225444d88bd10960d141a583c718b20f6cae2c7910715570e1788031097d57061d58d74ab7f17142e48db4ab7b1b54a1155bb8b8a17246db55b98dda1e6aadbc3931a5556d607e853eaa9b0fb4aad442988525532ad9c3ab2ac95536a9495b32ab60fd41f6954cab67556c1f683f52b0254a270dc7191c3510a6a9f8428ab5f16e42e78d96ab5300cc1b0959f8aae1de2470c52b0eb1230647088c0a2d7151c8b585f2ab3b0e8c629516ba2d6158aaccd34f25b9565e2ab936e93fb0174221442985ca34ec25f801f2b5200bc0a4841b0852109c012959d0136566417f82692b3e56bc11089fd2b2e133c3ae82cb2b63177c0c85597897e106c01284e90a66565a4fec9fd0a6613a43ce878f0ef20f2c3d655af85fe12fc00f82e504d20094171809b2b5e03729bbc43326ed56be29980ff05961d72acccd3b097e0094171809b2b320c22acbc79f275e565aad6c0f1248d56ae1d383ab17ad56a669d84bf005e06b2ad3c3ab1ac156961d18b96ab471c4c6af48a3a2d2228aad0c4331e2d567e2979322ab3b0b9493f8408ab3749142745599815a0372acbc76b07a554fe29590ed8a1a1d6269dd0ed2a7d34d669d87191a6956563898d38ab2717142b45591875648c61c989a0a1db43b4058923105e20c8c19287aea1db183c0d390ed0c05563e2278698ab1b19dc3de558b88664542ac4d52b193d561629993aeaa7f54fcac255878a2a1d62a60c5af024607eca60938cab0b183c30187690f3d55b6389956caa9b1c4cac183ab2a99560e6c283931a415606ac09537875654daac0cd8b072634a2abfc3ab1ad135b61d58d6caafb0e7c62a557b875638eaabcc3ab143155de59c81231c0955d671683ab1af555ce1d58d78aae30e6468a51cd80c24732ab7c5c30b8a2c4aab6c7111c7555ae2e185c51b8155a61d78b96aacf170c2e28dcaaacb1c4caa64b358746295a597cb2f0e322cd2ab1c39907620ebc51c556193721c4c4df554b9abe1c4c6b0553faa9612c4307934f2a7d557e1cc8cdaaa7f556404d953f0f59557611b832105e1556e3d787ad0f1a51daaacc0cf05e200b40d5555782160522aaac5c30b8a)))) (q (q (ReplayFast.packedGroup 6 0x298e9cb9161034e065c1f68a63189e0e949f38a6094c717141f6921f14c63142b6bc7210e26310ab61c1a32d2b45840d396cc9a6f1c4c7164be98756325a0d1d6d71876307c390871303462fa46218d372a6d301e39084d7180d34de1fa87912bce30a63d5873b0c81068e875876b034509063908c288347069c30896c32d2a068c8a683d72caa455400e823f1a6e0902b6bc77d2dad5b6e44488d491931e2c1a388c8aa931cf4aa480dc834700b40d14ac39a1e0e5c56156d980b249aa61dcc3b0e221c5c3898c3cadaf43ac60f56c38c7a12c430256b9ad8617c2450d6b92d1d00564508014adab107422050bba5d211b2262c42f217e42ec2628fdaada70ca4a2056d18ba23682b5fc5472d7d5b3e22790c8ad9b0fb4a01d33f28060bac118912aa807036c1929402ad974e2c54956c9a7162a1ab63c3b516dd5b162aa95b2ad875aec44a56c186a64e2ab5dc8812d755afe1a996bbad761592b5ec11723055aee08b836ead73225444094c2a2c30fb48b056b78a1612e2b5ac42f22a15ace46e88b10d35563643e87812b195ac639287a8ad570e4c6b84cd787320eacb558cd6ad5f082c2074a6387da298ab56c78f2ce9298e1d293e714c55aae1f693e6ad535aa4391871517f15aa667b871717e15a3e2a385f0a72f4e5c8aa968e91a718ec46956a7ad4e5a42af6c5c50b92173454e4c47988e0e7caf64c4796a60ed462356a78b8e172c6dc56a59a32170c67956a39a060e545df4b71875e0e645b856a187322ddab04d6a11ab954aea958c87196a170c64e552bad4654acb0456a398fa172464b56a18b9e3502b4fccfd0b9233a2b4ed4f3190e2a9c1d48d4eacf359e41c9839517355a6e1d583af07322daab49c3ab075e28eab48cacb154e170c55b55af874e291aa9dd67b2a7555562e78a98a7db0eac1d78b8a9b47025404d80cb01aa4fb2173cda32aaa56bcb4842418046090417380dca993368caaa9683156e53246f64da3ad36368cb49569b9bca37d42de8d989b4716cc2e48da2ad331194361569780ce0642b4ac09700525952b49cdb90b62382ab48cded0b6e3682b47c3eb070d5a36033806905a95a2e2dc8c7aad130e94532568794de31741ce8c76acbb0edc63455198aee59742be5393aa3231da9c8d39327215a1604b809907a95a0e2e985b90b9e2a6ab40c54b2b65068e0d1965495732ae42e085d51b452ae654e85bd157159fe068864086c30d7c1b08032acfb025c04a81daa2c30f541e980990ee24582b3dd67d2cf55456a8a9674acfb0ff4b278393075229fab3dd64f19c60e5c54b567996fe0e9c671557daafa139a8b0c3ed22c20f54b3bc3250f5559d61f687acace726841cb8906ace30e641d88a7cacdf106c25c566d8a32173c326566bacca1c5c3888c449bbb128c6ee5549841e103266cd54907320eac66c565b86b2596a1c8c3eb272e1e5c1c8566986b20fd41e9566786b20fd43c8965aaccb390438e8c42897b106c25e4e378a1a1ea2620cc410dc21bb46de4c419c6e1b9c6e44c3b98821c7438c8c3aacc7347438c8d26988338dc3908c40acc30ec4549565f8ef64bbab2ec1330bcd596e1c883d0acb31e54afdc67b0ef15526afd8d7c9aef55246bb4b31966231ba534c3b714d159163b9876f2c89595e1da8b5cacab0f5c1e9963986460baab0ac39f18910f1eb0a9639078d594e1d88a7aac734bc4b1c565187320ebc5bc564f87560e641d88a70aabf0eacaaf5645851a1b22b1dc48f091211f485a4e098b7a3822b0ac3c72c231deca32560587262feaaafc3b1151d554e1d28c469bc318342a6805d00b215f21ecc35907b10f1eaf38de12c0a58ec1e395532abe58546f096052bce34eaaafd5e72abd37866f083ed2c8a1ebc1e39610ac9b151470356118a1a12eab02d5e71bc258ec1e396452c22581259fc24d04962cfab08c7130e2e5842b22c3ed0f5e50ac286873d2c8a12fab25c3a514cd2cbe5978c72ac93170c2198562ac871404b2156478e2630fa5f9c39917e558765b183a318a9135e389961c878f135c1e39412ac8b00c417556438a5e12eab20c72117d158fe2e28d14ac7b03d4059563b9bc258e687684baac6f0eac5c956358eca1d9c35f56178c2a585ab19c3ab17dd58c645b8864ac5f521c7d54bef87322fbab16c8dd2c5722c434c5627873233f2b0fd61f0e2e1c846fc561f984e30a63898c28ac13173c63c56018f2a0e322ffc5ff0ef134de05581d91a6e076a6f0d6011bc2586cb0f96091c7258563908c42ac13589cb0a87212c115856b13860f07561c84b0a8c06ac531e5c2d25627ac4e0e6468e56278c1e0eacb0a8d80ac4b10cc2b45621832e06fab0fcde12c3e5882b11c52f0cd958863898717187d587e6f0961b2c3e1c4c38b839917ed587e3898de12c02586c30796150756587638b8c02ac375814b0ccbe90e4232e2b0bc52f0cd10e468aa8390ac2b4e5c1f5879f22aa1d941c856058e265812b09c6cb0ead58465fb83931805583e1cf8c6eac1b2f6c1cf8bdcac170eac582560987322fe219bc427066d581e2d985c51c11581638b8be6ac03378460f4dd78a1a037260fd6011bae1c8438f8c1e9baf30ec3918dd6ac071dbc30156018e2a1c4c38b8c1cabff015405a55fd87563222ae1c7b1193a45b6ae18d648f631ec48b655fb87263462afcc6cf28452e461d78b90ab83) (q (ReplayFast.packedGroup 6 0x10148234b8faa762e3a556caad0baa365ab7bc5cd0b922a6a35cc6b90ef1159e2a38566ab5f1e543624ce599ca56bab79c20f081d5a1e02d8146ab83033406c8538a86b0d64a774a59a86a2964ae09686aba7574c64955c7ab8e3192b29c22f29dd4ea61a893a8ab3f594c2d985c91a854e0e3179382a1172d5c2e78b60a0c71e4cacf505f812e02641eb4fd181365bca7e5cfcb21163f5c17c90629f973f2c17a82fb1fa13f2e7e582f720bd507e2a9941ead33593cb4c56f584620bba7abc3a1075a3172703cf5702ee05947b04dd19c0e374470b56f3883600cab78c157001222aab77c10302ad5bb628885aaadd70c8c17856e9884e12dab4fc77706dd3396b4f85cf19c95b9e17a8bfcadcb53bc9b296e3864e0a4a52cd5c114b20ee45aa56e18a1e119ab6fc5ad0b520b9a851c351283d42767c2909d08ea428ab26c4731f2d35de2ab811499d335dcb268dee99cb339467485c519e55b765d68bbf0b862f1ab6dc795186e1de2b68c4192d715a0e0c585e495735a0c55c56cd97860e9c6b856cb875e2e32096c12d0065303660785c518195ae61aa8357006530de1ad96b89833306461b85c318555b26b6d9184ad730d7401956a78a0a14e26ccc32905252a7654e8a990ba6366254ec5cd0b8a2a72b52d09721660f0482142df863a0b7aa4dc0632935595e1d59656ad2314643295679ad4e5a44b688df497232e44b3c569b8f2e155c1ae8778aaeb54ac1d59574ad2b58a42d4855508cd50160589404ad2704c41b95609aa5655d41d583932b5f5a9468155759a8a353c6b285c31af93516b0485c90b8a3512822c3ff08024112430c06510c150d6aba9693286a56bab49cb9b075a2a5ab43d435076a28da53fd68707670ecc1cd839d148d0ece53f83b316fd5a1e6718b9b07422a5a9e4c3b7073e0ed451c42ada7920b0c15f82ad1eed0436086810f0ef1076e10480dc83b307640c281daacf7187427355c187625a4a5c8d5c1172235f2b3cccb516c20ed4636564b8a32592aa17c21101ba02a4a175393988e4e4ab25c42f0b8642fa9c9d6792725311eb4d8c46ac67156425c5627ac9658cab06d6272c1a172c2da8da8895f12bc88f567789ca12be99184af2249596eb2d85c90b9a292ab2dcc0d0baa293aaf0c5c90baa2ab28b0c02722c137aeaf08d9d0b7a37aab29cd410b7a356ab25d64b157a16c4551564f8f261b02b25c5cb0b6a369ab19cdeb156616fc6ce56279bda2adc2df8da0ac1b2a9c2d88ac0ac0b0e5c5235553876e31caa9dd64f2a760edcaa9557598ee50d45375573aaea3312125c24d04962d42ab8c7070d7d552620c8468a9b714b429a93c4a807309c6634e3f8da238fa9cbc6e70dd21b845d54dd1894637429a1c39917bd4ce61d58c58a43f509c8ca86fb243e0fdc99b521f8e6a1d6a8bfc7950d814596561836c9b2b10d46ca51618032051cb3e4e238c664d8270ecc45049a331a70dc7370eb1379e6f389789b2b10cc6ca4df987ee1cf43d54de7a46227126bcc721129d35de2a385491bd90f461fb967707a13576298852901b934deab88cb08347597c0d14cd7846245fa64ccc992ca6315264cc3992c95325e1cc8caa98fb16e46f34c519c36388a61ac3a514b530ce1cc83b114ed30c61db8958984f1b8c6434c038ea247ba600c7930ef22fd633c94da97e759640194bef993e16f463e4be9887215f25f2c03104cd202e43d880a97c745f464d4bdba2920fb40cb921e971f59ecb434ac384ae097c0194a63971e0e7c5ba4391adae0e4244acd771ab1068e0d1889515862f6c6588a6307324e5c68a4bddaae632c25edd69506a635e49c583b715892b0e44a81a314c645840cb81a717b65b34561939714c52b0e2e28bdd0f1e59d431085c507da38745614bdd87da2f74687921f1a0d2f761f68ac3243e0e646504ac39956335c5614bdb834637e438b8c2694c722540d18a632cce300c1cf8bf694c722540d187171b020e7cb338d1c927f0eac64c489583460e4661f87171c71090608b938c8347068c3c788d30482225449f8a6322c259d40cb862117b60e443908c3517ca30c45fa86750a8e1e141a3916494c709040d1878f0e422f745318bf497bb22541208721073e300249fc8950346090449f8bdb192e0e44b134bdb87da234ca01493f848222546ae8be9048222540d1878f06a624fc628965b19f924fe1a983f518a233f244acd370483068c469878f048230ccb6b85c50e424ce45ee91612cea0e449828097032e188431f88951c3a2fca44ac5c517c624fc5ed968f2a921e1444a8beb11b24d0a5eec78f17ba0eac3c7965b17dd2f765ee839f2cb62f6a99cc3ed07ea58ccb064e1da6725a3a69ac78512a531ae63583ab1c3931ae69a8c6aabdf3024b028becab6f56dc66353358e6a1d5a6bbd5ef192532be6bb8cae9867234cb6688d32dae5b243908713186653ec0cb933f0b8a0d4c2a3912b04620bac19296b926695b261fa87212d921c4cb6556c98e265b22b65c39f17f15b261a98cdf074a5b2ab5cc6212d715b0e31f87a8ad13097c1b853e781e21d3418991ee98a30e7c1d296c894c70fd4b2d41a383464e5c53196d718a20e643898d1698a3068c9cb8a632d865b5c1f68c5327ce5a22531c1a3272e45840d382412dae5b345318c510e260e646854c518b8a45840d3819707da487c39087131865) (ReplayFast.packedGroup 6 0xdf48d15099816259ea053c0e3014d414e3059382a0a318349bf502980624f2a314c0610c51342e03091c29337078c98b4997861e46ba446c0612905222e1bc94e28b1f0c443ef882f287d128634b93db23c609f224fc6972456512a24cc487007a01da24bc8170f92102e03a800504f10d3e0b3945908f644bc467801100064c421a6c08f27b107d602791808383096c16b4015838234a400a8497076e245466f4015802a340404fc613231d005666581c1093213246888d29092e190c4cd89970b9a151c2058d0b25ae18dc1ed866d2836185457e8cf7023a45c40fa819b19de1594217887d110e45ac8b488431002127c25085f1078a070c316834f069a027c00a44c98c165c0a205cd29092e4e1c66584c90a8a125c69485cd08161594a89811d18b22bf42b1c77d25a5102e31085eb1996070443e91690be2065c0cd8afd0816070431c899d13320fcca17932b2d5113262a28d29092e173424c81c10cda506c30a8afd19ee04740cd856510fa221c8b488010be613240e144bb80b64b8224cc49919ee14bcb314499933a2664a158535269650ac24b84bb133a266429a8d290932196c44587ae893333bc0e084970976493468585bf1a52158c3c1851520a61ebc8ca86210c66348c2358d11089e152482890290b1e059c44688690931414e29a8497097626744cc888bae0a4e1a2dac25b06d912ee28a84970c72141c2968501249a1ea4a128cef1a4e342c3b7877f1a52348c2df86ed089e16d446b88dd11aa21fc4348889097612643008d110a9205b42c844c58f1a1d043d544bb8c16184c688923f1a01125e2628cdf14fa34a425d85152a6e0ed44458c5916f642642d6865b0bba176c6808cef1a161e0c82985b51a4e237439a852f10d2348c67b86db085e125a84cca7d1a5212ec0e0909927de18548a8ccf722331c7c68e509999de342c2de90531a4e1cd43a98d23279a1b6cb67488b9116349c9268d0b19be29f4a9b83b518b22dec67790538f061bb42de879b11ae21fc38e8bf904b60dcc08b813922ee3402445d24d1a1612ec28a8a7d0a5e33bc67b888b0f5250943b78d291a4616f4a9b86db2316316446e8869092e10bc680813929e9222e32b8d292a6e4bcc62c45638dce347225dca7d038226744cc9053249a342c8a884bb0cda19c431086330bba34446808d2919de15243c193392cee222c46b91852b72348c693840f19be0ed43cd8b7b0d96487c84c83fa897712ec262c1c1081d12ee53e84bb18b254dc69444bba0a64934685860b1a2215243098d0122a233bc99c88d70976195469487830b6912ee8a886131a02414c9268d0b0c1634442a48cef0ac621f48b493391116185467b861715fa1e740e0866f0c4218e48c285f1032612ec691819b261e1e3466584c5031e44ac88c843f80b610fa8a8d053249a07042d686710c2656fc69450539a52454496b8d0b03824ff4338866f0c16184c3108d111a0256fc2a4967719dd06de0db84c320a55c3604080dcacef4b5c68587832672222c46b91852b72348c8ca8d26a7fb454496b8d0b0f0616b42ee8d0119de151499c88d72b72349c39a918b1a454ce60e0887f0ac619b43198d11298610cc68e45638c2a158c2178cf6a2a307043d3866d0cde184c30a8cef0b5a176c6808cf71a52342c217878322a2221446f85b58f36462c3768d23284e349a0e0c1c11a510f5607e920283834ff40e087ad0f520cac1ea83fb19be16d44ce8999270e29f410b80dd0a0e19a40c2937126714e1e1db8cde87ab4ff40e093870f5907064ce89990c72070466f821b2e0d0706b868d271a5218dc68586331a22152432f86390b6a07cc4ce8999076e0eac53e8c59041a085c57e80dd0382065c0cd8ccb07ee53ea0e0cd110c42070404e871b2cee33da1e8c7ab064a0f441ea811103595c369fe899d13325c3c3d5934b04365c32b87d70f0cbe5c4e3d38758ae1f4ff44ce89990f521eb496e832b2e160374b86d70d19bd5c2e10d9704ae13337c1db8a7ca9eb1774a7a53fd8eca16d43cf534b8e764d2a2dac6130c2e19646808afd2e1208642da8a7d023a5c2c96b87ad0f5e342c3bf878d0e7634a42d993fd1a46349c36a87c0ae174e1cb84c61519ee196433297092e1e5c2c96e942aae23096c895570b8f465c2ab84c6650cb2185467b8cdf2e1226744cc87af1a520edc53e821701ba1ceca15570f8cca196430a8cf70b6a337cb84899d13320374b86c21714fa0edc6945709ae120cacb85c75928555c263d7873d28571c6c69345b58c2e2bf43098d010c16344432c81f3133a266410d82192e0a037453e92d70f5e0c94685942b0b6a45c4665538784262bf410c8a7d043607cc4ce899907da5c1466586392e121dbc3b2878f1a164e1c6945621896218029c3c5c1270e340408e917127fa3444443860b0c062004b10570984262bf41f68ccb1332267410d97050c72086453e81f325ba1ea4693850d0a0e5c2497b86690c0a16b46889171231e34028b8c547023a15948b89188ae13185438d8cf6ae0f1024b82c3f301b95c0e319866cae0307ec32755bf9a0216cc6854df3ab7e36742e78df2947f28fc1d883b916b528fe52f83af147d5bfe04a809b09cd5bf604b809b0c0d5936a4a8f912c9a3e82b7dc5a72df35b842d2553bac521ddc9b250998e721d6a823c76f0ee20452822d0452132))) (q (ReplayFast.packedGroup 6 0x182c3198602a02718c4acc8600a01f403c66883ab1895403e1cf839918c93fae30690369fbf04e41b94d8781d251b403c4cc18c46193a618c3b117bd2f6e4ff8c3729dd2cae2768522964f01741354aeb850e037250cd6b9006604a41b749ff8cf2118436249c58f2227124f2c3512ca65b924e2c35107e20e2a4e1c77d275126fe46e95f8937b2c9c3898b2a9373085420749b780ae0c224dad0d9059d26c602e8fd0935b0c3ca8049a5abe657d24c6cd251b0e0e4c660497fa642140c2d0497d81e2498a4b8c05f248525a635790fa92bf130c575495986fa4b8a492d0d90d7a1ea247fc4ef0b0e513a3f4c0fb00ce1fa2386c0990642037234ec4f5082e114a34ac1ef255d194607d865b2d4d164e1c689a08b23090450c87131415090612086510b2223dc1bf89fb07560e641d786950b26270c38889be8b2716443bd92ef13f60dfc47b82410ca216441cc83af0d2a0eac034897f071a1ddc38689ad070e0f6c82589a5124a16e40af80cd00ce008411181ab031615c4b4685930c42188c30189b68b2724943c186cb0df61e6c4dc89bd11ae237446a844f0ce6211445888890b261a74907929325791a563c1806900ce517434a8921130623fc8c9899f05aa1bec4ca840f12af07cc90848ff804218843119675131a06ac41cc60d29bd19464f9855f073251744c54591848223dc1bf89fb00d2019c010801705ce177c0c98191022e0524105884b071a0d142af8591138a26c43c183af271a26d4492459180d2019c1d583a713da24f49c6888710724fd41b4455f91fe27ca120c96513f625742af89610482254c3c588f706fe01a4033897910960e8c48f85910ca20b5234ac0670d2919462db86cb0f36237c454877b00ce1944a34818a8ca316dc01081f30416193cb4886210c46257cb3a89690c3206ac2a6897c8b2327ec4b2895d0b6e23dc1bf8067032607ccb4686cb0f36237c454864f0c42188cb3a89690a9a407a2afc55f048223dc0338021002e212c2ef923e848325944fd88f712f21e0c2dc945d2096255c1bf8069071a1dac1a28777070e0f6c4ae865111ae237c422887f11520f140cb824112ba27ec4ac85910a324b344af459193ca25f42c846518f36462c365921f12e1164603397010ca2242c0f9859092fb18843118fea8e1b019c0c9870d221d09064b288f713f6019c2ef89610482064247bc8f711e227fc4a9945d12fa25e24ffc8f711e20e944bc48f791ee40c4b3948f7a8ba27fc47b83ab120d27fe1d883a913892796306864d0c4625a24f1c0e900f126d60348067110e221441c88df06d21e6c12186cb05a523fe1d589b48ba727ec2e985b90b5a279438688fe86ff278c4bc837f138a1e4491849e386fe278c1d5839f0f22254a4f1c95907321e444bf497d876230c2489c4fd0452127a386c61b268d1a5610585918266062a1bfc5910f4a27ec4ff837f0f1a1e443c78bdb0d2a237c454900f242516464ff89fb06fe1e3c5ed900f0eca244c2c893810b221e343c8869511be22a43b780670042005c0d586030c1a193c0a481f307320ec40c588f48b231e343c8869511ae278c1ed85910732224c422877f131625f42a490d706924af4465870d1331278e3c6879113c52f6e3c889fb0b72404a4f1c69511be22a490949138f221e34807837f13fe1e3c3b2877113f60084a8a8913035a3f7c3cf861b13ca278c5ed89de9fbf171434a88df1152193c0f98914922754543c8878d201e0dfc4fd89ff0f1e1dbc9a793610c1a183c2fb89e50d2a235c46f887f11521934aa29013002e033405a938d229e048c48984cb09863f7a807c37f13f627fc3c7878d0f2242148b385b90c461a5446b887f0732263480789890eca51928b3c791202542163c8903187320ec447a46958d2a4c8a815d1670789407e0338021002e06440c9820b038e05243068602a0270e644c5500f80ce4e3408b81230316082c4874695a3160e644c14591873226321bfc9fb0f1e1d944b2837f0c4625a42c8854528ca25822c8c78f12ca27ec3c889530f1a25c44ff85b90efe257436d918b089e237446a88b1111216441be869d0ce625aa1bfc79112a627fc4fd878f00d601a41bf8695210a4e7c80746958f1e1e34a59895c86ff1e444a9878d12e225942dc877f20561a5c349879b11aa0dfc1be90310f460de480f437f8f1a25c434a879112a61dfc809858906fe1ef2809c7a50f421e344b886970f22254c0349012a0571e444a9806b20561e941be837920313fae301896893ff25e49c1878f26561e444d08feb13e627fc4f6877f13f64dfc9c3539f8f4a41de1bd90769fd727cc4ff89ed0042005c48381470bc6054408f8feaa6ff15149bf938d10fa22241be8590a70f4e0c995878f13e627fc03580690bbe420a9bfc06726fd4e0e3c789f30f1a285422789d4a6ff045c091891b0416062a99cc47521814cae3c7876513f61e343c889f313aa28544d0844f265640ac311946513ed4cae3b280d928ca1902908c5cf2422462a992c021002e48fa991c39913294c5e0a48190a623082c0c952e1824615a291fc1930322082c0a44f8980d61dd47c4818506dd48ae3ba876d0719487e03580692a09470e0c581390bbd46be9f2879aa34702d418449ff8b0227944f685af13fd463eb219322a30b460c134517789de51628b5c313273d07a60f49324a2d3) (q (ReplayFast.packedGroup 6 0x3b7c7898f111e3a1c2c34b8e3cacf727bc3be820d2cc659deb298ca8acc74d2c92656538ef637b40918b22abeb544c2d687650ef61df43b482e715be251c2d285a70a1e03749a587ab07e60fe4b0455b98a0a1d62ab7c63f25b926f63be877b2a56048cab789bc9c031dec7004df587323682596cb2d024637d24bfcadf0eca1da44bf80dc993f14d464f551381024fa62d68117032137de3be877b2a5630641268b259bfa55ac7154b158b922c924facdb12ad6366a4ebc9d713ea1e6458a4bbd8f3a1dec00c802b012a032c06a93e9088655f429c45a18a221682592c5cf1be12c565de85ad15be1b2c3bd89ef1bee11f424784950912594c59296790a6a14bc21e8f111cae021493c801f25be544c73a8117262a2c52592c5ad164a56e4afa56538ef63c5472e8f212c9f014494355f593de1df43bd85ad15be1d943b587690b4a1d5c093838b08125822adfc77b250d56e63bd80811cae3974299843c964b1d7408b87650ef61da4297843d1e22395cacc930f1cea2c5432f85a4962b14bc3ce866b1d7218bc0de9103162a2c947895599841a063a6fbc9ef022e1dec3be8da1190e048c08f8b13154e37dc3ce820903ba551607b875c9bef16b456f934b0ead2ef65de8df72133370482cc7191b9937de5de8dff1bee16b408b879d0efa170c82c8cbd1c7638ac0918b33041a19ac33893150c6a03dc29d84d109b6426438e8c3ea0b337fc08b879d0efa1b8c6638e2f02462ce4106866b0ce24c5431a80f70a76134426d90990e4231126ffc77b1bfd2ef63bd8bbd20b21b9c3768dfa977b37dc0af85ad022e1e743bd877d0b921714aa28db1292236fc5de820d0c6a19c498a80f70a76134426d9099265555163ce877d2b0a1b840918b111b6e08349f74df79bee55142e485cd154a1b8454f55458ef641642ea86e7156141663bd8d9b0dc2367a6fbc77b1bd237dc6ffcdfd1c0a1b8c6d04df7823e37926f4cad115ae1b8c5534de58efa29bc2e58c86974705e455b4b1b8ef61df464e8ab702362c6a5cfcb1b023e2bd2479c1170f3a1dec3be967d11e52c7e3bd8b1f0daa1b846fb4b1f8ef637ec3678dfe93df045c3ce877b0efa59f482c89ee95bf1d943b4806b0b4d27d64eb877b0efa1e646548ded023e048c5608b2313e638444fa86cb0b5a1e743b387650ef60b9c6d4820d0da21b8c33586711c2a386499b82870e721b0255fc123163d2aee55d86e1157d275e4eb8561173d275e2d68b9f13ae37a42e485c50b9a2b7c5d18a3c95bf2e7c3be8b5702462b7a5d1c1171bca2e8a6f4c9d70b5a2e7c3be8b6902462b9408f8a47022e2eb42e18bc71bcb08346f249d78b5a2e7c3658de90da61ba437586e513ad54de08f8ad6aa43144c2d049d7822e1df44ea8c8713ae371c6e6811f02462a9c5898de50eba544e3ab95058e720f526f2c79d1bc937a62d68b9f022e1e743bd877d1bd2172c2e485c3092a53ac5688cbd1c5638ec0918b33041a4c54338804b0a5e10f472b4de99b8216b45cf81170f3a1dec3be85c50b9a2a7c6d89491041a37960ee804b03192ef63ce877b0efa2a7c6d89491041a19aa5cfc77b173e2ef46fe86f31b352ef63bd86e90dd636825cfc77b177a2efc3738b9e993f085c3384b218ef61df45908ca3024637a258ec77b0efa2c7464f81231bc924663bd877d13be2464091896496071dec3be8d5b18d2048c581519f81e2467aa80c7072c9d537e0548308a8831b2482d83830ef14ad61939199052208e41b650738b32449a82dc3272881109e21385f9097d3dfe1f684089593007495a4ac5958a1c4c5644f7587e21022414c8291efe3dd2414c829054e0a848324829a0b60acc839425181d20c34115803b05ea0acc19c882904a152fe07482c10ea2490a8eac403062247529bfd36105664dfaa59c3f12886101c10a934aa92f152c3cb85a6a2a71e0c3119152a88f182c30b81ac886f10542549447086d4d7e2a5935ea2c7453c2a291628bff17fc1eb54838216043c301546d8c3615f2973c52f25cd51961bc942ea8b3026419283d483af1e740eb542f863609f28f1c27d23c6115aa15c693221d48d6349831b24694ff61938290a7eb13f4a904ff38e86144c3d64fef864a0bc25e8c50308d52f26b8287ac964b2cdc2518b248ddf3eec7f781b91fe5127e7d98fab1f6a13f4114841308e2127a36cc6ef0db109265e78b69049a2d42123c247049232f2377c6ef17a22f3436a8bc897a31b3c3708bd08ddf1b7437486ef1c651b6636c8bad179e1b8c5ec46d98db23734378c6eb1c751b6637886d8a6c300ec9b053e5858201f29ecc03b00ed4f2e403882c82ff05a40bd817f1ec14ea61538496a73f00ac22053878d520a4a9c1c82f06714dfe91683388e1f1e9c38751fda3fa01d29b0c2b300e94d1e4038204a6571c7438c8c10a64717740ca52ef8a0259ba971c1ab255f006c95743c586960f128cfc313233e45aa81bc315206d4b367d78fa9103a3eb2957c02f08814a4e018802f06c6107290cc1e124320552931c091061a0bd48d05243861a0d0291fc68b20ef08a413c4b2986fa41da583c0fb011528be5948a2f03fa2c1a918c23706420a4290fc509084211b2909c26524d6464e1a8805906dd459e348944d103622e437a510fa666115486bc00d0026477a842c71d0e2e1cba825c41b2d6d40dea4b94bea03f) (ReplayFast.packedGroup 6 0x3a74a624b1f8ece1d94193832b0d812c769e38dc51a352be638382890df92aee3b296c301b924661208919081129e656f92911e7916860bc87650ed2036453c8f3d024e168253cc18914c239943ac8f431e6e3c1401c82bd0dfa1a2c231925b1e51298606c87650ed2049cb764919842a1d943b483f3128e298448c80dc94c31d9c3b2876900d201ac2d587a70eb23d0c520c6c90df927863b287691e7a1e9c2d24241881205e43be8a411e62278453c875914c2086410a8241128e4d2a530c3f114c129e652087650ed61c1c37e8abb21be29860bc877d1d56059453c8a6095771dec3be821904162c7455d8af9194e147c63d4abb8eca1dac86f49e1948205e43ae89e11e7529063bd85e50432177a4f0c7650ed61dec75083b114822aec1058af921be2c8458f86cf13c13a863be8ca10dc2329a74ec1270d7d379e9418de5820646ac0ac4c3399e63484371875d1a55309e79a8ed51d5a398c081815901d644bc3e4917709322e8eb8a8f26972311ec7934b71872633ca577c77d15de2d7663f86cf19012bbe3be86e70db632da570ccc715c22bbc79a8c870866147c78d8cb524f6176c731817714dd2bbe3be8c2719792b863be8cbd184e3cea55fc11d15dd29066198b5d16e2048c55f83af1482082c5704abf9582082c55f4b71ad9a0eacb654af987320eac67d8cd50246082c57c4a79873229e2544c77d14c22b041d58a8896bb30cc3be811f19520ee45ae49bd8ef61df44c488f5023e254a2b0c5611dba0df475049198c7e5bb43d445d38eca1df452c876b27260e340348de717224fba2b0c37b06f23a720bcc56102f22e8c6f285d3137a24625adc77b0efa2d6cb518c9c96b71dec5b8877b0efa31341d18b5a95b70ebcace49bd822e16b45c893ef2aaa1dec3be952b137a2b6aaaac76b07e24d929f7c22327d303e40c84b918f3a1d943b5877d0ed259f4105820927264d941c696290b4e0c9c28780dc923337945d181790ac21df461993ef1232082c5c885c52d9924662b08c331bca4fa22e9cde50b5a1da456f89190ba627ca9f7c77b0efa562464a53e9963a171455f52c18bfa1902906c0eb01d23bf2700d22d068137d608181589bcb2e8c0bc82190ac216b43be8de51bce4e4a6f2cba302f2083410c85610efa2afcb2b8b029a831df49c94ba382f2045c5d14c338ef61df45dc8ded075e32525d1c5ad031d2b6e672839507322efa558c1bd15b5275e3be804f04d208c4132804b060905e60bc89d7155928fe38c8ad093af1dec3be89d714be172452d49d78ac21dec3be8a3f0b9215841d78a3c90970ebc5214561909615844eb811f155a1724b7b88f30b5a2b7c3bd8d4115392ab6568871315a9275e6f2877d0b92173452d484b8ac21dec3be89d702f21584425877b2aaa2ada425c5ad155a15843bd884b02f22aba556c77b15be277a425c56110961dec5568dec909715842d6877b174605e4558884b156d2e8e2b0877b174615843bd8c329a831e7496b924d25d64fbc55ac32b07a9212e479877b07562a1c42587191569212e425840f0812086c96049d782f2297a3d8c77b1c0115866a087b113ae1dac3bd877d2e064fa4040938f2a560b9c2b086fd0d5e475ca778ce506ce3b0c1be8e9a8ac34fa49c7807f2b7e483478d85610ed61dec3be952b05ce43e4a778f3519ca120c6fa57159e365c3e02e95be9c03380470157039a82103c2d687650ef61da4b0ac2190b4e0b9a906c77b0efa0b1476a840f06ce0864a954d41a7d201fc6a095bf241a4fa403f8d412b7e16b408b87650ef61da40c785a705ce083455f520d8b5a1d943b485a72419566638c8b389a8335049f4808100ce1ec44eb879d0eca1dac3bd877d2b323c6c2b084710906570c7938f35071a43e4281853b050a5bfc6ae55999a824fa404091d7059256643b2876b0ef61df47648561071a570aaccd61506ce5662b0ac76b0ef61df4a7796150ac2570ab0ac77b0efa3b7c1b395c30b9231741be8ea29a834fa404089d70ed61df46a08f1b23ae0b2476483672b32321c63194ef2c2935063bd877d0ac2368463c83ab1a815b9624584911e295aa618e830f1e0959ee1149677861e09e2afac0ad061156de35782ccab331df49068ca8ab07136c21e55138246324a8b6c77d2b6d37ae3be958319792afe3be967693c31df455f8ca08f6357d49c795f52a2616b46f58adf128e212c3d880dc90971e7431a852d0cd11ec6afa884b0b5a045c4f095990f6259ec3be95330ef6048c8b647b18ef61df4b5487b10ef61df42e4812329221c4c64156a98ef61df4b5485c929225b3e3898b0ead531dec3be87b0acf72ccc3898b36aca71dec3be8da1190e048c58953378eca1da42d24debabea16b43ce877d1bd648344f78ca913e6594c106866b266e19c2906c77b2b3e1df4b5483ab0b9232526f5c84b0ef61df44f08deb241a1ec42e496a8a41b1c4c7084deb8ef637ac70b49e18eca1dac906484b8b5a544cafa884b1bce1df41fc83f513c218e4b3d820d12322c0c06e89ef0756259ab3dc117031d27862d689d70f3a1dec33596170cd22b8c106843d0ea6246478d83d50ac227826f3c7690c6e58a2425d5f52a261dec3be8de72cf61ec442585c92cc65aa63bd877d2b3e0eac63d567b8ed6034c82f83fa9bcf57d4a8985ad0f3a1df46f3967b0ce214bc4d24eed9dda))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec3ce866d151a17a4a96459388020ffc75a42c38412011420789bc841301143be820914de1dec55b8125081e29645c787b105360dd4161855f241a01d43e187e51bea3a642028e9e8abf392c2028e528587045c3ce8a2524f20772104c04502eb05940ba8e98808b1dec3be80450586164c104855f0ba632f464e8a6f02ee047457a89bf1cba03e44f88c8708663c524dfc77d137e32d428f877d190d26fe3be821314ae2e3a2e9c0450b2608244df8179144a157c4f787650ef61da42e984090426083c2f48f311dfe2b7c530874d163a0372512cb1b023e048c51945d38abe174c3d8c77b152e047c6b245d3875228fa104c593058601143bd8a5b041238140918b390416363452b916c8413011416189bf0b26296c1b382090312176c52b86fd0e0e1a2c3d88a25041633642e9851f16e128963bd96530a3e2cb23d8ce5d1d9e3aa416394ff1dc5174e38c8d84841305e402282c3137e164c52d836713de045c3b58f311dfe2b7c768874d1e7a289410487b108124d9478685d319c60de41638ee484131dec10482151aca048c5854a25937e2b7c0bc804513de045c51293e90f61231691088c494c3036c7988eff0e9a29e252dc77d197a1c6466347b18656049c06e85112989164e02285930f61289677f83ff1e191ec63be95328b2701143d88759008a27bc08f81230b26282c5688b3304124d2a2c9c11f008a1c4c56a8123137e01144f78b370eb2082c2c983931b15164e3b2876b144a296c0ed80690b25296e3b5832929de34a2512c7690a22144c9b78d28937f011470889b38e26385a161c0450eba0b0c70c87191c21157e3bd877d198e54dc70242c38eba01140bc855f06ce26cc0af82c31e763cd476a81891cc6309c47983932ca6082c6a742c38eba157c4d983670eca1da46ff82c303123cc477f85a71da21d440278dcd1c7656fcad042c386ce1d744df82c30926289476742c38eba0d9c4df82c3136637346e09653175a1b3410582d50512353c1c98c32944b123424984811e2a5c3c79049bf9bfe39747298e4d0ea2373471d843308f2395cb878e5893670d9c4d98de9023e37fa4d9cf351daa49d47318177154e23ce23d84871745157e3bd877d197a2b8464e42418a3e31b2022c55f048201143be9530808b157c3be839f008a1d144798a570e323152479c045073e0ed42af88f30eca1dac3be89bf2cae26cc62749bf82f21df44df8a2518921bb479d8f350bb6147c6294a258eca1dac4d9c9b3071926fe3a2877d27222d5c79d8f350a3e176c5b049b382be05e41448aef136501161cf83b50abe23cc0af81790efa01143ae8cbb16ce56144d9cf3b0312309c12182d6808b157c3be804519421c4c6524045873e157c3b2876b0efa01145128c5a808b0e7c2af877d008a31542d0c71318b101163ac8725048223cc48886cb073e0ed42af815f0eca1dac1c6936500d20a1416382c90b4226cc02289bf1ca63a7c9068de500e926ce726920d136526fe184877d137e040c0ac87e7225e1f443e494cf1c860bec053871f17cd26fe184877d1d52391c73480f125060bec3e28be70fa226fa2d0c8f3012a03d42d0932c937f39a438f80a6936739346f38e9a92231d943b5877d27261c0c383838d0d521d622afca5b075609042af86cb0eba360c3738d4c8abf296c1d783ab07320d9c479815f04821d943b5877b0abe356c5c58cd31366358c1c693650eba0c9c16382c914c2393474d80df1bcd157e5328a5b07560d9c479824102f2045c0918911137e2a242af8b031ade082455dd34b0eb126fe1d583990efa4e4c6678ce108661d7437d89bf19b922b645686889513045c12083ab024624445328a5b075e0e641b388f30eca1dac1c69365064e2a2453049118f3a59f44884a8982be034410480f916022c2456e8c2708661bec1638ec91c9a3b3c87d8a7788f63b2a532c3ab073223cc12087650ed61dec6b48cdb1376357c1c6936502460c9c53082091609296e1d5839911e609043b2876b0ef61c646b48cdb1376357c1c693650246351c1938b050dda08245304a578eca1dac512caf9071923ce120817911e527863be8a8907625972479c77d123223cc1d883b72b9d23ce3be94f311e626f63be8a57123123ce47989190efa29643bd836707562a1c21989bd152a1d7437d8a91137f19cc34488af137d26f638c89198efa246454783ab14cd24663be83b1076e31ba479c77b0efa1b2c37386ed0eba37ec567811f197509060bc824112323dd447984090ef60fcc52d89bd144a084c10785e915761c944f04a5b88121df464c877b074a0e644788a5b0f4e4cdc2f4821b2cc61c645364a5b8efa296c3bd8759249a29b42f48a650a3e3cc252bc71314d528963bd877d144a0ec455f8c4c944b1dec3be8a5714ee048c5124b1d9e7a1444a90491988120fc448c4a618eca1dac1c6806902f2037453085a10eb22be458f4919842a090420487650ed2251c48c8067031216942d3850f2e0924662048241042a251c58e89190e4a1d640bc83fd163e1c1c37e868b0536329c77e8e531d3e00e4a7f925b1db61abc77c4ca78d160a6c1898ca71cba483494187cb105e1d1c1a04ca7862613cc3a6916b1643209c4358732963f3cec7818f35031203c473182bd250648b48b54b1d8d961d7458f8aef07322c7258fc7670eca528458f80dd08c6) (ReplayFast.packedGroup 6 0x399c9d78fad045a47a489f881723720bd489787c31f5257242668fb326323d14877923d226a16042a9815f1f4607d41be810102b131367dc8c0b1f6a31348a14d4f92fa130425c4cd99f7a17f47d24c4d989a17f4669cfbd196307bc7d14c938a1e01ac4a38c9301ba03e47a286bb1f56329e8b48fa299271a9c7df86bb1f560aa4345832b064a1ce47d88fad23d247fc415910d1f721d44a1f4c6d9cce1e7a632c4ef18ca22fc43591e510e611544be841109825ada632c3130e9a13bc3994c4d9f4a079c7d14731801a0c4c3a680f109de01943f0924710aa1c543984c3385663ea2605c2bf0e9a0c4c0788c0b067a1a3c2778c33117e4212619c74d062603c4605833d0d1e11e445a87210de9309e162926a98171a3c189874d09de2c825f0cfaf06261d34277829b01e211ec5d18fbf17c2302643287cb2746001c03c4be18d1e227c3994ba3862603c414d847b27ea3eac3a684ef058e3ea401d80790f961f34417887b067a1c8c4be491386261d3414d80f105920b2c7d58fa90d2e244ca26846f08ee47fc7d98fbb105649ec5c8c341171710147d34b71853e3ea259fc74b1f5d2cb634b841309fa116a595d2610b551a963529034963f02a40ee4aaf81ba4d2cadc92dc953b2a747c8847b217d2a7623784751f391756b3c8a9d2bda17542e78aae963b0db48c18b1b80b2050a542ca8516360ec41d48d58963731941db8c9294a32944554c7231551293638f8a4c8b37166c2cb877895d316742cf91909493292414b4ae795ce3db40b6900695cf06047ac4a4f81ce47ea524d4cd05ad28866b28b0b024631da08fca2114922ba408f8ae69493046c08e8be09443293c510812314912aae35d93cc950b2aac52e83ab1509131e5848ffd098e3ee2584c4cb09863eda582c0eb25462a32581c2b917492c063be822f04d12be60f0858702b52bd600f846695df18e496e4ae1ac6e2d8a56fcf431e4e1a5c7734add80a6052226ac0570ef6135243ac4c3151a1c2c43a886d09512afe3bd95829563016c0a44a8d89862caa545c5810c86177a544c7650ed60e32543ca870d221a4c7944a879dd21a3c7704a79876a2e92532c50b01b9298690b852294b701440434a578292391251fc0572b7d289620d844294471df40af8a5886330c649d84919a27622340088452905304440d542a390520a8c48c8a2310520a8c48c8f7285772d5459f8b92854720a415a82bb05463dda511c2a91ee1281e38f8c0a93df11ec2378f9293c3121486249bf8062110a4dec1fb2311269e38f8715140d23b62a285b30ac9128e2a3811d0ac90b6e16d809b012a026404b80a11f9e3f0c251819b134d1bbe7e286ee860f025404c830683ab025404b81d5013223b47a749678ee21dd435f496585120b5248bc6cb090252aa476c099122e3fc47f3816711d9246615782c10576415a488c713143922863b8950290bf3ea43438fb28f63032c96845d38a96175c2d345a1a3ca11522afc099012e4de21b1c8e310be50f2161c031005e0d8a120c25b2d2508263c695fa840f00bc2ac81ab265105d625886310c01049612d8302823318ec94d4045848208241d783ab02ea011408b879d0ef6103c08c93ed02460b0c0ee8adc8233011408b840f048208241d5817902ea0d9c1cc855f16061dec6ad8123023204946b483af02be350c37384330b42174c78d8eb91dee03b478b82cb0bbe395c32191fd040d174e3ce81dd00aa1dec3be843d08864e5401895248b43057c3bd8ec51d663b4476780f10bbe190c90c8e9a8abf103c3b5855f29de16842e982890eba3b547628ecf0ea237146c1455f99b61c4c66f420984820d9c0ba8045022e1e743bd877d0412103c6b88d851aca157c0918d7d161607741618d4f08661ec402a88a11e2a4df422180312a4a501421e48a1881e353c28f8d8d0eba0b2c0c547b18ef635946c28d4f08663b2421e93950e423022161c04b03150826104824106ce05d402282c3022e174e3b2876b071a062c16289d685873b142028eb2841309041c983fd02ea011408b877b0efa3434ae18deb0abe048c68c8aff19e6082428c8cf9272a1c845fd424182ea01140bc81170efa09041618ca88abf1e742ed867085871dec3be8c9d197a103c63b859304120b0c2ed8cb5190e147c2198cc70eba1d64488855f1d723adc3d3818b0eca1dec3b4807f250e16aa2afc4050c923bd43d38f0085873bfc2028ebe848305d4022817904821df42078c69073e313c10485932cae2594650877b192a259c3ce8c7b0866157c2028ebf1d723adc2ef866d256e0b0c75d455f8ef61df464a8ca118f610cc2078c69073e313c10485932cae25944b3879d1dfe3bd477b85df0cda4adc77c82c388f618e41fc970d0abd0906022840f02ea045c3be824118de0ed41cf820916c631542d08c7f031e1d742ed8cbb0a3e32c2120c04502ea05e43be82410d961b9c370875d1909090620781170f3a1df4120818b13ae012c4888ed503ba0c2473f8ab11d810906207877d05861d747818ec11e6a3cec20285db18c6090463a42c38b42103c3be82c32b9d16863b2876b071a0b240c542c3873e1df42d042099d7a101477e41d79cc62e4479a4175808a05d4104804502f2045c3bd877d081e278416183ab150e048c51181d7032e174c310877b150e24643be969d086618ec4508a8a8ba7)) (q (ReplayFast.packedGroup 6 0x105c8c489130c8651240458fb301a211bca68869d0bd64ab28efd39d0d161abcb175189a28e3ea42768873082e244ca248fb3278611bc290491385360b244898fab1f82222c842c7a71f6118b604984791f7e3ebc7a78ea11f4e03bc277806503ca22ac3164f4f86160c3418783131f5a3eac7e0823705924e1a316cea11f4e19240f2809308de3ecc23c8fbf1f5e014407784ef00ca200c8bb8089228e0a6c1648fa91f5608a418794550192113c44e862c93e30c3c277806501e20344289850d1f7a3edc0498f4f1f4e079432488ab23ce200c8f2908508de3ecc4f8917782be45b620282049e9f024c27780651d423d3c8f28cb123cd3d3e20b8f4f08aa1a4c7df50079d4201947d780f1056600ec03c87c3200e3eac1878de91f82144c2868fbd1f6e32c49ea50079d423ebc07882b3007601e43e6887b0f9620bc3e191b3200e1a2c81a8fc10a2614347de8fb7210b3f9c34e50359f5e0acc078831317c21d349f0833d05ea3eb2803c4eb01e249247db850d1f821d34313c6270a4d3ace07c93b91e8a3a84159803b1f893a767d68fa91f5e0c0417a8eb29697399c00e8031047608e474e82370486034407c80fb1f5e0c045a54eb3856a2d325a5c2371f5a0bd47dd8fb91f4e192c0188e6708ca119c57486af0cde3efc15a8b4a9d3b166c23280d1010d358e11782c5052502e615880b895f313ec6b18fbc81733a747d581710172401c18580bb0186031c186831102b63eb47d8912f046e1f249b08f451d663ee423b84590d160a641fa955c817301a44318867225e1f340838af902b2056c7d28fa7000602e40f681ef012e01d47d88fbd1e8a0c9c07c8b090fd2049c7df8fc31f71401e74e8fab02e2401c7a280e908fe4d843e187e502b2056c00880c508a5401e0b8900709de11dc0788453001a47347d38b091d7e3efa803cfb91d6613f427d8fc11f7a0ca46b14eb38b5a513c7d9805121ee0b247df847d0d3a114c7db841129593a760b8830f06fa401c11494f71f82539c40b881b237244bc43387c3020e2be40ac815b1f4a3e9c0088003017207b40f7809708a601d47d88fbd1d423d1419587e91f7123fe5848fab01f251e452d8fbb1f660c3c0b882a506fa3a747d4927d1f7223fc4318865225e469c0ac800f04ed3a761be8171045253dca73881b10ce513a584c5e11f8203e4033844906521aa416493e105260a5c92994791f5a00a41ad8fa906023eec17a8fa30562161c5a385a9024e4d922f0c5e11f463ebc759815f200e3eac16485e11f463ebc759815f200e3eac0c48fbb09fa03e452d8fb308e2513c43191e5225e21dc584837506f63ec41938e9c9613019c0ac815b275a07b40f780971f623ef419387e901ba3ee42858b0912f9401e18984fd1bf61a5c1be827d102e206c897886729120562759c0f913e23ecc2098eb321e6020c4898fb89d6703e44f88fb30bc2013c7d48eb31f560b240454eb3853a2cb434b8865234e51322f0cfa30b0e162c2f08fbb1f7a14147d78eb31f713d3e20b84f50d3a11547fe8fc10d2e3eac16494791e9e3eea7fecffd1f4617862c080f90b0e162c7dd8fbd031249ec32e92710c82178430d93749ffb144c7f8cfbd1fcf162c7d14fcf88263a8427789471f861a1c7d780f10ea239a43498fab06523f3c2868fb7151a4d6c4af4fcf81f2019c06e4fc581d601e27acc3111f6139a673484549d7f251c07c80671eb2105c7db8fc31d7e14347e286931f560ca406e4fc59d4213bc7a784589eb33d647e1cfc118163eba7b6c22f23093d6675084ef1d7e114c7a7c5871f453afe4a380f900ce21948d38f4f1d7e3eba7a7d1e510ee3a8427785131f7a19147d78edd81e21d442934ebf81ba0c2c19283291f5a3eac1168693055209e2759d27b1f66104c6058fbf122651e2750c47b08ee11bc7a28ba39f7649ec7d9491392262e8c7a24c6585ea0a7419e4731857a0ffc921462788f613f4463924908b21cc47db862718ca3ef2412c70b274a209442a83189d3b516c0434e998d1e3ecc42f8473274639a6b1886f4899f133c3cf4e1982d246f26ffc091291d37d68fa8fa2940702440498fad1f6e14049d748bf9bf60c7434b84fd0e4a09bc224927d1f7e1b0c50188bf08e611f47d98fbb24f63e9c7d180ed03c20df48e248bfa4fa3efc3a5831d09fa1a5c6fd8df5117e1cca6fdc2a9053a0a9c7df8fa91e8a37ac93e8fb89bd70a946f54df58d2e13f48f291ff08aa004ca254deb98163efc6f48f45063a1a5c8eb80f91f4e3e8c202837d22d644f413e4de981e20c74153847b27e9379e7d98de5899a4bba176c0ed03ca0bb2461c29d05ea230a6b7c06701f6251c0934d6389ea13bc7db8fb901361fa2626cc4d1f5a47a440d88550e5e1c2c7db8cd98bfa450a626c50f00ce4ebc07c947e8e5b02e434882a923d2206c42a872d0e163edc626914283d71d2c34882a9128e0c3c03182270016004c002822d1f5a0c8c17582f105e60f3c19e8fa5105647943e393a300f23ed47a28d631f7a13fc0f58cd89ac701ac191850f0fd24ebc7dc80f909e64f9c0ef8fa68e5b1d2c348830f0e59356e1db93e485db1d2c34882a919b20244047800b1f5a3e9489f83cf06460bcc1764cd9861e018c8ef91ef044e08b417996391f59313662685151ab64ee47d381df03ca33626adc4210a1201ac34882a9128e) (q (ReplayFast.packedGroup 6 0xa6c7d7837911160ffc40b91ff225e20fc4158b091f824f1ca6a8fad003e0bd488b83391f764d6c47f8fa2961303e48eb8fa9116a0a6ca1f8fb1111647fc4158817107e44bc7d783ff06f209bc8b58fb91f46203c7dd88ff9f6205c40f68387077a056c2c290d30cbe3ef245ad43f1f6209bc07c947914b6022c0438fbb1f66057c00f92ad1f460e1ca6a838103da3f045b684831f724ca487745e196123eac66c85e11f823ff445a43158bc23f0437c8fab1f5e0c5428389f11f7122d647f8fa28df303e445a8087116a0c9c07c806705360b141648fa91f5e3efc4a386f901ba3ed47e185071f722e8e7e78ebf17453f0e4a380671f823f0c347874b1f724c8488a85011f7a3eec7db879908fa160c34e96310ded22d619380670032013c0288fa91f6622d414d82c91f5e3efc37c8fb508263f3c7dc8db787aa3f043a58e98916b00741938293116a3efc35786a91f6a17847e048b580a23ecc0278fa90df2217c15c8fb508e62e9237cc06701f2251c19380dd0a063ee42888fc10e9214247db850f1f7a13ac3658faf0eb60afc07886f91f7649ec7d984e3278612146c946f98f32123c322852710ee22d437c92f90d16358c42f841900a2110c23493f91b6d4b0e961815aa87f513c18a53ef888e3eda42dc46708323eca407c1ed06220ffc4078f4501d205b415e91d910a60f9a407c1ed01f2062493d923d010a022c7d98fa9003e203c42793ee901f0a6c8e591ff10b6203ca7185811f56449c87782c91f6e3ee47df841512bd203e03581ed00c2056c197815f02d205b40048003001e3e9c7a2927b01f248f40458fa9053650fc4278853101e47fca718fab05923efc7d7885f0622094c17a8fad0e1a13ac28187df01e23ee2a1fc1ed1f5e4fbe18883ff07cd4f1e28880f91ed3019c04c951a86770bcc19d4cd981f2475c7d4829b111647fc415881323da3ebc1ff831b0bc23f0466c8fad064a026407c806728b23ee44f880dc99b303e48eb8fa905ea4e94388833a862b03e403383151f6a17847e0832b0b47251c06e431580ce03e49d78fad23ae3ea4a2d8faf062a08a414d826f27de09dc40991ed274a205c44e943f1f821c2c7db91270842450c83b85a324f601449bd84428b47449c8a185530bd61604223868b2b9210847b48fa3278e3e9466c8fbd0b4607bc0c485e90c8618aaa2dc06701f24ebc7d6831523ae3ea4114826f28f2296c0438fbb1f66006400f80351f4603741be829f06563ebc18082771f820bd4409849f16822034232825326d610cc5a2544fa89e3eac16486af2741513e28485030a1e13ac03380f9287e3f047d7831d01f2475c7db80931f7a3ee415280f11f5208a413793ef1f4609dc8d39438a87f0caca6a8511005603729f7d3ef1f5550f615280bb04fa4fbe1be8fa2a7db07b4030838127d2479c8fc91ff001e09fa9f4c009001651aa9ecc74d01e20c2c19383231f563eb46f58dfb1f5247a489e8c64a7a30244116948728aa3ea414d82a7258e3d129e3c27f0fd6041a9c8c74d2b5941de7e084fd09fe13e47da8fbd1f6e18ec8a148c39b9638b42e18e0285bf13e416f472d9f4607bc7de81e71f4a1a2c2c0822d1f7641dc7d88faf06563f043c980db01ae034c73385a708c233647db870b11863ea41198033022244b43968fbea0ef0c2c06781ed070209fc40b912f02b64f440af80851e8903ae3458fbb0616014402e8f451f524efc075849127b21f0c8dc93911f5a0c847d582a120ed4e467d4868b05b24e447d582871f5e4ec618082f505662d029d5c7450e9a14fc7dc539184560c541508278a5170c3417a937f251648729c3d1b30fca4e1c1ba8fa302da056a9c3d0dd21b23ed434586a908b212047df510789e2441a9bec4f31f714de61e7955c840301ac1008faea6cb47d47d54201879e143c9d782011f6e17f4ad54201879e143c9d7832304023eec2cc846500620bc2100c061079e05ac10081b52ab14d6e7dc933781e23eba994c581063a4ca497786911f7e49f4a838fa8a653205c897837d02b54bbe18e837d04f94b46007827896e30a6c07d92c716e14ab60278b70a54721dc43991cb2de14a6e35793a108cd38661ba8e191f4549861ba83bf07ea3ec420083e4a4b722ac0058276a48f0efc90fc1b50355485e0f1831111550c5e048831723cd477e05e80c523bd47f61878faea3f72be41958fc0a3bf13bc27684f109e63ebc7da8fb71f7a3f04649921ea31352ec7d24985857a3eba489c41d27551efe0348e6726c201d47d48035045e00f4019841d1f65147693d8fb30312197428e8fb501f2244c7dc846f09de104c0328067222e022c91e801905363ea47e78fa31f7e17841648fc11f5e3eac0938ffd01e23d3c1be8fb1070e114c4c281ed0f7d244e7b586508a3b16642f3433f80ca13b404980ef0a3a11bc23b862d1f663eec7de80511f5e3d3ca3e91e711561f648f291ff1006209c436918922ee147c2028341067e0a9415882f31f56309c7d4451d81de019427680931f5e3d3c28e947d23cd14768f2869d1fe251f47a784ed082e479422a868b0d3a16040778065012622ac3ec8803104e21b44898fa9228e475c8bb80cf01a2190c2028d630c823eac2f582a5094e14741a0491380ca024c276841723fe07cc48984050562467c5c38fc10f4e101a8c4c4ed0126451c7d491df1f6a) (ReplayFast.packedGroup 6 0x2dc605c8fa71f4607845b893289a9316042324cd989f63ed427f84f71f823edc21094d497fb08f41784ba3891a12047d98fb50d7643f25b5c0ed01d22d567d380b91e892c263a2853e94e300c423348ff861a0bd48dd468d86261a3245cc0e926c122d67d990fd1f6922ce2358fb4914305b47a2484d857e3eba416c4fd1f81203e0bd8fa6901b13f427f84f91f6a1ff67de90731f6d1fe62c584588fbb13fc1648fbf1f5e0c4c3a580ed080a50e441783408e9f0dec7d846f9911a4734048800d1f5a116c34593e08d1b1d2c1a0468183e63ec47d784070316100c1bd8a708b1b1f8c7d94589846e0f9229cc6bb0a2211b2200c4010d1643641f2c3e51f5911360938fbc88033ebc2408417018e115443387cd01764f940b68fa287cb0c347d7431b8536145416482c70d523d147d78fd51f5200ec18d8fb508f63f143e4880707ca401c2898fa71f7a05ec0f284050c9208121f2c3290e850c6e354831a87931d347d7431b865214443a1431585924a6a15dcfb308263a620f5c2c903873ebc6058fbe821307ac7dc80ef05623eba077c06501723e9c0f0816909de03bc1bd840102120c543f691cb10a621044028317077607fc0e1808f0575070e0e187f910864cf41f2431581723e9c0f0806502aa002415dc0c906223eba084c0b91f4e03bc277816903c244bc403815b02aa46f40ff858b0b1a1624080801102124eb40da8fbd2976070c7db87fd067e22f47df868d0d021d3c23c8e6885730dec114829f063609dc40b91ff225e479c129c00902a907ae1bd80b91f4e10040f081eb1f5608a414f831b04ee205c42883e683d702e47d383db03d63ecc87b829b05923ebc203825301da0c441bd8401048605a40f082f3060249dc16c882b104e20b48e5883d109a201c8de83bb07c60f240ff42539f7e0a6c1bd840102d2094c66d8ccf0dc61b9c47383bd107e20b2129c0ed05360dec200816903c20a241298fad21ce0efc98e884f10a220f441683bd11ce1b5436b8d4884a7019417a926317fa113460241eb86f602e47d3840107b6090c0f081eb26ce094c1648faf080e0c447d782b116aa249c121806505762e4c126830123924f8427e86a91f81094e05c8fa708020f6c7df84730d0e101c6a341eb81723ebc20382b116d6333c16484731f7d02e618a8fbf03d61be47d882531f6a14e416282b901723ecc42f847319d617861bd8fa2817307ac29c8faf058a3ea41298fb50df23ec493d8fbb1f460dec2c380b88573094c7da82b9062a3efc0f58539058a3ea45d18fb90df2251c033828526423ef42f0927b1f7654ec23e87990b0636a22f0c1eb0a720a141298fb505720c547df82c51f522e8c7dc8faf128e019c7d984131b6d14e618a8fbf04a63ed415c94791f7611f40f586f91f6214e47d1837b16d914e618a8fbf057251e47dd879904a63ed475f8fb921ee14e442f8bce8a7307ac0278f6c84a7094c15cc29b062a3efc07c82b908af4b1c7d4425383d61be47d88fa303da094c7e0831f08ae3ebc41d837b07fe21341f3451d91fe43d222bc1eb0df23ec418a8fbf1f5e0dec1ff880f1f7605c4914427b90be3a72129c1eb128e03e40338329252d07ae18a8fbf01f23eac2f0829b03d6115c7dd818924f609ec7da93c7222e48f47d6801f006a3ea442f822d25b61a2c8f48813101a094c17a8fae84f73e8c7d585e105360c547df869308ae3eec93d8fb308e6104c28e8fbd09f6115443291a710c644bc1be827b001e1a5222bc1eb0bc20a6c7d583151f7e251c07c80670fba3ecc24488a11f72141c29c8fb50826115c7d693af064a3ec49908fbd1f4613ec1c0923488af3eac18a8fbf0a723ed434981eb11423ee43ee8fb30912178414d894700ce0f541958fb11f460e0492a881b10ce161c22b48a183d60c547df894701f2019c75f8fb50a224f1c7d680dd03d6178414d8fab062a3efc1958fb11f5e03c43a8837928ae44f492a45399f460c547df87dd1f66122407c8539247a217c0b88a9e8a733eac29c81ea8fbb07ac7d583151f7e1f744508fb91d7e3ed429cc5110a71228618a8fbf0f323eac7d1837d11663ed4349847d0b0e371c6798da9114253ba459c1eb0a0e1f747d58539a78e3eb445a8fae83d7178414d8fab062a3efc4a380671cce3f04348853924f601447dd87dd02be3e8c1be81eb25de123c23e88171f723ed489790fd29b2140c20c87932d3216043b9877502b20404a6e47dd80a21f720f5c53924f63eec18a8fbf1f563f04348831d0bc20a6c7d7874b03d514e618a8fbf1f563f04348831d0bc20a6c7d988b90a723eec2448faf03d71e6437b88b32372519413c943d03d63ec229ccfc111723ecc18a8fbf1f56178414d80f9031233645848473090a3ed47dc85030cce3dac29c4cd9831249d245cc315167e3efa2f0cfab0bc23f047d783151f7e1a4418e82a90e9651e47dd8fa30f320df413e881b11724be437b8fb9091243dc7d94b099f52217c8b345e19f5603e47d794791f7617847da8511278e3eb404588b5845a0c3c18a8fbf0552251c07c806702be3e8c1be827701ba205c195883f1f620ffc91445e1862a3efc15494791f760c3c75f869308fa3ee487b8fb31f46161c1be91e2862b22d47da83151f6217847d748b581f222d47d582c9253623fe00f8086916b03e48eb8fa904de50fc7d8831b116a)))) (q (q (ReplayFast.packedGroup 6 0x244030823b0fe61fd48e580c905ba3eac3fb832909d600bc83b84648fef13ac7d18101005e0084013802d01ba0cb435d8fc109e63ee49dc83631f4e1194a5a8f44865b0a6423683750b02041a16ec7f710a6208c3f991ff045a0e0416e8277065a4a027e7cb6b0d2e521c7d48deb117e3ee27e1c4951f75216e8e389710d1600f442d4f6d854a3eba5d1c2ab1e8905f60be8ba31e8905f605c817d1f4d3dae0d084f50bd612fc7db4f59897e12e430786029d7f008401380df266e03742838fb89d3b37ec7d74d93a2863eda6b7c1eb17c23d12609c6b50d7a1de25d1c0e91f5d1ae61df82f08d673f0427e80650536023c05c82c91f4e3ebc7df81df080a03b43ef882f0d190f967dc93b901f63e9c7d78f4502ce12049f243638042009c07d925e847708ec6db8fc086c30f940ae423b84760c2c080802d06c2141c28885130a1a3ee47da8fbd1f6e0d8c14c837507b23e8c2c5869507cb44c434e43d988f618b47a243638e7e0d86185802d06c20bc41f24361804e0c2c010823b005e006c0168e6706c20d8c1e9829907ea3d647d743d38d661ae21b1c02f004e008400d8361077e08ec1858101005a156c0898fa3097e3e947db83d90d161aec7da83d306c619163d38fbc87b30a641fa945307b108ee8fe8faa84732e8c7338ae91f7a08e411d859b1f7608dc018801d08ce3f047d680d10a123edc38586451e8a0b2404346458c8a12449268db4974700c42344aeb86b65914b2c49e380c23e8a4e4cfa701be3ebc03680ff02ce07841ba8329057a10148ec885324c2257c0aa912f0f9201f49b08ba31f523efc354925292bf059c0f0810100064eb490f9222913b13cc18f91e690b30a9c4f1462b861e03b40f0822904f2204c40b91a710b222744af8fbd09e250e432480931f6e449c8a185810bd618aa4afc5110b324e7483992b708ca1a9c7db8fb30822257c7df42539f5608a47da944b103647fc8d3886713923fc47d58fb50452512c40b912f23fe13f418e815f00c602e47d382011f724cdca3e8fa323ce0df412949c989fa0c7434b815f00c602e47d3845b001a27247de82011f724cdca3e87de939302e47d381e523ce05f60768fae81cf039c0be8076884f3ebc3458427093f127c293c2b11f51127e8eb80cf24a60a947d544279e9e1d1405c8fa728fa1a2c277933700ca109c7d491d7019e494c2028fa31f560d041be882b104e47fc92d44279e9e1d1434580b91f4e0cfc7db84ef266e01940338e670486127c4458fad084e3f0434b8fab05924f82213c0cf0a16109c3d0823d06120baa24fc50b013613bc99b806501ba127c7d586971f82049c1928fb11f5a100c931449f8e1a0ca47d68fc101220bd49f34201831e3ed405c8fa70a0a03ec1008fbb28fa196c29f852724fa3ea47d782b101723e9c7d780ed0ea63f0418984fd24fa3ea43a280fb00ca019c24f8fab0e1a3eb4445c09105ea47ba24fcfaf0ea63f04189927d1f5203ec24f45278a4e141407d82011f76196c3ab853e8a4f019c28280fb128e08047dd865b269614fa100c0fb0a0a063c7da80b91f4e019c1008fbf128e11f406e8faf01da149c6b78329064a3ec47d58fad03c6100c734869323d2205c8ff88071056081492186431611149e7d78fbf01f63ed47e0874b0a4e43dc9638fa9056a0aea293cfbf1f6a3f043478faf00ce03ec4a380dd0a4e1c3416282871f5a0c047d482f51825149e7da8fc11f5e3eac45f82ce84033ebc93e8fa901f614140c78fb501723e9c0768f4f040243dc14d82c91f56101424f8fc11ade1d4c7d8853f03c6222c3219347102d127e05c8fa7080a08a407680672896205c8ff8807105623fc1a08fad27564ebc3218fb103c60812100d27d1f5203ec282818f1f6a02e47d380671f6611c41008fb70136037420282b10a4e3f0424f82c9064e101c5c3452781723e9c2028fa91ade0c942038fad06025b9a13dc88d08a508060c78fb51f6611c47a780b91f4e03b493e8fa901f6141403382b104021c341648fad06020bd45a042019f6a13d4049806501723e9c7d5849f1f8235bc7d881e3234a222a0c7c0b90402007c20c84210a4e3efc26390f304f6063a263cfaf1e9e02e47d380ed08423edc04984191f663ee427184c709da2bac7dd864b090614844e4887328fa22aa575cf4f01723e9c076939d28fa1a9c3578fc11f561d3403188ab080a0a948fb45278402108420c8fb30a4e138c2638fb9090a1b2c7d787510eba364a293c2010832108413d80fb003e021405c818e84f7143c2cc865b0ca2190430784e68403143c05c8fa700ce5b8423285810b323eec7d182011f561aec3578fc11f7e251c6db85271f7203ec575827a8a4f13cc2934db786263eba13dcfbf00ce03ec87b92c70e1a09ea293c1e100c24cdc3258749091e4a8c29342018a1e11947d1859d0b025b843458e671b6e3ee474e933704023efc353912d1f820c741a693ed1f4a3ec41e681110c7606ca100ce9d1b6e3ee405c8fa71cd247f4b70868b0a1e11942c08fa303c23a647d893371bfe0d347d682011f493a766db8fb901723e9c28784651f4607842c096e10d16031c2798fc129aa3efc734837d25853a661c094e5285d39a61548fae9b6f02e47d3850f08ca3e8c0f085812dc21a2c03380fb16e23f046b78fb1128e0e0406e815b064a1fb47d691a70661) (q (ReplayFast.packedGroup 6 0x4547e08fa303ce023c0838fb5047604048fc82dd8b1619120cfc1e916d603247d5802d05ba0fa40cf86b91f590b760838fb51f46008401384eb09de03747dc80fb27723d143dd8fa683d32dac08a8fc101923eac7d181e7020e3ed411d8101005e036c19583251f623eb41c083c105ba3dac1f4411581923eac7d181e7011e041c7da823b0d2e13f408a8faf16d63f3c0f48f4507020d8c7d84115820e3ed40648fab0d2e3e8c1e4837d02290f267d180c91f560df40f4c1071f6a13f47d181e70476023c0648fab0d2e057674e91c4822b041c7da8fa30202008401380df266e03747dc85050a023ef498f8fb6819305f40ae81e91f46032419083271f5a3ec47d7837b07d103261e48fc1011e3e8c0f3823b00c2065c0ae81e9019244bc0838fb5020200b414c829306ea0d746b791f90d2a04547dc85810b0e3ef42ad8fbb0a0a196c32043c9811e3e8c0f3823b00c2065c0ae81e9019244bc82381071f6a0404016832905320dd41ae86951f7a1e9c1c541e9820e3ed47d18021004e00b427584fd09de3f047dc832907aa0a6406e80fb13923d120aec1071f6a00b40f4832702fa3ebc0ae829106ea0f2427e84fb0c8a3f021e4cfa303ce023c11d81011a16476c0b48b5482bb3ebc0cb817d1f46079c04781071f6a018411d83c91f82057435984fd058e3d144558fa90f8605b49b043c987923ee40f4832702fa3e8c0f3808f020e3ed4030823b0042009c35485071f7e03741f287c3115613ec32243c983d205f43458fa303ce023c0838fb500c208ec2778d6f0fc23f0443386a91f7e11e43fc864483d305f47d78fb103d23efc3548fc10bc2041c7da84fd07d23eb41e4819f820e3ed47d1808f03ce040411d91f90b0e3eec2c58fbd1a16057c03087df10a61f643f8899b07c6067c7d383fd036a49ba1f4c1071f6a3e8c04781e7020208ec8fc85871f76162c7de8d0b02be01843ef88530fb21fc496583c1250206d44cd83fd24de3e9a0f4cfb1032e041c7da8fa30042009c365815d06523afc0f484eb09de03747dc93b907ca03ec7d387c31e8a1f9491d816706ea1a020f4c107032e1b2c0ae83291d7e3e8c0f3808f00c208ec3ef88530bc207a41f48fad07930efcaae415da08e259c35f87730229041e7d18061092e399c314889f1f5605747d281e70476023c3578fbf0d763f0408382870d7a1a2c0108027167e1ea4399850f10aa037406f87e082bb04440898c12820f05747d1810703410d8e1918faf1f5a2dac1538dfe820f0d8c7a284970c5205741ba8fa300c200b435d86af24620a447e08fbf1f5e3eb4193874b16d60b047d881ed020e4f741ee882f24850d8e0ae8fa30e9e3e8c05c8fa703c2125c314815d06ea018411d88230536213c1b18fb9266e227c7d586bb058a3f040b48fa91f5e0f240c7888b124a3eb244fcfa306fa0572427c68b019e0a1c1918faf1f563eb45b593d0904705741ba8fa3003600b404380cf0522068224bc15d1f46208c3a784971e8a13ac0178021004e213c06e832b20ee3f04877937c909f03ec0c78fb909e23ef2411c4971e8a02e47d381691f45125e7d1882302da125a411c62910463efc1608fae90471abc7d582a71f5d125e41180bd018a13ac314868b1f4608ec080802f00fa11942c08157225e125c7d586bb0d5e3f047df880d1f85208e01784eb020203147d187c30fca35240ab48219f624ebc7d64629805e18a423347f78e9a1fce3d38fc0866b00f499b8b050a463edc26083348c5305741ba8fa3005a036c14c81a186fa3eaa0aec15d0a1e3ef47d184eb03de140c7dc9337020208ec2848fb70126342c0af80d100360214450415d9f4608ec017801b08ca119c2c0868b0c523ee40ae8f4501720d8c07d8fa7010e02140f0829b050e057c9618faa82bb3ebc01784650aae16042338fa3020206842cc8fbd03de0574897816d16d61a2c7d1823b1cce4ea47d58c130d7604447e08fa509fe0d320d0cfaf16d600bc233868b08ca155c89a823b1f7616949df81a1225e1f249d48fab0d5e3efc24a93e48c5300bc2328fa30c523ef42cc8fbb0fea3d143f98fae8feb02e40c7816b1f4d1fce01784650c523ef42cc8fbb047606843f6912f277e469c24887c90bda0cc47d54629a66e00bc233868b08ca155c2c08fa30476040473381ef09e247e404793e91f4a3eac0888c128bdb2dac24c93e51f6612964b48fbe85bf0b7c03c4331854e216416fc00504ed06867d181010b0216649df8158820f3ebc7d181ed00c208ec080802f020e3eac1c081a109d6143c28893dd1f7a0cc47e04107820e3e9408981111f4607b4030802d1cce304c16f80db09d6143c288829927ba3ef47e083750663214ca1d42df9cce041c7d281110226304c91341a18342213c1f441a1a39647fc0ae92a70661041e7d181ed02021fcc0d085eb1b2604047d181ed0fe6068411d80910bd617b43fa8fab070218a47de822d00c200bc16f846d0b0247e408384a510410b7e34582df06623f0440b8c9310a24c747d345ed8a1e14247de85ed1f6d1fd6048823b1f4607b403081970fea032489793dd113e00bc01687f71f82208c34586af22863efc7db874b0e161cba411cfa303da08ec080802f08da16041bd91f88fef0ca435d832c8feb00bc01684eb0fea4a3435d835d1aee11b23facfc109f2364a3f9cfa303da) (ReplayFast.packedGroup 6 0x1a02037c0bd018a031c8fa402786520cac7d587bb1f61004e01781071f6a03247d2801309d613ec27a81591f79004e7d1823b02020084013819f1f7a004c03780731f8207a428980dd00ee3ee49dc80fb1f4e3ebc7a28167297101de037819f1f7a01cc7e081e9062e004c7d1823b020201dc7d381e107a901de041806f00e63f040f4819f1f7a0c5c00980771f56041c7da8fa300c208ec05c8ea11e8a3ebc958811110ca219c8d387cd0662053403e4111820e3ed475080731f82067c7de80130a2603247d2802f0d3a114c7db84130bfa12dc7d984d318d9020e03b8fab0536020c7d380b91745020e03780731f8207a40cf8fbd062e004c0838fb51f4608ec080801b03c20d3c089913a80e73ebc0838fb500ee3eac34b819f1f7a01bc18b80131f4608ec01080271bf604540f08fa701724c847a28de91f7101be00980771f56041c7da8fa3047601bc0be80731f821a5c9f68fb106463ebc7d68dfb27b247a47dc881b10ce4f6c5968fb721e23eca039c01300ee3eac7d1823b02020cac1928fb11f5a07b41c0925c80df004c03b8fab033e3ef40648fa51f4608ec08085fd1f6e024c0be806f1f820cac7d881ed249d01be0be80c91f4a067c7de85fd1f6e17ac00980771f56041c7da8fa304761a5c9f684ad1f621c2c1918fac802705f40838fb51f46161c7dd858100ee3eac0cf8fbd01923e9411d8021004e004c0f081ed1f4e3ec405c87a71e8a3f0403793211f723a8415593f480df197406780db0c820fcc0d2822280273e8c03b8fab06fa004c7d8819f1f7a053c3f94013820e3ed47d180771f56018411d81010702020c0a78fc103d2479c3ec8d0b0f8e47fc0af80130d26113c2288fbf00de538c16f815d1f5101be0af80771f563e8c030810100360a6c13887b500de0442009cfa304760404685815f00c2479c8ff91e500ee3eac0838fb5238a09fc734801304523efc22a8fa900e605768a38f44829f01dc7d581071f6a08ec34b815d033e3ef40648fa5005e024c7db850b029d020e0cf8fbd01923e9401780db0106024c0accfb7029f17f425f40839f5e033c03b8fab1f46018411d81010036479c68591ff02be053c7e083251f5a495414d82a701063d120a7c1071f6a08ec34b8dfb04f9044e0af811181123d1203bc19f1f7a01dc1908fad06523f04048823b1f5e2dac7d18061064e3ec40f687e110e2044c45588030fbe214c06d810102223e9c20183d503da16043208643040a05441f3411381923e940838fb50bd617f44728fb6822301dc1908fad012208ec7d78b6b1f4601841938fb103da1f8443883291f82036c0cf8fbd01923e940838fb5022216042c38fbb0cba0f8c3208fb70bd62392088c0b91e8a01dc7d78b6b1f460c9c7d881ed06423eb4048832901b6033c0cf8fbd01923e9411d81012276057c9df92710cba06949834077833e3ef40648fa5022604447d1823b020200b4733831700ee053c7e083d303d20a641ba91f903da42120a7c07706c6067c7de8317020e3ed47d18101005a0f247a2847b029e1a2c22c886310ce44bc3e683e905220dd40b6815887d3041c7da847b1f460a6c1f2c16d00f9053e1e48f45020e3ed4016849680ef0d8c0cf8fbd01923e940838fb51f4608ec01685810b0e3eec03b814f07ca3f041e48f4502ce3e9c32e83e31f6e45146b7868b05250f960cf8fbd01923e940898111005a399c1e982990f4e571203bc363033e3ef418b80c91f4a044c0888fa3047604040168e6700ee3d1405c8fa703c20f247e083d303d20a641ba8d0a879303247d28113020e3ed4017801b0042009c0168e6703d60a4414983e92db501de0838fb51f4616041b1819f1f7a0c5c11d8101005a01dc1e481ed07ca3ec224bcbe105250fa635181c287cb041c7da87a71f8203247d28113022200b47338faf17c21e9460582930ef21a8c7df43e38a164b0203bc1071f6a11ec0cf8fbd01923e94017809300023edc03b850b0bfa12dc3e68641098221ec32185208793018468587e10fb60dd4433800705321a2c4634363833e3ef418b80c91f4a041c7da8fa300c208ec080802f0042009c0168fb9264214147d380dd03c203ec7a2816706c616042c38fbb0cb619042f585fd1f6e024c20b87d90fb621b401e803b094e3ecc7d484c12a4d0d8e0cf8fbd01923e940838fb51f4608ec080913b10c2024c23a8fb71f6617f487843178042009c06f933701ba14147dc419f81923e94310831706c60dd4016819f1f560c9c14c8e67022604441e9942486c7067c7d583171f4607bc0838fb50b1603247d2823b020205f48fc809126f23eb218bc17d1f62041c7da81011f46178434a87ef10ce472c0cf8fab03de162c0648fa50222018411d802d23f20c5c0068fad08b60c8434595c50531067e0cf8fae83d303247d2802f005a02440498fad03d23eda0cfcfa303de041c7da858b047604045b5819f1e8a02e47d383c91f820d8c1eac16922750d8e01680911f5a0d8c7f743c996d63e8c0f781071f6a162c11d86971bf604521b1c0c91f4a041c7da8fa302020efc1e78fb107021a54919931c833f2dac0cf41e98a1a0bc40d484be833f3e8c11d81ef23e9045699990d708b503267d180c91f560df47d781e901923eac0838fb51f460084013811509d613bc57c80dd27723d144668fa6822b3ebc0cf8fb116d6))) (q (ReplayFast.packedGroup 6 0x19042fe87a7275a4c0c7d8425382b23ee499b84ef1f46018405c8fa703c23ebc7a788ab10061f7c417858b1f7a16040f58fc1067e3edc28687b100ce004c733846f1f66106ca2491770c86147c2028641068217e43d082b103ea3ea20abc0b91f4e3e8c0ac8fb9266e3ebc7a784ef03c222340ab891929724734237801106ea3ecc22d8a5b0d16033c14b81a082af3ebc7a78fa302b23ee427780b91f4e078499b888d03d63f0419f8fb70a1a0244004800d1f5a055c13d845b064a472c237868b0e8620147d9842728923ef4324917683d73ebc1298fb502b23ee40f58fab1bf60c62129c1591f7213cc7d78f4f266e02e47d38fa303c201840b48405031e3ef432483631012200c41788ab22d6024400482a51f5a48647d58375246105667d786cb01923f047d180b91f4e03ec0b482011f7a13fc93e8fa903c201840338b6b1e9e094c0ac82c91f560df4a7b82b923fe3ec450191e682b31b2c0648fc11f4602e47d380fb02d2021c00f90ef25360562129cf4f16d61b2c0648fc11f4602e47d3816904023ef427f81e11f6a094c2c5801d00a222347d98b2d08263eac22d82c90d161be41ba829486c72dac8b642538d9603247e0927d1f5203ec042808705360b24129432d817251fa0f5c0b91f4e0cfc7db844903d647947d7832d1f6607fc345849f06310cb6033801300a23f441178527063107fe277846f253907ae0f580b91f4e0cfc7db8faf100a02e47d38fa303c2057c2778065266e004c189840522ee479c0ff8649011e06d48c48fbc83d707ac05c8fa7067e3edc277808b289202241a78faf01a23ecc00f91e508de21dc6a743199f6a02e47d3832d1f5637ac34b8fa9289a47fc4158318865b02e47d3831309de019499b81eb065a20bc7d181e1080a1f7c2078926869f13bc04594490112033c7d9801d08de104c149868b08a90cb605c832c862f02e47d384ef0a1a144c7db8fbd067e18b43248edd1f7d09fe7da8fab04fe3ea411483171f8237a4a258f4523fe02e4415832d9f4e0c66202916a84ff0c3c032933709d637ac7e0850d0a263edc7de8093082e0f6413f4317861e14347db85131f7a0f64049933709d627c47a2803b200e25c40f28fa685d33f042868fb70a263ef41ec84170126019499b84eb046e3eb4186827f9962479c8f28fe708a509c67d7875116d614442848fc11f6e09c411782371f523eb415a93b484e314247db80930a1e3ef42888fc116d6004c149829b196207a47a280b91f4e1f747d141e98926017c049831309d64e444b893c3006a1064894419fa73a3eec248850f00be399c7d7819f08da16045748fa3277e17b43e187cd0f8e1f9443d8271053609fc14c832d06ea3e940ad80c503da3ec40f487f71f7e0cd44b48fb284ff4cdc193832106523ec47d68fc103da024444e4271852a0a4c1ba832702b607b47d8419fa73a3eec24893370062104420c84211f663edc276819f05364f846cc8fad1f821d3443a419f88323ecc01e84211f6e4e747dd84910a1e4cdc03c8b050e9a3f04194819e84770efc98e41d59f5a3ebc0ea8fb104fe3ebc0ea8fb1080605eca3e81f306ea2dac0368013080e08ec144828503162a0454883c11f4a06ac0da81ff100a202441e882f04e20ef20eac17b28fa07cc5b5806d00260c9c1c2838303aa3e8c0c5840505d21efc477828912050ba61ba87c30fca05541fa895e85bf0a247d78405057a05eca3e81f306ea2dac036801301320b7c1748fb1070a0e0c7d1818b0f7e2a443e183eb0fca257c0aa42e985123ebc16f840502f607cc03683db080e062c54842df85020a141448405057a05ec1ba8b6b03aa3ec4188827f05d20bcc8dd937f10563ea43e3883d24a601f41de86db1f7d09fe0bd947d06ea2dac1df931d10a647647d141d5880a0af40bd947d03e60dd45b5806d00260e141c18fa3031647644178841077a09c47d681d50f7e1f0c3e487e5100e46f452794bd1f4909c6345840516d6490c47f86d51f52494c7df423b9f5e101415e81f300da0f6c203818b147507a603685ad03021e640c88aa6834b3ecc01e8491054e1fdc58293ee833f1f3443d84ed21f63ecc9e1803d160a25f43a287431f8105f623f848b1169057687e8fb282b32dc47d5414f80760c4c5b593f500f23eac3e1806924020c4c9d293f51f5a1c347d541138d4e1bf2080c0fd0ea6141c93940c99f5e3efc3a985070a2a03249dc80fb1f4e3d140808fab02263e8a08ac38f0f95044e1be88cc8203033c08040c99f5e1d4c28380c91f76056408a80dd01323eb40898fab0d521bf208acfbb00ce01ac7a28191277e3ed423f88f882270a947dd8b6b0ea6044c8dc814f0f8610147d380b90229044e08991e8829f0a941878b6b029d05665b5830b06560c941948fb11f5a3eac1bc83ff054a49540a7d1ff237220ac3e1833905ea3ea493e81159e8a060403e848b08fe3ecc7da810788325352064c7530a0e14fc7d7865b0cce3ef47d38cd903ca041c7d580c902271a2c37e4111994e3d12083c32902031aa43a140c996d60c3c9e88df51f5a3da47a240bd86124e62041c1b31f4901de24093a280e707b47d1406f80d21c347d687c310d6251c06e83291f5e3f043a584f90631009e7a280bd018a031c0378947004d01be0349364804f3e9c7a28faf004e13ac06e806f1f561e9c4e48f4502ce) (q (ReplayFast.packedGroup 6 0x3ecc7db8485151907ae0458fc11f5e055c7df86bb1f560aa418780ef01f63ee43a880c081df022c7e08faf0a22002c0ab8fbf128e02e47d3806701ba0c2c194832506563eac7d68fb1055208b4077868b04f247fc41594f908ad03be05c8fa701163f041958fb1064a3eb47d781571f7e0ca47d582a9001603bc7dc875111ce20ac8ff925503870e047d1408b8016055c7df808b0d161a443478fab1f6a070c7d48d63019e05aa0e1c1571f7e022c3478fb50d223eac345800b0386033c5a582928387055c7df800b01161a2c3478fb50d2205ac7d5418f85ea0cf20b5c08727422bd2077c0fb0a39022e0778fb902ae3efc0458fb50016056687b8fb308e6002c87b80fb02ae3efc9638fa910be2c0a077c08b1f6a055c0e1408b9f5e022c2848fb7012602e47d3850f1f7a07942818fb90c92055c7df8749266e13ac068872500160c4c3ad80ef1272149452d93c281df034400581571f7e0ad422b408b82ae3efc4268faf01de3eac05c8fa702b23ef40b58fb103c6100c0458fb909e6063a045c00b01f6022c0af8200831f055c7df874b0e4a002c7dc875b127624e48cf416b82ae3efc3a587250016251c05c8fa7064e1fa47dc875b28fa278c279816a82b3055c7df874b128e36dc392800b01723e9c03384ff03ca05647d8832701ba03ec4f18fb90eb605ae49d8405233d056627f8b2111cd03be0ab8fbf1b6e02e47d381591f7a07940b58fb11f5e2dac3a580ef11cd05ae27f81571f7e02e47d382ed1f5d05660ab8fbf1b6e02e47d38159018a078c0ef8fb11f4a2cfc626415982ae3efc6db8faf16d61d2c06080ef80c6251c03380131056209c8ff932f04f251347db82271f521084027803280173ebc14d81571f7e251c05c8fa700ce2dac0058fb901f603bc28180dd061605647e0816b058a48f47d5815f00c61a44202832d031e1a347de882b105e13fc8ff93310fbd05ae0ab8fbf02b23f043a5894700ce002c7dc80fb01de140c06e830b16d60a6c05c8fa71f5205ac7d5870d064e0a1c2038fad06021014196809105ea47444a191ef0e5630120b5c1571f7e1d2c1858b6b01723e9c348822904f244fc8ff82f510563eb447383231f6105660ab894700ce002c7dc80fb01de140c06e8329059e02e47d3894700ce002c7dc80fb01de140c06e832b1f62078c20183291f560c947d6822d06160a6c009923d02be0de440a8277132e3e9440b81b510a2042611d81aa81df002c7dc80fb16d60a6c4a380b91f4e019c0098fb5021203bc0ac8fc10a0e0374194832506563eac7d68fb1012208b48f4840303c6515440b84f509f6201c7db8fbd040606d4a5d88151f4905660778fb500163ee414d81571f7e02e47d3874b0626056415d926902be08047de81e501824f2c1b1415980163ee416288bf1f5503be0058fb91f6a2dac14d81571f7e02e47d380ef02be07f49348fb308e6104c0ac8fc10d1a21749d1415981723e9c0fe8643021203ec5b5894700ce141c06e830b06520c947d58fad23d247fc4158b090681042607d81571f7e251c03386930d1e3eac7e08329240503be7da8fa316d602e47d3840501de3ec42038159058a04247d441599f620dec05c8fa703c20a6c0ab8fbf1f560e1c349898129a63a642258cce81df02e47d381e100163ee407d8b6b0536055c7df8067140603bc7d582cf23fa1a4c1be88bf23f64712077c06701f6280c14d894701723e9c19387e901ba3ef428387dd1f81002e5b5829b02ae3efc4a380b91f4e019c0058fab058a3ea42028fa303c205a40f58fb5181603bc0ac816b1f823ec43248081089907ae0ab8fbf0ea22dac05c8fa703d608144028809239620bc92188e706861a347d68fb105e63f0411b90dd273238647d241eb81723e9c324818f1f7905ae05c8fa71f4605a420281571f7e11e42078a8282b311e4277820510163b72005c00b1f4503065b580b91721002e1878b6b0536055c7df80b91f4e07840058fb509de11e4a15400b82b202e47d381e1061e018c0ab8fbf0ea22dac14d800b01823eec91c84ed09e21ff2060c00b01723e9c0f0830f00c6055c7df875116d6123c88387f51f79002e05c8fa703c20c3c0318b6b02ae3efc04980c100163edc210850903d63eec247816b1dba21dc95191ff0b024a9413c41eb81263edc284842101723e9c4a380670026399c8399127088e44d42cb868b03ea3ea4315942482b302e47d381e102ae3efc32186490c963ef47dd81590126023c0608fb71f4a142c2fe86410b021664a518fb482b302e47d386491f7a0784187806302ae3efc3a88b6b053605a4202818f06823ed4942882682af02e47d38fa300c207840ac8fb9266e055c14d82c905963ebc7d58fa902d23d3c202837d29ee205c8ff91a7225e201c415815506c60d0400485170fbd055e0ac8fb9266e02e47d38fa303c201847d78f4f03d63f040ab8fb50d4e5354223801f098e3edc0448fbd27aa1924401917682af02e47d38fa302d207ac7e081591f7202e47d3833f1f6e14347d1801302ae16042c58fbd04a6023c7d294bb0bfa4c54320425382ae02e47d38fa302b23ee499b8faf1e9e13bc0f0806123ce4794129827b147a0d3c8a38fab053a3ea213dcfaf1e9e3e8c03080b91f4e07840ac8fb9266e13bc8f391cb1156200c0ab858b1f7a16040f58fc1067e3edc28691770c86) (ReplayFast.packedGroup 6 0x1f0c3e59201105e4e9490e818f06720f7c39488aa817301dc1908fad06523f047d78b6b00163d1405c8fbf05821d2c0a78fa923a2063c385882b1f6e1f1c6f293191f65053e7d7807706523f0405c8fbf0e960c9c7d883211f5a01bc0058f4516d637947d993190f9620bc398406f845e3ebc0058f45058201dc1908fad06523f0406d80d300d2004c7db870b00de4c647d9805d006610647da84810d1e2ea41438dc2817301dc1908fad01220c9c7d883291f820c2c7d7800b1e8a02e47da86af088e3edc27c870b029e0b1ca8483751f4607b48ed414f9f5a2dac0058f451f520acc1ff881c8173080405c8de51f6d02e603b83271f620c847d683291f823ebc5b5870b01720a6c16383ff259902e603b83211f5a0ca47e0870b040207d427e83271f62036c7d78b6b00163d1405c82391f524b34412814f08061d140ab8fa6847308bc02e91852a11080603b83271f620c847d6830b1f5e002c7a28fb3007a11d4100820396d6002c7a2829b058e01e47d487cb07fe0bd49c1420180163d147d9847503ea01dc1908fad1f5e0804a8493b11f5108060058f451f6611d403b8329064e3ec47d782bd07fe543c5c341f580ee0ca47e084fd06420c9c7d8830b01a601a47d78b6b00163d1434586ad050e0a3c14581f51f6e37947d9803d082611d405c930883eb3f0427e8fad0122002c7a2870b01722dec5d484751f6607d47d4830105ea2d3a0facb6b00163d1402f80131cce0174489826904ce0d4c1798b8107fe0f848d040b980160af47a2407780d23ebc0058f4501723ee48e78fb703ea3ed415e807683eb02e47dc80690a06168a03bc0b91f7201a403b8fbd0a0a168a03bc0b91f723ebc0058f4500ee120423f8fbf01923eec7e08cb10626105c27a809316d6002c7a2805f23ce47940fa88e31f4507d61898b6b0126002c7a2805f0fc221c499788270f861a2c9298fa926c207a60af880f0626199c8f983fd06821d143938537098212a203bc4f5012602e47dc80691f5e2dac0058f4500ee3efc0648fc1062632c43db89710d1600ec9298fa880ef105c7d78b6b00163d144a380dd0a0e3f04347874b181201dc41788b710ce1a3437b87cd1ab502e60348faf00163d1405c8fbf128e0b0424980dd03d209c47da8c0b1f820ba4289850d05323ef47db837519623e8c2c583610d3a000c43387cd01dd07a60058f451f7e124c7d78751058214545b5801303ea3ed435d850f0a123f043ad8fbd1f6e2eac1418cb103d107d634584eb00163d142498faf0ea20b045b58c0b1f82144c2868fbd1f6e492443291e510ce20bc43b87cd1dba44dc9f286431f4e057c11283fd297e0d0c7d6815985e6455205ccfaf00163d1405c8fb502b21a2c3548fc117c20c4c3a681eb057a001e5b5800b1e8a03bc01a80070076231c7d48865045e20bc13382f3067907ae3a684ef00163d1423d8b6b0f861f348d9887b0c4d056605c8fb51f5e002c7a292531f5200ec15980ef0f9620bc81a815905260ba4a14415981723ed47d792531f52002c7a282b3007603bc3e5882f206a3f045b5831b0e8a063c7d6815921b1063e186818e82b301a40058f450e1a0b7c8038fa681733ebc0058f450d5e067c7de84f101723f0411c831305320dd465884471f6e024c8ed8fa281731abc28880b882af002c7a2847f0a7e199c7dd40ef88f63f12060c4f9090e10543808874817301ac06e802b08cd022e8c88292801b12043d9400b9f5e03047da800b02ae3efc00681591f71003600680ef0d1603047da808b1f82055c7df894700ce13bc23c875103ea0ca406e850d062e3edc43b84170b4100360ab8fbf1f5e0afc7d181eb1f56055c7df8faf01f63ee40608fb508f213bc06f80ef0d16019405c8fa700ce004c0f082011dba21dc43991e508aa07fc00684171f6622ac7db80510b123f42100c0ef01163f0407d8fb91f5e037c34580c11f6a055c7df80b91f4e19247de820106224212100c1e108f213bc0328201236622ac006845484031d4491b41eb81823ed40ab8fbf01f63ee423c84ef1f5e037c077868b01723e9c734830f040103be0608fb502ae3efc05c8fa701de3eac34981eb01be03ec7348faf1f720c3c2778479040351f488741eb81de07ac7d781f59f5603040458fc102ae3efc4a38067055207d406e850704fe3ee20fac1571f7e0aa40608fb50d26022c7e080b91f4e0c941958fad1f6247a489e88e683d703047da81571f7e03bc7d5869301163f04005894701723e9c0338faf0ea20aa47dc850701ba0cac7d88403080e2e52077c08b1f82002c05c8fa706524f846cc8d6328fa3eb400e8fa9010e02440608fb500ca055c7df80df01f63ebc7dc830d05ea0ad42778c028183022c7e0800b01de07ac0608fa903ea3eac5a58d9883eb055c7df808b1f823ebc07780fb1f721d440608fa9056a02e47d381f510f220bc4738fb110ee47fc0f580cf16d61444733830f045231941a0833d04ee3eb41fe82f306ea456c1fd846b08ce0f2cb6240c183d6055c7df8faf01de03ec7dc8751019e358c7d5830f055207d443c882f018107d60f581571f7e022c7e08faf01de03ec7dc875116d614440fa846683d7055c7df808b1f823ebc07780fb1f721d445b5894700ce004c34586bb1f560c3c15481eb105620c48ff887b04f2089c1148fa9009e00cc0fac4190842)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7847d393b903de3ef40f38fa51eda002406880cd0196002c7a280131cce17ec00780771f661fdc19a407780ba10640198227046609e42cf868b2555003e0038fa303c23e9c9dc81ef1f7a002c7a284870922003c7d94071800e3e8c0f08fa7277207bc7de80df00163d1424c807d1f663a842488fb5001f4adc7dd40059f5e3db47d1800701be03440058f4500be22ac8f3919d29361f0c8ff80050b0201f413c844f0d1622ca006cfa3000e037c0058f450122023c05f8fad1f4a52dc40c40099f5e00340058f4500120acc15380c11f5208bc7d54009800e037c0058f4500be3e8c7d881ed0012479c8ff91cb1156200c3e180d100e63ecc03b8fab07021b1c8e28331021202e43458071001e03bc1978fb50b024aaa03bc00d1f463ec40f6800b1e8a017c00380df001222ac3e180731f6601dc01a803b1f5204461178007019e0334065800b1e8a004c14c82910d1600cc7e884191f6e0b1c7da91ad1f7d01de7d18fb103da002c7a2805f000e037c00491dc80e7002c7a2803d00ed00260068fb11f46001c066800b1e8a004c0488093000200247d68fb700e63ea411889b11f66030403b87c30fca05b49814109870209da060c007019e002c7a2829b054e0a447d54077800e037c0058f45010601d49dc880e80e73ec40058f451f4605b40058f4500123e8c0f6800701be0dec075400d9f463ec40f6800701be03340058f4500260dd40068fab00ee024404980091f5a3edc11b80c11f6626c47d4807327723e9c7d7816701d501ce00980911f5a08dc0498fb7000e03344d88fa9011e3e94004800106ea3e8c0f680df01a2002c7a285151f5e03fc07593bf00e61f0c3f2832f0b021f8c7da86951f7a19741f1407380163d14159800701be034403c8eb300e503ae0aa91ab26c103067d78077011e3e9400483751f4607b4003800b1e8a004c06093b91f4e059c201815524361fb40da8853021103061ba8fa300163d1406087e502da0552060c00b1e8a1f0c15e808281733e8c0f6800701be002c7a2805f00264ee47d38faf2476100c4cd8fa5248e293a03bcfa303da002c7a2837523b63eba039cfb509261292037c22f122500361378386800f00347da8077000e143c6694007801a3ed40058f45000e3eac03b8fa303da3ec403593af1f5a01bc3e191b912b101be039806f1f7200347da800b1e8a3ebc0038fab054e020c2c6407380163d147d780071f560a9c0378fb9001a3ed403580731f624ebc7d680b90d1647a48dc87c301063ecc03b8fa303ce07bc7d28fbd012e16742cc80dd01d61cb205cc0731f6201dc0378fb9001a3ed40058f451f5e001c7d58fa303de3ef42cc8fbb21f60692039c07300ed020e01e84871f8901be05c800d1f6a01ac7d780071f560c3c0058f45054e2dac02f850300de03244a380dd064a3eb4048808323ce37fc3e3868b26320572041c06f001a3ed40358503128e0374195811080df00347da850300d6002c7a28faf000e3eac1538b6b029a04449d78fad01061a2c87e8fb3007a030443787c723fe01d40379254818300347da850301061a2c233841101823edc7e0806b029a04449d78fad0e1602e473384a909824ae40a88fbd03ca44047d341518cbe51fa0a7c1e11f4d020e0608fb71f8200347da850300d6053408893af1f5a1c2c0038fab045a02e47d7830f00163d14153801323d2204c40d91ed10da2154170872f077e1d1429d84c1095617ac0ce8082829b03047db8093001a3ed428180b900d63ebc0038fab061e002c7a282a716d6053c6ff814d1041053e7d780071f560c3c5b580c11f6e024c0058f4500be02e43f088711f824cbc413800d1f6a140c153885b0d1643f4233817d1f6610447dd803d03d246720a6c0b91f5e001c7d5830f00163d141538b6b03864712088c0731f6103060068fb5088e1a2c003800d1f6a3ebc0608fb101723eac1878b6b224e16049f68fa2818300347da8503017201ac0058f451f5e001c7d582a716d64ebc7d684470d1637948f493d11f6646e401e87c310b2122c7dd907319a5003600680b9818a01da006cfa3001a001c0d0406f829a3e8a006c0071f5601bc7dc80b900163d147d782a7061e09f440d885500ee2dac00680c91f8251f47d38fa303de3ef488687450e6502e634b869301923f0203bcfaf000e3eac005811080df11247d780071f560c3c0058f45054e2dac6f4827f08f613bc7e0806f1f5a026419280dd1f4601dc474805f1156479c4b892b10f8647fc002807d02a209da037c06f1f4601de0098e6703ce07bc0f08fa51f7a3e9c3cf81cb0bea06b2037c0071f5608b404884ef00163d1423d8faf061e0a9c5b5805f1156479c95887c323fe01f413b81511f45001e7d7800b1e8a01dc18583291f8202e47dc806f1f6a030434582bd000d03060058f451f5e2dac03b830b06523f041908fad064e3ec405c8fb900de3ed423d814f1f522f8411c8fb3007a0af400581eb1e8901be05c8fb900ee0c9c7d883211f5a0ca47e0830b01b63ebc5b5800b1e8a01bc4b486af1f66111c01e84871f6e080c060406f80ee0ca47e08faf01723ee43a683271f620c847d6830b16d6002c7a28fbf0eb60b042498bab029e0a1c7d4844700dd07ae07787cb07fe20bc8b5400780163d145f0874d03d6001a0abc19f1f79053e048805f00760acc17a822b00f2) (ReplayFast.packedGroup 6 0x320a15fc6730da21a6215dc6372a223292047c08f21890ae62a68de125650a5e02e89bf04d506fe09181be852b10f42218057223d0a2eab9956916ca0ed4639415baa9e056c67083ab1a55056e1c983991b190236046805f01c251ea008c0e1006e01d43e187e52366023402f81ef09f652bc2c5919d0022056c13a845a84ff286409a918284f71e441c642798a0e102420780fd252109de13b85bd2bc109de13b85c10b9a365a13bca990b662a6a138c6190aed070e2b981c28123024440f42538cce490211dc2c325d108e61a4836881170e2c1c68327011508de166822d864e0a62115c22d206d08a63898c1484070d2c46542018c76183ca0e41f593ca4b620f5c4ef0a4507a62a28783235d07963c6863903ab1cfc3d4419d80d65b420bec17d033a2ec20e1c05b26a2110a0d2d2e908c9068600e802d0285067e19383fa833b2ebc0be842f1749060602d912282ff0bec17b905c82fb2e745d7417781d24bb42028e0082e31e343d64165a53e1eb20aec2b325fd0566065822282af043ca8641558b7a113cb16918a82a30d444e18bf2829f014caf8414d821606b208ac0f500a602d2088d2e908d1001e00386d702221b9c36d8e3282231b5c71d86d71c7d04260c394a481df00b400d82668113013c04440eba88e1e7a064d19325b1031e1a8813506e1031602c804f032103061a894ee817f00bc00f8140817b026c03483291bad02e604d8a64801300247ec8fcd05ea3f4a049c0931fd205dc7af409382ca05b47aa408f953a121c7cb407795de327c06e406f80d201ba039c17f15cd01c62ec9368804f186ca8c401384c204fc1b8400f81ee02ca006ce0702e206047a5400b837a4752004c009211a0be4832400985f60bdc8304007a9d237143668dcc800b0e6463f400180260dd40078fab000a3e8c0058f45001a3e9c0b38001018e001c06f8faf01fe0c4c18680091f823eb47da80c921b210043458fb72626379a009c00f1f5600147d1800b1e8a00347d381670002001c06f80131f5e03fc189830d062200247e08fad1f623ed4064823709024f9401387c3251e3e92013c3cf279e4e640d98611163d003e8fe8000801b00140008faf06223ec41868fad06263f041878fab018e030c7d1800b1e8a00247da800d0f860b749c3400d800e4ee40058f451f5e00247da847b1f46037c1f2400980020c447d8830d1f5a0c4c7e0830f1f56031c0618fa3000e037c06880cb00163d140098e670d7643741c18385217605b42c087bf270e1f0a000cfa3000e037c0058f4500020314004800d011e4ee2004cfaf00163d1415380091f550036000800b001e3edc7d380271f6a3e8c7a2800d1f5601c43e187e52372449c22385810d164b44467400f9f46002c27c84f7001d01c67d3800d1f563e8c0058f4502ce001c07f8faf0002009c7da80df00ea01cc0018fb321fa53643458581275244bc467400d9f46002c7a281671f5e01c400080271f6a001c06f80cf001a3ea41178a27251a3efc7e0880d00ee3eec4158495251100367d1800b1e8a059c7d78071000e037c06793610f861f2c900882f01263eb4a7c800d1f61024e3e5882f1f5e01c400080271f6a001c06f90d921ba1abc7e08fbf0e96056419e40099f5e00040058f45001230ca047c08f26c901c6000837500e23eac04984f11f7a14540138fb5018a3e8c00380df00163d147d780ff054e477c40c8599277d024e7d1800700163d149dc8fa7119a3eba038c375004e3ed40628fa3000e037c0058f4500e23ea40478fb927723e9c7d7816705664d8407591d903aa1f0c9d6882f0fca056c2c092151f7e024c5558fc08127001c0478faf27723e9c3a588e726f23ec2047c0271f6a002c7a284f109e63ef47e086bb033d01c60138fb5000e002c7a2800900e20a240478fa7277213c40ab408f80163d1416f81d480ef001c06f84f30d1a4ee45c54071800e033c0138fb5144e3efc004822f00163d1414986bb1f8213cc40693b91f764efc0c684951479009e7d18007001613bc27e84fb2772003e7e080271f7900261178007019e002c7a2829b05263ebc1608fbf144e1aa44168fb4800b002c4c28f448003002c7a289851f46002c7a2816d1f4600140a7800500e21f2c41787c323663e8c0f78fbd03ce3e9400480011f563ebc00393b9001e0e0c1c280771f6a023c7d480931f5a08dc05e4093800e037c3fb818e811f001c9dc80cf019a032c0058f450026399c117806f1f6607fc345829317c21fca03bc00727723e8c0f78fbd03ce3e940058f451cce067c2fd8c12801f001c9dc800500e21f2c45b882f0f8648047d181e71f4a00240008fab1f5e037c067800b1e8a004c0078fad001a3ea48cc94cd058e1a2c7df875109261bd4390833c801f4f3c107939a801b08ac9454005801200047d580051f5e3e8c00380df00163d1402f919d006a000c01e803b1a163ecc7d48375022100160098e670122024c0478fad1f6e3e941e781b30bee1e7a000cfa31eda00047d48229000a1f0c8dc837d04ed00160008fa900163d1401d8f6d1f46001c06f816d00e900060058f451f4605b47b6800701be3ebc00683fd022a3db400380df00163d1403a807100020012006cfaf1eda00247d1800700163d14006800503de07847de8fa7277201c43e187cd237221ec0078fb51bd21fca007c0071f46)) (q (ReplayFast.packedGroup 6 0x8bc17b83bd009608bc134869307ea1a3234ccbb71bc61b946ed46958d2a1a646b883a317191a661cf839b17851a565b98d0d076a3352349c7950d1d1a46095857a8d1f0d441c5468daaba0c12344c55b0ab200ca32cc6591a422de41da8cda8cb319645e786818736361232cc3a3073e2e4a327d5d31ab1192e2d985c51781192622785b12161191e3d6866b156a19a2322c081042e03fa213c427152a0ec463a44278756109a31cc5350eb118b686c82cc83bf18b40ef81e7200918b681990008c5718ac80581df200518ae0f381e1207118a612d83728c4f058c0464315a1ce09b41c4416b85920c54357803102d6033c1494099813254721e6c3cd105117ee23d89ac8bf310242078215252117de2e485c5181d0bde04380cf052106ee1be9020820b42547f082f72151028e866874b214d00fe01f80e305ee04140dd80a28b77160455c8db90b762a9a2facab9158236a42e88e0a8be31dc43ba86c08bdf1394a6584e08bdb1e4431987ac8bd70fe426245e18b6e1524311888e8b9b19cc21994088b834fec8bc45a383f2171c8b841bf908e212444087ff113245e40df86472d1d168666d871f19a1167e05391d3238116762e291788b2f1bec99a458dad1e228cb8045898eb21bf22c3c0f9258d14ee00c939e8a4f0f742844523805e007c0a44521802e008403393168a3b1ba43798d468a2f2e4c3738b868a13066c2a39205078913ee88196e90b4d13de02e928689d7095412e803289a703849fb44c78a964e1208ec4c7173e047408d8c9c898f2adc519812314dd12de1ee83c489675614a0144ad9052457c0d544ab8e323242253cbb10e322ed2252cb250e26230a250d5dd1919127e54f871315450e9e5e78d85074e32f224ccb0709d1125eae383ab2a3d11b61d58d5688031c64388840088d318bcb0b445b8aa618eca0644599a3e1c4c69344579b061c4c6c4445588aa2b3c3898ad288ab1c643888acc88a755741804451a01e2252226d40f0c01112e2b493fb047111269fd8368884f0edc53644239b0655ec65d43a987521086aaf8b30882b351c63f83ab1b8110066c095d701210fa665d95391c750ea66c28ad1075232f21f3c7710ed61ddc5fe43e5aa7232ea1f1cc530b9e31221f0c63f27750f7e3ba87710eee08f4aae8fef0d810f660d5860687ab4d5c71243d3aa7e38b209bcdad0e2636aa095c12b026e00ca1e8c47913dd081e25982068793086499143c38c16404a1e0c615269d0efe17f8cd6877b013c61343b3830e46fa1c7c61917d105d6305817487071764a4b43818f2627fa1b1c6152865073e3069354822b073c08a43618f1e55ba1acc02b20510d3e1fb83d086871df44bd431d863a128219fc77d21450cd613b960c86634f241d9432f8dce569a18dcff50636406a196c419084615f218dd4ff20f10be607a932685eb31ac657427580b24602102c1e102d20812139c141028a016c82840bb82da0df4155926501764b12100c6150ce107f603081ed0fbd06de02c826a83331dbca7e408f811e2a7423f847708e23e3a047c08f0332122c2418f94833342d42488f8c811f023c85b4071827201c2048ccc52ba233140cc8ca50f0606dc65985b903fa024463985410c420e7c62c87910f5a33140db8cb3033232942dc809118e61e0c3cd82731986080464188dd116225d44bb839f18b21e441fc8aaf0a661d6465c87250e6a535c65f420183fa06dc6598cc5033232942dc87830f36237c4548c8f2d22320a0ccccc5012231cc13a8c83033229ac1cf8c592b9a09cc661897712ea1e3cab783f901ba33140db8cb30b9e14cc3ac87350f4e32e465f820126be57e46568c9b11ae151c9bb4275836e32cc1398cc3232a32fc662878f0f5a18840fe9211190507f664181b7196609d464d8cb903fa024463981fb15e63314b0c95cb08661b9c0f993950162045cac983091106221412188af11be1d7c3444275812231cc0db8cb303f6597c57941fd812231cc0db8cb303f62bcc0fe8a6b198a16e42e28be3194909ce3a2952883333314aa98091aa5232e417a8cc5012232943c181992832509c62c8cbf0ce657e446b831b04063dfc6304199a30e18844bb8975036e32cc6628091194a1e0c32788a711b21e6c3658278812359048c38cc5065a31643c2878f036e32cc17980910eae1ea436586210a810246662832d18b21e143c781b719660be4579897312ea25dc3928735269632fc06f86730d9e57e446b88dd11be211445888a90d361a64327827504e613ec31096750f5a31841ed83c50696066404883c2865b06dc6598cc52832543c31087350c9e32fc45388d92bf109e63ab82790eb90c6e2a2831a85eb0bd464142f9881233141f88c59074a0be218dcc9b0a925844656431984623fba18bc63d25b90be6b578a6a85eb06dc65985cf19890bb63c8835905bb0fd41c541c382be070a0dbd5292b9a06dc4ba897705d20b7453542e9857614bc16fc21715750b766629553036e506462c83a5271e29aa15dc6152c4506de0db852f2b9906de3ac81b705be16b466286210c6618dc39a8cad194a32fc2a482e105b906de66286210c26185c30a860b0caa196464d8af3191e32b42a38637194a16cc17082bb11ae21fc449914f11da17bc0db85f085c31b2c3ae42df92ee25d43388cc50f424d2c39e807704362cba16ec2bb2d92) (q (ReplayFast.packedGroup 6 0x19c33280d7022e06ec1bf89fb0bbe1f34169806900ce24a44e589cd05aa1e0c3dd938c86ff009c010801723d61ed20ddc0d7004e008400b81bb23d61edc0a141bb8376273c38989d2837701ac03387cd004e1bd406bc665004601a4033873113f61f040c8818b0b5a177c0f980d712520b54365841f13061e142a086210ebe0dbc1cc895c81af1f0401380670e6206442ef89fb0cca008c06b945d00ce062c0f981910b5a24841cc891f06de3e243af862106fe484436581ba81af1f0401380670316082c0f987310322177c2d689fb0cca01a416a86cb28e2170c06b918306de1d7c1bfc6210a821e143d940d780d2019c16a86cb13f61994013837f01ae1884a2e87d92a8e34d42a047d9921e0e6448540d780d2019c16a86cb0cca01ac06b85ab0a861f641cc9547121d1f664b089530f0a1e6c46b887f2c9225aa3e0c73100d6019c2f4800d0f9a23e2398c66500ce1efc3e088f91e9a003432e87310bca035c818895c8f8301ac03387c10f9b51c404747c18f7e009c8f5873111d651c42e147bf804e019c10c818a8e63009c035836f081e1ddc3b8821916561792332c02713aa27b4a38873123d6246c33280270042005c3dad38f02851cc6035806713aa51c404780270bd21cc4b57891a8e6327b4035806713aa51c404780270cca1bd6889840e8ccb008c49e85c3024625e40cc86f68b8701ac0338f511ff63fe423a8f548047009c066806b00ce1ed44ea866513f6008c204840f0b861bd428f8519143e276c3ac86190c3a236c3d389ed28e2246c04785df030a1d7c7a8836f024625e22e1c7b50046009c20781f30f3a19944fd89d50a2a5704a30861913ee27b42a385c30ca6229443f964914151bd637a806900ce41bc1558f848ccb1ed44ea802700d6019c011948d081e198c332808e80470a6c01187308f6f176c32447b58746107c3d947b18bb23f923ccc13d26921ddc2bc4023a5e6008a14ec29d1c9d1d7e035949c8047005c01182688e9f01a454447318e9e0aaca2f46f580d2019c15e875e8de711d4827419980d2019c0cc46ebace625e2324c02700ce10a610c8192883f5174013439d8c1a4dd218dc13d0de5089605883088377528449a419984b60b3206bc06b00d206649b740bb827a5a7ca3640278176558406b839f073a260c4c7842d0866009c4c440bbaac20e7406b839f130610a405d85ad044a0ed4490898f00ce06ec013898906361c7c4c3841f022e15a444287210e32237c4a0899f2316070437d8994883f03340338017031618a4111841f0166199c274431b84821922013d561073a089405d8429019a019c2ee85d902721bd40c58777004e088a0ddd56101ae0e7c1ce842901760ed4490898f004a4aa4314864881af55841ce8225017610a406b8025002e26844ea839b127a1bac1fd89a907ba1ec43cc848108ea11ec0dd87b50636113c39889f2863701a40338025142a1bec954818b0e660c6a3dac0690f6a405a375c3530b6a1bda1cec7b7085102ee21487b701750b4e16985c90b7a277a169c9cd0b66272a05dd56100ce089405d8192844b08941cf83b711e908964d0839d120d02ee0f982250852019c0c8820d027202ec31b93bc817710a4ab080bb05a60e7c1da89210b6a263c324c72112810b4e05d8117044a10a43be9561134227544f9891b13da0e6c2a285b1127a15942da8887129e20040e280a121c6276a05dc1170852558406b806b00d2019c1a9930106d60fec16989a113aa27cc4f689a90b620f7481d90670c923e2c83d901d007602ea169c06900ce0e7c1da86eb1306262c4c489210b7a0b4c47687bb8d961f02112c42900ce1edca379561019a019c1128073120e0e7c47a47b78f22518a3d8c06b00d21ec23dac37d20e91ece4c7871313311ec659490188f3301a40338f7906fa3d723afc2a51ef51d3e033945f053e1d261528f728e6703640669272837701a40dd907c8e631764221472f8bce01ca37ac0cd00ce4e2c11191c303250f262be80672d2e0f242ec85908afb4e241b989470c520d5c2be86f515851bde6bc8a0a8deb1bd44a2871714091bd6389872112951bae3c1878513151b7e61e87231bb115f631493890eee0e3c60f432d865a4e243bb813906e61b7c37a857c8dbf0cb430c8c1e8da71bdc3698e350dd6371a369c6df0da6370237bcbad179e1b445e943d187a23e7c99c90c68deb017497d432d928e4e241ab87770dea04e41b9917b04c200cc1c786f7065a186c2048373081e0854aff86f906091bde3bd93890eee1dc43ba894702720dcc31486f70e5e0d5c37a82610eae1ddc019838f1bbd1cbe4dc813906e618a43bd93890eee1dc43ba89470dee0d5c37a826100660e3c963840903162ad43ae8dde8e5b0cac204472b8eea1dc43bb86c52da6259a37bc7070e06103c20482150dee5102394c7070d891c9e1638a408e1b36f438b8c108df30c8c1f343d1a90a0f447cc46f78e6e4a4237ac35527111bce30d857e8de34d2cb8293048daf2d5c1da8c628d9b1d243a890ae8d8f557418146bd873232ea35cc39919d51ace6208e392aa23902356c09701b91a7634e939729da36fc3798bcc8d3b1a746e686f117b11a76a7594ed0dca2eb234dc47313c11a4e2c3840e8d1b187c3cf4449a186432423790ca877b4b84091844885ef3fbc18242c5858a013c04380cf1ac6) (ReplayFast.packedGroup 6 0x141a985f50efa1e7c307870d078a229c38987b71b6a07ec6608dac8f6f4944587470d8bea128c00284150efa49443cf860f0e191ed63c883f52bce5144614466f802e18dc92685db269614d433747b3802e0d4c3c783610c6e4b5c2ed8df929b64f14337c2170cdd1ec6af3952e8ec75b04002475f87ea4db205dc24126b202ea386c2e71b82351c6d28db1161a10546d581fb06a633041e288a6896f1c4c38c8dc8878b15142d996ba84071c4c6a5417b8c66407cb198604800b1bac00285f50c1e1cbc0bd80050e5e17d43af84b7078a1c3433182e70ec2080c3898f7519dd1d863898da68e1b001439785f50ebe183c9798dc11b7a31fc1d88717153e1c34608417b8c76509c0bd475f800a17d43af8f53083d1d7e00285f51ea610523a7c721140d1a169a980228d07496496b45c38b86363a33fd2f70c09080e3c185450696080c33f86852811080e3c185450f36235c43f82030d06453a397c7330e5e1c4c6e4462582624e5225bc60f0c66509cb0b82bb0432066224fc77d06a2069216fc6230b1904de3b184b6800b08a437585f5000a189416f86e1078a127c09b42df802e285c16f82e70baa0d844dc86f08def1cd4381449f893e2c4c0cd86f7190e048c8bc887d10861024398c3db241d1bde3be870d21c62a9c2d18db8893f1bdc398849e8def1bdc16f8648893f5b3c3868713093e168c6da47318c2a4bcc7ba938f0e620ec41cc8a728e6330d462446f7961a1bdc6d885a3153e1c3600b8a170812103c10a97052696238237bcdc10a8e14bc30a875925e636f439a8c7f292236ec1a4958d22f1189631286eb8ebe366a312c625045308a43864649aad636c2312c4a3078a00142fa86250c92107a370d0eb0eca0894a0982310ceb0bc47f783230f55192631282f30e26372c6a5839f19de0ed439846259b5637046a38db10ab617149288b0d033616343108623284e36941cf8ceb26b207d2259c5ef0166007c89242298e4208a2251c5f50c2a4bcc251841f8e26107a16fc0171f8e185429785ad0ce24bac16f8334894717d430a92f308290f1669787131a6104860cd84a326c60f12002c74f0dd617d409090990d3a1b2c31280050dc236bc32486f7096519262a38f7519e210241ed92511622066c1e288470c9219d46e440059b7e00142dd932a8c4b34bc3708d328243048482c85f50dd604843128719190a1bde1cc8f7519e1189637b877d0e3236bc7ba8cf121c61e142a395bb0f36235c43f85f384061a0ca614437a1d62bda090c6eb0bea36ac6978dc11b7e1c440908005800a3dd467541218a8e13043be8f7524a2438c6758b0d1b621e140cd85c5235e1e6c09088d710fe224ca61968f0be6189421b474f8e9e367a3afc7131b391d3e38c8d9a8e671c64397473197524d6460a472f9b7e1c446de46eb8dd61c646a687191b9a0e7c67887190e42305c1d58c8526b20ed45d546f78e3234ca375cd472b2233ac6df8dc126560eac63f935914f1199600b8a108beb17d46c787131b21198e3898dca8c930d2c3c288bc8beb1c7c2e1c7151b7916ee12d837305ae1676899840e8b2336846ca8dc08ab70eac63f45218756024220fcd4b01220eac6e543c9802e18cc4b1864700450dfe10b84c885a7005c8b241bb8b7617d2075d6750eca54540d480ea833317940bdc78f282d04b62ad81aa81b318cc33540d7802e04ec09640cd851a45fa05dc39f076e29ca049cbcf07622d8a035c6630f3d019e7b1817b2011009e0b681691edd00963c680238c661ea2010c4332019005e011802500d6008406c968d127a024c0dd802713f616b448f851500ce005c0c581f30ca6229443f82d3125a24241cc859d124224bcae0874f22e9005e0c28016804f009c3df91eb293d024e324802700ce0dfc9924021804a009c0498021017647ac06b85e881770094049802103320334333821e8043009404985ad0d9601ac28a8023004e06ec00b81f304321ccc4fd85910f62194c45288a710fe2364010893d121224b49ff879a8043229443f86cb0df602ec48d897913aa27b450581232c49005e0338021002e062ca4f814906ff1ec42c841bb804e082c0ccc40f004d024e013806701264c4406cc06b11ed024e03588f70126009432480d6812701ac29088f680d7009403580250126035e97895c08127024c0cc80250dee5a344fd86cb004e145406c80cd0a7e103c37d81f301ae02ec32940d78b9e17144e540bb914e2364452887f28461e6c4e88a0113d21d84b244093804e009428a8023127a024c4fd89292b82173c9788f53081e24b449781f30a8e194c452887f2c9224c2049c02500d7009c3be9101081d01a630a92f2804b01a404f80690376024c03587b1004a02ec7a685c30cc902ee066965f043d009605d8025002e51cc22040bb804e033405d80d680d706ec034802300d6019c012801705a6179c47b800d06de23e43bb808f0af2186422042d385a624c438f92f112550b4e1e48026812706ec0348023004e275449e83c913f6019c48380930a324bc44ed41bb80d2009c06681bb083e0dfc3d882d30dd50dfe06680670b2204f409c821f0e5e241a0ddc069004e06ec3d8837f0b8619941d8945d12a51996013945d11e9170e1d2839911e10dfe3d88027019a0b4e09e80d6837701a401380cd0b2204f409c80d7843e103a034c02300d6)))) (q (q (ReplayFast.packedGroup 6 0x342213cc6db0dce1af417089470d96346c1cf827910951136305844c8d73213c18145f591161af45ae888b0d7a0b842fa86cf0d7111363b6844c91171af436d86e705c2346c1cc8cb6910f03d418248818c660f343d647e58ef61f9243ec91729023e342428f9490f303dcaff487590ea0e641d28a3690ef163440f836e90eb2d4c1d88a388e5f103c3ab872f0eb921b61cc961a90cf0e645b646ed836618cc0b243d98c160f6235ec2e1000a1b9c376886d1a3e219c00286ed0dce0b84436869d0d9630ec68f85bb0d7921c61cf83a5151d21be20489b903aa1c32341c8d30d0521b6365933487bf1df412d9711024a0f7c1b6486b8732583a433c39f1b050ede66d83b714f5219639b875690c71f043604861874a290a149c22f052501de2be87910c26177403b444d8ee618cc2268022821b04340a1485f8e761d5242ec55710a515f61fc857c8d8718ec985464b8c961b0a29ed16f0a79216e45d8a5f076e319a42ac7150121214e3cb96fa83f728bc0fb81fb158d21460fd9690909f57fc182484d8eae1d74424c7d9081114ae299852b01b9088e0688222896f4574086432f95220ec463842e1909212dc002832f05c21b6c71883ab196e4d6438b8c38896f12dc42482e1109735fc36d800490931b9c002484586a22c7441cd15d2d3520c61d58a688dbb0eac65146078062007c13340b7803602da25bc4b7128e1b2c13c450b9072142c085432f85c206b619781ad065e1b745d24517873a4b8c41c410b8a9a18341ec810b0c0d0b8625b851705c2251c36587570e5e103a170c2e1096d065e0cb8778812720c41dc8093148520c64258a668daf31f46f846c3977216e45dd4359803e0d6228bc4b70e6a1b5c28b83510efa1e5436586c3051a20c433c92e90d7d20c64a3827e8d870d443be8795128e1b2c36186c125d219ec13f46578cae1d5240fc13f103d20b609a82668aff1cdc39c80dc8aef18642bf85790aee10e4095457f8c32153c0cb812b087615fa412c0dd288e4d3228ec3030ff20c1228bc8250a3a145a36bc8250a2e0ed41d586d70dce2d8a28ec3b5076e290c3738a3c8a2f147428b4825896e209414486cb29de1cd42f84825904a12da414d275081d209614487950d961cd4a1388238d821b0c33c92be89af135c6c04733a832144ca8744b78e661b9c25b4821842e1ec2323c6370c8d207e09780328793182c1e4435d86ba0e3225ac6310c0205d4a8b84b52bd120761a88816903755fc6504819ac162bc240bc79521bd205697495ae8e6720543768732902b1a74003879505123dd46c183ab231a32ea16fc19b05bd031e12f80c690270d448c1833106d9203e6bf83ab196d20364068ccf07462e1a406c39f076a2db2405c5550f7d202610d840e900b0d4c1b6825f229a4dc408581428beb17d467648038c164bca263c5d7098d17ce2a385f2840314bc1004801873202423fec43d08551fe602a82688a93188c2a488908beb0e646404005800a4bc42fa45c3800a4bc42e147f780ba065a075c0eb2299148638985208feb179c9bd46dd8dba36ea3f9c61325e515f639e9442865b04e42be832c8603107c18047f19fe61eaa3f7c9b90fb51f962a587be8c8f191c3d447e18f1a1f043bc438f9fbe0dbc13082590eee0e3c33147df819e088a17bc25505ed1f76068821c8de318fc06e44c39f36130c2658f468dd7251c38641d58f1e18fc0ea46e99f4205b48174371a5261102108c7cd0422037407b9314840706841b841ad8dd21b3c5d340eb835a0534077937281770d8437840998c6603aa002c0991efe001204cc6eb0176080c6a34017802e0262356c0170d591f6e00b97068d13005c3444647802e191a348c0170d2117e600b85f8865b005c1964275802e09d2275c01709d504ae00b812a8fb3005c55a427f802e09fa174c01705d109e600b82788173005c05c4157802e055a3e6c01714591f0600b8bf48f7f005c60047bb802e2f6a0a8c01702a101de00b80768de3005c37847b7802e244a3d8c01725211d8e00b8aae8ec3005cad4475f802e52ca3a7c01717911cbe00b95048e1b005cb82468d802e5c2a331c0171431192600b934a83b7005c0ed4609802e3f422c6c0172d71156e00b8d5c8aa3005c61b44a5802e2b0a1acc01706b1128e00b93ae886f005c9e2441f802e4cb2108c01704210f1600b9320824f005c0934331802e441206ec01701b900ce00b8032832f005c2a840bb8176065c20f8dc0832f02ec20f855a81770f14251800501761d7c672839f094902ee05d877d000a1e7c30784a321d6065c331872f09460f1405d80050efa43ac3cf860f032e157c198843710fe1c4cb5f8dac886f005c3c78df906c2229446b839f2bf21a34310970101ba36cc29987350eb10cc63be839f05da10da0cbcdc11b622c346d587b10c4216340cb96692a5d02ee1e284a30e5e001405d86490c121d8c2ea40bb89460f14397800501760cc4304c6090e9d1a36a1395e719d9182600b83530efa1e3c6fc836125e6187c31d85530232509c3d695b3278a503c30483cf024a0c143819544866300143be8dc10f6218ec34640bb8176128c1e2874f000a0d4c9c580170e5e00141b0855f0f1e37e406e80a90612096c97985e906620fd4b3481cb208902ee25180050346370405d8a78878b1c3420f870d0ec21c3433184a305ce) (q (ReplayFast.packedGroup 6 0x1fee269928300011746a4a948a8b7f2f0c2278bd28b6f16fc2e885b7158116fe56585bf1c151f768d8808906e5028e05190d1215a1d3486547bd8e262b423c2ca4b0e422a7a0bdc60b02f51b3e5608e0b03f22c8a284cb331a7234842848e1e8d7b22cc34ad5b5081d18d62878465040e1902312c713179917b635a838c8bd744e4ada445788ae0dca229c6292e22096c22992c8897f4b9c25f91250fba0aea1fac7910c160fd431980230cfe143425c817b0b8b00bc0d543f587ea17b21bfc1e50bd6156c1bf80dc886f1e043c18d6a82ab1e0c0aa43b785661b6a169c7910512509c39a86fb1045090612082d30c4a171466f85f3076e0ed45bd84370d79171616986bd05a6090468b83b719be17cc31a862528e634042e2899d04f20ed45bd8629015e5c442da81351a460d142c6878128464f0410388d50f7a151c688463584820b4c8a845f385a609042f982d304824462312c2411a7517ce67b92511a7512ce19487aa84831b3c12082d3076e18d42f986bd0c4a12cc22c46358d9e1e1416982790d2a1c4c683865919fe227c057879b1a36220446b424185a61af416982410e263452120c3b705a617cc36787850e26336c4c986590c6a18a412097110b6a235c08b813515f633243fd89bd0b1a081c68747858d9e0b4c1db89090d791b3e3898c508d2b1e0c34a80af0d9d18d616982790cb218d405794231a3518d6b1f8cfe8be70b4c1c744af8e3e312a1c7c7130e2a33d2169c39f09ae0e7c16984af071e18d448383b6871f0e7c16984af10d61e141db82791b0235ec4878d2d071e35842e2879b11ae17cc7a98d748be721fc2f9438f938204e41c7490f85a612bcb8895a490d70e7c43540d98c160362483c3a3086e2e5a45fc7191b1121ae16995de8c6b0e7c16983b7095e0904ad244af9a760b4e1cf84d7076e22fc487886b095e0b4c259956482774c0409d44b38bb608047e3852f086e585c10b86350eba037490587390e050b4e1db88bf121e21ac25780710f0a0edc13c95a31a8a1e6c38988d71376196443f86292e22045c09a917905a6081c6b940718c3201c2257c241120d09c62ec854b04e111a62ed8615040214bc2349617042e12cc25747b38f1e18dc3d9816492270e8c5c4490f873e5752183c30729be037245fc39f117d189610686248b7b1dc47f783cb0f5516ce2d985c90b7a32522d9cc7b0b6631e2099c13320be240c095490b8cf61de20aac67702a922fe435890b117d10de3be86292e22096c2da90e3026a0c2421b80b492171df487195d4917f1e14435890b04f2241c26b8d670f36235c43f8629022e1c4c45f490b90d60edc26b8909827218a4483c7130cb1240e1af82e511ff05341eb486b8e2621aa47ccbcb0e322f5247bc6b70b5523d62f485a690e34664918933e8c134ecc3049404886f033c1f38302876f10dcb8484370e260eda21bc871086d23ce8ae95b290e31c4c43846c3a862111c36148f19c62113c6de48818a8a19dc46583450b6a1af23e6c3e1276d1b4e4b187cc8c8f1e3c32341ad835a1b4a3ccc5b922a519ee3b88880819b19ec06646f98c361e621f0c78f07c10f2e1e586f88f771e5c3dd46db80be46720aac6db02a905463be815091df0d4458e4343a7d60d0a15cc77b057105de15e817682bb00ec0ae48eb81da485a474c49311e52396074937e90db03f44bf481d90da2632285c50b1831116622c85f78e321c4468e450b981a17dc2e78c2488af016c96443dfae2218a412d8453259218a409f97110a1502be40e80af26b2238c1ef84570e321c44acd48e38b6a18a4b88825b0606557437c82cd0306101a22bc457073e11621efc6fb07bd02be40e825b225602ba470c5e922391b1e215876f0d89114e029804d08a60b32057c81d0d8e238412d8629044a4b2405783088a17096c181955d0a15238697886c78d8e1bec6ef450b8b6a096c1669279010a4fc406783e68297042c25c814b0a1522063bb8881203d1b1e40e825b0d8e49e418441978f1a065a46dc77d00265b52425c73f0fb5207640e884a8e5f1bec397484b98761bec425872f928e1cba46cc735284e0fcc1e2875a83031df40c09689224518fe31f87ee832f1f040cb48d38abe0d4c9b8812f0fc9233e33c96c4919b14fc27148c782725a7ca7a48c3a12e4a64844403f807e42b221bc39f074a2a4a1fbc3f7086d0b4e2c682d291770e8c45d46cda60a18fc38640a38d9a028a45fcd6911da357a45dd58f18b50b4e331802d05a507060e08c3a8f9b18cc0f294250e821f3245bc3df187522d601784b8916714142839424915f097c9e948a78f1a0f2244ac8a7112a33f2453c5c50b7233ea451c12311d9228696b93452499227e67f85b31a0d22763c187851a0d22663c287811a3522562d98d04839b07340c546c78d8e0b42449c01d04aa468a448c261026a4dca395c76b0e55223e52482d4911b1924982488bade602ea36bd6070dad1b3e3c086ce90db21b41cc924490db33741d58c56909f21b435e40eba2560d4c075484b89ae0e7c35e43cd879a04ee0a5836e81af04ec12f825701ad04ee1b683730276163206bc58d01ae0dba373c3ab19a91af635e8bf70e262fe235ec7170e42347226bcc0709ad17d61b6836f01de2c6a101c355040509e635e800704f21af42fa822905c21b2c0d6812504b626d2367c7830f0a) (ReplayFast.packedGroup 6 0xfc051816928220606349840f081202044a381810c921d6a0c0c7d90ead05a60518169081e0b5c10a836d06aa069409a92d92256251c33187710eee1df41b281c7035a1cac22f840920b61ec42f84169807e028c0d2812900b20dac0b485b5271e10242078257030a0b5417381e711660e1448f81812c9a08a20f3c40905aa0c9c4dc894710ca03720d2c18b043256c20b4c409007e028c20780c3030a0864173805902be0ff41b2914b02d2465c15681ad126905a6061826700522362061ca171099028e05181e72821028e01f80c3271e1bec2ef819101464b6409dc36d06aa08da051c0c304b608a4204813b007e030c1b588af1372096c059840922960b1c9c785df05ce1bec3be80a30eb24f3404787a32245028e0af83fd0efa1e7c05184d90879030e365877d01864b641b683730eee1dc408b8135271e103c20482e70bbe085482d83cb05560c0c0598fcb16a22d1c0f48b4481874e3c2ef81910812030c09dcf7f0799030e02c803f271e177c173877d0812103c10a813b02d2030c8a5919b05560dac1bc82ab02be0ff4051808f224e138c0be903d211e409494a907e81470aac3a2877d06ca028c5e8891b21dd028e1bb80a31ec20df414840a3a13e0c3c0518037110105a61b5812900b2103c10a8409271e1df450b825902d20cc438180db0e6e43b433c86ab0eb20694364413b845e466419396e307d60bc4354813b04cd0f7e02c92b286f32ea438b8b40857b0fcc3b142ab857a0a941558f86857b3df415e907086ef1bbc7be41c183820df41bc901c8383404483d40119f0e405485290ab1fae0aac00841b19efa420c23d9086834b1db43b7852b25721ff20b4ca1709461ec409dc3050d72492c3ac40a381d20a9c033c341245a01d201fc03f014604ecb1380670bca1acc0b4887c8277028ca08803f014606940d7825b027659920d7c69312490696051806705965042033c0a3124a1a4c0514027804e019a051c1a50382028a0d2c03f08a654d2051c03f0146589c3de87070d661ba456a8abd156629142a28783074646bcb5e8a7c81471ef401f836501464b641b9912b08521c1c35981c71259028e3de803f0d661c1c051819281872f94221407ba332102201fc77d07be09e406185e5066a00fc03d816906da0dcc3b88775009a04320b4c29b07fa0d9416282cb04ae096c93a9055205e20141778169126901ee06187dd007f0f7c06183350bca09e41fe83651076069414d80af205e1ba403d9549113e115c12b825b087a110c4028785040e00bc17788c1028606c484b84db1ffe410c01f8fe280f70cd42f28fa1218600f40d78aa100f62a6c54c8aa50f0219dcade87c90a8a235c41f88cb06ee0eea0d7d0c31f4259342438bd12195069641d83df0186179419a8279034a001424f81af07be030c19a82790bca20ec7d0877d2186593424390cb17a243bc3c68679003e04341b9449f835e00147d090c32c9a121c8658bd10a061e3424f8069081205f48cc82ac835f01a421e41a587be030c19a82790bca20ec00288b708ae0cd42f28fa10efa430cb268487219614dc2f58bd121de140c82a878d0cf2007c29f902f02ce069408680f706a6081c0d748b7800a1df445b805d087a110c20c88c109b21e7a45bcfa12186593424390cb0d7a2f42420c02f003e050a3ccc48721de432a377d07f08ea420a0d7c515035e2b143778a290f3228aa10fc0cf043d030e1ef80c31082504409dc15f04f20ff41b282c5271e0b9c2ef9089215a0a94349825b0276101c859913306f24dc4b7a88c2827742248a5813b1185210606194110186079e16586928187030c41d82d706ca0f7c13c80c325b244ac1b9883b1256071e1fe8219030a071c1739043205e3e8483681e7215a09448b490972462422241dc45307bd0a461dd929910763d6c9478f648187057c1ef827907fa0d9422988b7042a086417385df01460a6c057825f04ae096c059892f0f9220fc1dd8375205e0df41bd9089045a42ca051c2190bbe0b9c7d0815f07fa0d9485682bd01460314817926b29c224c2051d0ad01d20af410c815f07fa0d9417982590186028c844830f067220ac41e83bb02770df481740a3a33248c443882910276036c19496a52b6a028c5c1440b81d20c3c19c882b0f8e47fc20540c381d20af41fe836506ea0eec41e8841205e20ac8ec80c3067122de0c987bd922e177a229c6fd015e1c1a1efc453116e0dcc47192c90bca0cd402687bd0dd21a741ef966a91c722dc1b9902311c524d68178931a1120df446148e3916e0dcc229892b0432061417382d70d3a41b47d082b711c524ae0c9938f0bbd22de495882912561ef419a85e508a61ba434e88b7000d24ae495825b2cd524be7d084d31fc524ae229869d081e161c10c82e70bbe3e8485682bd11c71c4c5e7445391c61c1c229966a91c71c1c495837322564e3c17385df081e060c166955d11c6591c8cd8fca925b177c0c9492b8e0e096c61d492988ca023a492c59d06e51aae3558921a5d244a40d2491f86a21df424f92e92251246e35592e892330af415b82ab20ad245e0348dde921f21fc389856513cd189638886249213035442594250a1e5102000c039006e0002483cf8108de3e0a459c2d5045a102243ec373009a4b221e8c87d07a108de11b8408913f016c02e8372910300f47ed486b9faa))) (q (ReplayFast.packedGroup 6 0x248c180c9271e103c035879706a21df4034935901be23bc2ab8b2b091e022a06fc8db098d01ae00492d9001a1e5c1a8813d071a08bc8c1840f271e03243be92130512037c477802f0aae01ac42940df8efa131c09785d3083a5112004c13d001a00244a3840f043602ea004c13d001a002406f806904b601ec383869d271e0ab458b843d02fa42048138f9306fa05b451c40df801204f4006877d128e102420780df06de1ddc3b8877506ae0d54595812107c201ec3038467043624243d8950082430034252846106ed037e09e938f128e0024006836b01be2c5c2fa40df80b2103c006825702ae0ddc3c981d0801304f41b9800900d2103c08a8308801304ec1b683550ee21ddc1b9912b027a00344a3938f0812103c06f83db079a455c8cd9053165606742638707000a1a7415180090396048209dc13d001a251c1b687710eee0dcc207813b03a3116c59541a58056110c0d2413d9eea04f20d2c0950136032c06a88cc827b069420781d104a204f41018447043e14cc07a84e2846b1c5c6f94203801a07440d28409128e0f9ca1341a584a2127c0e8800d128e080c22381a5046a0dcc1b7819d09c601542c6845d08be4bec05687da846b097c382842500b24a1c11a8004884b097c3828947001a0db43bb877106aa067424481350cc6001422e8695046b1bd40b4420383a2251c128800d08c2080c1b9937106de1ddc1ab819d0b1a129402a8707000a1af4230846309c605a42cc81ab1eb1080e006825108c6127c22d820300b24a1c34a836b00b2116c3be8707046a096421284df82d2001211ac70704ce08d4002859b02d1080e00684610d7a080a22dc77d052201641b5825708521a8435a82d4852356dc16b420386da06742c681350e0e080a128c49f03a200344a38251081e102414883e78f4e45cc366425188b6251c12883e72a121c1415684d98c4a23e2261c719179d116e24f800d06e60db43bb877108b50f9e4a3825104bf097c1f3836c84bf0d541bb4251801a127c12f859709860dbc1b6805900f6137c01681a104a21cdc2fc44c3801a1e4c3bb88f50557103c10a80ba84bf00343c9849f04be130c155836f00b2137c11a822f0e510aae155825f801a1e4c24f84d904ae097c26f836f0eee21bc47a44df8f261df41b581570f7e04a447a44d9801a1e4c1b6877711ea18fc2d544c385560db224fd47303a1123e1a8877d0bda04320e8c1d11bbd10963be85e90b36109433144898bd24b2400f96f88407080c002445f87ce0dca22dc40f2226169a051c5e90baa028a1f3c25706ef1bf445942ab8e0e1caa148c291293a0dba148d1130b5109463c987c10d91067644f819c83a307442078215043f00344a380ba83a3116c2f481d10556460a0e8c45b0bd20ddc006845b0bd2152c204877d0f1e074495a91910b2e08b20e8c1d1059a096c60f41d1801a102422f83cd08b617a4207821f1fd61e3c2a591392482107c3be84890b32440c3e687a9284e56cc96d835507ce0a4430383fd06ca1c0c00281ad055a0744004825109862d0a244c54b2e2616aa22dc00d0812103c22d878f22724904244861f25e512262a597130b49117e20791392482117cb888c1e88bf44ac9b88059001a1df43ae87590e061a7c3c988d30219080e2f4816881471c1c0514169840605a424a8489091e3e3a229d64d292a52642e840a38a6e10f40514429a0c6202c019431b890e11ec84d4121946a2d245a28ad91676048459e4251890e41ac85482512129080e0b482030916120c7cf42039f26124486041cbacb6072a0e8cf9320d242841289090839730ac2e58a54827b4bcc26c875d020e1d62051c1690009004693a80a2801b04f4006801106e6103c1059274827b1674006c00d002247ac10185de801b0044928800d0022117c21e853b159204f437c87f70af100360069251002106962818694801b1df43cf8011063604c419a84290c2e14dc002800d02d306940b48485090e3e820b4cf9d091a432a006c4290022185c29b831b02620cd4002808f0e0e1bf4357829b0d16103c22981d1039600fc006816888bf186c30e843c88af2124207442988524bca098c20b0262062a214c011081e10240e8820f06de251c3b882bc87970bc418243bb829a59521c2d0c32c9a1e647d043798d520b321bbc56f25e5030e061840e81bf1df482d84088023004497880df183d0aae3be946883d3023c00241bb83d206ea06fc2ab01bd0bbe207870301850aae00887f304b200441968291881e102410f9139083e49fc1824203865a179a0f4cab90b6d05a60b4908683cf1bf416b4169a14e40b4820830f258900fe28d8de31c0a592c71740118022249401f40a3a2660dca01fc0a30022080c96c803f02d20b5c0e3c6fb046d069686190bf09263e420b4c0112256028c0088169066a069410182ef081e4b641b9919b1f9610249fe82ab16a22cec1d28a348363016c22141a58022037e181840907960db2008c0a31052037c008875d007d037e20780a30efa0692008c169014600fc207877d034a071c37d825f058e00fc20480a305360cd43a283fd0efa0d943ac92f3279a079c0068947000a023c0d887a70c9210f426f80df00220c3c1a0882b0f8e20f443583bb06fa3d820f3c14322ba1e8c08641c78efa00fc051840f034a1bdc3ac41a5a202499a0b4c5e50147) (q (ReplayFast.packedGroup 6 0xa8a1bfc1390879060e6e8844f1c42377471e4137a25601c2082d37100e103ae038805301d501c60048070819f033c2348b78819f0e8c0c1407180e2027e92885f3134901c604f878f020a0b7c06780710c760592067c947055501c6082824100e2465439a83fb0722033c979407180a6090404f82df094a01c41bf813707ba1c4c253413784822f4c5bf8bc50f12151c09b44a580a6090412f84a685bf00241b241f9847a19d2006c279001a0b7c25286e515ca07e45df43f387e613120fccbc7148e171c5e38a47178a07e48b844a5966638ac70f8dfd0b462b42244d54d1b150e061cf8b6e840f0ed41d185a0813f027c1038105232a1cd497980cf00120fea067c0cf06461ae418284dd0eb1041608282da85bf2e1469f86e51a71081e00483d8830721845bc40c980a61c1a04fc009013e090424480c91a0634346668d1915fe338c0c182071ea60b7a103c2410965032604f8489070209041038f5307ba1c4c06442078482014c10395951a790e06120805317ae2e6c1c08f530e2a2eda244c2410912014c034880319d212f409bc24117ae2f4c5bf8b8515ca2e6c5e286770696066c09b43bb84820b6a04fc00925e6183404f92f1020a014c1dd84a5097b57cc1ee44a5970a12945e744b39a421c7c67c42078cb212241a582070e3e0e6c6ac420797a62f0c5df83cd040e2eda24fd5db1bf90f4624f84b283070f4468640c983064824064437f86fe3592259cbcd0e362ec2252c48916fe12945e244a7979e1a0469044a597a62f0c57286730a910eee6be83bb178d127e38f84a68913122468687871a4912263c4878b1c2903267158e111c3e188c0644469877229ea233c3170fdd117e5e7845d8e262f5a22dce171c5a16bc701444987462252212c39f07cf1c7c5b743dd848234a41cd8d8a87b309041c842df85be344a1e8c5af1a310f363258bc7178616bc5df43bb873634621c0cbc5178e2f0c3118bc5177e2b945bf852717090dfe681839b177d02160428c230e3631121b2c05306ab090453f431b8f1a493431b88f6862b4ba419b819c84af258c1bf83f4824b04942028256824b427418d890680a704941a985b500a50b6eab6953485030534a7d4125824a014a13bc52b0eb1014e02983908307387c70881830c4638aa0ddc7131c05060e6c281830191037eaa480070442001437e85e7037609dc06f90c884ef1bf42f381bb20a908fe1e880048383070495783d883ef04842c841258b6a0d542de812482d300140908168830734e41ee8d2082d3001c37e8fdd047e40fc0dc904d030a060c0fb816884db1e4457780dd0a6a1912128c71f1ab108feacc8b328217052c19b810a83f7287448e89ab12a2277416d89f881bf1b3c06f844f03f508d611f968103420eea114c55711e5081e3398545281507de5e8845282230a6411684b2818f22d40d540afa1d209b43d540858e461c746f1405380a600249ac824080a702bc0829667183e4bc461d8105183e0444029808503021c4c6f94053a4a218541a880090efa11a4029918304a221040d08207097d021660f925102220414042877d1089014e1a8877d230621040d081f7040e0d94abe8053028502163be810506a2307c08880c10502031c3cb8c3b05c20d8441c9123000a08a4015867d067e460c2a18117010a235ca11894884530a1414080c706a21df401980dd0a564ba404083d1058e4b62088cc1f25e230ec60f8105022216b41738615040209dc1068217018e02cc11a4111983e01a408282e10bbe587c1c088d710fe08a41e6810506a21df43c8831502220f9c38b8c2d18720554227870921250f9e3be83510f2204441708e0f11da23c408b90c926ce0b1c1c643cd8e261c84ac58c2e87031e6ca1187831c261c4c70643798c6e176cb4a437788a600121b5c2c70ead081e103867d283d0d96087885286af1c7c3908c1a854b57cc71c425fabe6576212dc71f0e422ffa11fc8ff047e0eea06fca9701be2c2a12bcf672092121c37942518ae607da11ac52f222228942f7421fa79a2f443aa4203806e05da0fbc8410361074610e8670838312f48258516835f1c4c71e419d8cf21b1a0c0c9f5162a2c920b6c081042e064a09ec16d2c7604f48608477217105b6224869b217e11e485b413d890611c4863413186f20b5a090c121026237f209dd30f0c5904c621784331bb5048621884331b9d0416004824081f31c8455440df83f207dc6be40d7a08a070467140c98a1237f2042c87f121e15944f5401180221c7438d87191839004636f871f0e423082006cb391c0a389c69f8ad70b4638ba004c00d001220249c7923d010a01341b9400d80220034b5780de8023103c004913301f200441b991d7030100fe84482a521590036004800d035e00242ce8628801b0024064869300120324162804f128e204400683fd06ca0a6c165825701ae4dc41b780050eee1dc42c68381000e037c0af832d0812455c09090f9033a111c271840f222e24d42858235007e0412090c40f222e169a06fc0090022103a06bc59d00110326492800881472404389890480d724cc3898936801300242b18009001a03240358a17111501ae4a380090262032403580090efa43acb2f80a280d7002400680d704b616d42dd855526761dc403540c9801230ec0068947111501ae16688f50d5e1bf2004c13d001a) (ReplayFast.packedGroup 6 0xe8c62540a396ee173c5b6408f96fa0e645b3408b817e052a044d0d507322fbc2e7968a810b1bac2034073918a134a038d59f075616ca02cc00900b101ae38f872117e101a638f87211685016602980590cb20ed412d405980a61964212825a809f182c301403f9b9e02846154013969a1c8c5d8400d80260bb400640278d4a1adc11f400d801a49440828013001a1e4401f8c1f04b24bcc0e986750609003600982ed002600341a8877d004e013c04588cf01120304a13805325b2028c93586a3018a165419f404f80260d4400689c500a6022c0279183025204d41b6825900d23d4c02c806b134a269c1da89ae80d3004c1a88791001a009c2be808b230604e409a806906da4bcca1380530efa187cb3f86410c6a4b1c28280052246177c0474069a5e61cd4a1391950efa0794034828121fe195432b84bb0056032c4688070809f009c0458735001a004c2be879100a61df40828607010a0c5c12b8073000a27f423285df15d6099c00c8135009e03740ca80fd011d028e39a835100a60334416836e810b014c013800d011604143038735284e004c3be80850c8203542878aeb04fd02160458053001a0414303801306a203bc3c8877d118e1574104808501d5022e00980270afa0d443c8805306da0a4c1c6406f88a61d4c0474027802600341a8877d004e01bc4678c3b0113285c409406f804e004c006810500de30ec8c1825904c204a450b8058810b006413f407380a60ae2037c105004e004c006879106a21df4039918304b2098409480c9010a0a3c16282f1124201bc1bb8013001a460c09c87bc80df1df49f9806e810b004c8c1812904c209643c883510efa0e24b7593f30f8220540b44073820a00340098791007e04e409a80eb22420414029860680b31a240a8402780261e4402980a3020a465c347400d801a0bb4009400d80b2004c3c8835100a61df404280a3138a003401f808925e60db4130802701be0432013d4210aea15c435a86a300e50036051877d00260d4402c808501120414130955d007e0b143c88053011604340a1848f0ee61a8cacb831b0c760884006802708a9022e146877d06a2233c9f9881e8113028c01f80532db20412042c0590026014c0fa407381120dda02cc0130f2201641a882dc80b300fc009879106a2014c3be8073020a01640428143021a043c1c6808b01bf1a8c99a408580b215f43c8835100a61df409792f1071a0a4c117810b284e0d6489487f30c8101ce01f801306a2014c3be80731082037c0829601058a377c87185e3299206c404240df802600fc03981a10f220d4402980a32dc60e2a051c0130f224632039c77d00260d4401f80df06b230ec09f8137020a096413d8877058a032c4e2821d00e6028a09bc0df007e04fc097801306a21df42b58a090fc1037e01f80130f220d44029877d01be022c029854f0ada46c409b4105a5b2004a075c0530efa4aca06fc03f00a6004c2b5879106a21df40454085800a1a74383838480e324a4002403fa306004e038835300264e2c16f401380261e3c0388353007e154c31d808507ae06a41a9855f0efa44ac9b885ab25d209d2042c07100261e3c01f863b0aa603ac04283530abe1df417280df26e216ac974816881bf0b943be83530ef2157c9b885ab25d2207c470403f80e20d4c06f80eb010a004c3c7807106a6157c029877d24620b941718105007e3dfc4488139025205a412081570fc23fb4974841d0b561bc489582ff0f3e187c27185330fd21bfc156845e807f01c40828053007e0d52075c0130f1e01c4029877d01d6154c08283df225505362ec936a826f1c14002845325be137a042c0130f1e01c41a9855f0efa18dc04281371122176c1e481830cde05341eb4183a1b616920a6c637249a1e3c17285a907c24ba445086b10ec104de042801300e2157c58b83530efa44ac9b8825904c2055c0a1831b04510216009807100120d4c3be8137010a1ecc11a9370826f004c0388b170f1e0d4c1e485db0305037e47f9370810b004c038855f06a62c5c00481830bb6191c30a82410109004e0048012807f0d4c0a69148802701c42af83d9026e098400982590d1209041a980530efa4dc401f87e1025229fa01fc053035a01c40298241032e04dc06f845f10e200fa0cbc8030025060e02985f481bf01c4029824122f629fa04fc75301fe1922009c09f00e20d4c2af8013020a23fc06f80eb05c6060c39a82768307014c082807100260d4c47f8241246206b4029806925e2117c01fc70305ce177c01f4169825204d401940df80a601c41a9810511fe48c42af877d01be1e340758903026e0d5409483310f6e4ba419b87070339037e029807106a6041447f923100261df436c86ff21c6090489583bf08be0ab406f8a7f030e05a401f40df80a604e430c80df093105a622d8713093d004e03883530abe05a4075810511fe240c171801303064bcc8ca94270502187a0c1c77d00e20d4c0b4878d01d6041448180130976014c47f92310abe04dc0648365062a0cc2009c3530abe1df4009812f032d05a6038835300a60d9408288ff027248c4120816925e6187c21e8703000a06b410f81f7217216fc0c182a3217a590c42f918e85031e9c332416986ca0414038835311fe090402992310dfe117c151813906a623fc14083cf06fe05a2151d30f077e))))) (q (q (q (ReplayFast.packedGroup 6 0x41450b8071013e02a412b409f806601c40ab87970afa1d8c3ae808101ee0b5418282ed2ab901c603892f1026900ce0068033013e037e7ba8a58813f00cc06f8a17013e1c0c082840f08120fbc10a852b1c36037204fc033013d0416389828a813f041400996af013d041604f95eb081e102410a91b72d5e1ae206fc0330e0d032626c83af2a510066014801904d1027e38f81a8806704a4019809f0df603247ba805305c204dc339878104f61854297920b0e4a037cafa8309044a074493c85ad059a1e6c13796b281bf014c09b87810ce65a74170824301be216c2e48433115a1e6a06fc0532cbe037a064c6fb00a6176c0fa816d020a04bc06480130606482c00b9616820b176c106826103260b24a7740c980a6097416382cb29de04141308148813f3dd437e80330252014c10487970bb6438431b85a480673dd404f81290066285c054c7970afa1d8c176852b015a57d417b8758806704a4054809f0dfa0694144960106b61dac915879706ba0e1c87083f9006657d409f846301b900ce12e84eb0066118438740a9813e04a40548053028502a630c827107064f7c21c843b0d5e53bc37d8da30aa1027e02982070252014c11a8a170df6088caba81590f2e00142be8361021a1d8c18381db0152020412182c7031603fc04f9435070e53bc08b851515c60d14310871f04aa032445288d70c9a462c6e940c9906a21fc1b480c884ab099c21995fc84470564094805322fa081a0acc1290f2e014c0098255058e0b2c103943506ba05647e4818b04461f7c20f83ca82b317641c3838326be064c0c887a7259e056409584610b1109ee029820684eb1ed43704267886610c46a842618ed64b4a094cf750251050e389814284b7156c06e8229815a1912094c1290df609620d2c019034904a6029822900e1042e20f830880e30b84002810b00e21e6c46b887f0e26024409483ab2b16358212cc05304af095c1d5952884af1c4c45f423580a6055a114d2f100a604d6389871f0269082638c842682eb1854b7e817501b9081e38f8a8482af1c6438f846d02ad06860048115881e005410587130229067631e9620817302e471b41838c7a1cfca1240ef83063c8a075c031112d02de07780b7036500561208009033a3dfc00a92f101d5005600a82070e26344468b8d011996024457e819b081206843984207840e03ac307871308b226743cf876508cd00563898014840f1c4c903419d873206720eac3992a510456b38809081f31c643908bea81d703ac029871f001203e41cf891281f35b1c66840eb833a0e6438f871319ed0306177840f142e1e341f982150ec5004e0088013016a354c060805329e103060088013094202d605a80130022030205ac0b507562152060c05325b2196205ac011002601ae38a8d808027004c29080110e3e1c4c6aa4013a5b2004a034c77b0a9a113448540138022081c00880130e3e0e045c4405980b20e64373405998d20e7c62740138022014c38f84508023016405a92d900d200441d78c8d00d6095a008c011016a01640358012816b00440348009043901ae1818309081e10240758215016901a603492d900221c4c38f8bb3075e0242034c011001201a41d7839907cd01a638f80c080233dd4104806901f201ac02c83f300a6004420489b9081e07cc08a873f03aa09e4a12889d0c42150469b4011802201a67ba8068841301ac0298059000a04ee2e78d3680d303e409d806b00a601a20e3c399199101a61148068827726e40e3406b80d6165c6ef406b80d63dd4181813b061101ae03580118e5e0042035c011046a082402980050e3e01ac1f894190ebe101c310895713b108d602c835684530e6467a872317ed0886a58840e833b1c4c04840f9844201641d8819d01f10886029805904420674034422180b2014c110819d861203ac1814059a71e016411a92d9033a08a403442578e462f9a11ac3030612103c204821b016b0fac05a801d2dd508a61d880f884431c8438f8bde843b5944b0e40c181822d6208ac4a3060101660048059022a08741d783d0843b016408a808f0e3258720e3c30911264c3c11b4115a71e014c64c81150e3e29741cc8a74822b0e941d884ae80b3016418480c3081e4e3c987811504360dcc05a821f003a071a02cc059043a004c1d783a318961c7c62a421faac621d41dc8b34843b4e3c10e406b8e421c7c9a1806a843b014c64c820980a606720fac02f10b906fe15381be83a71c9c3834097812e20920e0cfc705d106fe27785fa8353125c32741a1824606fa0cec0f90e3e1c846184197842a101a0cac5c52bd1060e23a8f1682d3580c3d441578e3e12aa0a8c90d0c2e12d406e40eb881e102489c80f50945022e2a6808b038203aa034cbe70e463232009c0690025052e16183368137025c04d860481f3294407c8a4c828702441d5966101210436308810c827f4dbc37883f9050a0e1a09cc7a9261a506a09bc831065d04d6af18090825f184c9ef80de825335b4048410f8c924932086c63b2839042e3c187810dba10da082c5db032102de05b953c81df084c30b941481d7022c1ce4033885200cc3bb84610b55037e9fc854b0bae02fc42940d587d65baa066c63b2831032e31d96ac811f22ec04740c99912530c64540c595b65a845b040a3818a0ebc1cc80a2818b422c1d183e28183) (q (ReplayFast.packedGroup 6 0x143425c40b5898202d2144c01103420352121c15101a906560ca92f6814300445eb8243012100fe01f80a12a250a1629a864884870e546944239847231720e2c243175904fe0e2813e8503085c06a427f85a2046a13dc77d023509d600880a8843f057c06a8275043d09de0af80d5043f002410f427580a654ca138c21b07e6079406e410f84e2043c5628397074a0e8465a8053178d09c600880d504e20684067815084e303540088d2100221c8438c8bfb018634aa0a8c01103423262087c10f155a0544087827084e71c4c6944271802202a41cb9532821f05440878011002a08d210fc011043e3d5c008821f027d09be00893fd0811054600480d4816f1ea405b876f02a1043e8f580d5821e0352047c011011d09b665d825584aa056e008815a843b15f413b41a9835200442fb41a983520dd438c800d043906a638880531001033e02980ce82170fc439987910afa103408581a884d318cc011832b0f59099e1e796ea84c3197cb53425b91ce23ac41340e7807a039a072c2fb00e502960728a6101490966910804284af3a543cf41158022045410e425580220452128c2250632504a125c16300e50926abb8cc6835f06bc71a410b8afa1ccc33a80af0462042c206424780221962067c011019d043e029810e84870044406423d8022114211ccaff0246340a0bac6330c2a1da43b2860300461eb41958175015a5564182423580223262119c01118a10166008805919525aac68642298a0a0372111c187041315ccb434207a51a00c429c41eb80220fa20edc011053106ae69581151a3d05b60ed8bec82b309240ac824704962fb20accbcf048e30fa0abc15718f6004467383991b51055e0088053174200246a1839b19cd05562c1858b205d050e0aa8011028505561d7801110cd050e6798bad072a321a09fcb7f2c0a2da2092c011188d046e0089392822f49f43ac40938faa21ec3e991e503fe024c3458700821f00441aa41058022037e0d0824081ab00445c740c980220902060c011103902a669487131a41027e35393cc812711bc0f5404f8cba06ac027406b866e57a2019c02d003609aa008c947001a01ac01980a9006601ac04996af002101c644386b8802301ac01980a9006601c4035809f08120fbc20780c30126085406e80d502ae1d64295887900222692054c105074d027e03580c905b5024e04980de80ef08cc0a1406b844601dc03580331eea0ea42ed816d021d01de03b809f05c2088c035807100663dd41d48bdd082a45f40ac80a90b9e030440784a12846146421788d711ba237c43f8869115215a424d9691022e01b4a3a40779eea027c0198071044601ac1d48159101e20645ee82e1082a173ca1188d711be21fc454807709422144b368c6f0c424d7c060842f25c1027e4d28077844601c4054806b8446055408d80331eea108420a809f09421e442be8aef00ee04fc2cb8763087a107c235853501020494035409f823600cc1118f7500e20554210809f0c92482a0aac11b05c200cc7ba8209040e1e0c2dc879b11ae21fc0aa84a104522064b2f80c12d6a0012114c033023608243c182e10b721e6c46f88a90e2a00144288d8082ab046c01982231eea08243c182e1040e16e43cd88d51112235c43f80710f22165c13a82291032105497880c111463fdc04886212d62055208dc22300e208d40198dc102360ea46c287910afa2bbc03b813f0b2e1d8c235825b083e14d4040843d0249046e0388235006632f49c791eb081e1024af58ad1166607cc1ed811b1a7108d64d28033044638440388e2b1eea165c71a87871b0a32f413a8415166638e4227867725e20304a6081230a2a4e343ae875911061b2c392962a818303046fe4229901e38d2111c0331eea1004211420990363842103cbdd1c5504fe2be826c821b19dc71c40df81be2f3a038c3911eea01c2082cae1076a0ebc637407180e2135a06fccbd075a2b42060c93f1abd00ce0068033021a0412019c13f01be043401980c1072107d659b81231c05076e615812315d9055e39b870281bf043406f411b8236055a0e8c0ad01fd07160e289190e923dc20e2c2b1053e0adc7bb410d9eea04320ddc19b241d055e0ab823904860c24181809d05b207149a092bc82af20cc41b88430ffe4af40e282d92bed035618283090462035209ac631096219fa094c43302510436086805300661c4caad8090825f4aec220857a821b00cc4888157271e055c09a8033021a04bc09f8791000a15f4577826d0ec6096c1bc80f7083e020431c843d279a0494128412f825e04fa0abc13f0066055c08680a904bd06a620f830482b30a2437d87bb04ba0b3a0abc15702b20696219800482b304d401981ba82af04d409f82e7006606ec09780050f2200cc0ab89b30253113c3c3914f22c6220c31088b102521ea20abc033035d04be3ca82890df625941ae807f010215fc0974149848657d209ad2f10269050e11e8302827f00cc16d413580662692086d6d7006700cc08687130e422532086c10d001200ccb0d8033026a1c8438983b114a504de2f38272826b0434019875f187504be3ca82890df6218a086c10d00661c4c3908c0700a60ed45a741298e4a0afa086c033180e01c61d5961a806700347ba8143020a01c40198289059e09740868a170f75043603882d304b1027e298822880e3) (ReplayFast.packedGroup 6 0x42c0d0889d0dae34dc2a0879b03e6237c20688a90f4e047eac3864c8113307c0e480b90c1e07147bf863d03ca5004006863b0112006c8ba934f039e19243d3840d042a05142f1811f1d25079650b934f039e192439e93a7236a57d20e7c7ab22e61c320e4ca09038226e405c863d0fb5071600696af02a102e60e48f7f038a026ca0c81a107320e3c68e409b8c1e1e7c04d80b883930714a0c81a11efe00344b781c90c1e1e7c05cc7690eca02e430187ad0f521c349d382512ab10726a0c81a1001a57920e2d419001a213a0e0c00d02a1047e08f8717146105360f7814c834f1d4c10e40f981f22f9c38e826c833b173caa1419983924b3a0cac7671481036606c825a811f0364047418d81b207f20c1c0d911d505fe06c86da82f703642c7417581b225c20b8c0d9290d05b606c94b882d30364a4d416581b214920a7c0d92399053606c913a828703643dc414181b222aa09fc0d92281048e09185c106d1028e0518009027e0e8c1cd8488827f0a6c13a813f001202fa09fc29b048e041413a40a381460e541d7827481470a6c05f9532804b00441d7839916e9008e16a82ad0046030c261804c8047002416a82ad01864e3c008840f03e6028c0118781009a1b543cd88df1152194c28f80248267003405f412f8812046a095c0710866495a06cc011025e04ac06c83ab076a25540298922825f03641cf812b8256002400880d9034226441cc896c82570364008812b1302256c1d18053124d04ae06c801107322602087c05300ed037e00890d881b328343898a1a81ab3a44745874d1d2d01de03b8397074a087a03bc077076209d203bc15f0486087a038c23301b232f2016c02d001a004406f8077048208d4087807080ef00b4006917d048500b6b2f800d0022035403b810f134600b2087c78f2d5a0fb431d9685069e1bc410a8914805b03542ec8077005a15dc4d2402d8bb2152c00e802d00620d7c09781330fca1834361407781aa1e3c2a5877b00ee00442ec813f060a02543c7800d0a961dec087857702560534348814f047607a2095c0950bb215dc087878f001a1dec94982f90256063209fc78f0a961dec0fc40718f1e152c3bd81f925e201c206ac0d525e21e3c2a5877b1efe07e4038c071081d04e69128308819f08bc3fc40c9936e110a059c3030165022604480cf271e032206dcca107320044683408981b600440444135800a173c09a40db80a6033c09c832d01b504e602983cd00221122067c289019e090a09ace090b8504b615980e4825306bc00881a1018104965fb81a117f504763579508822b3f5407880e31e91043e04a8577261d039e2d88128809b01340088b9916fa0e7c5ec40db8022375206cc0112af1034624580e6818b03f413040bf822a049205cc60f033902de1368cc6813300445ad409780220bd2047c03b076d0216008960880d70a9c205406980220f92026c009011e2f62013c547280e159a012c1c50012050c5ab40238022031200dc027004600943a0863302e2079400d89630ab60212013c04d004e008c45380250e8207943c6896300d2037403592fd012e199c07d9682812f258c01181e5004a18cc0b8801b010901ae01181e50c6605ec0b8878d009a0fd400d816512c600943a080dd04824e6c034844d0cf6009c00684b92cde17fc018801f00d6021605c84c880d703dc0fb83051d1a3bdc73a826b02fe05b2026c023004e00943a0863303ca258c10840278c1618cca41800d0046229c012801100d6082404b80990cf605040a2804d0ef6153404280268133025c03580110046229c00d86830da602142a685e4812f01ac008860b0c66520c00680230f1a006c0e78605028a069c376406b8c1618cc01188a7030a132403586010ed21982035c023114e061426480110f1a02143b48777099e01aa042c00d004600943a08633114e1e3400d896302ca156c71180be8047008c04c84c912c60a1400d80850f220eea042c963013213240428097016e09a406e80fb0315008e011860b269d02de319860b0a02141c34240978132132406c8633012e0aec29480b70eca198205bc2690e86008a04bc0b70c1618cca418099099203440118507012e05ea068c4c901b218cc305876f0c02003405fc0bf2bd1025e04c863304d2008c04b8742817f02fc2ee8522816f182c9a780b6818f3c9c23a8f1a816f18cc00d80b7034e00440b240b78c66008c04c82690992141c09c8633057605ea04cc011013202dc06380b701a20262063c00d003618cc30580230ede180480f83c707f6036c06a83c70382083406340d18036258c39d80b99042035205bc01b013218cc3d687af0ede1cec39e901f05021ab204cc01b0775022e08e801511f5021606a801b92c618cc00d80850d1a09c410d80dd0f5e1cf410c86430dfa043a042d1eb0992006c04c86330c1602141b1819502f5021600d8084809f00dc01e8fdc8037022c31980990c16036c068801b099214042948507016e19fa00dc18301a2036c0458633283202643058219042604d433f85010a1a02e433487af001a1dbc027802d003608b488b8033002608dc09f408b8c660264305816923d604b40ba8601051614040c183c30992003410c808b03310a2e8f5828b02eb026430581750f3d0a2e3058633013205a409680c70c0105a6319860b203e18140b4855921ca))) (q (ReplayFast.packedGroup 6 0x1dec3be843d24da136c55881b511721f143e8803b0fae39cc97f8e6a82af1dec2f485e50cb653120aacef91e123aec8ea8e7681a3010400580190ef63b547638707000a0a6c1488ecb08ea3b2421e84cd09b63b3473684f51d363b14188877d03da189c04681c31d0d010606880190ef61df400281290082397c77f8f23056604e623a8f17087a136c2608e7b05f601dc0394041800a00643bd81351ca6395472c831100ca11c472b843d099a136c2608e5b1c8613d402080e305f61f3c0f181f11c9644347304135800a1dec245847f1e223be421e84db056613041848e7705f601cc0af81ca82533934765847f1da10346005801901a20a4438340e19ca6122c77b40d3800a1dec0548df681a3398c79d805b8a061e7400281970fc656fc2c0805b02f2095a005c76500161eb2044c0e901c239c2005c7650016034c3f8400ba21a1bf47818e6300323b5415980e91e1e002c78d80490efa3b04206812901a21f2c417808904fd034603c80d1273a055a044cf031e1e100c18894f901123bcc73f832101ee08a2094c1e31e060c4415980e91e4e01b403c81750f9613f427a882f1e863cb4a7c94771de5044e1268c768093055472b80491c99002e87e86fd00323b547878f27221a398c01d8f0305660c443ce877b1d82078c08984f51e5a135420d84cd1cfe10fc00582568227398c78180e9026a05fa080ca8715bd031e15782a91ca5008e28e826480331df4011811f0032395c00280c70a0607040ad80710dc63c6c08081131e39040677b877d01f31d1c0ad40c7800a1df43b3876500da3c440e9847f1e2e0404035c40f01f100663bd877d00ba56fc00c8e5902524784179843d0efa01dc05184c109b6031a00cc01900d60174adf879d0ece1d943bd877d000a10f4a00813903a6115c07c41398efa398cb1a8457033901ae37e80071cc500663bd843d0efa006409491e105e60174adf807701461d9c3b284c109b601cc0028e7108fe051473d82c70dfa074c0808e6f0d1639ac202806a82530174a33407b80ba1dec3be826501d64c6c22284db0271008e0d280198efa099400c87670eca0044051811b023e02fc03d8457179e1c1c01186c1025106963bd877d034a103c20480fd037600444a381c5058e08bc19382992c6a140c06e41c583761d9c3b282d5038a140c0e941c5823e07069c78694837710b43ce850703760704b7f845683831dec3be81a580e2069492b41bb823e06a49c7853c83531dec3be807124ae10d411e419d82b61b8c03840c780e639da036c06d02a2031a0cbc49509163c6a0abcf17091a3cea0aac03d00763b220a8c151294e39620a8c4730902395a0a2ce7f1cee1204721413d8cba062a09dc48d090a397209bc1591da104d67318ec102ce3ab2099c77d017d04961bd8ce2823f1df4086c07704862ab2085c77d2bdd03e603880db8e32056a05ccf351cc602e400240c3817e056205cc1d72542121c78d40ab80b64a1a050ce4f1cb21a5c732409b800a1dec243847b1e22011420d81b11d1d022607182fb0671009e05580b9000a10cc0068091002638b40fa95670e323904050801100ee3dfc6948aad1a7a0d1c397844b035e093406187891886009c12f80890136389205cc0131c0502ae008800d2b020242054c5c90339022e30b89c722c1004e008801280d301a41e08791134a004e009824080d300340348013020a08ca034c069134a1d948ba40698f1e022c3c681af00d21e443bf80ab01520f4a055cce91bda02ac0ab40a98f1a06bc06180b90f2202a2061c673021902e604583470f1e33a43c681af1192221400285e11bde562c70f40ab9a1a38441a385cc81170034a9940698f1e0b9a00dc20f22b202aca1694c6802707147bf80132a1e068400680c3035201a2009c0b90186001c07c801b001a103c06d80130216047c7ba825d026604949e6851125b61e3c016852304763a5401587ef011504ce07c801b0172103c06d80130186042c08f8f7504ba003421e877b06e21e8c2044125800a08fc88b813c823f00342c380eb25b6549c11f410b8a0e48ba06dc0f9081e030c50b80db221a141c07e95b507821d3a06dc0110172003406d93cd0a22111c96d90fb0f1e13843ce823a81b7003405f872d0172030c3a1851303424bc42078007003600344478151271e06242d496df219e43240aa80da819327f406440c381f2006c06140f981f200349c7815081f300440d08005001a04ec00881a1001a34dc00d8011023e0684006875d01f201a41cc810a823f004405c81a1113209e43cd88df11521454110410b8e3a049205cc01b00224cd400681d508b1006e0068151003602e437d81328173004400d86cb271e28240d0886f081e26e409a889d03e6212ca1281a90c421504714401b8d961bf40e0938f002206844a3801b055604d200dc00d003600147bf81a1113210241ed80b9038e003400d80051efe068444c840907b602e41cc8d0f1a36508c46a884303762bea05ccc5519562bc4aa08c5f0b9e0d2c0cd902b0f35022650b840913721e9415e401b801a006c05c863b038a0724044877b11fa042c3d087a70e6a19240cb87f5096e04da085c0b90c76006ca8781a1026a0724b09950f0342006c0068d37017218eca8781a1113a1e6c46f88a90392188408f4089839202e431d86211efe006c00682790112) (q (ReplayFast.packedGroup 6 0x5abc21980151c0900ee01c803505360064005803f1dc60c3c01d8f1502763cd437e868b1e2a00f4906877d00ee01d43e191b904fa0df4754403b8016006401f8ee3241a00d414d879d0ef61df421e926d00823c842408f350dfa1a2c01d89fd00ba00c420d91e109ca182417f8ab11de23a448f491a9250501063bd8019006a10644fe82cc807f00e401a829b00321dec243847b092600fc7738edf1dc210f451f84f7020e13047378ec31dd20c4c3a6859e807f11ec2488487007200d414d800b0ef61df401d88e90dfa1a2c01f94931e2e004408f86a71e3a1d340ad81eb2d5e4e3c207801522260924746403f8f3a1dec3be843d24da27f402e84f70062106c8f084e50c120bfc03b85231dde3a3c8f491a923e100ee01a8019059900e601a829b0032002c3bd8efd1ca63b6c90680390f8646e4002848708f6124c77b8ef91e0613dc08386fd1d8a5aa491f40398efa013c0418ef70ef611ec77c8419147e06c474587fb02c63a7a01ac019001600fc34580410146013401d8e531dd63b6c90691e923721f0c01a94eb0e0e3c0a01ac77b0efa4bd403c807d1d8a00d401c815f2a16051c745403b81460134020803f0d160064005877d00760994179851d044e010c90680c31dc60c3cb3b91ff237220ac3e1833907fa024ca7587071e69030e906877d04ca1474113801d05e6542c026868b0f3a1dec3a880c304f60ff4063807900fa00e40af81471d12095c06a81bf0d4e3a3a063c7c30f9646e4417967706720c3476c40c38e0e23a2049ca2300f9010e051804d0016033a020c00b01f208c498d805d00823bf47298ef7090e0012020c0430032024c16082a70081024e02180191c9e031c06140438efa03e4131800b04624c6c02e826505e600fc00c804d022204540898e5d1c86395c3a8874d0086132c7318e6501261a9c72c41138f3a13a43bd811302fa3c52089c68b0ea21d340898f1b1dbe3c740df86a71e21044e34580830f861f148d987d103fe010c73f8e810d4e39da088cefd1ca639c477b8259010503e601d87070d3a3c0a01dc01901720134005803b019f39743a880c38e0e398a01dc01901720134005803b1dc61d44020c7071dcd00ee01f801901720134061803b0d16002cb3d91b90f862164a7581310e0e3cd40208083147e3c6a061c68b0032002c7268ec31d9e06fc3a8874d1d963b543538ed6817302e40618e4d054e3b0a061c2b3053902e67298ec505423b6a01fc01900161bfc36c8e631e063cd477382a7009a1d3405c8f4280331df400c803f0dfe1b649f080231daa0c0c06140238efa08bc011403f807e00640f340a5814a0ccc0ad40b7881e5abcb1e40a58efa044c6c2403f802208bc00c876502210066005877b0efa00640678129007e02947318e5d0d5e1aa41638e591cca00141848e4d08de1d3408f8e57016e056c936805706ce5abc52b40a5807e0bcc09480cf00161df405286af0d520b1c0028197026a3cdc189807711ca0ff407c41358efa11ec79483130e9a01dc47283fd02b50296005920d007e0bcc09480cf00323cd40528f430d7604d2052c29b0ece1d943be872506261d3435f833d033a20ac76a87c711d2013e03b807c807f04a4141829b019e0064005879d0ef61df40ba81390d5e1aec79a8f43062613cc3a6819d1daa23a45939525036e013c78d8e7f09d2095c0f58d870996029412a803e833b1d34189877b033a121c78d843d147e13042cf8e7e833b00ec3a6831305fa361a09cc00b02ea04a40678019026a1aa41638005032e04e4794847b1e6d065e53b8ece827300143bd877d02723c8427e847500ee3c5445c843d0f861f1426088570fa2029c73c84d51e56455420b84a90e163bc209cc77d027105d609480cf0032002c3be8e631cba1aa41638e651c9a04e63a681eb04aa3872098c00b0e0e075a094c131019e006400586af0d763cd40948f428263006400581310d5204d60eb800482631d9c3b2957082531d34051804c819f00640058f031dfa394c3578ef908f6001200cc00b0032394c77e8493000900660058019019e1d2c3a88f370d763c842408004819f006400582c10ef6001409d848109263c8478a92870d7610f451f805d1e6e130473c80cf1d9d0066005877b1cba1d4400c829b000a04ec23c8e571cb210f451f92870d761304721805d1cca3934067c3130b3d00660058e5d0ea21e743be804d056a39341178b01019e099402e84e91c86147472b923109960b8434c400b80161b2c00c82d70d39034607e84a280833b543be83090185002e0058019000a010406886fd0e0e1a2c14d81291cbe04c472b847105223962098ce4d1cbe394c3ce877b087a136c26094010612390c06980a70a5214c43e991ff01ba59ec097c3271c9d04a600c804101a21c1c37e8291053600143bd877d025204d477f81391e4503467318ed51e76016c09a406b8d7629c4946404182ea1df4035400b808205d40688e630e0e006400582cd081a394c731877d0d5203e473240d18efa04bc068801905ad0346068804100160064383813102ea062c148815682eb1dec07e910d0cce14fc2ef8503298904c63bd81310cce444a098c291081a0a6c002877b0efa055c0af81310256065c77c81751e21065e0cb8ef51d6a3c1474f84fd063e04fa0cbc05f11721f0c0ba8f071d723c7427e818282eb) (ReplayFast.packedGroup 6 0xacc1538ec91dbe0c84011400f9d463bdc00587531e3a0c4c0af84c100061d1400780491d92019c09f859f07fa3ae40cc8e74801f3a8c77b800b0ea63c74189815f01d214cc00185050e8a1dec3be80331cea015400782f301620cf4aab882b1d1a1f1ca67400f80aa003ca1b81cc80673bdc78e831309821e743b5877d013a01cc04684e705e607b42fe80331e0e0fdc0d940018982000c3bd877d00023c8c77c80370cb6136c2f48e7702be010403982f305f60a5c76540419df20a6c159807b1d9500de77c80e90ef61e74a00800300161d743ac8f21006e177c2f4858102be3a9402084e51e3e015c27684430062017c77082a7295205a478481e1024e03d475d405f86521aa40ed40418ef6177c2c0809b1e4100de00587591df21dec3ce9401000a000c32e8ebb006e3c7c20d84d5036227f407f8e771d1e065c09381bd0566055201bc0030cba3aec3218f2100161d6477c80e90982017c3a284ed223621cc0c187a71e1100063bd879d2802017c0028003001611ec240806f000214bc32e920b1d7a00dc14a8f2b006213d403a8ecf0082059c754407580623af477e800300161d143be80eb164e0a6c0e880d9024e3c2a020cebd1dfa483402f800300161d1415988b901b21f2c785882f024e0cac0c781d105d63bc201bcebd1dfa000c3bd841b09aa06c44fe8e7901fe3a44767812702e606f40ae8f0a80031dec3ce9401000a11ec240806f098217a40af80011dfa3aa401b8f2b083613544fe8e79025a3b3a01bc00508f6002c3ac875d0ef61e74001849d09ca015c2218031006e48340af870300820a6c77194a90f4e3c2a01bc735001500063bd879d2802001423d848100de17a40af8003001614cc26684db011200043ab8f03028a3ab47968127006e13d4787831103da023c0bf80751da9000626d8089099a002c29980030a0a1dec3ce940124da001423d848100de17a40af85df0b021d9c3b2876b0efa1d4c0e7930502320fdc378832703660c2c36481d900f21c0c9678ab109ea0a6c00087fb02fe1f0c31581df23664f6a03ccefb1e5e3a9c758831309fa0d3203ac29b00f501be7988f3b00161d4c79e8533000614143b2876b0026073c0d387ab07ee35040cf86fb1dca013634b81ae807f03bc245847f1e2100ee16082b301721abc76a401f9e2e3a342d88178800700ec00f800b0e8a1d943be8769009a16042d294c50a06001401f8003007a028c03b811f0bb62ef402e83fd0812103c10a80d1030a0374185832700ce3a7c76d8e8b1dd607bcb7787eb12b1019e074806680bb1dec3be812a809f0bec12540038016007c01d87650ed201342d294c5007e140c2c0804f1dee03a43be80770146004475181ef22d23b7c0358f1d062613fc0a6800302fd013e005801f009a5314a1390fc807f0014281877b0efa3c040518077007e13040278f19147e10644fe8e7d01ca3b4a027c77d00ee028c78080e90e8a1dec01e848d00ea3cfc3e58753105e3d04189834107fa04aa01fc77b087a094c01f8f18809b00ec00f800b009a013c79c805d1e4a1dec00285df08ea14bc21e8f1880bb047c008877b29b200142ef8f190a5e4e3c1208120809f013401d801f00f23c94a6c805d1e31013601d801f009a013c0378ea500f311fc002406fa9b23a8c02ec48b0009013e026811f0076007c005877b1d56013c00285df08ea14bc21e8ea2809b00ec00f800b03de01342c2858b023e00440278eff1e4645a47728207242a1d5a027c77b0bbe1dec297852d271e10f40d48f11284e11aa026c01f0eca1df402c894708ae1ea201dc79d0eca1dec3be87691cc2391c01d8e5f0b4a161401c82e70cd6086402c403b803e00ec005877b0bbe14bc333843d1cae00fe20781a88077398400f94c50076176c08f403b800a140c2c08e4703de1dec3be85e9177a057c01d8e4b030a490472284c12dde1f9c3f687d1234e00fc72b812b01fa028c20480d101ba394419392d51c9d00fe729877b147e10644fe8e43014e393201dc0051ca61dec3be81f3080a103c0c5954b00e210cc0558e5680731dec19a401f803e391c005875d0eb2007c01c8ea9298a001408384871d4500e600f800b0eb21d7404f8e47000a3aa423d8ea4803f002c01d80050eba1d6400f809f007e010c01c877b0efa047c0268e611cbe013c72c404d823e1d743ac809f000a1bec3bd877d009a11ec7988f33009f177c2c5938f00b1013608f80110f3a1dec7928f231df207bc2ef91690cda085c7708329053202f4018829480873c4478a847b1cad00fe005875d0eb2007c04f80050ef61df4216806f0bca177c9c7812a803f1dec3ce800b00761d7437d94c5088e1d6408384e1003e00be00981f6803f002c01d87590eba5314a6a801f005e00c408385810df63c5472b8ef71e3213c40f7803f02d23b7c020c32903b500fe3bd877d02be058c0a38e8c8077028c3be803b017e2f3a01dc13308b900e63ce87650ef61da42d686690b4a0b9a01ad20d01e2394a00cc77b02f2160417340159e623aac79c84f103de0502005c005006a0064166877b0076005472b926d087a002c72e879d0efa27f402e80310832106c8f08e5909ca182423b8add1cbe391408f80450b02177c09e8e470b16398200ac00b0076397401c877b0efa11bc2428e591cc61bf43538e650e9a004408f815b03d6)))) (q (q (ReplayFast.packedGroup 6 0xca42b08272802f002c3be877b023e4e3c92b800f0002046c040807f000a00443b28769005249b49438ab1002e445c2d380590b623a4c7918eab0472162c1bd8f39024e3c3200bc77b0002047c3be800b271e046c92b800f01021e740178a210b2600d43358127002e3bd201ac77d0ef6047c005938f24ae01c400287650bb6016407381af0e6a0b6a017c77b0002047c3be800b271e046c03f8029088610449368ab1250e008c008925700e2001402e86431d163a1474780ed080a01946718c7716160d1c01785ad0bb60ef402c8e83049e09140a98205100e050a017c11f0efa002c9c780710402036a014c00b0efa1dec08f938f24ae003c000811b010201fc002805d0f3a3bdc00f8eb9080a288474683b30cd6049c00a401f800a007c00040238002047c3be811b00fe1dec92b800500ba10f49878e7500463ae400fd1172266007a011cef70002047c3be811b00fe1dec2028a2116163a340dc95571d5d003e3bd877d26ba022c29d83428017047c000879d0ed61dec3be87690016061c0c4840f00e2041400796fd20be285ca00967d03f5003e3bd800b0bbe000408f800f298a1df40c4840f00e21c640ad811b0102049c446401787fe101475b401580223bdc75c8ea31e0e1014092400f8efa047c000800b0312103c0388105000a01740088511000601ac76f8ef71d723a8c202837d19c5002e08f80010eca1dec3be87690016020400782e7010a10244a381270b49003e08f8001001602043be800f020a01c44a38022801f3bfc08f80010016020403f8011002a02540118017001e042c17e8ed0804700042048457081e049c89987b11e723a4c7558511008a162c79140178002047c005807f000a1dec3be805d00e23c5c38c843d088628fc0ad80b109b63c8c291875d1d2603cc022844f035d005677f811f0002002c040807f000a1d9c3b2877b0efa39ec07180170612475c1628f3b1dca018c187801500ba01c478b86d1250e1b140d74015942e0bcc77f811f0002002c04080a307fa102422b8339024e005441340179dfe0044000877d001e3b4417d8bed02160d9c20791331d25003e00280010ef61df48eb91e104d63cec22180291e2e121402e84571e61002e05180010ef61df402589d7017e0c24b6e8136800700043bd964e8003000c0118001000a005c23f848b0922002c007852f1e41000e0118001000a005c2d68003001600bc32f8035032600e201ac001000a005c245877b0046002c017852f087a3a8c001865f1d720784070849500b61d4c78e831302de03a428785ad0eca160431784fb1e2613e40b4814f011e3b7c1ba8ec906d60472011c001000a005c2d6800b0eca1dec3b482e70b4e008c017c75d0eb2041cb724023800216b43bd85d5032200040028017092a1d942d6877b05ce1da400185a700b6141405485d500161df4051808503265b7410585232a45005e723801700020014005875d0eb2397423b84831cb2041c72b4017800216b408f81930022000c3ce877b0efa197c06282e7010a3394a00886d08120df40974001800a000c005877b0002397c0178e59002e395c0a8846f0826398c72e85050cb61d4c2ef8bbd1c8e028c02e840f0812444c1e280d11c8a0c9c72880470206393c050822a802f0004723877b087a0004729800b006e00ec01e802309b6015c26a87591cba110c01a803f002e0c3c1868e4f01be394200bce4d1cb613b414d8e530006002c3a28017008239440c787a7105e063472a404180620c941754017800657d400b8302807f1dec02b8443001610f426d875900760a6c3ce940124da000c3be91e1058e02b405882ff1c9e01dc0938ab11ca239549728e44804700f4000803700760a6c3bd843d0982397c0178e591ca6002c3a2877d1c86038c01187591cca482c2668157062613f42ef8e5b02be167c2c08e4d069a27f48f082c71c9200c41828e4f04ce158418e40239c861dec21e84c11ca6002c3a2879d0ea6139420d89fd0192008c726403d80021dec3ce843d2802397c0178e5900ca394c001800b0e8a1d743ab8e63099a136c2998e5b1c86049c27a80e31caa07b40bd403b835a1c0c7314037800200ec051803680771a2c3bd843d1ca6000c005877d09b6015c26a875d0eb239742218e5b0df6144c39c86a9006a13b40758e4f1c9a05c40f0841f1c9500de3bd843d09820004005877d006e27f42cb80ea806f390c729800b0e8a393418480238b3e0c3c1868e4f22aa3942000c0030ef600042878023005e3bfc78b843d147e106487d84c11cf606c44fe8eab1d2600ec0278ed0805f000c00585990066196c3ae809f0eb1008e0008005090e00bc24680030a1e002c3ce877b0046500429780331e761d4c3b281cf00b900ce3bd85990bbd00be001800b0eba1d647988599013d008e3bd802e80030014001800b0e8a1dec000843d00da003c243803d08ea3c8477c80c50ea63aec794831302ed003e002877b087a00fc036800300161d140218ef7018a196cb5387531d7203dc78e8e750626080a000c00500061dec000803f001e121c23a8f210cb617a423a8ef9001601b42438f210ea63ca4189815f0e8a028c23a8ef9007a019c1fe805c801f001401f806d0ef61e74a0080030016010c77b8f110cb614cc07487530bbe17a478e858102be0c4c27e8ea3069a3abc114800f0536) (q (ReplayFast.packedGroup 5 0x1fc2e4801f001e3ae42028ea3002a0374671837d064e3b7a014c0210a06000407d89470fb5008608f8005003a16b43b2877b0ed20084014805d2c2a103a010c00101f6002c3b3876500420b1488486c10202004c0d74021957e000487b877b087a014407d8005003a002c184802b0042034c77c920b08fa005c781402b800a007400580010ef63b5c765847d1daa005c16488d124163b0c054804c8053047c002801d001600043be8f1108fa3c6c00b8023271e046c16486fb1dbe030434b8f1c8047047c00e80010ef61df400c808520463a32010c011023e0074005877b0efa10f455f830901a64e3c9058241014a042a00ec00b00021d9c3b2877d00423cf477f801d00463cec003874b0d7e1b0400182c51e2e3b4434381ea8047007400280211d563bfc0058f3d005200043b5877d0e0e005c37e82c9102e000c2878ee51e2e047c1be805d038206ac3a68f30803b001400580211e7a3bfc1898eab00021d143ab8759022e03ec768801d05360b24772811f2a0e01fc8ff882b238239ec55f8f1700ba0ff419d80b6804300a400580010042008c3ab802b001658d43ab80010f3a1dec3be8005000e3d0c7568f031e6a3c9c18984f300c21d34078846f1e3610f4936927b0982088c760825702c207840818165151605b2015c0fb0cb6442a011c0210052002c000879d0ed61dec00280170e8a1d6408b80fb0cb604243288157003a177c0c4829b059201fc20794ef0056110c01884d103ba008c02e8ec8806300143bd8443002e1bec00082c90f3a500400581170eca09040188225034602bc02e8eec8063002c3ce84e70eb2000407d80b3260a0c8c378402b80161d643b38769048200c42158abf005500c6268802b86120e4200bc00b002d0086014800b00021e743b2876b0ef61df401992b7273a41cc2cc850f000a196c27092bf0bca1d64018802b271e00bc010816b071a09040908f151e3a1d340ad4021800a00a400580010eca208c16280350096008201ac00101020a1c06e4023800a00bc011805d1ce900be02e8ef68047002c01183132d523ba2011c59f098202d4011401d800a0004025808714b60074010c3090efa004405180bf023602645bf8bcf02b209bc01040298016226a00bc0010eca1c1c16481948017004c08f80010efa002c9c7811b010201fc3bd9257000a0174008879d0eca1da40078017041a00a40c386710cd6049c00a92870b4e016411485b10652035a014c00b023e005c106877d0ef64e3c92b800f0002046c040800500ba1e7498a80290cda141c55f87b1002900a6000811f00161df43bd938f24ae003c08d808100e20044289812701ba) (ReplayFast.packedGroup 3 0x542a9863b01960334a13800f142600049eb4017848e014c03840018002052a00ac0012701003e00084ac80170004871400980021e7a003c10f04ed000e1ea80110006001c0d08d0e800f001c02980110342325a003c0a3004a00245af4003812e001c0298002800f002400880530146298a001c0a317890006002801d001600043bd80030eb200540078051250e005cb1a80071e4e11dc79a40158006047c002801d0b5a00043ce848300ba103c58c913300323a42007c00b00061d6408f877d1e2a3c7477b80230e9a4e3c0ad40038022047c002801d00021dec3be80fb0042000c2818029010a00bc02e811b24ae))) (q (ReplayFast.packedGroup 2 0x1e343068613035e000c71586770bc1000650780bb00023dfc69c800f00360a92007c00d197a2ccc0008003141e02ec1a4819b001e18dc38b8c3f005a00246fe81810c3e0524091400f801a32f41a4800100065064a1393e31a4206bc1ed87890cee483c38b8847187e22f401685471bf900061b0878f001a) (q (ReplayFast.packedGroup 1 0xe009800d012200440038d29155a0e4cb578d8a8003005c16d8009001a04340028cbd1efe34e41a48e39000238445078409000626e415e400380d2) (ReplayFast.packedGroup 0 0xc38980130001000e009800100062694002800b004d001600992f11349)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37642 : (runProg 6 (evenMask 217) (s37642,get4 s37642 0) p37642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h75 h79 h88 h94 h100 h114 h117 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37642 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R Z7175 u75 75),(R u1 Z4 1)⟩,⟨Z780,(R Z4674 u114 114),Z780,Z780⟩,⟨(R u28 Z1612 28),Z5240,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2342 u125 125),(R Z5783 u117 117),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z184,Z3710,Z7610,Z184⟩,⟨Z945,Z4813,Z945,Z945⟩,⟨Z1828,(R Z5358 u100 100),Z1828,Z1828⟩,⟨Z2564,Z6098,Z2564,Z2564⟩⟩,⟨⟨Z387,(R Z4028 u114 114),Z387,Z387⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4979 u100 100),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u71 Z2007 71),(R Z5469 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z6522 u88 88),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u28 Z566 28),Z4319,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1358,(R Z5111 u117 117),Z1358,Z1358⟩,⟨Z2189,(R (R Z5639 u114 114) u117 117),Z2189,Z2189⟩,⟨(R u57 Z3020 57),(R Z6831 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3521,(R Z7263 u75 75),(R u65 Z25 65)⟩,⟨(R Z807 u79 79),Z4734,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u65 Z1698 65),Z5265,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,(R Z5830 u124 124),Z2401,Z2401⟩⟩,⟨⟨Z267,Z3757,(R Z7710 u88 88),Z267⟩,⟨Z973,(R Z4844 u100 100),Z973,Z973⟩,⟨Z1876,(R Z5384 u114 114),Z1876,Z1876⟩,⟨Z2642,(R Z6198 u75 75),Z2642,Z2642⟩⟩,⟨⟨Z458,Z4130,Z458,Z458⟩,⟨(R u71 Z1167 71),Z5024,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,(R (R Z5497 u114 114) u124 124),Z2052,Z2052⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6634,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z625,(R Z4362 u124 124),Z625,Z625⟩,⟨(R u28 Z1402 28),(R Z5129 u100 100),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2236,(R (R Z5670 u100 100) u124 124),Z2236,Z2236⟩,⟨(R u127 Z3254 127),Z6879,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3586,Z7388,(R u1 Z41 1)⟩,⟨Z859,Z4759,Z859,Z859⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5307 u117 117),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2449 u79 79),(R (R Z5869 u117 117) u124 124),(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u7 Z310 7),Z3823,Z7810,(R u7 Z310 7)⟩,⟨Z989,(R Z4874 u124 124),Z989,Z989⟩,⟨Z1924,(R Z5410 u124 124),Z1924,Z1924⟩,⟨Z2661,Z6342,Z2661,Z2661⟩⟩,⟨⟨Z487,Z4194,Z487,Z487⟩,⟨Z1207,(R Z5061 u100 100),Z1207,Z1207⟩,⟨(R Z2082 u100 100),(R Z5588 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u127 Z2869 127),Z6706,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4456 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1461,Z5158,Z1461,Z1461⟩,⟨Z2252,(R (R (R Z5696 u100 100) u114 114) u124 124),Z2252,Z2252⟩,⟨Z3337,Z6900,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3645,Z7510,(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z4790,Z907,Z907⟩,⟨Z1805,(R Z5336 u117 117),Z1805,Z1805⟩,⟨Z2491,Z6018,Z2491,Z2491⟩⟩,⟨⟨(R u7 Z335 7),Z3866,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1049,Z4912,Z1049,Z1049⟩,⟨(R Z1971 u118 118),Z5440,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2677,Z6422,Z2677,Z2677⟩⟩,⟨⟨Z547,Z4274,Z547,Z547⟩,⟨(R u121 Z1280 121),Z5081,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,(R Z5613 u117 117),Z2151,Z2151⟩,⟨(R u57 Z2940 57),(R Z6760 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4556,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1565,Z5198,Z1565,Z1565⟩,⟨(R Z2290 u100 100),(R (R Z5748 u117 117) u124 124),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3390,Z7029,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3473,(R Z7200 u75 75),(R u1 Z12 1)⟩,⟨Z795,(R Z4684 u114 114),Z795,Z795⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R Z5245 u124 124),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R Z2347 u125 125),(R Z5796 u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R Z191 u100 100),Z3716,Z7628,(R Z191 u100 100)⟩,⟨Z952,Z4829,Z952,Z952⟩,⟨Z1832,Z5363,Z1832,Z1832⟩,⟨(R Z2584 u58 58),Z6118,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u1 Z401 1),Z4050,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z4988,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u71 Z2016 71),Z5476,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u54 Z2723 54),Z6574,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z590,Z4330,Z590,Z590⟩,⟨(R Z1389 u92 92),Z5116,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2204,(R Z5647 u117 117),Z2204,Z2204⟩,⟨(R u57 Z3033 57),(R Z6837 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,(R Z7274 u75 75),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),Z4742,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R Z5273 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2412,(R Z5840 u114 114),Z2412,Z2412⟩⟩,⟨⟨Z287,Z3762,(R Z7725 u88 88),Z287⟩,⟨Z977,(R Z4853 u114 114),Z977,Z977⟩,⟨Z1894,(R Z5388 u124 124),Z1894,Z1894⟩,⟨Z2646,(R Z6214 u75 75),Z2646,Z2646⟩⟩,⟨⟨Z469,(R Z4142 u100 100),Z469,Z469⟩,⟨(R u71 Z1174 71),Z5037,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,(R (R Z5504 u117 117) u124 124),Z2058,Z2058⟩,⟨Z2828,Z6650,Z2828,Z2828⟩⟩,⟨⟨Z644,(R Z4414 u124 124),Z644,Z644⟩,⟨(R u28 Z1406 28),(R (R Z5134 u100 100) u117 117),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2240 u75 75),(R (R Z5678 u100 100) u124 124),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6887,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,Z7461,(R u1 Z45 1)⟩,⟨Z877,Z4768,Z877,Z877⟩,⟨Z1765,(R Z5315 u100 100),Z1765,Z1765⟩,⟨Z2463,Z5966,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z317 7),Z3833,Z7828,(R u7 Z317 7)⟩,⟨Z1006,(R Z4885 u117 117),Z1006,Z1006⟩,⟨(R u54 Z1934 54),(R Z5425 u114 114),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2665,Z6370,Z2665,Z2665⟩⟩,⟨⟨Z491,Z4236,Z491,Z491⟩,⟨(R u57 Z1242 57),Z5065,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),(R Z5593 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2884,Z6726,Z2884,Z2884⟩⟩,⟨⟨Z680,(R Z4469 u100 100),Z680,Z680⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5178 u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2256,(R (R Z5702 u100 100) u117 117),Z2256,Z2256⟩,⟨Z3355,Z6942,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3656,Z7544,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z914 u114 114),Z4794,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1815 u100 100),Z5343,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2501 u128 128),(R Z6034 u75 75),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z3927 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1070,Z4927,Z1070,Z1070⟩,⟨(R Z1976 u118 118),(R Z5447 u100 100),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2681,Z6446,Z2681,Z2681⟩⟩,⟨⟨(R u28 Z552 28),Z4282,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5086 u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5619 u114 114),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2952 121),Z6786,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4570,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1579 u63 63),(R Z5204 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2294 u100 100) u124 124),Z5756,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3425,(R Z7048 u75 75),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,(R Z7223 u75 75),(R u1 Z16 1)⟩,⟨Z799,(R Z4695 u117 117),Z799,Z799⟩,⟨Z1659,(R (R Z5252 u100 100) u114 114),Z1659,Z1659⟩,⟨(R u126 Z2384 126),(R (R Z5805 u114 114) u124 124),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3733,Z7665,(R u7 (R u1 Z206 1) 7)⟩,⟨Z964,Z4833,Z964,Z964⟩,⟨Z1836,Z5370,Z1836,Z1836⟩,⟨Z2620,Z6150,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z430 65),Z4072,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1137 7),(R Z4999 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),(R Z5484 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6602,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R Z4347 u114 114),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R Z1393 u75 75),Z5120,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2213,(R (R Z5659 u100 100) u117 117),Z2213,Z2213⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6859,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3551,(R Z7291 u75 75),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z4747 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z5285,Z1724,Z1724⟩,⟨Z2429,(R (R Z5853 u114 114) u117 117),Z2429,Z2429⟩⟩,⟨⟨Z293,Z3789,Z7778,Z293⟩,⟨(R u28 Z981 28),(R Z4862 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1899,(R Z5397 u114 114),Z1899,Z1899⟩,⟨Z2651,Z6270,Z2651,Z2651⟩⟩,⟨⟨Z478,(R Z4166 u114 114),Z478,Z478⟩,⟨Z1195,(R Z5044 u114 114),Z1195,Z1195⟩,⟨Z2071,(R (R Z5528 u100 100) u117 117),Z2071,Z2071⟩,⟨(R Z2849 u63 63),Z6674,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z650,Z4430,Z650,Z650⟩,⟨(R u28 Z1410 28),(R Z5142 u114 114),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2244,(R (R Z5687 u100 100) u114 114),Z2244,Z2244⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6892,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3610,Z7470,(R u65 Z65 65)⟩,⟨Z885,(R Z4778 u114 114),Z885,Z885⟩,⟨Z1779,Z5319,Z1779,Z1779⟩,⟨(R Z2479 u64 64),Z5982,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z3841,Z7851,(R u71 Z322 71)⟩,⟨(R Z1019 u88 88),(R (R Z4892 u114 114) u124 124),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z1954,Z5432,Z1954,Z1954⟩,⟨Z2669,Z6386,Z2669,Z2669⟩⟩,⟨⟨Z503,(R Z4248 u124 124),Z503,Z503⟩,⟨(R u121 Z1265 121),(R Z5071 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2119 121),Z5598,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2897,Z6740,Z2897,Z2897⟩⟩,⟨⟨Z691,(R Z4494 u100 100),Z691,Z691⟩,⟨(R (R Z1495 u94 94) u125 125),Z5184,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2260,(R Z5723 u124 124),Z2260,Z2260⟩,⟨Z3373,Z6978,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z156,Z3670,(R Z7584 u88 88),Z156⟩,⟨Z921,Z4800,Z921,Z921⟩,⟨Z1820,Z5347,Z1820,Z1820⟩,⟨(R Z2506 u128 128),(R Z6058 u88 88),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z3986,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1075 u117 117),(R Z4946 u114 114),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1986 7),(R Z5451 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2685,Z6474,Z2685,Z2685⟩⟩,⟨⟨(R u28 Z556 28),Z4294,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1339 u94 94),Z5092,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2175,(R Z5623 u124 124),Z2175,Z2175⟩,⟨(R u121 Z2957 121),Z6793,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4594,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1586 127),Z5211,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5768 u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3443,Z7070,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R Z7258 u75 75),(R u65 Z20 65)⟩,⟨Z803,(R (R Z4714 u117 117) u124 124),Z803,Z803⟩,⟨(R u65 Z1689 65),(R (R Z5256 u100 100) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2391 126),(R Z5814 u124 124),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3739,(R Z7701 u88 88),(R u71 (R u65 Z232 65) 71)⟩,⟨Z969,(R Z4839 u100 100),Z969,Z969⟩,⟨Z1843,(R Z5376 u114 114),Z1843,Z1843⟩,⟨Z2634,(R Z6174 u75 75),Z2634,Z2634⟩⟩,⟨⟨Z450,Z4086,Z450,Z450⟩,⟨(R u7 Z1145 7),(R Z5017 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,(R Z5492 u124 124),Z2041,Z2041⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6618,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z602,(R Z4354 u117 117),Z602,Z602⟩,⟨(R u28 Z1398 28),Z5124,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2220,(R Z5665 u100 100),Z2220,Z2220⟩,⟨(R u28 Z3091 28),Z6867,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3570,Z7306,(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z4753,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,(R Z5298 u114 114),Z1743,Z1743⟩,⟨(R u127 Z2435 127),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3800,Z7801,(R u7 Z304 7)⟩,⟨(R u28 Z985 28),Z4869,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z1920 u117 117),(R (R Z5404 u114 114) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2657,Z6318,Z2657,Z2657⟩⟩,⟨⟨Z482,Z4177,Z482,Z482⟩,⟨Z1203,(R Z5054 u124 124),Z1203,Z1203⟩,⟨(R Z2078 u100 100),(R (R Z5575 u114 114) u124 124),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2858,Z6690,Z2858,Z2858⟩⟩,⟨⟨Z654,(R Z4446 u114 114),Z654,Z654⟩,⟨(R u28 Z1414 28),Z5148,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2248,(R (R Z5691 u100 100) u124 124),Z2248,Z2248⟩,⟨Z3323,Z6896,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,Z7493,(R u65 Z69 65)⟩,⟨Z895,Z4786,Z895,Z895⟩,⟨Z1790,(R Z5323 u117 117),Z1790,Z1790⟩,⟨Z2484,Z6002,Z2484,Z2484⟩⟩,⟨⟨(R u71 Z329 71),Z3860,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1023,Z4904,Z1023,Z1023⟩,⟨Z1961,Z5436,Z1961,Z1961⟩,⟨Z2673,Z6402,Z2673,Z2673⟩⟩,⟨⟨Z517,Z4262,Z517,Z517⟩,⟨(R u121 Z1274 121),Z5077,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),(R Z5606 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z2928 u88 88) u118 118) u128 128),(R Z6749 u75 75),(R (R (R Z2928 u88 88) u118 118) u128 128),(R (R (R Z2928 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R Z702 u94 94),Z4536,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1499 u125 125),(R Z5190 u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2272,(R Z5740 u114 114),Z2272,Z2272⟩,⟨Z3384,(R Z6990 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z164,Z3694,Z7600,Z164⟩,⟨Z940,Z4804,Z940,Z940⟩,⟨Z1824,(R Z5353 u100 100),Z1824,Z1824⟩,⟨(R u121 Z2547 121),Z6082,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4002 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1082,Z4957,Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R Z5462 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2692,(R Z6506 u88 88),Z2692,Z2692⟩⟩,⟨⟨(R u28 Z562 28),(R Z4306 u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1346 28),(R Z5096 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2185,(R Z5632 u114 114),Z2185,Z2185⟩,⟨(R (R u121 Z2964 121) u125 125),Z6809,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z771,(R Z4644 u124 124),Z771,Z771⟩,⟨(R u127 Z1597 127),(R Z5218 u117 117),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2332,(R (R Z5775 u114 114) u117 117),Z2332,Z2332⟩,⟨Z3451,Z7147,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,(R Z7187 u75 75),(R u1 Z5 1)⟩,⟨Z782,(R Z4675 u114 114),Z782,Z782⟩,⟨Z1614,(R Z5241 u114 114),Z1614,Z1614⟩,⟨(R Z2344 u125 125),(R (R Z5784 u117 117) u124 124),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z188,Z3712,Z7614,Z188⟩,⟨Z947,(R Z4826 u100 100),Z947,Z947⟩,⟨Z1829,(R (R Z5359 u100 100) u117 117),Z1829,Z1829⟩,⟨(R u54 Z2566 54),(R Z6102 u75 75),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u1 Z389 1),Z4032,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z4982,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u71 Z2010 71),(R Z5471 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z6526 u88 88),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z583,(R Z4322 u100 100),Z583,Z583⟩,⟨Z1378,Z5112,Z1378,Z1378⟩,⟨Z2194,(R Z5640 u114 114),Z2194,Z2194⟩,⟨(R u57 Z3021 57),(R Z6832 u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3524,(R Z7264 u75 75),(R u65 Z26 65)⟩,⟨(R Z808 u79 79),Z4735,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u65 Z1700 65),(R Z5266 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2402,(R Z5832 u117 117),Z2402,Z2402⟩⟩,⟨⟨Z268,Z3758,(R Z7713 u88 88),Z268⟩,⟨Z974,(R (R Z4845 u100 100) u117 117),Z974,Z974⟩,⟨Z1879,Z5385,Z1879,Z1879⟩,⟨Z2643,(R Z6202 u75 75),Z2643,Z2643⟩⟩,⟨⟨Z459,Z4131,Z459,Z459⟩,⟨(R u71 Z1169 71),(R Z5027 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2053,(R Z5499 u117 117),Z2053,Z2053⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6638,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z631,(R Z4364 u124 124),Z631,Z631⟩,⟨(R u28 Z1403 28),(R Z5131 u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2237 u75 75),(R Z5673 u100 100),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u127 Z3255 127),(R Z6884 u75 75),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,Z7393,(R u1 Z42 1)⟩,⟨Z864,(R Z4762 u114 114),Z864,Z864⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5308 u117 117) u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2454,Z5954,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z314 7),Z3824,Z7813,(R u7 Z314 7)⟩,⟨(R u28 Z990 28),(R Z4877 u114 114),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1925,(R Z5412 u117 117),Z1925,Z1925⟩,⟨Z2662,Z6350,Z2662,Z2662⟩⟩,⟨⟨Z488,Z4201,Z488,Z488⟩,⟨Z1208,Z5062,Z1208,Z1208⟩,⟨Z2083,(R Z5589 u100 100),Z2083,Z2083⟩,⟨(R Z2874 u117 117),Z6710,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4458,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5163 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2253,(R (R Z5698 u100 100) u117 117),Z2253,Z2253⟩,⟨Z3351,Z6920,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3647,(R Z7518 u88 88),(R u7 (R u1 Z100 1) 7)⟩,⟨Z911,Z4791,Z911,Z911⟩,⟨Z1808,(R Z5340 u100 100),Z1808,Z1808⟩,⟨Z2493,Z6022,Z2493,Z2493⟩⟩,⟨⟨(R u7 Z337 7),Z3868,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1051,(R Z4915 u114 114),Z1051,Z1051⟩,⟨(R Z1973 u118 118),(R Z5441 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2678,Z6430,Z2678,Z2678⟩⟩,⟨⟨Z548,Z4276,Z548,Z548⟩,⟨Z1282,(R Z5082 u114 114),Z1282,Z1282⟩,⟨(R (R Z2157 u46 46) u58 58),Z5614,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6762 u75 75),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z713 7),Z4558,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1574,Z5200,Z1574,Z1574⟩,⟨(R Z2291 u124 124),(R Z5750 u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3415,Z7032,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3475,(R Z7201 u75 75),(R u1 Z13 1)⟩,⟨Z796,(R (R Z4686 u114 114) u124 124),Z796,Z796⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5247 u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2377 126),(R Z5800 u124 124),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R Z192 u100 100),Z3718,(R Z7639 u88 88),(R Z192 u100 100)⟩,⟨Z956,Z4830,Z956,Z956⟩,⟨Z1833,Z5365,Z1833,Z1833⟩,⟨Z2613,(R Z6126 u88 88),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z418 65),Z4058,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1129,(R Z4989 u124 124),Z1129,Z1129⟩,⟨(R u71 Z2018 71),(R Z5477 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2735,Z6582,Z2735,Z2735⟩⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z4334,(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R (R Z1390 u75 75) u92 92),Z5117,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2207,(R (R Z5648 u117 117) u124 124),Z2207,Z2207⟩,⟨(R u57 Z3034 57),Z6852,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R Z7275 u75 75),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),Z4743,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R Z5275 u124 124),Z1706,Z1706⟩,⟨Z2423,(R (R Z5841 u114 114) u124 124),Z2423,Z2423⟩⟩,⟨⟨Z288,Z3763,(R Z7727 u88 88),Z288⟩,⟨(R u28 Z978 28),(R Z4857 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1895,(R Z5391 u114 114),Z1895,Z1895⟩,⟨Z2647,(R Z6218 u75 75),Z2647,Z2647⟩⟩,⟨⟨Z470,Z4146,Z470,Z470⟩,⟨(R u71 Z1175 71),(R Z5038 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2059,(R Z5506 u124 124),Z2059,Z2059⟩,⟨Z2837,Z6654,Z2837,Z2837⟩⟩,⟨⟨(R Z646 u79 79),(R Z4416 u124 124),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u28 Z1407 28),(R Z5135 u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2241 u75 75),(R (R Z5681 u100 100) u114 114),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6888,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,Z7463,(R u65 Z62 65)⟩,⟨Z879,(R Z4772 u100 100),Z879,Z879⟩,⟨Z1770,Z5316,Z1770,Z1770⟩,⟨Z2472,Z5970,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z318 71),Z3835,Z7844,(R u71 Z318 71)⟩,⟨Z1012,(R Z4887 u124 124),Z1012,Z1012⟩,⟨Z1937,(R Z5427 u117 117),Z1937,Z1937⟩,⟨Z2666,Z6374,Z2666,Z2666⟩⟩,⟨⟨Z492,(R Z4238 u117 117),Z492,Z492⟩,⟨(R u57 Z1248 57),Z5066,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2112 121),(R (R Z5594 u100 100) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2885,(R Z6731 u75 75),Z2885,Z2885⟩⟩,⟨⟨Z682,(R Z4474 u100 100),Z682,Z682⟩,⟨Z1484,(R (R Z5179 u114 114) u117 117),Z1484,Z1484⟩,⟨Z2257,(R (R (R Z5703 u100 100) u117 117) u124 124),Z2257,Z2257⟩,⟨Z3357,Z6955,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,Z7559,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z915 u114 114),(R Z4795 u117 117),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1816 u100 100),Z5344,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2503 u128 128),Z6042,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z3974,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1072 u117 117),(R Z4931 u114 114),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,(R (R Z5448 u100 100) u114 114),Z1977,Z1977⟩,⟨Z2682,(R Z6450 u88 88),Z2682,Z2682⟩⟩,⟨⟨Z553,(R Z4290 u114 114),Z553,Z553⟩,⟨Z1322,Z5089,Z1322,Z1322⟩,⟨Z2166,Z5620,Z2166,Z2166⟩,⟨(R u121 Z2953 121),Z6788,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4576 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1580,Z5205,Z1580,Z1580⟩,⟨Z2295,(R Z5757 u117 117),Z2295,Z2295⟩,⟨Z3427,(R Z7049 u75 75),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3500,(R Z7226 u75 75),(R u1 Z17 1)⟩,⟨Z800,(R Z4696 u117 117),Z800,Z800⟩,⟨(R u1 Z1663 1),(R Z5253 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2386 126),(R Z5807 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3735,Z7669,(R u7 (R u1 Z207 1) 7)⟩,⟨Z966,(R Z4834 u117 117),Z966,Z966⟩,⟨Z1837,(R Z5371 u124 124),Z1837,Z1837⟩,⟨Z2623,Z6154,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z431 65),Z4078,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1139 7),(R (R Z5000 u100 100) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R Z5486 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6606,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R Z4348 u114 114),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R u28 Z1395 28),(R Z5121 u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2214,(R Z5660 u100 100),Z2214,Z2214⟩,⟨(R u121 Z3058 121),Z6861,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,Z7294,(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R Z4749 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,(R Z5288 u117 117),Z1726,Z1726⟩,⟨(R u127 Z2430 127),(R Z5854 u114 114),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z294,Z3793,Z7792,Z294⟩,⟨Z982,(R Z4864 u117 117),Z982,Z982⟩,⟨Z1902,(R Z5399 u117 117),Z1902,Z1902⟩,⟨Z2652,Z6294,Z2652,Z2652⟩⟩,⟨⟨Z479,(R Z4168 u114 114),Z479,Z479⟩,⟨Z1197,(R (R Z5045 u114 114) u124 124),Z1197,Z1197⟩,⟨Z2072,(R Z5529 u100 100),Z2072,Z2072⟩,⟨(R Z2850 u63 63),Z6678,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z651 u79 79),Z4432,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u28 Z1411 28),(R Z5144 u117 117),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2245,(R Z5688 u100 100),Z2245,Z2245⟩,⟨Z3318,Z6893,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3611,Z7479,(R u65 Z66 65)⟩,⟨Z887,(R Z4780 u117 117),Z887,Z887⟩,⟨Z1787,Z5320,Z1787,Z1787⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5986 u88 88),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z3854,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1020 u92 92),(R Z4898 u117 117),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1955,Z5433,Z1955,Z1955⟩,⟨Z2670,Z6390,Z2670,Z2670⟩⟩,⟨⟨Z509,Z4254,Z509,Z509⟩,⟨(R u121 Z1268 121),Z5073,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),(R Z5602 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2910,Z6741,Z2910,Z2910⟩⟩,⟨⟨Z696,(R (R Z4498 u100 100) u117 117),Z696,Z696⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5185 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2261,Z5733,Z2261,Z2261⟩,⟨Z3375,Z6980,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z161,Z3689,(R Z7586 u88 88),Z161⟩,⟨Z932,(R Z4801 u100 100),Z932,Z932⟩,⟨Z1821,(R Z5348 u117 117),Z1821,Z1821⟩,⟨(R u57 Z2509 57),Z6066,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z361 71),Z3988,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1076,(R Z4948 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R (R Z5452 u100 100) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2686,Z6486,Z2686,Z2686⟩⟩,⟨⟨Z557,(R Z4297 u117 117),Z557,Z557⟩,⟨(R (R Z1340 u92 92) u94 94),Z5093,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2177,(R Z5626 u114 114),Z2177,Z2177⟩,⟨(R u121 Z2961 121),(R Z6795 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z758,(R Z4614 u124 124),Z758,Z758⟩,⟨(R u127 Z1588 127),Z5214,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5770 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,Z7078,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R Z7260 u75 75),(R u65 Z21 65)⟩,⟨Z804,(R (R Z4715 u117 117) u124 124),Z804,Z804⟩,⟨(R u65 Z1692 65),Z5261,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2393 126),(R (R Z5824 u114 114) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3741,(R Z7705 u88 88),(R u71 (R u65 Z233 65) 71)⟩,⟨Z970,(R Z4840 u100 100),Z970,Z970⟩,⟨Z1844,(R Z5378 u117 117),Z1844,Z1844⟩,⟨Z2635,(R Z6178 u75 75),Z2635,Z2635⟩⟩,⟨⟨Z452,(R Z4114 u124 124),Z452,Z452⟩,⟨(R u7 Z1146 7),(R Z5019 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,(R Z5494 u114 114),Z2042,Z2042⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6622,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z609,(R Z4355 u117 117),Z609,Z609⟩,⟨(R u28 Z1399 28),(R Z5125 u124 124),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2223,(R (R Z5666 u100 100) u114 114),Z2223,Z2223⟩,⟨(R (R Z3092 u58 58) u64 64),Z6869,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3581,Z7366,(R u1 Z38 1)⟩,⟨(R u65 Z853 65),Z4755,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,(R (R Z5299 u114 114) u117 117),Z1756,Z1756⟩,⟨(R u127 Z2439 127),(R (R Z5860 u114 114) u124 124),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z305 7),Z3806,Z7804,(R u7 Z305 7)⟩,⟨Z986,(R Z4870 u114 114),Z986,Z986⟩,⟨(R Z1921 u117 117),(R Z5405 u114 114),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2658,Z6322,Z2658,Z2658⟩⟩,⟨⟨Z483,Z4179,Z483,Z483⟩,⟨Z1204,Z5058,Z1204,Z1204⟩,⟨(R Z2079 u100 100),(R Z5581 u117 117),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u127 Z2859 127),Z6694,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z657,(R Z4448 u114 114),Z657,Z657⟩,⟨(R u28 Z1415 28),Z5150,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2249,(R (R Z5693 u100 100) u114 114),Z2249,Z2249⟩,⟨Z3326,Z6897,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,Z7499,(R u65 Z70 65)⟩,⟨Z901,(R Z4787 u100 100),Z901,Z901⟩,⟨Z1791,Z5324,Z1791,Z1791⟩,⟨Z2485,Z6006,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z332 71),Z3861,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1032,Z4905,Z1032,Z1032⟩,⟨Z1963,(R Z5437 u114 114),Z1963,Z1963⟩,⟨Z2674,(R Z6406 u88 88),Z2674,Z2674⟩⟩,⟨⟨Z518,Z4263,Z518,Z518⟩,⟨(R u121 Z1276 121),Z5078,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z5608,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2929 u88 88) u128 128),(R Z6752 u75 75),(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4546 u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1553,Z5193,Z1553,Z1553⟩,⟨Z2275,(R (R Z5741 u114 114) u124 124),Z2275,Z2275⟩,⟨Z3385,Z7012,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z165,Z3696,Z7601,Z165⟩,⟨Z941,(R Z4807 u114 114),Z941,Z941⟩,⟨Z1825,(R Z5354 u100 100),Z1825,Z1825⟩,⟨(R u121 Z2548 121),Z6086,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4010,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1088,(R Z4960 u114 114),Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z5464,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2699,(R Z6510 u88 88),Z2699,Z2699⟩⟩,⟨⟨(R u28 Z563 28),(R Z4308 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1347 28),(R Z5098 u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2186,(R Z5634 u117 117),Z2186,Z2186⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6813,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z774,(R Z4650 u114 114),Z774,Z774⟩,⟨(R Z1600 u79 79),(R Z5220 u124 124),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2334,(R Z5776 u114 114),Z2334,Z2334⟩,⟨Z3452,Z7153,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3471,(R Z7189 u75 75),(R u1 Z6 1)⟩,⟨Z783,(R (R Z4678 u114 114) u117 117),Z783,Z783⟩,⟨(R u28 Z1623 28),Z5242,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2345 u125 125),(R Z5786 u124 124),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R Z189 u100 100),Z3713,Z7615,(R Z189 u100 100)⟩,⟨Z948,Z4827,Z948,Z948⟩,⟨Z1830,(R Z5360 u100 100),Z1830,Z1830⟩,⟨(R u54 Z2572 54),Z6110,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4036 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z4985 u114 114),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u71 Z2012 71),Z5474,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2717 u100 100) u124 124),(R Z6530 u88 88),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨Z585,(R Z4323 u100 100),Z585,Z585⟩,⟨Z1385,(R Z5113 u124 124),Z1385,Z1385⟩,⟨Z2196,(R (R Z5641 u114 114) u124 124),Z2196,Z2196⟩,⟨(R u57 Z3022 57),(R Z6834 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3525,(R Z7268 u75 75),(R u65 Z27 65)⟩,⟨(R Z809 u79 79),Z4736,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u65 Z1701 65),Z5270,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2403,(R (R Z5833 u117 117) u124 124),Z2403,Z2403⟩⟩,⟨⟨Z269,Z3759,(R Z7714 u88 88),Z269⟩,⟨(R u28 Z975 28),(R Z4846 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1885,(R Z5386 u117 117),Z1885,Z1885⟩,⟨Z2644,(R Z6206 u75 75),Z2644,Z2644⟩⟩,⟨⟨Z460,Z4138,Z460,Z460⟩,⟨(R u71 Z1171 71),(R Z5034 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2054,(R Z5501 u124 124),Z2054,Z2054⟩,⟨Z2825,Z6642,Z2825,Z2825⟩⟩,⟨⟨Z632,Z4370,Z632,Z632⟩,⟨(R u28 Z1404 28),(R (R Z5132 u100 100) u114 114),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2238 u75 75),(R (R Z5674 u100 100) u114 114),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u127 Z3256 127),Z6885,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R Z7440 u88 88),(R u1 Z43 1)⟩,⟨Z873,(R Z4764 u117 117),Z873,Z873⟩,⟨(R Z1763 u114 114),(R Z5310 u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2459,Z5958,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z315 7),Z3825,Z7823,(R u7 Z315 7)⟩,⟨Z999,(R Z4883 u114 114),Z999,Z999⟩,⟨Z1928,(R (R Z5413 u117 117) u124 124),Z1928,Z1928⟩,⟨Z2663,(R Z6358 u88 88),Z2663,Z2663⟩⟩,⟨⟨Z489,(R Z4230 u114 114),Z489,Z489⟩,⟨Z1235,Z5063,Z1235,Z1235⟩,⟨(R u57 Z2086 57),(R Z5591 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2878,Z6713,Z2878,Z2878⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4462 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5170 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2254,(R Z5699 u100 100),Z2254,Z2254⟩,⟨Z3352,Z6928,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3649,(R Z7520 u88 88),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z912 u114 114),Z4792,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1813 u100 100),Z5341,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2495,Z6026,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z338 7),Z3875,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1054,(R Z4919 u124 124),Z1054,Z1054⟩,⟨(R Z1974 u118 118),(R Z5444 u100 100),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2679,Z6434,Z2679,Z2679⟩⟩,⟨⟨(R u28 Z549 28),Z4278,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1288,(R Z5084 u117 117),Z1288,Z1288⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5615 u124 124),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2949 121),Z6767,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4562,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1576 u63 63),Z5201,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R (R Z2292 u100 100) u124 124),Z5754,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3422,(R Z7038 u75 75),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3489,(R Z7207 u75 75),(R u1 Z14 1)⟩,⟨Z797,(R (R Z4687 u114 114) u124 124),Z797,Z797⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z5248 u100 100),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R u126 Z2380 126),(R Z5802 u114 114),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3721,(R Z7641 u88 88),(R u7 (R u1 Z195 1) 7)⟩,⟨Z958,Z4831,Z958,Z958⟩,⟨Z1834,(R Z5367 u114 114),Z1834,Z1834⟩,⟨Z2616,Z6138,Z2616,Z2616⟩⟩,⟨⟨(R u65 Z421 65),Z4060,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),(R (R Z4996 u100 100) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),(R Z5479 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2738,Z6586,Z2738,Z2738⟩⟩,⟨⟨(R Z594 u75 75),Z4338,(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R (R Z1391 u75 75) u92 92),Z5118,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨Z2209,(R Z5650 u124 124),Z2209,Z2209⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6856,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3548,(R Z7283 u75 75),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R Z4745 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z5279 u114 114),Z1712,Z1712⟩,⟨(R Z2426 u63 63),(R (R Z5848 u117 117) u124 124),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z289,Z3776,(R Z7728 u88 88),Z289⟩,⟨(R u28 Z979 28),Z4859,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1897,(R Z5393 u117 117),Z1897,Z1897⟩,⟨Z2648,(R Z6226 u75 75),Z2648,Z2648⟩⟩,⟨⟨Z472,Z4150,Z472,Z472⟩,⟨Z1193,(R Z5040 u124 124),Z1193,Z1193⟩,⟨Z2064,(R Z5517 u117 117),Z2064,Z2064⟩,⟨(R Z2847 u63 63),Z6666,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R Z647 u79 79),(R Z4422 u100 100),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u28 Z1408 28),(R (R Z5136 u100 100) u124 124),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2242,(R (R Z5683 u100 100) u117 117),Z2242,Z2242⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6889,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3606,Z7466,(R u65 Z63 65)⟩,⟨Z882,Z4773,Z882,Z882⟩,⟨Z1771,Z5317,Z1771,Z1771⟩,⟨(R (R Z2475 u46 46) u64 64),Z5974,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z3837,Z7845,(R u71 Z319 71)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z4890 u114 114) u117 117),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z1951,(R Z5429 u124 124),Z1951,Z1951⟩,⟨Z2667,Z6378,Z2667,Z2667⟩⟩,⟨⟨Z499,(R Z4240 u117 117),Z499,Z499⟩,⟨(R u57 Z1253 57),(R Z5067 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2115 121),(R Z5595 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2888,Z6733,Z2888,Z2888⟩⟩,⟨⟨Z683,(R Z4478 u100 100),Z683,Z683⟩,⟨Z1485,(R Z5180 u114 114),Z1485,Z1485⟩,⟨Z2258,(R (R Z5705 u100 100) u124 124),Z2258,Z2258⟩,⟨Z3359,Z6957,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3663,Z7562,Z141⟩,⟨(R Z916 u114 114),Z4796,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1817,Z5345,Z1817,Z1817⟩,⟨(R Z2504 u128 128),Z6046,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z3976,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1073 u117 117),(R Z4935 u124 124),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1981 7),(R Z5449 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2683,Z6462,Z2683,Z2683⟩⟩,⟨⟨(R u28 Z554 28),(R Z4291 u114 114),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5090 u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2171,(R Z5621 u117 117),Z2171,Z2171⟩,⟨(R u121 Z2955 121),Z6789,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4582 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1583 127),(R Z5206 u124 124),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2310,(R Z5759 u124 124),Z2310,Z2310⟩,⟨Z3428,Z7056,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R (R Z7244 u75 75) u88 88),(R u1 Z18 1)⟩,⟨Z801,(R Z4702 u124 124),Z801,Z801⟩,⟨(R u1 Z1666 1),(R (R Z5254 u100 100) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2388 126),(R Z5809 u124 124),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3737,Z7680,(R u71 (R u65 Z221 65) 71)⟩,⟨Z967,Z4835,Z967,Z967⟩,⟨Z1838,Z5373,Z1838,Z1838⟩,⟨Z2629,Z6162,Z2629,Z2629⟩⟩,⟨⟨(R Z436 u75 75),Z4082,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u7 Z1141 7),(R Z5010 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R Z5488 u114 114),Z2030,Z2030⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6610,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R Z598 u92 92),Z4350,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1396 28),Z5122,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2216,(R (R Z5661 u100 100) u124 124),Z2216,Z2216⟩,⟨(R u121 Z3059 121),Z6864,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨Z35,Z3564,Z7295,Z35⟩,⟨(R u65 Z847 65),Z4751,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,(R Z5294 u117 117),Z1729,Z1729⟩,⟨Z2432,(R (R Z5855 u114 114) u124 124),Z2432,Z2432⟩⟩,⟨⟨Z295,Z3795,Z7798,Z295⟩,⟨Z983,Z4865,Z983,Z983⟩,⟨Z1908,(R Z5401 u124 124),Z1908,Z1908⟩,⟨Z2655,(R Z6306 u88 88),Z2655,Z2655⟩⟩,⟨⟨Z480,Z4170,Z480,Z480⟩,⟨Z1198,(R Z5051 u117 117),Z1198,Z1198⟩,⟨Z2076,(R (R Z5573 u114 114) u117 117),Z2076,Z2076⟩,⟨(R u127 Z2856 127),Z6682,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z652,Z4434,Z652,Z652⟩,⟨(R u28 Z1412 28),Z5145,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2246,(R (R Z5689 u100 100) u117 117),Z2246,Z2246⟩,⟨Z3319,Z6894,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z7484,(R u65 Z67 65)⟩,⟨Z891,(R Z4782 u124 124),Z891,Z891⟩,⟨Z1788,(R Z5321 u114 114),Z1788,Z1788⟩,⟨Z2481,Z5994,Z2481,Z2481⟩⟩,⟨⟨(R u71 Z326 71),Z3858,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z4899 u117 117) u124 124),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z1957,Z5434,Z1957,Z1957⟩,⟨Z2671,Z6394,Z2671,Z2671⟩⟩,⟨⟨Z514,Z4255,Z514,Z514⟩,⟨(R u121 Z1270 121),Z5075,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),(R Z5604 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6743,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4506 u100 100) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5187 u117 117),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2262,(R Z5736 u124 124),Z2262,Z2262⟩,⟨Z3380,(R Z6987 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z162,Z3690,Z7597,Z162⟩,⟨Z935,Z4802,Z935,Z935⟩,⟨Z1822,Z5349,Z1822,Z1822⟩,⟨(R u57 Z2512 57),Z6070,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z362 71),Z3990,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1077,(R Z4950 u124 124),Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R Z5458 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2689,(R Z6498 u88 88),Z2689,Z2689⟩⟩,⟨⟨(R u28 Z558 28),(R Z4298 u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1341,Z5094,Z1341,Z1341⟩,⟨Z2180,(R Z5628 u117 117),Z2180,Z2180⟩,⟨(R u121 Z2962 121),Z6804,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z759,(R Z4616 u124 124),Z759,Z759⟩,⟨(R u127 Z1592 127),Z5215,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2325,(R Z5772 u124 124),Z2325,Z2325⟩,⟨Z3446,Z7140,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R Z7261 u75 75),(R u65 Z22 65)⟩,⟨(R Z805 u79 79),(R (R Z4716 u117 117) u124 124),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u65 Z1694 65),(R Z5262 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2394 126),(R Z5825 u114 114),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z247,Z3754,(R Z7707 u88 88),Z247⟩,⟨Z971,(R Z4842 u100 100),Z971,Z971⟩,⟨Z1871,(R Z5380 u124 124),Z1871,Z1871⟩,⟨Z2637,(R Z6182 u75 75),Z2637,Z2637⟩⟩,⟨⟨Z453,(R Z4116 u124 124),Z453,Z453⟩,⟨(R u7 Z1148 7),Z5022,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,(R (R Z5495 u114 114) u117 117),Z2044,Z2044⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6626,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z615,(R Z4356 u117 117),Z615,Z615⟩,⟨(R u28 Z1400 28),(R Z5127 u100 100),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2226,(R (R Z5668 u100 100) u117 117),Z2226,Z2226⟩,⟨(R u126 Z3205 126),Z6874,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3583,Z7373,(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R Z4756 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5300 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u127 Z2441 127),(R (R Z5864 u117 117) u124 124),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3818,Z7806,(R u7 Z306 7)⟩,⟨(R u28 Z987 28),(R Z4872 u117 117),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1922 u117 117),(R (R Z5406 u114 114) u124 124),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2659,Z6330,Z2659,Z2659⟩⟩,⟨⟨Z485,(R Z4182 u124 124),Z485,Z485⟩,⟨Z1205,Z5059,Z1205,Z1205⟩,⟨Z2080,(R (R Z5582 u117 117) u124 124),Z2080,Z2080⟩,⟨(R u127 Z2860 127),Z6698,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z663,Z4450,Z663,Z663⟩,⟨(R u28 Z1419 28),(R Z5151 u114 114),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨Z2250,(R (R (R Z5694 u100 100) u114 114) u117 117),Z2250,Z2250⟩,⟨Z3327,Z6898,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,Z7504,(R u65 Z71 65)⟩,⟨Z902,Z4788,Z902,Z902⟩,⟨Z1802,(R Z5325 u124 124),Z1802,Z1802⟩,⟨Z2487,Z6010,Z2487,Z2487⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3862,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1044,Z4908,Z1044,Z1044⟩,⟨Z1965,Z5438,Z1965,Z1965⟩,⟨Z2675,Z6414,Z2675,Z2675⟩⟩,⟨⟨Z519,(R Z4266 u100 100),Z519,Z519⟩,⟨(R u121 Z1277 121),Z5079,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2131,Z5610,Z2131,Z2131⟩,⟨(R (R (R Z2930 u88 88) u118 118) u128 128),(R Z6755 u75 75),(R (R (R Z2930 u88 88) u118 118) u128 128),(R (R (R Z2930 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4548 u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1554,Z5195,Z1554,Z1554⟩,⟨Z2281,(R Z5745 u124 124),Z2281,Z2281⟩,⟨Z3386,Z7014,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z166,Z3707,Z7603,Z166⟩,⟨Z942,(R Z4809 u117 117),Z942,Z942⟩,⟨Z1826,(R Z5356 u100 100),Z1826,Z1826⟩,⟨(R (R Z2556 u114 114) u117 117),Z6090,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩⟩,⟨⟨(R u71 Z369 71),Z4012,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u54 Z1089 54),(R Z4962 u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1996 7),Z5466,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z6514 u88 88),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z564,Z4314,Z564,Z564⟩,⟨(R u28 Z1349 28),Z5099,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2187,(R Z5636 u124 124),Z2187,Z2187⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6814,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z777,(R Z4658 u117 117),Z777,Z777⟩,⟨Z1606,(R Z5235 u100 100),Z1606,Z1606⟩,⟨Z2336,(R (R Z5777 u114 114) u124 124),Z2336,Z2336⟩,⟨Z3454,Z7158,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3472,(R Z7198 u75 75),(R u1 Z7 1)⟩,⟨Z784,(R (R Z4680 u114 114) u117 117),Z784,Z784⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z5243 u117 117),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R Z2346 u125 125),(R Z5794 u124 124),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R Z190 u100 100),Z3715,Z7623,(R Z190 u100 100)⟩,⟨Z950,Z4828,Z950,Z950⟩,⟨Z1831,(R (R Z5361 u100 100) u124 124),Z1831,Z1831⟩,⟨Z2576,Z6114,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z398 1),(R Z4042 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z4986,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2013 71),(R Z5475 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z6570,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z587,Z4326,Z587,Z587⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5115 u100 100),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2198,(R Z5645 u124 124),Z2198,Z2198⟩,⟨(R u57 Z3032 57),(R Z6835 u88 88),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,(R Z7270 u75 75),(R u65 Z28 65)⟩,⟨Z811,Z4738,Z811,Z811⟩,⟨(R u65 Z1703 65),(R Z5271 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2408,(R Z5835 u124 124),Z2408,Z2408⟩⟩,⟨⟨Z270,Z3760,(R Z7723 u88 88),Z270⟩,⟨Z976,(R (R Z4847 u100 100) u124 124),Z976,Z976⟩,⟨Z1893,Z5387,Z1893,Z1893⟩,⟨Z2645,(R Z6210 u75 75),Z2645,Z2645⟩⟩,⟨⟨Z461,Z4139,Z461,Z461⟩,⟨(R u71 Z1172 71),(R Z5036 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2055,(R Z5503 u117 117),Z2055,Z2055⟩,⟨Z2826,Z6646,Z2826,Z2826⟩⟩,⟨⟨Z635,(R Z4408 u117 117),Z635,Z635⟩,⟨(R u28 Z1405 28),(R Z5133 u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2239 u75 75),(R (R Z5676 u100 100) u117 117),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u127 Z3257 127),Z6886,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,Z7457,(R u1 Z44 1)⟩,⟨Z875,(R Z4766 u124 124),Z875,Z875⟩,⟨(R (R Z1764 u100 100) u114 114),Z5314,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2461,(R Z5962 u75 75),Z2461,Z2461⟩⟩,⟨⟨(R u7 Z316 7),Z3830,Z7825,(R u7 Z316 7)⟩,⟨Z1000,Z4884,Z1000,Z1000⟩,⟨Z1931,(R Z5415 u124 124),Z1931,Z1931⟩,⟨Z2664,Z6366,Z2664,Z2664⟩⟩,⟨⟨Z490,(R Z4232 u114 114),Z490,Z490⟩,⟨(R u57 Z1239 57),Z5064,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),(R (R Z5592 u100 100) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u54 Z2882 54),Z6725,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z679,(R Z4464 u124 124),Z679,Z679⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5176 u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2255,(R (R Z5700 u100 100) u124 124),Z2255,Z2255⟩,⟨Z3353,Z6934,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3651,Z7535,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z913 u114 114),(R Z4793 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1814 u100 100),Z5342,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2498,Z6030,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z339 7),Z3881,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1060,Z4921,Z1060,Z1060⟩,⟨(R Z1975 u118 118),(R Z5445 u100 100),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2680,Z6442,Z2680,Z2680⟩⟩,⟨⟨Z551,Z4280,Z551,Z551⟩,⟨(R u28 Z1302 28),Z5085,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5618,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2951 121),Z6785,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4568 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1578 u63 63),(R Z5202 u114 114),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5755 u114 114),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3424,(R Z7041 u75 75),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R Z7220 u75 75),(R u1 Z15 1)⟩,⟨Z798,(R (R Z4688 u114 114) u124 124),Z798,Z798⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R Z5251 u100 100),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2382 126),(R (R Z5803 u114 114) u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3722,Z7663,(R u7 (R u1 Z205 1) 7)⟩,⟨Z961,(R Z4832 u114 114),Z961,Z961⟩,⟨Z1835,(R Z5369 u117 117),Z1835,Z1835⟩,⟨Z2619,Z6142,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z422 65),Z4062,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),(R (R Z4998 u100 100) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),(R Z5482 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2745 u61 61),Z6594,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R Z4346 u114 114),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R (R Z1392 u75 75) u92 92),Z5119,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2210,(R (R Z5657 u100 100) u114 114),Z2210,Z2210⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6858,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,(R Z7288 u75 75),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z4746,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,(R Z5281 u117 117),Z1723,Z1723⟩,⟨Z2428,(R Z5850 u124 124),Z2428,Z2428⟩⟩,⟨⟨Z292,Z3780,(R Z7729 u88 88),Z292⟩,⟨Z980,Z4861,Z980,Z980⟩,⟨Z1898,(R Z5395 u124 124),Z1898,Z1898⟩,⟨Z2649,Z6262,Z2649,Z2649⟩⟩,⟨⟨Z476,Z4158,Z476,Z476⟩,⟨Z1194,(R (R Z5043 u114 114) u117 117),Z1194,Z1194⟩,⟨Z2070,(R (R Z5526 u100 100) u114 114),Z2070,Z2070⟩,⟨Z2848,Z6670,Z2848,Z2848⟩⟩,⟨⟨(R Z649 u79 79),Z4428,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u28 Z1409 28),Z5138,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2243,(R Z5684 u100 100),Z2243,Z2243⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z6890 u88 88),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3609,Z7469,(R u65 Z64 65)⟩,⟨Z884,Z4774,Z884,Z884⟩,⟨Z1773,Z5318,Z1773,Z1773⟩,⟨(R (R Z2477 u46 46) u64 64),Z5978,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z3840,Z7849,(R u71 Z321 71)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z4891 u114 114),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z1952,(R Z5431 u100 100),Z1952,Z1952⟩,⟨Z2668,Z6382,Z2668,Z2668⟩⟩,⟨⟨Z500,(R Z4246 u124 124),Z500,Z500⟩,⟨(R u57 Z1254 57),(R Z5069 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2117 121),(R (R Z5596 u100 100) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u54 Z2890 54),Z6736,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z689,(R (R Z4490 u100 100) u114 114),Z689,Z689⟩,⟨Z1487,(R (R Z5181 u114 114) u124 124),Z1487,Z1487⟩,⟨Z2259,(R Z5715 u124 124),Z2259,Z2259⟩,⟨Z3372,Z6976,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z155,Z3665,(R Z7583 u88 88),Z155⟩,⟨Z917,(R Z4797 u124 124),Z917,Z917⟩,⟨Z1819,(R Z5346 u114 114),Z1819,Z1819⟩,⟨(R Z2505 u128 128),Z6050,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z3980,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1074 u117 117),Z4937,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1984 7),(R (R Z5450 u100 100) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2684,Z6466,Z2684,Z2684⟩⟩,⟨⟨Z555,(R Z4292 u114 114),Z555,Z555⟩,⟨(R (R Z1337 u92 92) u94 94),Z5091,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2173,Z5622,Z2173,Z2173⟩,⟨(R u121 Z2956 121),Z6791,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4584 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1584,Z5209,Z1584,Z1584⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5766 u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3430,Z7064,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R Z7257 u75 75),(R u65 Z19 65)⟩,⟨Z802,(R Z4712 u117 117),Z802,Z802⟩,⟨(R u1 Z1672 1),(R Z5255 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2390 126),(R (R Z5812 u117 117) u124 124),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3738,Z7683,(R u71 (R u65 Z231 65) 71)⟩,⟨Z968,(R Z4836 u124 124),Z968,Z968⟩,⟨Z1839,Z5375,Z1839,Z1839⟩,⟨Z2632,Z6166,Z2632,Z2632⟩⟩,⟨⟨Z440,Z4084,Z440,Z440⟩,⟨(R u7 Z1143 7),(R Z5015 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2038,(R Z5490 u117 117),Z2038,Z2038⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6614,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z599,(R Z4353 u117 117),Z599,Z599⟩,⟨(R u28 Z1397 28),(R Z5123 u117 117),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2217,(R Z5663 u100 100),Z2217,Z2217⟩,⟨(R u121 Z3060 121),Z6865,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3569,Z7303,(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z4752,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,(R Z5296 u124 124),Z1735,Z1735⟩,⟨(R u127 Z2433 127),(R (R Z5857 u114 114) u117 117),(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨Z296,Z3799,Z7799,Z296⟩,⟨(R u28 Z984 28),(R Z4866 u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1919,(R Z5403 u114 114),Z1919,Z1919⟩,⟨Z2656,Z6314,Z2656,Z2656⟩⟩,⟨⟨Z481,(R Z4176 u117 117),Z481,Z481⟩,⟨Z1201,(R (R Z5052 u117 117) u124 124),Z1201,Z1201⟩,⟨(R Z2077 u100 100),(R Z5574 u114 114),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2857,Z6686,Z2857,Z2857⟩⟩,⟨⟨Z653,Z4438,Z653,Z653⟩,⟨(R u28 Z1413 28),(R Z5146 u124 124),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2247,(R Z5690 u100 100),Z2247,Z2247⟩,⟨Z3322,Z6895,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R Z7490 u88 88),(R u65 Z68 65)⟩,⟨Z892,Z4784,Z892,Z892⟩,⟨Z1789,Z5322,Z1789,Z1789⟩,⟨Z2482,Z5998,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z328 71),Z3859,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z4901 u124 124),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z1959,Z5435,Z1959,Z1959⟩,⟨Z2672,Z6398,Z2672,Z2672⟩⟩,⟨⟨Z515,Z4258,Z515,Z515⟩,⟨(R u121 Z1271 121),(R Z5076 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z5605,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z2926 u88 88) u118 118) u128 128),Z6744,(R (R (R Z2926 u88 88) u118 118) u128 128),(R (R (R Z2926 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4508 u100 100) u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5188 u117 117) u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2269,(R (R Z5739 u114 114) u117 117),Z2269,Z2269⟩,⟨Z3382,(R Z6988 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z163,Z3691,Z7598,Z163⟩,⟨Z938,Z4803,Z938,Z938⟩,⟨Z1823,(R Z5350 u124 124),Z1823,Z1823⟩,⟨(R u57 Z2518 57),Z6074,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z364 71),Z3998,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1079,(R Z4954 u100 100),Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R Z5460 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2691,(R Z6502 u88 88),Z2691,Z2691⟩⟩,⟨⟨(R u28 Z560 28),(R Z4300 u117 117),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1344 28),Z5095,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2183,(R Z5630 u124 124),Z2183,Z2183⟩,⟨(R u121 Z2963 121),(R Z6807 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z770,(R Z4642 u124 124),Z770,Z770⟩,⟨(R u127 Z1594 127),(R Z5216 u114 114),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2330,(R Z5774 u114 114),Z2330,Z2330⟩,⟨Z3447,Z7145,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R Z7262 u75 75),(R u65 Z23 65)⟩,⟨(R Z806 u79 79),(R Z4722 u124 124),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1695 65),(R Z5264 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2396,(R (R Z5826 u114 114) u124 124),Z2396,Z2396⟩⟩,⟨⟨Z265,Z3756,(R Z7708 u88 88),Z265⟩,⟨(R u28 Z972 28),(R (R Z4843 u100 100) u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1873,Z5383,Z1873,Z1873⟩,⟨Z2640,(R (R Z6190 u75 75) u88 88),Z2640,Z2640⟩⟩,⟨⟨Z456,Z4126,Z456,Z456⟩,⟨(R u7 Z1149 7),(R Z5023 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,(R Z5496 u114 114),Z2047,Z2047⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6630,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z620,Z4358,Z620,Z620⟩,⟨(R u28 Z1401 28),(R Z5128 u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2232,(R Z5669 u100 100),Z2232,Z2232⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),Z6876,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,Z7375,(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z4758,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1760 u100 100),(R (R Z5301 u114 114) u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u127 Z2444 127),(R Z5866 u124 124),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z308 7),Z3821,Z7808,(R u7 Z308 7)⟩,⟨(R u28 Z988 28),Z4873,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1923 u117 117),(R Z5408 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2660,Z6334,Z2660,Z2660⟩⟩,⟨⟨Z486,Z4190,Z486,Z486⟩,⟨Z1206,Z5060,Z1206,Z1206⟩,⟨(R Z2081 u100 100),(R Z5584 u124 124),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2868 127),Z6702,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4454 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1447,(R Z5155 u124 124),Z1447,Z1447⟩,⟨Z2251,(R (R Z5695 u100 100) u114 114),Z2251,Z2251⟩,⟨Z3328,Z6899,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3644,Z7508,(R u7 (R u1 Z89 1) 7)⟩,⟨Z904,Z4789,Z904,Z904⟩,⟨Z1803,(R Z5334 u114 114),Z1803,Z1803⟩,⟨Z2489,Z6014,Z2489,Z2489⟩⟩,⟨⟨Z334,Z3863,Z334,Z334⟩,⟨Z1046,(R Z4909 u100 100),Z1046,Z1046⟩,⟨Z1968,(R Z5439 u117 117),Z1968,Z1968⟩,⟨Z2676,Z6418,Z2676,Z2676⟩⟩,⟨⟨Z546,Z4270,Z546,Z546⟩,⟨(R u121 Z1279 121),Z5080,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,(R Z5611 u114 114),Z2136,Z2136⟩,⟨(R u57 Z2939 57),(R Z6759 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4554,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1556,Z5197,Z1556,Z1556⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5747 u117 117),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3388,Z7024,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z181,Z3708,Z7608,Z181⟩,⟨Z943,(R Z4811 u124 124),Z943,Z943⟩,⟨Z1827,(R (R Z5357 u100 100) u114 114),Z1827,Z1827⟩,⟨(R u54 Z2561 54),Z6094,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R Z386 u88 88),Z4014,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1108,(R Z4964 u124 124),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z5467 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6518 u88 88),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u28 Z565 28),Z4318,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1355,(R Z5100 u124 124),Z1355,Z1355⟩,⟨Z2188,(R Z5638 u114 114),Z2188,Z2188⟩,⟨Z3018,Z6816,Z3018,Z3018⟩⟩,⟨⟨Z779,(R Z4666 u124 124),Z779,Z779⟩,⟨(R u28 Z1611 28),Z5236,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2339,Z5780,Z2339,Z2339⟩,⟨Z3456,Z7168,Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37642 ok37642)
