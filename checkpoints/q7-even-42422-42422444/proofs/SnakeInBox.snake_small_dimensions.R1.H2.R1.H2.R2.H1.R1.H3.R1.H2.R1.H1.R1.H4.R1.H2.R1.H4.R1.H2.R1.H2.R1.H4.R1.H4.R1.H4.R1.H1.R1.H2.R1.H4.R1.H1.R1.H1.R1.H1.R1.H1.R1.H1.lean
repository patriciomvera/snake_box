import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s41998 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326223) (lf 7453250302382673575962) (lf 155653)) (node (lf 3422871587) (lf 8264979100320919928860) (lf 3422871587) (lf 3422871587)) (node (lf 120410416455883) (lf 123157516910646) (lf 120410416455883) (lf 120410416455883)) (node (lf 9003056068993060733092) (lf 1130512369127571492) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 647199) (lf 3227975) (lf 8781559997477323096102) (lf 647199)) (node (lf 130303739076749) (lf 136351522422836) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 8412679184486756958292) (lf 14295916691) (lf 14295916691)) (node (lf 131407411962027) (lf 1103509466550960216) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7822122132367603810436) (lf 3424627) (lf 8781623067663315697738) (lf 7822122132367603810436)) (node (lf 1107986125593821334) (lf 136354877866086) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885015) (lf 136354072559706) (lf 16711885015) (lf 16711885015)) (node (lf 1085498367919587504) (lf 6125012663782550487052) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10404369013426501148690) (lf 8634031073187070640152) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 15235375299) (lf 8855274923874838855732) (lf 15235375299) (lf 15235375299)) (node (lf 12913153249393488019486) (lf 1130525561656688652) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 1153058410315284696) (lf 891794095449096212) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 1409392645) (lf 3440925) (lf 999883785980477466) (lf 1409392645)) (node (lf 125356406571173) (lf 8486457122796149047324) (lf 125356406571173) (lf 125356406571173)) (node (lf 42336231399437) (lf 9150548933142830039098) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407277777095) (lf 1130525563401519142) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5436088337) (lf 3293521) (lf 8191246178216592326704) (lf 5436088337)) (node (lf 1369121227842879504) (lf 119859250413626) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9003002018649834406084) (lf 9150611997831264501844) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7315693645) (lf 7305577260705321746440) (lf 7315693645) (lf 7315693645))) (node (node (lf 118208171548823) (lf 3506557) (lf 118208171548823) (lf 118208171548823)) (node (lf 32439015923739) (lf 7822239236948668891180) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398212635) (lf 136354743648356) (lf 51133398212635) (lf 51133398212635)) (node (lf 111830139851395718072385586) (lf 8560027917512914272268) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1286173) (lf 128653061865496) (lf 1286173) (lf 1286173)) (node (lf 13758931077) (lf 116560312827956) (lf 13758931077) (lf 13758931077)) (node (lf 53332690051153) (lf 1103472078725873686) (lf 53332690051153) (lf 53332690051153)) (node (lf 761917) (lf 747680004065984534) (lf 761917) (lf 761917)))) (node (node (node (lf 1122313) (lf 3326247) (lf 1044931877552914464) (lf 1122313)) (node (lf 32438747504683) (lf 123155772080156) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465227) (lf 8412670172889455689804) (lf 5436465227) (lf 5436465227)) (node (lf 9076870067985174806694) (lf 1130531061630828592) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013723795) (lf 3277151) (lf 909831583702794302) (lf 12013723795)) (node (lf 12550840499) (lf 117661971955796) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 119861129461846) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856929839) (lf 1071931485487104008) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2214797335) (lf 112160387203096) (lf 2214797335) (lf 2214797335)) (node (lf 4094074909) (lf 112161729380396) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029609626) (lf 1130488177992351752) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9224480056518695862450) (lf 8560262104693537964044) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120956816408724) (lf 136349911810076) (lf 120956816408724) (lf 120956816408724)) (node (lf 14430036163) (lf 8855491096656953032756) (lf 14430036163) (lf 14430036163)) (node (lf 140752589652184) (lf 1130494776270176282) (lf 140752589652184) (lf 140752589652184)) (node (lf 2105585) (lf 8560145016600784257046) (lf 2105585) (lf 2105585)))) (node (node (node (lf 95118293082253) (lf 3506485) (lf 118753162035232) (lf 95118293082253)) (node (lf 26941055131685) (lf 123156845821996) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071978770998051014) (lf 9150593979034708475980) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712016101) (lf 1130522267014070342) (lf 16712016101) (lf 16712016101))) (node (node (lf 99516071190675) (lf 3391851) (lf 8191264204709729747014) (lf 99516071190675)) (node (lf 1499191) (lf 125358956118106) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 128657222615126) (lf 66526426882133) (lf 66526426882133)) (node (lf 1974385) (lf 7231790286609372577804) (lf 1974385) (lf 1974385))) (node (node (lf 119307280490633) (lf 8633886957998994522136) (lf 119307280490633) (lf 119307280490633)) (node (lf 17181425840) (lf 8855491092258906521644) (lf 17181425840) (lf 17181425840)) (node (lf 14832853197) (lf 1103463281961631756) (lf 14832853197) (lf 14832853197)) (node (lf 7986667575) (lf 693635711844433940) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819095707) (lf 8264952078723155656732) (lf 12819095707) (lf 12819095707)) (node (lf 15638143113) (lf 8412670160794827784246) (lf 15638143113) (lf 15638143113)) (node (lf 57731139264581) (lf 138000118136864) (lf 57731139264581) (lf 57731139264581)) (node (lf 3211529) (lf 8191327228716233981974) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548883) (lf 3211543) (lf 792718202181648410) (lf 548883)) (node (lf 87650737709102135901454371) (lf 102265050841116) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 129207314784459) (lf 126456051843126) (lf 129207314784459) (lf 129207314784459)) (node (lf 61029942616135) (lf 1103503965503078436) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695889) (lf 3162443) (lf 7305703380186586021930) (lf 1695889)) (node (lf 1062946280693858444) (lf 116560447045686) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 117661971955796) (lf 14698569923) (lf 14698569923)) (node (lf 9224444023324234498218) (lf 1130534362850115672) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 7822230220957885309060) (lf 3408249) (lf 1071975465952673872) (lf 7822230220957885309060)) (node (lf 8120623157) (lf 136355548954736) (lf 8120623157) (lf 8120623157)) (node (lf 136904298930389) (lf 9150639026026098540640) (lf 136904298930389) (lf 136904298930389)) (node (lf 974965) (lf 8781343810401557757964) (lf 974965) (lf 974965))) (node (node (lf 102814874558611) (lf 8412679151501408124952) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042086981) (lf 8043699249423435006004) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195679) (lf 1130488178797658132) (lf 123710025195679) (lf 123710025195679)) (node (lf 1007723) (lf 972858889278717972) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630814725) (lf 3211553) (lf 8560262112390119358490) (lf 4630814725)) (node (lf 56628540203047) (lf 8043744272225569259548) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939107644646129676) (lf 9150593969139103825978) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407143526599) (lf 1130512369530224682) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456905) (lf 3424597) (lf 7969903263730184568880) (lf 11879456905)) (node (lf 1369155862660481040) (lf 128655343566906) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9003002018649834291348) (lf 9150621005030519259220) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 15906726117) (lf 6051207670890045292552) (lf 15906726117) (lf 15906726117))) (node (node (lf 118209782210711) (lf 6715317487938654404632) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178115550791936065562) (lf 100067101294636) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357961290) (lf 9150666053121420951658) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2007251) (lf 7453376395475658784780) (lf 2007251) (lf 2007251))) (node (node (lf 51129505521691) (lf 98966515908636) (lf 51129505521691) (lf 51129505521691)) (node (lf 125908377247941) (lf 117659824472116) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332689952801) (lf 1130500273559961622) (lf 53332689952801) (lf 53332689952801)) (node (lf 2056413) (lf 82468741054486) (lf 2056413) (lf 2056413)))) (node (node (node (lf 145137145552900) (lf 3457325) (lf 107757508788256) (lf 145137145552900)) (node (lf 58827831894059) (lf 126454307012636) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 116561923440716) (lf 5302214727) (lf 5302214727)) (node (lf 66528037642343) (lf 1130514569895690302) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 891820483728162884) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 128657088397396) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 9150593984532266614870) (lf 135804653068487) (lf 135804653068487)) (node (lf 13503521126143398363182) (lf 8781397851398063046664) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5972893719) (lf 123155503644696) (lf 5972893719) (lf 5972893719)) (node (lf 1432179320012783646) (lf 116559775957036) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 6510321755) (lf 1130493675550572552) (lf 6510321755) (lf 6510321755)) (node (lf 958549) (lf 675621310113693716) (lf 958549) (lf 958549))) (node (node (lf 1302559) (lf 7822194192156302082076) (lf 1302559) (lf 1302559)) (node (lf 15503909063) (lf 8412553067204515938358) (lf 15503909063) (lf 15503909063)) (node (lf 7181492323) (lf 1103489671180615706) (lf 7181492323) (lf 7181492323)) (node (lf 3195139) (lf 7969876227838769135638) (lf 3195139) (lf 3195139)))) (node (node (node (lf 112710479093893) (lf 3391803) (lf 999917870841004064) (lf 112710479093893)) (node (lf 24741897609229) (lf 1409068) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 9150611993433217990732) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 61030211084363) (lf 1130534361642156102) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 117110136283283) (lf 3162479) (lf 999907975236288582) (lf 117110136283283)) (node (lf 3691307031) (lf 126458870415456) (lf 3691307031) (lf 3691307031)) (node (lf 66526426882073) (lf 8412724223781565628506) (lf 66526426882073) (lf 66526426882073)) (node (lf 62129856716849) (lf 7969660049559096819724) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 972861642219094152) (lf 7896026202248525037592) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5033730115) (lf 131952938975276) (lf 5033730115) (lf 5033730115)) (node (lf 15101304989) (lf 1130488178260787212) (lf 15101304989) (lf 15101304989)) (node (lf 16577781975) (lf 747678904554356756) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966841503) (lf 9150395794262824747036) (lf 14966841503) (lf 14966841503)) (node (lf 1044953874094915720) (lf 116560447045686) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 107598678076773038304280644) (lf 138001997414432) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326217) (lf 8781695096670051434518) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3326231) (lf 8781532969282489057306) (lf 1597573)) (node (lf 55528894275589) (lf 8412634117704157593628) (lf 55528894275589) (lf 55528894275589)) (node (lf 981897982156300482) (lf 136351656640566) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 56631493189671) (lf 1130534359360454692) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1140957193) (lf 3375437) (lf 8781541985277836836906) (lf 1140957193)) (node (lf 7449485359) (lf 125356540198966) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 9150566961834990714964) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941613) (lf 5460866824533992112136) (lf 1941613) (lf 1941613))) (node (node (lf 10256632915856673923090) (lf 3506553) (lf 8781695132953935151192) (lf 10256632915856673923090)) (node (lf 171531867439128) (lf 7527082324569524437036) (lf 171531867439128) (lf 171531867439128)) (node (lf 136903762026649) (lf 136354475212896) (lf 136903762026649) (lf 136903762026649)) (node (lf 974947) (lf 882782497342226444) (lf 974947) (lf 974947))) (node (node (lf 120407194820755) (lf 119856968712216) (lf 120407194820755) (lf 120407194820755)) (node (lf 13758931139) (lf 8855355988668131672116) (lf 13758931139) (lf 13758931139)) (node (lf 122610245099679) (lf 1130507970007253012) (lf 122610245099679) (lf 122610245099679)) (node (lf 2056411) (lf 8781650059574266019860) (lf 2056411) (lf 2056411)))) (node (node (node (lf 13221568645) (lf 3424547) (lf 882795691481792544) (lf 13221568645)) (node (lf 1324114369164197927) (lf 8412697168098940895260) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 121509793849485) (lf 8634112156672061128762) (lf 121509793849485) (lf 121509793849485)) (node (lf 135805726941351) (lf 1130525563669954602) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1812111379) (lf 3408215) (lf 1071953475720052784) (lf 1812111379)) (node (lf 16174686353) (lf 117661435084876) (lf 16174686353) (lf 16174686353)) (node (lf 48934106488855) (lf 128657088397396) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175177933) (lf 8191029983444245594120) (lf 16175177933) (lf 16175177933))) (node (node (lf 963870386419859607) (lf 8264843990133075312664) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1126004372998078634) (lf 9150422824656682041388) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610379350171) (lf 137999045009434) (lf 122610379350171) (lf 122610379350171)) (node (lf 2023635) (lf 7969903243938975268876) (lf 2023635) (lf 2023635))) (node (node (lf 33537319477269) (lf 116558702215196) (lf 33537319477269) (lf 33537319477269)) (node (lf 8412670172895966150788) (lf 9150593965840568942644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600452128) (lf 137998776270870) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2007277) (lf 1071939182068498454) (lf 2007277) (lf 2007277)))) (node (node (node (lf 83572548509828) (lf 3244337) (lf 909835981346619424) (lf 83572548509828)) (node (lf 10994736881380318601250) (lf 136349911810076) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7449731143) (lf 117661435084876) (lf 7449731143) (lf 7449731143)) (node (lf 132506789404901) (lf 1130534361105285182) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 29139004497941) (lf 3391845) (lf 972885277557784644) (lf 29139004497941)) (node (lf 4094074901) (lf 123159664394326) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061571270) (lf 8855464093750886432854) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192058063) (lf 5534689831825006821388) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1677893641) (lf 131951596797976) (lf 1677893641) (lf 1677893641)) (node (lf 12819325087) (lf 123156845821996) (lf 12819325087) (lf 12819325087)) (node (lf 6510321749) (lf 1130512367248523272) (lf 6510321749) (lf 6510321749)) (node (lf 2007253) (lf 7305586274501646270484) (lf 2007253) (lf 2007253))) (node (node (lf 6375612447) (lf 8855211860285916020764) (lf 6375612447) (lf 6375612447)) (node (lf 15637995717) (lf 8265060179407863906358) (lf 15637995717) (lf 15637995717)) (node (lf 15772459235) (lf 137999044706330) (lf 15772459235) (lf 15772459235)) (node (lf 3260675) (lf 8560181045397803286550) (lf 3260675) (lf 3260675)))) (node (node (node (lf 918820095555379332) (lf 3309887) (lf 1071978764487606304) (lf 918820095555379332)) (node (lf 90673421238059478307602444) (lf 116560312827956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12396716473473078755344) (lf 126457528238156) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 61030076801067) (lf 1130525565817438282) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 99516071190661) (lf 3309935) (lf 8560262136579375169606) (lf 99516071190661)) (node (lf 100617327796375) (lf 1835104) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769369) (lf 9150612001129799385178) (lf 66526963769369) (lf 66526963769369)) (node (lf 13577312605488510992432) (lf 675616912067182604) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 32437539397651) (lf 7527109335172172431384) (lf 32437539397651) (lf 32437539397651)) (node (lf 13356277955) (lf 8633895980591412068404) (lf 13356277955) (lf 13356277955)) (node (lf 8265136760400524181660) (lf 1130494775330652172) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2039929) (lf 972858889278324756) (lf 2039929) (lf 2039929))) (node (node (lf 10625473221738958618640) (lf 7822239228152575868956) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 58829979623499) (lf 9150548930943806783542) (lf 58829979623499) (lf 58829979623499)) (node (lf 107598678076773038304034852) (lf 138003205521440) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260685) (lf 855768595756744730) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 872488965) (lf 3277083) (lf 8781541976481743814682) (lf 872488965)) (node (lf 125906229502117) (lf 7896161312436369653788) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053962173398212802) (lf 8855392020763685584954) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131407277777123) (lf 1130512369261789222) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 2214731785) (lf 3178833) (lf 8781650071668893925418) (lf 2214731785)) (node (lf 4228243495) (lf 136351656640566) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726246480931749908) (lf 8634085149367948017748) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7315742765) (lf 5682263782215928414216) (lf 7315742765) (lf 7315742765))) (node (node (lf 10256777044239291965458) (lf 3391869) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 33539064422427) (lf 9150395803058917769260) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711884953) (lf 8855491123045232099428) (lf 16711884953) (lf 16711884953)) (node (lf 1007667) (lf 972854491231813644) (lf 1007667) (lf 1007667))) (node (node (lf 981871590655615122) (lf 123155503644696) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 125907840311491) (lf 8412670159695316156468) (lf 125907840311491) (lf 125907840311491)) (node (lf 1008928926708908190) (lf 1130525562193559572) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 1007677) (lf 693636811356061718) (lf 1007677) (lf 1007677)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 891809487940616224) (lf 11074183301)) (node (lf 15436529831) (lf 8412724189696705167388) (lf 15436529831) (lf 15436529831)) (node (lf 1062970472097464460) (lf 131953878499386) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9076870068535266394278) (lf 1130512369932877872) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403094675) (lf 3391835) (lf 8560289146082511536176) (lf 10403094675)) (node (lf 3959857203) (lf 128656551526476) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 8265123247394833252438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 15906480301) (lf 738665108095631368) (lf 15906480301) (lf 15906480301))) (node (node (lf 13745439023113) (lf 94568200896536) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124085) (lf 8412634126500250615852) (lf 4094124085) (lf 4094124085)) (node (lf 122610245001371) (lf 138001460928574) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056371) (lf 999876089399083020) (lf 2056371) (lf 2056371))) (node (node (lf 85837127663781805736230924) (lf 125354795368476) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468229559387742274) (lf 8855464075059188760628) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 123709958095064) (lf 1130534358420930582) (lf 123709958095064) (lf 123709958095064)) (node (lf 17249018097) (lf 792716003158392854) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9887652997286160605188) (lf 3375413) (lf 1044943972181000224) (lf 9887652997286160605188)) (node (lf 128655344107691) (lf 112161729380396) (lf 128655344107691) (lf 128655344107691)) (node (lf 16040714443) (lf 119860458373196) (lf 16040714443) (lf 16040714443)) (node (lf 16175145191) (lf 1103509465208782916) (lf 16175145191) (lf 16175145191))) (node (node (lf 46731190509573) (lf 3539301) (lf 8781623064364780814404) (lf 46731190509573)) (node (lf 134152566751396) (lf 131955757547606) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076798002144061472918) (lf 9150621006130030886998) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1080995317913796814) (lf 6124985642184786214924) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5972959257) (lf 6862963498122637312024) (lf 5972959257) (lf 5972959257)) (node (lf 17248542897) (lf 125355869110316) (lf 17248542897) (lf 17248542897)) (node (lf 6241820701) (lf 1130525561388253192) (lf 6241820701) (lf 6241820701)) (node (lf 8121147479) (lf 8781325800401094754324) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228112407) (lf 6862999529118679597084) (lf 4228112407) (lf 4228112407)) (node (lf 15637995657) (lf 112162400469046) (lf 15637995657) (lf 15637995657)) (node (lf 15772442819) (lf 1130531060154433562) (lf 15772442819) (lf 15772442819)) (node (lf 3350935) (lf 972859988790345750) (lf 3350935) (lf 3350935)))) (node (node (node (lf 253969) (lf 3195205) (lf 1044925280483409956) (lf 253969)) (node (lf 130303739125925) (lf 125356405981236) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107619411) (lf 9150666036628746534988) (lf 6107619411) (lf 6107619411)) (node (lf 109412288176133265261412394) (lf 138003608223824) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 117108525670533) (lf 3482023) (lf 999910174259544138) (lf 117108525670533)) (node (lf 135801968320663) (lf 136354743648356) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441764505) (lf 8855491117547673960538) (lf 119311441764505) (lf 119311441764505)) (node (lf 141303419363505) (lf 7453160222693544607756) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 50031738707987) (lf 8633995044390051610648) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624729795) (lf 7896044232040197341236) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034719) (lf 1130512367516958732) (lf 53332690034719) (lf 53332690034719)) (node (lf 13872496543863466164312) (lf 7231862348601457147924) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10625756950164750401552) (lf 9150404801462079504412) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12175328513094859710530) (lf 8634058111277509328950) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 128108474179749) (lf 138004682096672) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211535) (lf 999883785980084250) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 765696604417376282) (lf 286725)) (node (lf 6644097059) (lf 8633913981795782049820) (lf 6644097059) (lf 6644097059)) (node (lf 129206509478091) (lf 8634103147273783115830) (lf 129206509478091) (lf 129206509478091)) (node (lf 9003074083391570215076) (lf 1130514568150859812) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647215) (lf 3260743) (lf 999890383050244134) (lf 647215)) (node (lf 1062946280693907620) (lf 1474612) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698602707) (lf 8634040113371674230868) (lf 14698602707) (lf 14698602707)) (node (lf 131407411765419) (lf 1044953869060997208) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7822230220957885309074) (lf 3506547) (lf 8781695125257353756746) (lf 7822230220957885309074)) (node (lf 1107989974220062870) (lf 1884262) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564384921) (lf 125359358771296) (lf 14564384921) (lf 14564384921)) (node (lf 1153054011731837104) (lf 7305604284502109274124) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 87421711769747) (lf 9150539907251877609496) (lf 87421711769747) (lf 87421711769747)) (node (lf 8338874188302428700867) (lf 9150422829054728552500) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913148743045081579550) (lf 1103509461450686476) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 1121531563521933528) (lf 8560181044298291658772) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2483134469) (lf 3490077) (lf 1044919782925271066) (lf 2483134469)) (node (lf 125355869642884) (lf 8855392004271011168284) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388872717) (lf 117660227125306) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407277777063) (lf 1130534359494672422) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5436219409) (lf 3342673) (lf 8560181059691454447664) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 123157785346106) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002018649834406036) (lf 125358553464916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7315693613) (lf 7969660047360073564168) (lf 7315693613) (lf 7315693613))) (node (node (lf 118209782161559) (lf 3539325) (lf 118209782161559) (lf 118209782161559)) (node (lf 94905178124558541550665770) (lf 8264961094718503436332) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909905947) (lf 8855491124144743727206) (lf 52232909905947) (lf 52232909905947)) (node (lf 2023669) (lf 7305676342096147333132) (lf 2023669) (lf 2023669))) (node (node (lf 18143888236565) (lf 131951596797976) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369674949) (lf 8265105214304626065460) (lf 15369674949) (lf 15369674949)) (node (lf 53332690051105) (lf 1130493676490096662) (lf 53332690051105) (lf 53332690051105)) (node (lf 14020074998952721350716) (lf 792716001010778134) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 1188963496839159812) (lf 3195179) (lf 1071953475719790624) (lf 1188963496839159812)) (node (lf 58827026571307) (lf 9150611967044938924060) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465223) (lf 8634031101774372962380) (lf 5436465223) (lf 5436465223)) (node (lf 1908841) (lf 1130534360165761072) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 3318163) (lf 972881979022901310) (lf 14161207443)) (node (lf 12148170899) (lf 123159530176596) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 8412724221582542372950) (lf 122610110881943) (lf 122610110881943)) (node (lf 13503521126143666995278) (lf 7231862342004387381256) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 48930482233367) (lf 116558433779736) (lf 48930482233367) (lf 48930482233367)) (node (lf 4094009373) (lf 8634031084182186917932) (lf 4094009373) (lf 4094009373)) (node (lf 9224362949183415074970) (lf 134699301470216) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2007157) (lf 8781623033578455236620) (lf 2007157) (lf 2007157))) (node (node (lf 120956816408716) (lf 1277980) (lf 120956816408716) (lf 120956816408716)) (node (lf 15503777987) (lf 128654940913716) (lf 15503777987) (lf 15503777987)) (node (lf 1859683) (lf 1130496975293464602) (lf 1859683) (lf 1859683)) (node (lf 2105569) (lf 7305793441184017317910) (lf 2105569) (lf 2105569)))) (node (node (node (lf 112710479126669) (lf 3522869) (lf 122052099571744) (lf 112710479126669)) (node (lf 33538393350187) (lf 125355869110316) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192781) (lf 123158993305676) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712081641) (lf 1130525565549002822) (lf 16712081641) (lf 16712081641))) (node (node (lf 117108257235091) (lf 3441003) (lf 8560199086184591867974) (lf 117108257235091)) (node (lf 3691405335) (lf 131956025983066) (lf 3691405335) (lf 3691405335)) (node (lf 48934106603545) (lf 9150666042126304673878) (lf 48934106603545) (lf 48934106603545)) (node (lf 62129856946257) (lf 7305577262904345001996) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84122707067016) (lf 9150395792063801491480) (lf 84122707067016) (lf 84122707067016)) (node (lf 2097328) (lf 9150638997438796218412) (lf 2097328) (lf 2097328)) (node (lf 14832853149) (lf 666609718919331852) (lf 14832853149) (lf 14832853149)) (node (lf 16712130791) (lf 7969687075554907602964) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966579355) (lf 8486313007608072929308) (lf 14966579355) (lf 14966579355)) (node (lf 127557845958852) (lf 8486457137089800208438) (lf 127557845958852) (lf 127557845958852)) (node (lf 59930430971973) (lf 138000520839200) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227913) (lf 8560262110191096102934) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548899) (lf 3227927) (lf 7969786158045244817434) (lf 548899)) (node (lf 1351717) (lf 7822338307344378200092) (lf 1351717) (lf 1351717)) (node (lf 120410416439491) (lf 8855491097756464660534) (lf 120410416439491) (lf 120410416439491)) (node (lf 61029942616103) (lf 1130525563267301412) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695903) (lf 3195211) (lf 7305793452179133595690) (lf 1695903)) (node (lf 3288719403) (lf 117659958689846) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 8265123246295321624660) (lf 14698569875) (lf 14698569875)) (node (lf 9224444023324234301610) (lf 1130531064717836382) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1237015) (lf 3424633) (lf 1071978764487606352) (lf 1237015)) (node (lf 8120623129) (lf 1966192) (lf 8120623129) (lf 8120623129)) (node (lf 123709622493337) (lf 128657893703776) (lf 123709622493337) (lf 123709622493337)) (node (lf 958563) (lf 738667307118886924) (lf 958563) (lf 958563))) (node (node (lf 120407060603027) (lf 8634040080386325397528) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412128261) (lf 8265060178308352278580) (lf 46734412128261) (lf 46734412128261)) (node (lf 123710025162959) (lf 137998641659924) (lf 123710025162959) (lf 123710025162959)) (node (lf 1007707) (lf 1044916484390387732) (lf 1007707) (lf 1007707)))) (node (node (node (lf 9463472261) (lf 3244321) (lf 8781623041275036631066) (lf 9463472261)) (node (lf 1324087980348203042) (lf 8265105201110486532124) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 100344827939109294114897932) (lf 123157785346106) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407143526567) (lf 1130514568553513002) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 96766755176584) (lf 3473749) (lf 8560199074089963962416) (lf 96766755176584)) (node (lf 11879686289) (lf 131953878499386) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 126458065109076) (lf 1761367) (lf 1761367)) (node (lf 15906726093) (lf 6124994647185017716744) (lf 15906726093) (lf 15906726093))) (node (node (lf 819742003801809042) (lf 7526974227183351070744) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 105015911276715) (lf 7822257251347178405932) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357961242) (lf 131957099724906) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007219) (lf 891789697402585100) (lf 2007219) (lf 2007219))) (node (node (lf 15944730714125) (lf 100066027552796) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 8634058110177997701172) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332287299617) (lf 1130507970141470742) (lf 53332287299617) (lf 53332287299617)) (node (lf 2105589) (lf 972859988789952534) (lf 2105589) (lf 2105589)))) (node (node (node (lf 145137145610249) (lf 3522861) (lf 972885277557686304) (lf 145137145610249)) (node (lf 10994520702001000833058) (lf 8855491083462813499420) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 6375989323) (lf 8634040108973627719756) (lf 6375989323) (lf 6375989323)) (node (lf 66528037642341) (lf 138001460625470) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1220629) (lf 3490145) (lf 8781541999571487998020) (lf 1220629)) (node (lf 1482805) (lf 131955623329876) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 123159664394326) (lf 122609976533143) (lf 122609976533143)) (node (lf 13503516619794991923246) (lf 8781541966586139164680) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 18143619751945) (lf 125354526933016) (lf 18143619751945) (lf 18143619751945)) (node (lf 1432179319744348190) (lf 117659287601196) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 6241869909) (lf 1130494775062216712) (lf 6241869909) (lf 6241869909)) (node (lf 958517) (lf 6051207677487115059220) (lf 958517) (lf 958517))) (node (node (lf 2214846491) (lf 8043555121041219354652) (lf 2214846491) (lf 2214846491)) (node (lf 127008023044291) (lf 8633913996089433210934) (lf 127008023044291) (lf 127008023044291)) (node (lf 7181459523) (lf 1130511268944838682) (lf 7181459523) (lf 7181459523)) (node (lf 3219847) (lf 8560172038198548529174) (lf 3219847) (lf 3219847)))) (node (node (node (lf 112711552835717) (lf 3162431) (lf 1044953867785797664) (lf 112711552835717)) (node (lf 33538124849165) (lf 100067638165556) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396716465226540220432) (lf 125358016593996) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 61030211084331) (lf 134703731048522) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 86321931657349) (lf 3211631) (lf 1044943972181082182) (lf 86321931657349)) (node (lf 34638307581975) (lf 128657893703776) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 8634085152666482901082) (lf 66526963769429) (lf 66526963769429)) (node (lf 62129722695761) (lf 8191020978444014092300) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118757524684936) (lf 8264961083723387158552) (lf 118757524684936) (lf 118757524684936)) (node (lf 5033746499) (lf 136350985551916) (lf 5033746499) (lf 5033746499)) (node (lf 14832804045) (lf 137998104789004) (lf 14832804045) (lf 14832804045)) (node (lf 16577781943) (lf 891794094777696276) (lf 16577781943) (lf 16577781943))) (node (node (lf 999903581552459926) (lf 98966515908636) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127557845958792) (lf 8043744286519220420662) (lf 127557845958792) (lf 127557845958792)) (node (lf 107598678076773038304280612) (lf 138002265882656) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178765) (lf 738675003700281370) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597587) (lf 3162395) (lf 7453376403172240179226) (lf 1597587)) (node (lf 10773132750418740527108) (lf 8486421093999130017820) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1053955576194228418) (lf 112162668904506) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 65428391780423) (lf 1130496976098770982) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 2214731789) (lf 3391821) (lf 972870983906623530) (lf 2214731789)) (node (lf 3154468903) (lf 126456051843126) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 119860995244116) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194667) (lf 5682227753418909384712) (lf 7584194667) (lf 7584194667))) (node (node (lf 10256777031044749778962) (lf 3187075) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1531963) (lf 8412526040109193527340) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 8855473108646722584676) (lf 16711950553) (lf 16711950553)) (node (lf 974931) (lf 891789696731185164) (lf 974931) (lf 974931))) (node (node (lf 120409073901723) (lf 8412724187497681911832) (lf 120409073901723) (lf 120409073901723)) (node (lf 14295802051) (lf 9150503893848021368884) (lf 14295802051) (lf 14295802051)) (node (lf 1008928926708973774) (lf 1130512368053829652) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 2056379) (lf 693636808134836246) (lf 2056379) (lf 2056379)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 90165322481696) (lf 10000375941)) (node (lf 10847144912193109418018) (lf 8486484144393913319452) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1062970472097464516) (lf 126456320278586) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131407143297191) (lf 1130531061228175402) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812127763) (lf 3424599) (lf 8191327243009885143088) (lf 1812127763)) (node (lf 131953275011216) (lf 119860458373196) (lf 131953275011216) (lf 131953275011216)) (node (lf 52232641470535) (lf 9150666041026793046100) (lf 52232641470535) (lf 52232641470535)) (node (lf 16175177901) (lf 8559964864919107715080) (lf 16175177901) (lf 16175177901))) (node (node (lf 963870386419851410) (lf 8633778871607937433624) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1126004372998078618) (lf 102266124582956) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 121510733373595) (lf 16845283360) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023603) (lf 8191264172823892541452) (lf 2023603) (lf 2023603))) (node (node (lf 85837127663781805736280084) (lf 117658213859356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 123157382692916) (lf 1630279) (lf 1630279)) (node (lf 12986944727638820388896) (lf 1130522263792844822) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 2007261) (lf 7231862349700968775702) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1155085) (lf 3260721) (lf 108857020432416) (lf 1155085)) (node (lf 129205167038635) (lf 98967589650476) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449862223) (lf 8265123241897275113548) (lf 7449862223) (lf 7449862223)) (node (lf 136904835916005) (lf 1103490773510832196) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46731190542357) (lf 3424613) (lf 999906875724660804) (lf 46731190542357)) (node (lf 3557072917) (lf 125358687682646) (lf 3557072917) (lf 3557072917)) (node (lf 8191327264458147414166) (lf 125358687682646) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 131407411994831) (lf 5682263784414951669772) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5972893717) (lf 136349643374616) (lf 5972893717) (lf 5972893717)) (node (lf 12819292319) (lf 8634103141776224976940) (lf 12819292319) (lf 12819292319)) (node (lf 6510321741) (lf 1130514566271811592) (lf 6510321741) (lf 6510321741)) (node (lf 2007221) (lf 675621313334919188) (lf 2007221) (lf 2007221))) (node (node (lf 2080595991) (lf 9150359765465805717532) (lf 2080595991) (lf 2080595991)) (node (lf 13356277897) (lf 8412634131997808754742) (lf 13356277897) (lf 13356277897)) (node (lf 15369789635) (lf 1130522264061280282) (lf 15369789635) (lf 15369789635)) (node (lf 3285391) (lf 909809593470238742) (lf 3285391) (lf 3285391)))) (node (node (node (lf 918828891648401540) (lf 3350935) (lf 1071984262045827104) (lf 918828891648401540)) (node (lf 97318390292645) (lf 117659824472116) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 8855491109851092566092) (lf 1728595) (lf 1728595)) (node (lf 61030076604459) (lf 1130531063375659082) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117108257235077) (lf 3342703) (lf 8781623065464292442182) (lf 117108257235077)) (node (lf 105015642742935) (lf 126459138850916) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900407449987481624) (lf 125358956118106) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 13577312605488510795824) (lf 6493929530858903093260) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 50029725442067) (lf 8043618169236979400728) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624713411) (lf 100067638165556) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 1130496974353940492) (lf 1826911) (lf 1826911)) (node (lf 8121147497) (lf 1044916484389994516) (lf 8121147497) (lf 8121147497))) (node (node (lf 87046200935750735069642768) (lf 8264961085922410414108) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979639883) (lf 117659958689846) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108474425509) (lf 138003608223776) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293453) (lf 891797393312579610) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1409359877) (lf 3293467) (lf 909811792493494298) (lf 1409359877)) (node (lf 125905692565637) (lf 8043735265026314502172) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 9150539925943575281722) (lf 1679437) (lf 1679437)) (node (lf 128108608643271) (lf 1130514568285077542) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 3288473609) (lf 3211601) (lf 882802289357127728) (lf 3288473609)) (node (lf 7449468967) (lf 1490998) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400518164) (lf 8855446078252865290324) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584194661) (lf 666607513789169672) (lf 7584194661) (lf 7584194661))) (node (node (lf 100615582834835) (lf 3416479) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576115755) (lf 98967589650476) (lf 34638576115755) (lf 34638576115755)) (node (lf 9150593986187843240088) (lf 9150639028225121796196) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 811091) (lf 999876089398689804) (lf 811091) (lf 811091))) (node (node (lf 981886983952629915) (lf 125354526933016) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 125908377182403) (lf 8634031088580233429044) (lf 125908377182403) (lf 125908377182403)) (node (lf 1008928926440472734) (lf 1130534358286712852) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 958525) (lf 8559982887014198624278) (lf 958525) (lf 958525)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 909823886718533664) (lf 13221666949)) (node (lf 15436529831) (lf 8486511165991677591580) (lf 15436529831) (lf 15436529831)) (node (lf 8707854107422429315212) (lf 136351925076026) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8781695141208057757862) (lf 1130514568956166192) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12013707411) (lf 3440987) (lf 8781650074967428808752) (lf 12013707411)) (node (lf 3691405347) (lf 131955086458956) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038939215151126) (lf 8412697199984778100822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8855504637150434525356) (lf 747672307484590088) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677910037) (lf 98966247473176) (lf 1677910037) (lf 1677910037)) (node (lf 4094124077) (lf 8633995055385167888428) (lf 4094124077) (lf 4094124077)) (node (lf 120410684874907) (lf 138002266234954) (lf 120410684874907) (lf 120410684874907)) (node (lf 1859795) (lf 1044912086343876620) (lf 1859795) (lf 1859795))) (node (node (lf 86322065875085) (lf 126454307012636) (lf 86322065875085) (lf 86322065875085)) (node (lf 1468229559387799623) (lf 9150611980239078457396) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1153045214564942040) (lf 137999044313114) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17249018081) (lf 8191147084731138834454) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9887797112474236461060) (lf 3391797) (lf 1071965570347876384) (lf 9887797112474236461060)) (node (lf 128655344107691) (lf 116559775957036) (lf 128655344107691) (lf 128655344107691)) (node (lf 14966972615) (lf 8412724216084984234060) (lf 14966972615) (lf 14966972615)) (node (lf 16712016103) (lf 1044942873944719428) (lf 16712016103) (lf 16712016103))) (node (node (lf 46732801187861) (lf 3228009) (lf 8781650085962545086532) (lf 46732801187861)) (node (lf 134152566751380) (lf 136353804124246) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798001593970114710) (lf 126458199326806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 131957436268750) (lf 6272559594774731063308) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 84122774184073) (lf 7527046284777389129752) (lf 84122774184073) (lf 84122774184073)) (node (lf 1556656) (lf 8634112148975479734316) (lf 1556656) (lf 1556656)) (node (lf 6241755165) (lf 1130531058946473992) (lf 6241755165) (lf 6241755165)) (node (lf 8121147447) (lf 6051225691885624573972) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375596055) (lf 7527082315773431414812) (lf 6375596055) (lf 6375596055)) (node (lf 15638143173) (lf 7896161326730020814902) (lf 15638143173) (lf 15638143173)) (node (lf 1053968771944571074) (lf 1130534358689366042) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 3482023) (lf 999881586957221910) (lf 3482023) (lf 3482023)))) (node (node (node (lf 385041) (lf 3227973) (lf 8560262117887677497380) (lf 385041)) (node (lf 97318390243469) (lf 126455917625396) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 131955086458956) (lf 14430150867) (lf 14430150867)) (node (lf 109412288167125515646877738) (lf 134705744511056) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 117110136348821) (lf 3506545) (lf 1044946171204337738) (lf 117110136348821)) (node (lf 855784546461073558) (lf 1867876) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272279) (lf 9150639022727563657306) (lf 15101272279) (lf 15101272279)) (node (lf 132507057856689) (lf 675616915288408076) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10404224882845128286226) (lf 112160387203096) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 14161600707) (lf 8264979113515059462196) (lf 14161600707) (lf 14161600707)) (node (lf 53332690001951) (lf 1130514566540247052) (lf 53332690001951) (lf 53332690001951)) (node (lf 141303956185305) (lf 7305649324896429572116) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2617548835) (lf 100066027552796) (lf 2617548835) (lf 2617548835)) (node (lf 12175328519692063703115) (lf 119858981978166) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 130307497435301) (lf 1130494776941264932) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244303) (lf 1044919782924877850) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 7969759136447480545306) (lf 548869)) (node (lf 3422904355) (lf 8855274910680699322396) (lf 3422904355) (lf 3422904355)) (node (lf 120410282221763) (lf 125356540198966) (lf 120410282221763) (lf 120410282221763)) (node (lf 9003074085041038983332) (lf 134701180911652) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1216014783430770704) (lf 3293511) (lf 8560289140584953397286) (lf 1216014783430770704)) (node (lf 1062946280693907596) (lf 102266795671606) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 8855401042256591503444) (lf 14430134467) (lf 14430134467)) (node (lf 129207851638955) (lf 1130531064315183192) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7822230218758660702340) (lf 3252619) (lf 999917870841004112) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 131957099724906) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043033) (lf 9150621011627589025888) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153054011731804336) (lf 693631313797922828) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 102815008792731) (lf 116558433779736) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 102266661453876) (lf 1613893) (lf 1613893)) (node (lf 123710025195735) (lf 1130534357749841932) (lf 123710025195735) (lf 123710025195735)) (node (lf 1153058410180968664) (lf 909808493958610964) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 4630618117) (lf 3522845) (lf 1071941381092147226) (lf 4630618117)) (node (lf 125356406513796) (lf 9150539909450900865052) (lf 125356406513796) (lf 125356406513796)) (node (lf 100344827939109294114947140) (lf 8265123232001670463546) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 135805324288167) (lf 1130500274902138922) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9731940489) (lf 3375445) (lf 8781541988576371720240) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 125356808634426) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9002984002601856041108) (lf 8634112170965712289876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7315497005) (lf 8781316786604770230280) (lf 7315497005) (lf 7315497005))) (node (node (lf 100615985488019) (lf 3383707) (lf 100615985488019) (lf 100615985488019)) (node (lf 94905178124558541550665754) (lf 8412535047308448284716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909840411) (lf 128658296356966) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056437) (lf 7305703363693911605260) (lf 2056437) (lf 2056437))) (node (node (lf 18143888236557) (lf 136349643374616) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295801989) (lf 8634040095779488186420) (lf 14295801989) (lf 14295801989)) (node (lf 53332690018385) (lf 1130494776001740822) (lf 53332690018385) (lf 53332690018385)) (node (lf 2105595) (lf 855766396733489174) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1188963496839159812) (lf 3244331) (lf 104458973855776) (lf 1188963496839159812)) (node (lf 58826892337187) (lf 125354795368476) (lf 58826892337187) (lf 58826892337187)) (node (lf 6376005711) (lf 8855392030659290234956) (lf 6376005711) (lf 6376005711)) (node (lf 62129454243941) (lf 1130511271360757822) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013756563) (lf 3342687) (lf 1044939574134571070) (lf 12013756563)) (node (lf 12550856883) (lf 125358553464916) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 8634085150467459645526) (lf 119311441649815) (lf 119311441649815)) (node (lf 110620845065368920025317422) (lf 7969732104954111623176) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1677910025) (lf 117657945423896) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 8855392013067104190508) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 137997836353544) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 991349) (lf 8560289126291302236172) (lf 991349) (lf 991349))) (node (node (lf 990878240020267148) (lf 6641602571436743295004) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430101703) (lf 131953475846196) (lf 14430101703) (lf 14430101703)) (node (lf 6913040483) (lf 1130500273828397082) (lf 6913040483) (lf 6913040483)) (node (lf 3162371) (lf 7453367393773962166294) (lf 3162371) (lf 3162371)))) (node (node (node (lf 112711552868493) (lf 3277113) (lf 127550328799264) (lf 112711552868493)) (node (lf 26941055131661) (lf 126455380754476) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418129) (lf 8634103159368411021388) (lf 62127843418129) (lf 62127843418129)) (node (lf 1117024664621465828) (lf 1103509465343000646) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 99516339626131) (lf 3457387) (lf 8781560015069509140550) (lf 99516339626131)) (node (lf 4228309031) (lf 1785946) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769431) (lf 131955757547606) (lf 66526963769431) (lf 66526963769431)) (node (lf 62129856913489) (lf 7453151215494289850380) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 972861642219094152) (lf 98966247473176) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1597507) (lf 128654404042796) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 1130484879725854732) (lf 15101305045) (lf 15101305045)) (node (lf 16712130775) (lf 8781343814799604269076) (lf 16712130775) (lf 16712130775))) (node (node (lf 12819095703) (lf 8633886960198017777692) (lf 12819095703) (lf 12819095703)) (node (lf 118760544960648) (lf 8634031089679745056822) (lf 118760544960648) (lf 118760544960648)) (node (lf 57731139018789) (lf 138001460477984) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260681) (lf 8560289131788860375062) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1161964990027153412) (lf 3277079) (lf 7305793443383040573466) (lf 1161964990027153412)) (node (lf 29140078338083) (lf 8043699236229295472668) (lf 29140078338083) (lf 29140078338083)) (node (lf 129206509461699) (lf 128655075131446) (lf 129206509461699) (lf 129206509461699)) (node (lf 57731273252903) (lf 1044925281758674980) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13825720464) (lf 3244363) (lf 891806190077001770) (lf 13825720464)) (node (lf 3288719399) (lf 119858981978166) (lf 3288719399) (lf 3288719399)) (node (lf 8043744303020015894674) (lf 8412697198885266473044) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224435015574619766954) (lf 1071978764957499486) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 47830836387863) (lf 3449251) (lf 8560289168072744091736) (lf 47830836387863)) (node (lf 8120606745) (lf 2031736) (lf 8120606745) (lf 8120606745)) (node (lf 16711885013) (lf 9150666047623862812768) (lf 16711885013) (lf 16711885013)) (node (lf 958547) (lf 747674506507845644) (lf 958547) (lf 958547))) (node (node (lf 120409073885339) (lf 9150548914451132366872) (lf 120409073885339) (lf 120409073885339)) (node (lf 11953868503918561476612) (lf 8412634130898297126964) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025162911) (lf 1130494775867523092) (lf 123710025162911) (lf 123710025162911)) (node (lf 1007675) (lf 8191327227616722354196) (lf 1007675) (lf 1007675)))) (node (node (node (lf 10000343173) (lf 3277089) (lf 8560289133987883630618) (lf 10000343173)) (node (lf 1324114368627269666) (lf 117658213859356) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 121509793849541) (lf 9150611983537613340730) (lf 121509793849541) (lf 121509793849541)) (node (lf 127008828350631) (lf 138000118448170) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1204243) (lf 3490133) (lf 972874282441506864) (lf 1204243)) (node (lf 16174686381) (lf 1523770) (lf 16174686381) (lf 16174686381)) (node (lf 52232775721031) (lf 8855491114249139077204) (lf 52232775721031) (lf 52232775721031)) (node (lf 15906726061) (lf 7305586267904576503816) (lf 15906726061) (lf 15906726061))) (node (node (lf 963857191877664914) (lf 7822122132363240767512) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 105015911276699) (lf 8486340038001930223660) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584816600607743361050) (lf 136355146301546) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056439) (lf 8560181039900245147660) (lf 2056439) (lf 2056439))) (node (node (lf 33537051025429) (lf 102265050841116) (lf 33537051025429) (lf 33537051025429)) (node (lf 125907840311429) (lf 119858847760436) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738600517712) (lf 1130512368188047382) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2105581) (lf 999881586956828694) (lf 2105581) (lf 2105581)))) (node (node (node (lf 10268778629) (lf 3178801) (lf 999906875724562464) (lf 10268778629)) (node (lf 10994736874783114616866) (lf 128653330300956) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 7449731147) (lf 8855401037858544992332) (lf 7449731147) (lf 7449731147)) (node (lf 1621357445551800420) (lf 1130525565012131902) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 46731190509587) (lf 3514795) (lf 7969903274725300846660) (lf 46731190509587)) (node (lf 3557187605) (lf 136353669906516) (lf 3557187605) (lf 3557187605)) (node (lf 135804653068439) (lf 8486529212276024311894) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507192090855) (lf 8191327221019652587528) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214797333) (lf 126454038577176) (lf 2214797333) (lf 2214797333)) (node (lf 11732412989545260630046) (lf 119858310889516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241869901) (lf 1130496974085505032) (lf 6241869901) (lf 6241869901)) (node (lf 2040053) (lf 6124994653782087483412) (lf 2040053) (lf 2040053))) (node (node (lf 2214846487) (lf 8486276978811053899804) (lf 2214846487) (lf 2214846487)) (node (lf 1035945575865442498) (lf 102266795671606) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181459491) (lf 1130512368456482842) (lf 7181459491) (lf 7181459491)) (node (lf 3227907) (lf 7453376400973216923670) (lf 3227907) (lf 3227907)))) (node (node (node (lf 112711552966797) (lf 3244351) (lf 1071975465952673824) (lf 112711552966797)) (node (lf 90673421238059478307651620) (lf 102266661453876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 101553901350691461298487312) (lf 8634112166567665778764) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 59930564976683) (lf 138002265931850) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 99516339658901) (lf 3244399) (lf 1071965570347958342) (lf 99516339658901)) (node (lf 105015642841255) (lf 131956428636256) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332377) (lf 9150593986731289870426) (lf 53332287332377) (lf 53332287332377)) (node (lf 62129454063665) (lf 8559955859918876213260) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118757524668552) (lf 9150404799263056248856) (lf 118757524668552) (lf 118757524668552)) (node (lf 5570617411) (lf 7896026217641687826484) (lf 5570617411) (lf 5570617411)) (node (lf 14832803997) (lf 738667312957390860) (lf 14832803997) (lf 14832803997)) (node (lf 16577650871) (lf 909808493555613716) (lf 16577650871) (lf 16577650871))) (node (node (lf 53328528793629) (lf 6863008536317934354460) (lf 53328528793629) (lf 53328528793629)) (node (lf 127557845942408) (lf 8265105215404137693238) (lf 127557845942408) (lf 127557845942408)) (node (lf 107598678058756990325784612) (lf 16844980256) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195149) (lf 747682203089240090) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 13020315780) (lf 3195163) (lf 891797393983979546) (lf 13020315780)) (node (lf 10773348923200854310916) (lf 9150503880653881835548) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053962173398221003) (lf 7896161328929044070458) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 61029808136231) (lf 1130500274633703462) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473613) (lf 3457357) (lf 1044928579018293290) (lf 3288473613)) (node (lf 4228243499) (lf 128655075131446) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632900) (lf 8412724220483030745172) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7315742821) (lf 630578716770140168) (lf 7315742821) (lf 7315742821))) (node (node (lf 10256777044238889312274) (lf 3219847) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 34638710399019) (lf 8486313016404165951532) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272217) (lf 9150621013826612281444) (lf 15101272217) (lf 15101272217)) (node (lf 1007715) (lf 909804095509102604) (lf 1007715) (lf 1007715))) (node (node (lf 120409073868947) (lf 8634085116382599184408) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369543875) (lf 112162266251316) (lf 15369543875) (lf 15369543875)) (node (lf 8265145767599913156766) (lf 1130514567077117972) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1007725) (lf 6493947550754970746902) (lf 1007725) (lf 1007725)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 93463857414176) (lf 11074117765)) (node (lf 1491111) (lf 9150566931048665137180) (lf 1491111) (lf 1491111)) (node (lf 990904631520952460) (lf 8855491099955487916090) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 135805189808295) (lf 1130534359763107882) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5570256915) (lf 3342681) (lf 8560262124484747264048) (lf 5570256915)) (node (lf 1466419) (lf 123158993305676) (lf 1466419) (lf 1466419)) (node (lf 65427317907527) (lf 131955623329876) (lf 65427317907527) (lf 65427317907527)) (node (lf 15906676941) (lf 8781325793804024987656) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253401) (lf 9150287705672744402968) (lf 1253401) (lf 1253401)) (node (lf 1126004372998013082) (lf 7822338316140471222316) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122610245066955) (lf 137999850315814) (lf 122610245066955) (lf 122610245066955)) (node (lf 2056419) (lf 8781559983183671934988) (lf 2056419) (lf 2056419))) (node (node (lf 85837127663781805736280076) (lf 119857237147676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468220762757849154) (lf 8486529193584326639668) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 141302345490649) (lf 1130525562327777302) (lf 141302345490649) (lf 141302345490649)) (node (lf 1941725) (lf 8560054944608236683286) (lf 1941725) (lf 1941725)))) (node (node (node (lf 42333143932933) (lf 3309873) (lf 972886377069330464) (lf 42333143932933)) (node (lf 12483657899) (lf 100067101294636) (lf 12483657899) (lf 12483657899)) (node (lf 13893198023) (lf 8634058123372137234508) (lf 13893198023) (lf 13893198023)) (node (lf 15638257893) (lf 134703328395332) (lf 15638257893) (lf 15638257893))) (node (node (lf 46732801155093) (lf 3457381) (lf 1071964470836330564) (lf 46732801155093)) (node (lf 93091568025196665124454420) (lf 126458199326806) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571222) (lf 8634112172065223917654) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1080995317913796814) (lf 666609712812425228) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2214797321) (lf 1245208) (lf 2214797321) (lf 2214797321)) (node (lf 105015911309471) (lf 8855464070661142249516) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321693) (lf 137997836746760) (lf 6510321693) (lf 6510321693)) (node (lf 2023543) (lf 8191029990041315360788) (lf 2023543) (lf 2023543))) (node (node (lf 4228112411) (lf 94568469331996) (lf 4228112411) (lf 4228112411)) (node (lf 15638143175) (lf 8486421108292781178934) (lf 15638143175) (lf 15638143175)) (node (lf 15772475619) (lf 1130525562596212762) (lf 15772475619) (lf 15772475619)) (node (lf 3293443) (lf 7969903249436533407766) (lf 3293443) (lf 3293443)))) (node (node (node (lf 918828892453732493) (lf 3547567) (lf 8560172045895129923620) (lf 918828892453732493)) (node (lf 97318390292621) (lf 119858847760436) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 9150639015030982262860) (lf 5839167571) (lf 5839167571)) (node (lf 109412288176133265261609034) (lf 1130534361910591562) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 117110136316053) (lf 3408241) (lf 8781650087062056714310) (lf 117110136316053)) (node (lf 135802505322663) (lf 128658162139236) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384981) (lf 8634112174264247173210) (lf 14564384981) (lf 14564384981)) (node (lf 13577312604388730732592) (lf 7231799293808627335180) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 50031738724379) (lf 8264979098121896673304) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 7527109350565335220276) (lf 14161584323) (lf 14161584323)) (node (lf 53332690034775) (lf 1130507969470382092) (lf 53332690034775) (lf 53332690034775)) (node (lf 8121147481) (lf 1071938082556870676) (lf 8121147481) (lf 8121147481))) (node (node (lf 10625756950164884652048) (lf 8412535038512355262492) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829979607107) (lf 8265123229802647207990) (lf 58829979607107) (lf 58829979607107)) (node (lf 125909316706469) (lf 134705744511008) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326221) (lf 84667764310042) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 2483101701) (lf 3326235) (lf 8781559990880253329434) (lf 2483101701)) (node (lf 125906229436549) (lf 8265096193911231774748) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921925) (lf 116560715481146) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608643239) (lf 137999850012710) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 5435957257) (lf 3244369) (lf 891809488611885104) (lf 5435957257)) (node (lf 7449600047) (lf 112162668904506) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530389) (lf 9150593983432754987092) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584194637) (lf 6051198663690790535176) (lf 7584194637) (lf 7584194637))) (node (node (lf 118207768879251) (lf 3441021) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638576115739) (lf 6863008545114027376684) (lf 34638576115739) (lf 34638576115739)) (node (lf 1794139) (lf 128658162139236) (lf 1794139) (lf 1794139)) (node (lf 811059) (lf 1071933684510359564) (lf 811059) (lf 811059))) (node (node (lf 981886983818403986) (lf 126454038577176) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14295867589) (lf 8855392017465150701620) (lf 14295867589) (lf 14295867589)) (node (lf 1004422578034032798) (lf 1130488178931875862) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 893021) (lf 8781343815899115896854) (lf 893021) (lf 893021)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 96762392346656) (lf 13221798021)) (node (lf 15436529831) (lf 8855446047466539712540) (lf 15436529831) (lf 15436529831)) (node (lf 1062970472097415308) (lf 8043735291414593568844) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9076843046387410583718) (lf 138000521101360) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161191059) (lf 3473755) (lf 891817185193279550) (lf 14161191059)) (node (lf 3691405331) (lf 136353133035596) (lf 3691405331) (lf 3691405331)) (node (lf 103367511405016791359471638) (lf 8855419057754612645974) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1957999) (lf 999873890375434248) (lf 1957999) (lf 1957999))) (node (node (lf 48929945346069) (lf 100065759117336) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094124061) (lf 8855355984270085161004) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675210) (lf 1130480481410842632) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1859763) (lf 1071933684510752780) (lf 1859763) (lf 1859763))) (node (node (lf 121506572230805) (lf 128653330300956) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504854511682) (lf 125356405981236) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 140752589668572) (lf 1103472078994309146) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105593) (lf 8560081966206000955414) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9887797121270329483268) (lf 3424565) (lf 111056043720736) (lf 9887797121270329483268)) (node (lf 15704998059) (lf 117659287601196) (lf 15704998059) (lf 15704998059)) (node (lf 16040714439) (lf 8634085144969901506636) (lf 16040714439) (lf 16040714439)) (node (lf 136905372803301) (lf 1130514570432561222) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 83417800140907063963435012) (lf 3309929) (lf 909835981749305414) (lf 83417800140907063963435012)) (node (lf 1098977826827436180) (lf 1753174) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 8855491115348650704982) (lf 1777753) (lf 1777753)) (node (lf 131957436235982) (lf 6493920523659648335884) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 119307280507029) (lf 8633850929201975492632) (lf 119307280507029) (lf 119307280507029)) (node (lf 17181425840) (lf 8855473077860397006892) (lf 17181425840) (lf 17181425840)) (node (lf 15101305051) (lf 1130534357481406472) (lf 15101305051) (lf 15101305051)) (node (lf 7986798679) (lf 6125012668180596998164) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375858207) (lf 7822230220953321111580) (lf 6375858207) (lf 6375858207)) (node (lf 14564237449) (lf 8043735279319965663286) (lf 14564237449) (lf 14564237449)) (node (lf 1876069) (lf 134701180551200) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 1044917583902015510) (lf 3514795) (lf 3514795)))) (node (node (node (lf 647185) (lf 3162439) (lf 7453376409769309945894) (lf 647185)) (node (lf 130304007577765) (lf 128654940913716) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698586323) (lf 136353133035596) (lf 14698586323) (lf 14698586323)) (node (lf 131407546245323) (lf 138004279394384) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 117110136283269) (lf 3359091) (lf 1071967769371213898) (lf 117110136283269)) (node (lf 1107989974220161190) (lf 128658296356966) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136904298930391) (lf 128657491050586) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153054011731837160) (lf 8559964867118130970636) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10404368998033204142098) (lf 7896161310237346398232) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 15235342531) (lf 8486340042399976734772) (lf 15235342531) (lf 15235342531)) (node (lf 105784551419033653416149022) (lf 137998105182220) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445854497302812360920) (lf 8781388850795878055956) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2885984291) (lf 7822257242551085383708) (lf 2885984291) (lf 2885984291)) (node (lf 12175328519692063694914) (lf 8634085132875273601078) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9003074085041039229124) (lf 1130496975964553252) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260687) (lf 1071941381091754010) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 286739) (lf 3162391) (lf 7305703371390492999706) (lf 286739)) (node (lf 6644129827) (lf 9150422815860589019164) (lf 6644129827) (lf 6644129827)) (node (lf 129206375243971) (lf 8634112154473037873206) (lf 129206375243971) (lf 129206375243971)) (node (lf 1892455) (lf 1103500666968145956) (lf 1892455) (lf 1892455))) (node (node (lf 1302673) (lf 3342663) (lf 8781650069469870669862) (lf 1302673)) (node (lf 1062944631225090188) (lf 112162400469046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 9150548947436481200212) (lf 14430134419) (lf 14430134419)) (node (lf 9224444023324234498250) (lf 1071975466422616152) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7822230220957683957892) (lf 3375481) (lf 1044953867785797712) (lf 7822230220957683957892)) (node (lf 3691421721) (lf 1917034) (lf 3691421721) (lf 3691421721)) (node (lf 15101272277) (lf 126458870415456) (lf 15101272277) (lf 15101272277)) (node (lf 1153054011597586608) (lf 7969687071156861091852) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 120407194837147) (lf 8265105198911463276568) (lf 120407194837147) (lf 120407194837147)) (node (lf 46734412128323) (lf 7822338320538517733428) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025195727) (lf 1130485979774369812) (lf 123710025195727) (lf 123710025195727)) (node (lf 2056315) (lf 8191264177221939052564) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630683653) (lf 3178785) (lf 8191327230915257237530) (lf 4630683653)) (node (lf 1026919682631049348) (lf 116558702215196) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 100344827939109294114947084) (lf 119859250413626) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608413863) (lf 1130507971483648042) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879456909) (lf 3391829) (lf 909823887121399856) (lf 11879456909)) (node (lf 1369155862660497424) (lf 126456320278586) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9003002017000365523092) (lf 8855473099850629562452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175177963) (lf 675614713043927048) (lf 16175177963) (lf 16175177963))) (node (node (lf 118209782145171) (lf 85772107743256) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558541550600218) (lf 8633895976193365557292) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 50033349713947) (lf 136354877866086) (lf 50033349713947) (lf 50033349713947)) (node (lf 2007267) (lf 792710505600253964) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477275) (lf 94568469331996) (lf 33537319477275) (lf 33537319477275)) (node (lf 15369543813) (lf 9150548929844295155764) (lf 15369543813) (lf 15369543813)) (node (lf 53332690018337) (lf 1130496975025029142) (lf 53332690018337) (lf 53332690018337)) (node (lf 2056429) (lf 891795194289324054) (lf 2056429) (lf 2056429)))) (node (node (node (lf 145136608681988) (lf 3309867) (lf 909834881834975264) (lf 145136608681988)) (node (lf 58827831877675) (lf 8855473069064303984668) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 9150539935839179931724) (lf 7449747535) (lf 7449747535)) (node (lf 66527500755045) (lf 1130512370872401982) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161240211) (lf 3408225) (lf 8560262132181328658494) (lf 14161240211)) (node (lf 12282388627) (lf 126458065109076) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 8855446079352376918102) (lf 122609976631495) (lf 122609976631495)) (node (lf 13503521126143666798638) (lf 7305658325498614562824) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 48929945346057) (lf 119856968712216) (lf 48929945346057) (lf 48929945346057)) (node (lf 11732412989545260630046) (lf 9150539918246993887276) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1810525) (lf 1103472077786349576) (lf 1810525) (lf 1810525)) (node (lf 958565) (lf 8781650055176219508748) (lf 958565) (lf 958565))) (node (node (lf 120956816359564) (lf 6715389547731715719196) (lf 120956816359564) (lf 120956816359564)) (node (lf 15503843527) (lf 136351522422836) (lf 15503843527) (lf 15503843527)) (node (lf 7181475939) (lf 1130507970409906202) (lf 7181475939) (lf 7181475939)) (node (lf 3187075) (lf 882787995705966614) (lf 3187075) (lf 3187075)))) (node (node (node (lf 95118293049477) (lf 3359035) (lf 130849266335776) (lf 95118293049477)) (node (lf 33538124898341) (lf 131952938975276) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192721) (lf 8855464088253328293964) (lf 62128917192721) (lf 62128917192721)) (node (lf 1925227) (lf 1130531063107223622) (lf 1925227) (lf 1925227))) (node (node (lf 117108525670547) (lf 3506539) (lf 972886377069412422) (lf 117108525670547)) (node (lf 4228309015) (lf 125359358771296) (lf 4228309015) (lf 4228309015)) (node (lf 53332287348761) (lf 136353804124246) (lf 53332287348761) (lf 53332287348761)) (node (lf 62129856913457) (lf 666609716033650700) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118757524684948) (lf 7822239225953552613400) (lf 118757524684948) (lf 118757524684948)) (node (lf 4765294659) (lf 9150666019036560490540) (lf 4765294659) (lf 4765294659)) (node (lf 15101305037) (lf 1130485979237498892) (lf 15101305037) (lf 15101305037)) (node (lf 16712130743) (lf 738671705165398036) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966579351) (lf 8855247889082935050268) (lf 14966579351) (lf 14966579351)) (node (lf 127556637982856) (lf 9150539923744552026166) (lf 127556637982856) (lf 127556637982856)) (node (lf 59930162274341) (lf 134703328296992) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293449) (lf 8781650060673777647638) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3293463) (lf 882790194729222170) (lf 1204357)) (node (lf 55528894341157) (lf 8265060165114212745244) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314768067) (lf 131953610063926) (lf 129207314768067) (lf 129207314768067)) (node (lf 61029808365639) (lf 1130531060825522212) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1187857) (lf 3342667) (lf 7969885246033140170794) (lf 1187857)) (node (lf 4228259887) (lf 123157516910646) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 8634058127770183745620) (lf 1744981) (lf 1744981)) (node (lf 9224444022773874507946) (lf 1130534363252768862) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 47832447000599) (lf 3473785) (lf 8781650096957661364312) (lf 47832447000599)) (node (lf 171527438237720) (lf 6862999537914772619308) (lf 171527438237720) (lf 171527438237720)) (node (lf 14564368537) (lf 131956428636256) (lf 14564368537) (lf 14564368537)) (node (lf 1007735) (lf 792710503452639244) (lf 1007735) (lf 1007735))) (node (node (lf 102815008776339) (lf 117657945423896) (lf 102815008776339) (lf 102815008776339)) (node (lf 11953940561512599404548) (lf 8633995059783214399540) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 122610245099727) (lf 1130496974890811412) (lf 122610245099727) (lf 122610245099727)) (node (lf 2056427) (lf 8560262109091584475156) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074084997) (lf 3326241) (lf 8781650062872800903194) (lf 11074084997)) (node (lf 1324114369164140578) (lf 8265123215508996046876) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 112713566560397) (lf 125356808634426) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805726941383) (lf 1130522265135022122) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1543675923) (lf 3359063) (lf 1044931877553176624) (lf 1543675923)) (node (lf 132503030833297) (lf 116561923440716) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775720983) (lf 9150639019429028773972) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175177957) (lf 7969669054559328321544) (lf 16175177957) (lf 16175177957))) (node (node (lf 963870386017198226) (lf 7895909108658213191704) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 105015911211163) (lf 8855274919476792344620) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350219) (lf 136355548954736) (lf 122610379350219) (lf 122610379350219)) (node (lf 2023651) (lf 8781541968785162420236) (lf 2023651) (lf 2023651))) (node (node (lf 18143888187405) (lf 112160655638556) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 8634085131775761973300) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944728738600517664) (lf 1130514567211335702) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105565) (lf 1044917583901622294) (lf 2105565) (lf 2105565)))) (node (node (node (lf 10268844169) (lf 3211569) (lf 1071964470836232224) (lf 10268844169)) (node (lf 10994736881380318609451) (lf 131951865233436) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 6375989319) (lf 9150548943038434689100) (lf 6375989319) (lf 6375989319)) (node (lf 1621361844068098150) (lf 1130531062570352702) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 46732801122323) (lf 3375461) (lf 8781560013969997512772) (lf 46732801122323)) (node (lf 4094074917) (lf 1736788) (lf 4094074917) (lf 4094074917)) (node (lf 135804116066455) (lf 8634103164865969160278) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507192090831) (lf 8781650052977196253192) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 48930482233365) (lf 128653061865496) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819325111) (lf 8634085127377715462188) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 1130500272620437512) (lf 6241869853) (lf 6241869853)) (node (lf 2007269) (lf 6493929535256949604372) (lf 2007269) (lf 2007269))) (node (node (lf 4228128799) (lf 8633850931400998748188) (lf 4228128799) (lf 4228128799)) (node (lf 14564253893) (lf 7822338321638029361206) (lf 14564253893) (lf 14564253893)) (node (lf 15504023779) (lf 1130514567479771162) (lf 15504023779) (lf 15504023779)) (node (lf 3252619) (lf 7969885235038023893014) (lf 3252619) (lf 3252619)))) (node (node (node (lf 774704907479523460) (lf 3277119) (lf 1044957166320730144) (lf 774704907479523460)) (node (lf 90673421238057828838834188) (lf 112162266251316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396716473473078771728) (lf 8855473095452583051340) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 61030076801099) (lf 1130522267282505802) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 117108525703317) (lf 3285391) (lf 8191327255104513048646) (lf 117108525703317)) (node (lf 105015642841239) (lf 136354475212896) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865689) (lf 123159932829786) (lf 66526426865689) (lf 66526426865689)) (node (lf 13577312605488510992464) (lf 8781316788803793485836) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269787) (lf 100065759117336) (lf 1269787) (lf 1269787)) (node (lf 6644359235) (lf 8412535051706494795828) (lf 6644359235) (lf 6644359235)) (node (lf 14832738461) (lf 1130493675819008012) (lf 14832738461) (lf 14832738461)) (node (lf 1117028512710705334) (lf 81369229426708) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 53328528777241) (lf 7527091322972686172188) (lf 53328528777241) (lf 53328528777241)) (node (lf 1663051) (lf 8486466144289054965814) (lf 1663051) (lf 1663051)) (node (lf 107598678076771388835266596) (lf 134704670638112) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244301) (lf 792718200034033690) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1089541) (lf 3244315) (lf 8560181047596826542106) (lf 1089541)) (node (lf 99517413499013) (lf 112160655638556) (lf 99517413499013) (lf 99517413499013)) (node (lf 1053962173263995074) (lf 8265096210403906191418) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 65427854647335) (lf 1130507971215212582) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 5435957261) (lf 3490125) (lf 8560262121186212380714) (lf 5435957261)) (node (lf 7449468971) (lf 131953610063926) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632852) (lf 8486511196778003169364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7315742797) (lf 5534689829625983565832) (lf 7315742797) (lf 7315742797))) (node (node (lf 10256777044239291973655) (lf 3375485) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 34638710399003) (lf 8633886968994110799916) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930329) (lf 126459138850916) (lf 136904298930329) (lf 136904298930329)) (node (lf 1007699) (lf 76971182915596) (lf 1007699) (lf 1007699))) (node (node (lf 837756402579759250) (lf 9150593950447406153752) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 117111747289283) (lf 8265096207105371308084) (lf 117111747289283) (lf 117111747289283)) (node (lf 1008928926708973726) (lf 137998642053140) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 1007709) (lf 7010456384819777716246) (lf 1007709) (lf 1007709)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 882802288551657504) (lf 13221601413)) (node (lf 1884327) (lf 119857237147676) (lf 1884327) (lf 1884327)) (node (lf 1062962225558880396) (lf 128655343566906) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9076870068535266394310) (lf 1130507971886301232) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10134659219) (lf 3359067) (lf 8781623053369664536624) (lf 10134659219)) (node (lf 3691421747) (lf 125358016593996) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 136353669906516) (lf 52232641372183) (lf 52232641372183)) (node (lf 15906676909) (lf 693629111553441800) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143619768341) (lf 85772107743256) (lf 18143619768341) (lf 18143619768341)) (node (lf 1126002723126591642) (lf 8265060173910305767468) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245066907) (lf 138000118751274) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056403) (lf 972854491232206860) (lf 2056403) (lf 2056403))) (node (node (lf 85837127663780156267462668) (lf 123155772080156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1468229558850871362) (lf 8634103146174271488052) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1153045214564942040) (lf 1130531059885998102) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1153058959936815324) (lf 7453277321781414592534) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 42334217805837) (lf 3326257) (lf 999907975236206624) (lf 42334217805837)) (node (lf 15704883371) (lf 102266124582956) (lf 15704883371) (lf 15704883371)) (node (lf 14966972619) (lf 8855419052257054507084) (lf 14966972619) (lf 14966972619)) (node (lf 136905372803303) (lf 1130525565414785092) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 29139004465157) (lf 3506533) (lf 8191327254005001420868) (lf 29139004465157)) (node (lf 99517816152213) (lf 128657222615126) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 8855473100950141190230) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 131957436268774) (lf 6051198665889813790732) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 48930482233353) (lf 6715389545532692463640) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015844192414) (lf 9150611975841031946284) (lf 105015844192414) (lf 105015844192414)) (node (lf 6241820749) (lf 1130522262853320712) (lf 6241820749) (lf 6241820749)) (node (lf 8121147495) (lf 8559964871516177481748) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375596059) (lf 6715425576528734748700) (lf 6375596059) (lf 6375596059)) (node (lf 14564253833) (lf 8633995060882726027318) (lf 14564253833) (lf 14564253833)) (node (lf 15504007363) (lf 1103509462390210586) (lf 15504007363) (lf 15504007363)) (node (lf 3318163) (lf 8560199059796312801302) (lf 3318163) (lf 3318163)))) (node (node (node (lf 918828892453707908) (lf 3178821) (lf 8560199067492894195748) (lf 918828892453707908)) (node (lf 95119232770189) (lf 123157382692916) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 128656551526476) (lf 6107603027) (lf 6107603027)) (node (lf 109412288176133265261609002) (lf 138003205521488) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 99516339626117) (lf 3457393) (lf 972888576092667978) (lf 99516339626117)) (node (lf 135802505322647) (lf 131956697071716) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043093) (lf 126458467762266) (lf 136903762043093) (lf 136903762043093)) (node (lf 132507192074417) (lf 7305586270103599759372) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50031738740763) (lf 8855274908481676066840) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235326147) (lf 7822257255745224917044) (lf 15235326147) (lf 15235326147)) (node (lf 53332690034767) (lf 1103489670241091596) (lf 53332690034767) (lf 53332690034767)) (node (lf 8121032793) (lf 6125057704176870785044) (lf 8121032793) (lf 8121032793))) (node (node (lf 10625756950164884619280) (lf 8633895967397272535068) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12175256455500821782594) (lf 8486484158687564480566) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 130307766132901) (lf 138004279394336) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162383) (lf 972862187813208090) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 4630585349) (lf 3391773) (lf 972862187813601306) (lf 4630585349)) (node (lf 98967590576260) (lf 8412670146501176623132) (lf 98967590576260) (lf 98967590576260)) (node (lf 44535388921869) (lf 8265105217603160948794) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726957799) (lf 1130522264866586662) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 3288604689) (lf 3260753) (lf 7969885249331675054128) (lf 3288604689)) (node (lf 1450033) (lf 116560715481146) (lf 1450033) (lf 1450033)) (node (lf 121510599237781) (lf 123159530176596) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584194605) (lf 6124985639985762959368) (lf 7584194605) (lf 7584194605))) (node (node (lf 100615985504407) (lf 3473789) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638576050203) (lf 7527091331768779194412) (lf 34638576050203) (lf 34638576050203)) (node (lf 52233044189211) (lf 131956697071716) (lf 52233044189211) (lf 52233044189211)) (node (lf 679987) (lf 7969732107153134878732) (lf 679987) (lf 679987))) (node (node (lf 981886983952621714) (lf 8855491081263790243864) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15369609413) (lf 9150539922645040398388) (lf 15369609413) (lf 15369609413)) (node (lf 1843297) (lf 137998775877654) (lf 1843297) (lf 1843297)) (node (lf 892989) (lf 738672804677025814) (lf 892989) (lf 892989)))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 972874282441244704) (lf 7231862348606289805445)) (node (lf 1400875) (lf 9150593952646429409308) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8265096220299510841420) (lf 1695823) (lf 1695823)) (node (lf 9076870068535266164902) (lf 1130525564072607792) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403111059) (lf 3490139) (lf 8560181067388035842110) (lf 10403111059)) (node (lf 12282405043) (lf 1671244) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 9150566962934502342742) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856929895) (lf 1044909887320227848) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 18143619768329) (lf 102264782405656) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094074925) (lf 9150503889449974857772) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675162) (lf 1130485978969063432) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1728691) (lf 8191327223218675843084) (lf 1728691) (lf 1728691))) (node (node (lf 86321998758028) (lf 131951865233436) (lf 86321998758028) (lf 86321998758028)) (node (lf 13893165251) (lf 126455917625396) (lf 13893165251) (lf 13893165251)) (node (lf 140752589668568) (lf 1130493676758532122) (lf 140752589668568) (lf 140752589668568)) (node (lf 17248952545) (lf 855766397941694486) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 112709673787525) (lf 3473717) (lf 1071967769371164704) (lf 112709673787525)) (node (lf 1417261) (lf 119858310889516) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 8855446073854818779212) (lf 16040845519) (lf 16040845519)) (node (lf 16175145189) (lf 138001997496390) (lf 16175145189) (lf 16175145189))) (node (node (lf 86321931657363) (lf 3359083) (lf 7969903275824812474438) (lf 86321931657363)) (node (lf 134152566636692) (lf 123159932829786) (lf 134152566636692) (lf 134152566636692)) (node (lf 53332287348821) (lf 9150639020528540401750) (lf 53332287348821) (lf 53332287348821)) (node (lf 131407344877774) (lf 7010429357724455305228) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 119307280507017) (lf 94568200896536) (lf 119307280507017) (lf 119307280507017)) (node (lf 2097342) (lf 126455380754476) (lf 2097342) (lf 2097342)) (node (lf 14832853205) (lf 666609718516678668) (lf 14832853205) (lf 14832853205)) (node (lf 7986798647) (lf 7305604288900155785236) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671579287) (lf 7896017197248293535772) (lf 10671579287) (lf 10671579287)) (node (lf 15637979273) (lf 8265096208204882935862) (lf 15637979273) (lf 15637979273)) (node (lf 59930430972003) (lf 137999849668640) (lf 59930430972003) (lf 59930430972003)) (node (lf 3178761) (lf 1071939182068891670) (lf 3178761) (lf 3178761)))) (node (node (node (lf 385055) (lf 3211591) (lf 8560199068592405823526) (lf 385055)) (node (lf 130304007577741) (lf 131953475846196) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 8265105231896812109908) (lf 14295916739) (lf 14295916739)) (node (lf 131407411962059) (lf 138004682096720) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 6641530511650192507012) (lf 3391859) (lf 8560262138778398425162) (lf 6641530511650192507012)) (node (lf 1107989974220161174) (lf 131956831289446) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622509721) (lf 131956025983066) (lf 123709622509721) (lf 123709622509721)) (node (lf 9445818464107210014896) (lf 6051225687487578062860) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10404369013426501156891) (lf 8265096191712208519192) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 14161633475) (lf 8633913994989921583156) (lf 14161633475) (lf 14161633475)) (node (lf 12913153249393756454942) (lf 1130522263121756172) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 1153058410315284712) (lf 7453376399873705295892) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2886000675) (lf 8043618171436002656284) (lf 2886000675) (lf 2886000675)) (node (lf 113813212455107) (lf 8855446061760190873654) (lf 113813212455107) (lf 113813212455107)) (node (lf 9003074085041039229092) (lf 1130507971080994852) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293455) (lf 7305676349792728727578) (lf 3293455) (lf 3293455)))))))
set_option maxRecDepth 524288 in
private def p41998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20fc4618884a46307fc116522f86d60eda916c36b096e0ef2914c791245148ae30a83b6a453132c2ce52278f221e3c22684511c76459471c52258ce60dac29283fca447459473152219016044290fc0ad016647746e1521d9b9a45946e7521b8166482290cc7f70ff61f1c3e787df1016485e02180010221480e9018084a42b24544275213805a0142904d20901094846482880aa41f196437f520d9016482e48287faa4131ff48af8110a40f021437492038ffe0a9615288558fae21528fcd1f91baa076c6ce51f983a6075c6da51eb800a0eda8e2c6731b5d470e4898806a36f007404c813f1b0b010c04291b70fbd206647788188fa71e3c58347cb848208d473f82411bf2470c1798db902820b843e58111100e1f1c41380a1101a1f4c441879103ee167c2d48e8f03d216642c9845b08ae10fc2558e691cea0dac11b860707791f2e05680b323ba376a120d1c51b0a384471181fb0f9647e412087932406390c13a8e35052647ac903835705c208ac41d89050ff6023421f8084a40f09043e582751c6a0a4c0f481e51d1e36e48d880850ff61f3c41d82e92381481608d8014a407388c120825f240646f404f8df8a40747e421f91b1011a07a474751bd851a46f28efc1d30221473e48988369b0b1f2c120827b23ed1f2e6c2824123fa37e404987a90f4e47fc71a8287239e07a40f281e11d1e36e46ed81c3034a1f2c09a813f026e480a3e5c0b32362470c3c791df010a0a4c711823505c2044440487cb102a05ec1248a4ca39f09048fe8df91b0a097c3c9835705c248148e781a1034a47946ed51cf8126470c0f8882710521f1c3e588070fda01640008017004200640888d9b1aba473c6dc5205826a05340aa92039b36357401c9166a403245440a51ff8f261e3c12e51fd8f4e1e4c3c791fb84ba0a128fcc241055647de3d28362a3eb244c43e51e98886075c04287f70ff61f1c3e78899110211a42ba83b4a3cf021440a91a7922a1fe2120ca69239a38d46fc91c3234e021c0f481e503c23a3c6dc8ddb236205048da91e90f261e3c8ef80850482090c61b51df8166477a8f1c09f23e1469e6fc87a523c6469c8f38362a3c737e409a814d02aa366c6ae802d00a246ae3d291aaa34f473471a91e3234e0bcc711829303fe0b846fc91c323ea023c0f888270f8e20dc11551f5a39a38d48f191a705e6388c1498df9238647ac8f9c08d087e47c60f891ef810a47b68db8826a3d747a46fc51a7a3c60b846fc91c30f4a36e40a08363234e044440387c7104e479c0f891e9814239fa8f3c1a123ca376c8da81a5014e36128f2c7930f22066a8f1c79306ad4786059808523bf1fdc3fc87fb0f8e1f2c3e78827102a202c0f9817d0aea044a8eec1e12345476e3e787e30095476609f81110456475e40691d591de20f28e9c1110086474640389130fbd200e0f880dd1052245440151cf82b6459a8e6c7930f1e09628d3c0ad0166469a8e5c7d7107d238648d88e0a39320fc04287d70ffd471e3c98791237d47166fc91c383921e4c3c881cb039a376c8df8db8a38307fc11551bf817e067a8dec2a1237702148dcc84d236f244c3fb51b58342068c0d28d9b1b0a46ce019806ea3631e443c7844f089646be73491651ce946b63c9808706ad23de37887db8fb623da8d5c0a906c546a6008821ea34f468c6ed51a58f521cdc39283a30941468e3c98791033d46863a8839d0ad6128242cc85910cd1e062868780a33f1d34286865b0ef91f763ee8910a33b048c180406380c610f20d9c1750365216e48d885aa33703b48c7c753057e0b6a2d8c7a30b62463c48c51998ece462a8c1c74d0f72460a8cbc5af0e9211d446488a9092d465601a8222a32703b43a682c105b5464633186fca31f246c46351578ea211ec27c856d01de128a42cc92510b121763d1915710b946363b2850123171ef48c4c74d0f0124064808720a30f2084454c90d1151461645288b7924a22da8c1c6570ef946062b481c2a2ff1c8445d890d120145f645288af924a22ba8bdc79304ae0cd28bcc90d10b945de158808c8bb7004c2ed51758ade018c0e151738ec2139c08784baa2e31cd43939132a2df15ac35a83a9086545b63558561081210ca8b5c74f0bfa1ed4250516984ae0cda263c4cb098e03228b3c0a900a113661bc84d8a2cb11541bc841885b31d4c16c5163906e244c42643378f260cda435c91310d54586441915f91de20328aec2c105b1456e3a385f122b31e8c4699157921a24728aac78f1ab2454e22b8418a2a31bf48a7c45f0119453605e848c8f0b1ef43c2514b8ec61e0a236c44108d9452605b8100a28f159c21e51458a261e12892cc7d224a2daa8a1c74d0f09450643e913f9226226289ec0e10029136622a841089a7136439884d2a2771e943d485c08b2f354c2928d588b27165c0458592a2731214243873f0e520b6489bc21d002944d639b8729226715bc3db51318a9a1e2c1f88697225f14a43d188b7225b249448b512b9212234648d88d0a2531e8c42488f9123d449e39b8729224b1ae4891c5670f6d448639f873103be078417f511f8f1615341f8852ca23b1524295511b818e066288cc73b0e62331e11a863c990b321464d84e1198d321627284eb1909445e23f84810029445634c8b04a22715243c5857508f214a2212c69d0aa610923bcc7450ef1) (q (ReplayFast.packedGroup 6 0x37cc6c6808b0f1e475414682930536378c6f08df9239a0ab436d51d5a62636ec17491d4a65307a46f248ff923623fc39051d5816647546f5844b03924bec41f88c30ffe021498bc09d1bd947560e487910f1e1e4c8b28de9096e097408c8de1101a0a4c8ea91c09c8705149634dfb84be092a6c6cddf054307243c78793013204fc15081e91b1a388493391f71bf6388c72192e184ba384a931c5251369390e14b80850fee1fec4898905104e202c9314dfb9c42022c3d487a50f1e1e4c36d82ad04b238742de8e130b522984551824715d53636174813f01324c4c0e493191bf64b846e28dbf25a236346e14dfb83924c6409f809901664b1c95f8807101a069448988ef0fbe1ff441e931b1c8604fc04c81c9262e35bc9688d731b1b0a4c8e942a1827e026498981c91bf60a8498c8d8d1b8e38dc05992c7257e201c0d081a5122635d43ef8045249a00746ff4d8d839237ec150813f01320a648e942a19bf6042c98981eb027e02640e48dc11c2e02cc9639329257e202c6b881a1034624146c6886d25120a847098295263b0c7c1a34dfb85d24c72150c25f25ba09dc70a8dfb051e0074150804324da2142994d3131b8204fc04c81c90f1e1e4c0d281f1264e20b418f88ef1c261fc412c825f00320162993c0b3264605ea722d3131b8e02cc08581eb027e02640e4808b0f521e443d2878f008a1f7c48987c5100e00340898365095610642c98e490b820da41b58e45079e391a992c78f0f2607fc94e53238f22205c40a8905122a202c4148113264307cc98fc4ab0b3e164a98ec2e71c2d4c6e00e8042a44f006491352e1827e026498981c901161e3c0fd91d3242e0a6c4618ddb107e4b8298cc13f01320a348e952e1845e181c36f5227834a0162721c1c901161e3c97081ff0526021411992270c0e1b7c7215317827e02640e4808b0f1e474c021828d05260a6c00192e1045e4b7430386df1c694c562d484b7183d4c4e0f092a0a623022c3c78449089a398c747930f8c661b7a986c82903e14c2e00f8044a4cf1e443c79266a6130a7471a530781161e443c78e0322ca10647008365260b12dc1da530385ce389a980c607046d4bfe2d4846ea5fb022c3c786230dbd4bee3c7879323824be612e8de0a3a7485c461883f0456001c00191d2a5ef097471852178fce203c90b52f588a646c2979d20b04614bc66fb86f71bf14bbe6f591651bd14bb6042834b25d71ff4974c8ef10dd47b604291ed03ed4b9e3c8878f0896113c6d791651b594b963c99296a5c7484440b48479186211a970c78f0f26097471252df83ce130c096487b920a21ea443c873110d4b763c7879304ea096296dc6f70db54b669238084a5af1fe4042513f810a11bc89f87f6a5ab07248f2925aa5a70e5489b52d18f1e1e4c139825aa55349bc0f84df1a55237c2967c039043d4b3618f817aa597024402c8045259349b43f752c781660442962c31f04954b0e2a484790aea14aa8d1d1a30172071a960d1c70e721cb40b1928b05fd21a648d8868a57f02640e681f102224af6908882a9b17468c05c91c71b16361c0a58d9ea5771ea43c887a50b82164a95cc80d11de220c1dd52b7920a22041db52b58956164c6ea52b3914621cc3fa52b1908e230c3f952af9b122932926c0a704f649323ecc7d911454ab63d1890912362462955c00f0056071c0ce52a9a552367c0ab8d3ea553051c0a18d449be336cc6f8813f1aad484e0439212a54f0dac1da47dd8fba22b245cc91b1171242e486890aa54b1ffc04252a39b8e471c6d548a79236229a950c7a506bd4a7e20c8e48a53b0974713529b8f1e1e4c8e0825d1b854a66724844d1ca14a5e0f08356a52b1e941ae51c783be471a949c7910f26006400d8d751b2202e40dd819c9b1704fc09c8d8aa523370c3398dce8b2f165c6a0528f88c60fc47365267889e112c933528d814a490a945c0b923b94a2604391b29b134a246c48d65034635a26c4c1af034a3622944cd8b1b7606ac6b552878f4a1e9c3c7805101121b7c36d92858cb21c1a941cdeb039a36ba92dd25b1b3a072c6cf5281839237840e581cd1b86471c6d351a7810a469c421527f814a014293ec7910f1e38ac8b28e28a37b1e4c3c7825904be46f293dc1ff0c2a08ca93cd1c1046218547145277810a482c8e05275920a20ea939cda71b1e3534938c139022149be415926d920a1f8a931d2630f221e3c08984ab03ee167c2c98e21096e15d470c8cfd22ca49ae3398e1aa4d304fc0f852679c36459470c5265810a483408c5263815a02cc9314867924a219a931d1dd1b8149860458356a4bf1e443c7925da2ca397a92dc1cd03a636ea90ac843242a0a8a92cc78f1819495e70d86151cb9495648a87eca4a7213415352518f221e3c6e08dcf0c2a45946e6512d8e421e8c89688fca49f397c9148e78a49b00d4037524b922a210a905d20b107548a622d9228a493072c0d2808500b6491e3fb89130fd5491601b8072a48700ac03752418f2630ca91fc02b005a071267ac44d08a239723ebccf5246220fc3e387d71aa622149174cf58f261e443c78dc11c3619cc1b58c3119ea0edc0bb9239910e1f6604287d910011f1e41b883f0f8e1f5c3ef888524711f3e3e7923d8ff6021291dc0850fee1fec3e387cf0fbe220491cd1eb008d48de04283b70ff648d64828880a467) (ReplayFast.packedGroup 6 0x47fc0e487a90e5a1e943c987371c8a1f4c6e38dc31ba207940f48dbb0b7a136c6ce8dd50b5212dc91d8249183d3916722929f25ce3792978c14502254b9e0e481e51b3e051405984b700964744089529fa65237ca722c08b0f1e1b6c37086df0c0e07243c8929f0ae607a46b78e4b027e02cc72283b710fa220c48988ef11322034237931f02253916002800b1c894a7e045878f0dbe181c94f815500961f7c489887d076e0dac8b1529f81161e3c36d86e10dbe181c0e4929f03ca4bc405992e6a53f022c3c8878f1c9616a4237889d120a22041db836506d64a7a978c08b0f1e1b6c3708db10b520554237804b25df49b444e52e7827e4b6e25b92bfa572044a933c673186d49461a1912ca4571e3c9875221852a0c7c004800b03020fd4128521d852a47528dcc4b7089e48e41dd516381161e443c78e7122ca10647318365076d39ce8b28e709c6f12dc9324e33a3fe389c04587910f1e00740fe800d049a0d94339929e9c2f24149104e0f827e4afa6c6c13f258d33d667a8e69089239d26b7ce4d03ce36aa3ecc01d0fb2010a3f9c7f701091f663f1890510a20a9a150c7d91bbe026415081c90fe6388493380850fee244c44c808b0f1e35bc36d86e125fe38723ecc2a101161e3c6b786df0c0e1fcc3c987d91be602647078d8d1c7e458c0ff92f69b1b022c3c786df0f221cd43968d8d0c7a39e48b284411ce1383e0e480850ff6241441d878f0f2648c497b47d98542022c3c78d6f0dbe181c98981c90f261f646dd8099107e09746b8cdc3184b07fc8e4483f8f221e3c225844f24391f66150808b0f1e35bc36f860703921e443ec883f262e4724225844f25dd20fe3c7879303fe4be23ecc2a101161e3c6b786df0c0e07243c887350e5a1e4c04c87d90c8618f41d99165107e001c00181ff04ba49f42258525010a1fdc3fc87fd1226245447787df102a2304021817d03de15fa41fd1c9088a112c73647d981320a84045878f1ade1b7c30381c90fb207ec8e484451ae2363473e47d9813220fc150808b0f1e35bc36d86e10fe607246128d710fb2378e04291b9054d35c6045878f0dbe1e4c225844f1ae2458c0ff825d24f935c672086211c711f669898d6f1c1e1af4045878f0db6378c15081c90fb235c2707cdc51b1a37626f1d2f11bc535c6045878f1ade1b6c37087f3184a4bfc71e4c2581161e3c36f87a90f221cd439687a50f26363431e8e0f0b7a39f48b292d10b5239cc7198525063e309241fc2a101161e3c6b786df0c0e20fc0f287f3039237949928e4d013247243c8878f0896113c72491651c8d0a8641f81e50fe60a8498987a90f4a35c414c828d05264a8c6f28e4d1c4e38dc96e81c31aea16f49158e4a9ae320fc0f287f326261ea43d28dc11bbe385c7108295051e384c70a92dd038635c42de8e1d245706942d489b69adf20fc0f28d6f1b5336a414d829d1c2d36a671182991ca135be436883f03ca1fcc3c787931ade388c6fc8e511d1e36a48d8c25d1c6936a69898ddb039246c404287f9122a210c40a808b010e1e443c7831f03fe092c12f91b502f605fc00485251cea459420a8e69083647a473f4d6f90da20fc0f287f326261e443c78d6f1c4239346ea91ff1c620c7c6d4844d08a2488e9118e709b5347fc71881ff0392022c3c8878f010a1fe43fd8915120a210c44082510ce639c48b284191cc60d949154d6f907e07943d2836108a621b498981c901161e443c78d6f0fa64b6c6e19291010a19cc8b284190ff649446d48dcca5b74c4c0e492dd1ad20064913c0850fee244c3ef80469adf1e3c3c992db25f2114c43681c9010a1fec482888125b64b9c3fe88ef11821fdc48987df0fd61e3c3c98d6f0a4a38ac12c92dd04be489c6bd4d6f90da07242bf85a91c5a4c4c3d4879125ba4b440e18a3703de069498d8d6ea5f7069451b52e781161e443c7879307de10641b2825d1c2648ac93e52db90da022c3c8878f107e079422981c9010a1ff4477886f25b610641b291650ff6241444092e71bbe48ac6f452e7907e1e3c3c8808b03ca114c0e480850ffa23bc43792db082a106c3fb89131132475472585a908d14b6e0e487910f1e475498e8e4890db026498b483f85421e3c3c9883f10d947268e4822c907f0a843f98db525ce369497d81c901161e3c14992db1b721b7c303822d107e230c3ff8085013a36c296dc2a11b4a0a4c3f98db525ce4c4c6ce87910f1e4b6c6d7931d8a4a19cc67e52dba5f6022c3c8878f22ca10646d683650c2a0edc44288c3107e08b26d4c365256d3636045878f25b51fce15081e71b4a4bec9898d9d03d236ac14c8d9f0132072404587910f1e1fcc1168607263a1b7c6d48db90c2a36b48b28daf089a02143fb87f9122624543f588431b1a369c18f867304a14c763d2829f06c14bee3c7879303fe21b612e8da68fe707a43d2836103ce0a849898d9d1b4a07a46d58299039220fc461883b120a21b43f98d8d1b4e475618f83489b1b4c4c0f38d9d1b3e02643c7879304b24b7412f92271acd0a860e482a11b1a475414c82eb26564cc4048932d25f635ac41d92dd120a3784436931ca6630bac14c81c9028a474a997c7910f1e113422892eea65b0d1494a52eba5d60212995c2992626072494d883b120a21b41a55163851a022c3c786df0db6181c370822d22c60a9a8eac2a12652))) (q (ReplayFast.packedGroup 6 0x113492f8daf1b2a35ec09f924d2512380c12f801d03fa092c42289050fc601128edce0b088239fa708d27d089a38d26c3c0b523ee0a848ff808b245637a46d68e29027e37ec8ed884482e707ac0f381e923fe38440b99309260d05ce0f581e903ce38440ba81a1016a47dc0e480870f221e3c04287f70ff21fec4898915120a209c40a88431116202c8d78dfb22ca05cc6fc93291bd6488433983f9049e106c02b825f00ea35aa0b9c17302ea06840f391f723fe07243c881a3034a361c09f866f0956164c8f0c59f03ed361e6c38d67249a498a6fdc1a11bd2068c0d28d931af249349448dfb1c0146be8ff81c9010a1fec482880b1bc2369c09f9303258d38460d080b523ee0a848ff81c9011648ac6f48dad1c52391c0d282951aeb35e492691b71c0107ae05a9313054247fc0e481711c8a35d40f58e730f960a5c04287f71226209c70891af1b6a49a46f951af9c220a848ff80b502e24c4c6ba81eb1ce61f2c14b8e4503921e443c7852523c245946f591af1b5d478605a81c91bd236b48d7c13f23c1384698982a123fe02d472281c902e235d40f58e730f960a5c04287f9122a210c3c8878f034205d470891af1cc538460ba81a126260a848ff91f7016a39140e481711aea07ac73987cb052e02143fd8905101622043fc891510861e443c78525243a45946f58daf034606946ca8d7b249a4a2412f8e10a43b05cc0ba81c90f521e943c98de91b5a19bc2ba85bd185539ce15080b51c8a022c9158dff1bd236b444e813f23b535d615080b51c8a47fc6ba4e4581161e443c78e4525ea398c9888e729c8b48ac73184451cbd35d60b881e51aea0a540e480850ffa23bc4378e44a35f37cc8b281a3034a39c46cc8d810ce64a2412f824e9c8b48746ba4e0b8f221e3c8d74dff816a0a84045878f0db648ac3708e631bd24bfc72f4d758f221e3c7238e4d22ca14947244171a4fa149471840b5a62647fc0e48e4525ce02d46ed8dc3267a0a5c04240b58f2205c43c98c2702e2489405a81c91aea37fc0f4932922c636aa6ffd22525ce391498991ff039207ac3e58dff010a0a5c97c80b31b4d37fe6ba8dff01664bc26bad22525ce39140b98d7503d24be4705417182e2489405a92e71c8a4c4c8ff81c926824d0c042932107661e44396873709b607ac94f87caa68748940e487f70ff2244c48a87df102a05f400080b31b3e0554022534182e2489405a92e71c8a47fc0e481791bfe021497c932183d24c1e71382971ca14be68ff93130392022c3c8878f03d61f2c14b8de11b4e38c425b85250cde38ac406841911de0d9444183b49bff02d40e487910fee1fec4898905104e202c6ff857303d235be9948d6f027e4c843374dff8ff6241440587f71226209c91280b5039237fc93492f1a44a4b9c150808b0f221e3c6da852525f236ba912c0b525ce39148ff81c9021607946b78e271ca20a5c04287f9122a222c97892251c914bc615091ff25ce072405a8e451ca2389c14b808501161e443c792f882e305d40b88d7503d239146ba87cb03ca0ecc8ff87910e5a1cdc26d8e0b253f0a5c6d38e311c6712dc6604e0b9aea07948fb81a1016a4b9c0e480850fee1fec48989050fbe202c6ff81a51b4619bc25b8d81249a46dc7054da39ace0554926931b1b4537fe0e4929f1b3e12dc9784d75834202d49738e4523ee47fc0e48e271ca2379414b81a3034a02146c88d750ff2493494489151bfe097c3e488431c653846125824f03fa38447058673260d4cfe04287fd11de21bc1a4533da5ce3914150808b0f221e3c99292f9a5f2106299dc41b08294ce601b806ea66b37840d18d8ea657106c23452fd8272044a931cda71ace368c9448dfb83fa37ea337c13f022519a60fe82690495168e2d48c2a816b47fc97381c91c8a4c2404287fd11de23043fc8915111620543fb8913104e1e443c3879325fa4c949958e351a6e38ac1b58de124c64cd49878e310a4a0ff42bf8c2702fa160c33786690b460c7418b80b5266f12d489653358fee244c3ef91f723fe06849268dfd26670074023532b9c8a4bf4992831f054247fc97381c9261202143fe88ef10de47fc984932b04694cc61db860704764cae1708346a64f1cdc2b9872d0766136c3c88793184e308c29284b71b5d4c968ff9313263b1f4c9488ddaa62f19cc1fe530fa3fe07249875263a3fe37849898dc303921ea46b981c3034a498c718930f83ce49a46d352638f22498a984c29526114bf69738e45054247fc0e4808b0f221e3c20c930f1c6a0a7497e530fa5ce0a840e4829525fb021497cc7fb120a22041b29301076d4b9e7228451088639fa8b1c13f264d39161d982a1011601043c8878f25fa391422484431cda10641b983e69c8b3914045878f0dbe181c8ff879122c64b9c1db836506d610646f552e78392220448287fb010a0a546f05163811607248ff93130f1e1b7c3038e4525ce1b6c3708791261e4be4237859f22c62204441890511de1fec4068085052a370c71881e70b26369c255813f0166044a8b1c79107760edc255836b0b26458a97cce4501161e3c36f860723fe072497c530f811607248ff878f0dbe181c72292e70db61b8497f92f99c5a0a5491d52e78f221e3c44e88a3120a21cc4408801076e02141b2836b052a1064715513f8b5244fa722c08b0f1e1b7c30383b32626) (q (ReplayFast.packedGroup 6 0x22644218d7a9bf70b847388441013a2204441890511de1fec4068085052638841798df31b1a07aa6f1c6c108ba398c1b58089088202746c3878f03aa47fc7188295010a1fdc3fc87fb122624544828899108622041db86070dae1b846bdc46b08360fc420e841f049e395c6c0825f24891f8e04287f712261f6644c846a8d8302d43d487910f4a1e9c3c787d90db61b7c360841508320dcc0468e0308791b063c787d90dbe1b6c3608dfb0a4a075c05a8e491bfe07ac0599177016a1e4c1ab82e10f4a1e9c3838e3b0c460a2c70d81ff23b237aa3eccd870d8237ec29281d708ba116472e8dff264d1b066f180b50f521e443d287a70f1e1b0414a8d7b22ca116420a84190db61b7c20d801106ca0dcc370808d087a023c03280a70e0e194411187e31c0236b46f48e39027e1f626bdc6c1052a378c29281d71b0e1e3c0f58e6d0166027422280850fee1fe43fd8913122a241444c88151086220441d817b1af61b6c36f86e10c0e391472e922b1c360bac0ff82329af739b4222808908ba39747088d7b0495378e0eb8d87016a1ea43c887a70f1e1b0414a8e3f22ca116420a8419011a1b6c20d836506e6023c370843d014e1f8c72f8e39088a378a3f1c1d7089e1f8c6f18e3c9c7f14940eb878f1cda027422280850fee1fec48989051132220441d8e3f0db61b7c37086071c8a397491592311c353916222809d08de15d41dd4e3f8a4a39b404e81d7088a02143fd890511021fe448a8843102a1fdc48987df016a022422e8e5d1c22092c6bd817b015a002400083b5008a12ac712c1350259384600581ff076e4c0470d4d7b83421ea43d3825f1af601bc03a8037086535ee3d487a70f2610e46bd8057182537f60d08089034606946ca91b31af51b0629291ff0d8249f26c3c17502f237f46c38db5016a1e4c7398e4d06ae0b847078df29b0f1e9c3c78e111b0e14946fe817902ea02d43c981eb1c920d5c1708e0f1bd537f60ba8177016a1e4c7228e731c9a0d5c1798e21016a1e4c1ab82e10f1e39e404e8dfd1c4a39c26fece79088238fc6fe8e309c7f39e422083ef02de1ea43d391bd1c7e4b746c084390386107c4d74e738f1e1e4c18f92f69c8b361c05a852502ee1e3c6fd8dff1c4b116404686db056247da6ffce6d088a37fa6fdc5251bf538463c88459082a1ea420c8373087a02d43d286db011a1b7c701c0a7250937fe05a87931c9239b404e835705c20bcc70d8dfd852649da6fdc0b50f521e443d3878f0542116420a841906e610f40468de5814e47da6c3c78f0f260c7c6c3825d02e136ae30391c89b0f0c7c360c525016a1ea43c887a70f1e1e4c1508459082a106420d836506e610f436087e31aeb097471647e3813a47a2360c78f0f260a3c046825d014e3892150c78f0f2609747154173a456397a05ac86d05424c4c04587910f1e02d40b98dcd22ca48ac992417f863e06020b9c173016a0a840e4808b0f221e3c3c986c103d2079c8e28d751b0e1f8c8b28de502fe205448a87f91bfa02120bfc17d02fe02cc18f8daa9bcb022c15080b503d247148ff81c91c2248740424d879aea1b040f48173016a1e443c787931b0e37946fd91651bfb46d494c4dfb9cd233d4223925e9bcb361c6ba808b054202d436081e9238a079c0b991f70392021c3c8878f010a1fdc3fc8913122a1f7c40a8843111639cc6fd91651bfa02cc0c0831f1bca392409f8e029bfb36ac6d79221262d37ee723831f1bf5361e6ba808b054202d436081e9238a079c8ff8e11235d35d604582a1016a1b040f491c503ce47fc9158e290fc6391c18f8d868d8305cc05a82a123fe07240458dff1aea47140f287cb052e37846d3921f027e1b040be8da3902a245498646c1854247fc6ba8dff011602d48e287cb052e37840f28da7027e47dc93e8e4502e6021c3c881a1266a06946b9924d00664a246fe8071003a106c02187df122622241fd86c1055a33fa6bacdff054202d4722817323fe07243c8878f010a1fe448a881511164a840f287cb1aea05f400480b31b5a369c8b293171b5d35d63c787911aea45948fb9225039202143fc891511161fdc48987df02e6368c6cf8deb028a380e93193169b471e3c3c891650342072404287f9122a222c3fb89130fbe05cc8fb81a51b4604fc93193171af649348db8e02a4c700140224d75834202d48fb81c91bd236b40d28d74a44b06848ff81c91bc2369c0d28d73249a46dc6fe51b5863e309a739cdf91ca246d418f825f0302001c1254dff854202d472281c9011637fc73988a303ca21cc8e291db900202128b1c31f1adf1e3c3c9926683d736d42928dae82e702d415081c901161e443c781eb03d2079c0b991c51ade48943f1916524564a6418f926322c6476a931cdb9089a36ba3f1c1e703d202d48ff81c91bd236b43f180b3027e4c8a912d1ff1c5248ac70851c5a38a0a5414b8e47245639428e2d1ff1c4e38a491593089adf05cc0f581e703d202d415091ff0392022c3c8878f010a1fe448a881510861f8c8b2922b243a35bc0bd8007016609448e28db89adf07ac0b9921d0ff6241440587f71226209c0f4857303921e440bc831f1add48763fb8913104e47fc9878de08fc736b47148e4701664b320b9c1eb03ce05d40b980831b0e1f8c8edd32f1bf11f8e8ff80b51c22020c0ba81a123ee068c0d291db088e) (ReplayFast.packedGroup 6 0x380636d86df1bf71bdc31e4de38b460a540ea80850ff6241444087f9122a210c40a87f71226226418f8171244234dc05a87910d820ed41f884ab04a216740ff845f1c4534de05a87911a6e1ffe22f8e7e8d831e441da931f08d1168e0b8878f0f26168c360825d0ffd21f6964805c8fff0fbc93e84431c591b063c7879304ba1e4405a84570b32167c3c7841906ca105420d83ef24fa37ec43e8913113211a471645a382e202d42d186c10a4633d2360c7ff053a07540b880b50f2202143fd87fd120a23bc440880b10de1b048ff8e2b1bc638a4914845b1b4e167405984ab0982044c0a38e2e9bf702d43c88d369bc747fc14e8e2d1c8637fa360c7ff02e247fc3604d7b816a1e4470c922908b636942ce80b30956130408981471c3d34de2ce84ab0769148e3d487910f4a116c2ce85230b311b0614e81d5010a1fec4828881016a1e447158e131a6638a4914845b0d82369a699c6151bfe38b23ffc1710b4637ea360c59d01660bac25592648b4702d43c8878f08be16642cf85a323fe48ac36d8e291af61b84360887d122622642378e2c8b4702d422f85a31a6e34cc3ff8d7a9b1b0bac8e94d7b9a7239742208e5e9a7311242218e6c9a6f0a3c14c8e149a6702d42d181d5010a1fec48288810d821e0422f87ff8f4a1e9c3c786db0dbe188438347818f1e1e4c12e8e288d831e4405a845f0b3a12ac95382a08b471e4422f859d0b321ea439a872d0f4a1e3c36d86df0dee18f4291c4c10b810c5e05981f585d649920b8c7910f1e1b040b881f522ca398c2d185230f0239346c38e8f052e114405a8793010a1fec482880b062e38841ab82e105e637cc6c68db4862f0a5c22883168f03148c0ea831f0f1e1e448b28e8f1cc6114414b80850ffa23bc437831c8b4705c48ff8e3083eb05c40fa8523813237ca0fac6c102e23a3c738844d02de02d43c981f51c9a47fc71882970a4638841ab82e105e637cc0aa91f9243607aa291c6c102e23a3c8ff8e31052e0c5e05a879306ae37cc17081cb24ed07d636081711d1e47fc8b18e3082e321b436092f503ae05c46bd83171a721f3c14b80850ff6241440588810fee244c44c80b50f2607d42918e4b06ae37b417082f302aa4b1c6d845238f1e1e448b287a90f4a1e4c61b85a30a3f1e443c7851f0d7e1e0228fc7910f1e378a0fac1d7052e02143fb8913104e147c291817506420c640fa8e3f1bd907d604287f71226209c3c7879122ca34dc04287f7122622643fd890511021e443c781f50c26183c392878188de11ac2ba841b076a0d9420b47258e4a1cb43c387a50f1e1afc371912d0e8a1d246968781196107d604287f71226209c3fd890511021ffc46188f10f0e38041dd857503ea34ca69cc1d7063e21b469c4de3876e0eec1b285752656105a69cd2f5052a4cfa18bc86d0d824bd40eb8171062e1f3c14b80850ff6241441d87f712262264396878f0f2235ec8b287350c821ea43d287931bc634e46198c370d7e395c2d1cde90b7a168a72bc61525fe377a69cc1d7052e02143fb8913104e147c291817506420c6469c8e509bc7378c72f4d398fee244c4138d391a6f34dc2d48de89ca3377c71fc15503e134e63ff88c311e21fec482883b11020a5c05a87870f2607fc30a8e01046634e4701c2e106ad378e14b80b50f26387472581ff0c2a0d5c17082329a6f07d46f443178d821cb43c787911af6459439a864102e2075c3c9831f052a0c5c6198de3013a34da6f1d2f5267d0d261b980a708790c5e18b809d1cfd0c5e711829525ea02143fe88ef10de378a0b8c78f0f2235ec8b280b50e5a1e4c39b8317069247fc0b88e2706ae0b841798da709b6378405984b71c1e05d46114349a3fe0d2269bce1d0c2a397a3e7c7cb1ca10d2618b878f0f2235ec8b286c125ea075c71a8e131c4e0a6c71f87cf10760a6c05a879306ae0b8493c43178d8238fc70191ff02e2147c29191ff25ea075c98480850ffa23bc4378317063b47fc9848348862f47fc97a81d7261202143ff88c311e21ff4477886f0ff624144408e351a6e1e1c18e83171c02390e303823b05c20d2a700c6cb1c021b2271fc09b012202747168e3d25ba35f2701c6c10f1e1e4c6fd825d1c0538ee00c805c9c731afc5244e038d824bd40eb83451b5202143ff88c311e21fec48288810e5a1e3c3c88d7b22ca1cd4320851f0a461e1c3c981711a6e384c30a8d2518661b2418e83171c031a4c1db83bb06de4cda6fdc78f0f2646c26f1c2e5069935ee36085251cea47fc715829725ea075c6bd8085013237aa6bdc6c10a4a39d48ff8e2b052e075c05a87930ff62414405883b1af6378c7244d7b8ffa23bc4378d7a9bc70d5c17091c11c360bcc72181ea9af739d414b81d723a91b063c8878f0d8235ec8b28459082a1064731841b06ca39e4221809d0f1e1b6c36f86e10c0e11ac8a083b69af71b0473c8d7b23fe38c46c3878f0dbe181c3608e710882027405a87931bc639341ab8dfb1bfe398c9158e21052630926ffc441245d378e3c786df0c0e110404e8295010a1fe43fd8915120a20544218881107648841db8e63245648c47104d7b8d8239c473c808908ba398c6f18e4d23fe38c46bd8d87839637ca6bdc793016a0d5c3608e7106d6110404e8d870f1e37ec1db86070dae1b846bd8293046e38826bdc441010a1fdc3fc8913122a)))) (q (q (ReplayFast.packedGroup 6 0x471c9168db09c971e3c3c992e09c871f4c1f887d89c7f07640ee8db5238e37523ecc78f1c7a021430387f70dae244c37087d89c7b48e46ff4e2b8f2233da713d20110fd387e9358e229c2b1e943d3878f1c3d38463c88cfe840b382c21f8449089e1e4473c8e6d040a1662705c43f0f22110c223844119ea382c2cc922b040a3972701c45f1cf105e605a87910b3a1664255859f02f1380695e81f6900f201c48987df009537f63c88793184d37ee25b81129be30ab40394de38f964bd4228924e8d8310fc22186c119e936ae05a878f1b4b45dc36d4d8782aa010c6bdc003045535be97980849a77075c6c34d398526470269bc3b7001608ca69ac55b225934ce3c786070c1a1b5c37b8e7c911724544454cf58f221e3c2228441244530c61728232979702143fb89130fbe011c00191c890871e3c3c98259055f0abc046417182e21f5e3c88ae48e4b1c943068e21096e3692392ce8b096e36da0b8c86d02e11b063c885990b3a1ea439c872d0f4a1e4c1ab85c109860c02309c085241a044a307c0850fee1fec48989050fbe22042d1c045000a0ed20b9c2f306ad05c60b981710f2202d42ce85990f521e94293c4fb0b8105e6221878f0db61b7c370860702f114863c8878f083105e61dd914108dd05ce05a879302e605c422d81791c8e0d5c170845f0f9e10fc6f481cb02aa14848ff82f31c52149c6d6452182e2116c0bc81731c8e37a40e58793016a0d5c170845f0f9e10fc70c829b23fe0214905927882f302d43c9817302e205e4725835705c2117c3e7843f1bda072c0aa852123fe0bcc7168db10a4f0a5c90d452182f205c40b98ded0396117c3e7843f1c3a0a6c30a91ff239207fc716417982e605c422f87cf0b460a5c22b843f02de02d43c986c102f239241ab82f305c2496c6d78145243505e60bc817302e2117c3e78d6f0b4505e6360817108ae05cc05a879302ea05e42908e4906ae0b841798deb1c1e36ba290c43f02e605c422f87cf0b460a5c0bb80850ff6241444087f71226226418c83210f22149c290836b1bfe0ed430786130956164c2cf872508dd1b060b9817108be1f3c2d1829708ae116c21f816f00821cd439686410d82210c92b87d6908705c422f81731ade1f3a360c17302e2117c3e785a3052e115c21f80b50f2605dc0ba80850fee1fec4898905104e220441d8e5103fe18546ff82331c0639222d1d1f702e2115c21f808902e602d43c985a323fe38ac713836b06ae0b841798de12502369c0a280b31c1e04440d081a5266a201c4068d730066244c47780711132220c20d86c08b4705cc0b8845f0f9e115c22d843f0e6a1cb432085a3179630c442192dd1c260a6c6999281247130c63d487a700a6107c21c87ec9797495c92047ed8f26304a2d1c17302e2117c3e7843f011202d40bb81750fda168c42192dd1c260a6c6f0815523e5210e8ff8d728fdb05c422b82a08b4700641b5841f00b61fbc3f68905122a220444d86c082e705cc04780b5011a05c422b85a2902b35f496e8e2c8dab1cd4396878f1c01168e0b9809d0122026c0b887ff1cda38f46be92dd22c638b20b9c171016a1e440b984570b32081499643178f4a1e9c3c784471c3e382a102c7910f1e10641b984150f4e0234053914682e707540b880b50f22081421f859d0b3212ac2cf8d3902e6397491484c11b5e39bc05981470226201c489882703ee37aa0b9c1710b46081469c8791016a10fc2cc859f0b3a0c7c0ea8041089a11041f9831702e633d436a92290982201c4898df91be2209c0fb43178f1e1e4c05a843f068a1ce4396932d08da33d418b8e2324520bac1828bca88db1cd4396878f0db61b7c2918dfa86db012c93781f6840b168c14a81d502e202d43c880850ff62414405820506da458c72e922908b636bc2ce80b30956130408981471cdd0db610285a3052a075404287fb120a202c3fb8913113205c405a8791040e167425586d508da35ec1b6824f1cba48a46d7446d8f2202d42cc859f08d91b563c880b5040e16742558e69062e13040598113028e3a22236c78f02e61b6c370846e86db1e440b880b5040e16642cf859d0956168c14a81d5010a1fec482880b0ff2245442187f71226226418f85730f1e35ec0ff825107e2093c18b8dab0daa1b84236924f1b610c5e73492291b71093e0ea8316840f116c22f8e68840b168c14a81d5010a1fec48288810ff2245418f81710ae602d43c887871a6e458c69d82050b3a12ac1da8843102a0024005836d02f60944125854f068619ac89742058b460a540ea80850ff224544218d3722c608143fd890511020c7c708824b04be075404287fd11de21bc3fd890511021fe448a8815266200240bd8dfd1bd5081669b83b30b460a540ea80850ff224544458843102a081470d92571849081635e872d07661cd4320831f052a07543c3878f0f26149c29092210ce60fe41288c31049e1a9400381ff040e0814309817b1a6a494269bc1710f4a1e9c3c78e151bc634dc73a845f1c3f1b6c36f86230e0d378e2d1829503aa02143fd89051076378c70d82e5238138562d1829503aa02143fb8913113205c405a87910f1e385469b8e7508be1b6c2cc86e11cda167c2374d378b460a540ea80850ff6241444087f9122a210c40a8171244234dc9808dfe9c2b0ecc0b887350e5a1e3c6f18e7508be) (q (ReplayFast.packedGroup 6 0x5c46e78dc1051a0a4c6e28dc325a24b748e68dbb1b7e35a412f8dd102aa007498d841f10f90c568fb813902e202d439c872d0f260d5c1708301238e37046dd8315010a10fc3608dab1bc50c563fb87fb122624143ef883b1b0d07d6374846a82f30c6c6dc4139a52a05c43e980b50f221e3c3c9817903ea371c95187cf033e4a4c00980b91b2204e418a82970ce6392420c843f08ae21b472681db1b090c5672581f582f202d43d487910f4e1e3c0fa91ff047a081c20a84190692023211ec7a90f221e4c236420782e24c720fac1f5040e08f48e387390e5a0c52150cda71c1e378211ec1711ba1081e0b881f5047a38fc0bc80b50f221e3c3c98da9040e37448e3819f015a02e412e925d10da0c7211ec7d30f1e1e4c3ff84571cda19cc6ba42078e5a05e439a83b30c8207d40b887371cfe374470e8e790c2a471c6d884db096e336a0fac43f02f205c405a87910f1e1e4c04e81f5040e38fc1fa91ff26120a848e3819f015a02e411e84b522ca36b46c981390a47021428fc2350ff60b8470b44b5878e11821fac17103ea081c71f81791b520fd2103c7d3016a081c29184570f0219cc72e43f5813a10fc05a87910f1e1e4c15091c7033e02b405c825d063a459470c8dad1b260bac09c9208863b10fc3e983f5010a1fec482880b096a19cc70d8daf063a365225acdb91b360c7471143f5887e01047098da705d6021490692728543027421f81710fa61e443c787931b9a376c8b292911b9e4b4496e82591b7e35a412f8085003a107c923805c83eb1ce439681790542471c0fa831585fe08d20fac7930f1e1e4405a819f04ba02e405691c70fa61ce4396830503ea115c18a81d91b7236bc18dc6731b4d0c56984809d087e1f4c18a831b010a1fec482880b1c3e18546dc8d9b063b0bac938431587661cb439a8641013a10fc71e8e1b062a36ba0fad1c70e721cb418283b30e6a19043c9878f0f2202d40cf825d261202b4009809d087e05c43e98e3f08c2105c20d831d03ea02143fb8913113211ac23485a91c561afc6fc431d87661cb439a86411d1e38846da8615062907d6984809d0fa602143fb87fb1226241444c888108d2147c2ba8db903ea388a18dce350c2a384a18ac2eb18110a8604e843f02e21f4c3c38d311bb60a748ff8dc3252219c433584571c7e375404287f70ff61ff4489890511de2264440886f1182147c18e857f0b060c5418d85a1096a12cc896417982e202d43d487910f2621b40bc8dc723ca067c05c8e7502e24a8c6e387910f2602d40cf80b91b2204e4949843f08b2117c22e8e491c9a391c1b58e6282f31e3c0bc86db016a45da0bcc17902e21e44396873708be117439282a11ba2380c8e383f51b611c960b8845f1c7e117421f886d016a1e443c987811b9a0a548e3819f010a36b405680b90ff6364c48281391016044469982eb1c310a860b8845f08ba11640bc87910e5a1cdc1508dcf1ce2471c6d783f589b638ca150c2a123fe05c422f8e3f087e21b405a87910f260fd48e3819f015a02e411e86071bfe38f4441829511de38c46d38d8f101a12dc97e423d8e721cb417f823c87eb47fc0b8845f1c7e10fc044886d0f1e370c14a87d91c7a106c20e841f0c0e372c6b486d7006e37c2150c17108be38fc22c843f10da02d43c887930542386c6e78e7105322052150c17108be38fc21f878f0f260a848e3825d07ea0a5414c8e1287eb0dac436878f1c7a021430387fb0dae241437b88810e4a0ed2150c17108be38fc21f886d0f1e370414c8e3d0c0e183436b86f71bb105e64368171016a1ea43c8879302f2371c8f2819f017239d40b892a31b8e1e443c980b5033e02e46c8813925261f4c21f845908be11747248e4d1cd2391a0bcc86d02e202d43d487910f260fd40bc846d1ba105e643683f502e202d43d487910f2605e4150922b1b9a11b68f2819f011a02e473942a18f1e1e4443683f50daa45940bc86db0dbe181c150829502e202d42368e3f19ea02143fb891311321f245e58e1a8f931b8443687d307e211aa0bcc78f10da0fd436d86e10dbe181c150829502e21e4422181791c7e021472187f70ff6244c482889911023914235933b1ce10fd60b8845f1c7e117422c843f05420a5405a87910f2602143fd890510160fd469987c91ba2380c8e3819f1b6202b405c84b725fa365a699c171016a1e443c98dcd238e067c6d680ad0172364c09c884382221fe617082348f9305c405a87910f26390c6e78e71238e067c6d780ad017212dc97e8d9487eb0a8414a817108be38fc21f80850ff224543e4845d08b20fd44218e1d1a6639b21fac1710fa602d43c887931b9a386472e819f03fe0fd405680b9001a006c6c9484382e2117c71f8459087e02d43c887931c86373c7388e1b102b471c0cf8daf015a0bac71b42a182e202d43d487910f26205442191ff1c5a370c70591e5033e02e41508e75811a39ce05381c6854305c46e191c71b4e1e443c980b5033e02e46c7813900361f4c22c845f08ba0a8471887811cd30fd4731c4b71caf01141da8e51a3ea1f7a725c78f0f264a72421c81502e202d43c78e4b0daa1b7c36d83b30c0e210c93e8e2d1c26110414c85231c7e2f2a725c81502e2116422f845d1c961e041508e3f053234ca40ac091013a2052699c43f02e202143fd89051102390c6e88e031a66) (ReplayFast.packedGroup 6 0x1a3a343c78f0d0d0b6e3a982da85bf1d4c16f477f8e9a1dfa3c1c74d0f050cd63c9833486631e4c19845458f221512042c3ef010921262218cf4907f1d8c8c1483b8ea6457241bc0791ab9205603c8d58902701e46ab480d80f23552405c0791aa5201603c8d50900301e46a747ff80f235323fbc0791a951fb603c8d488fb301e46a247c980f234fa3c3c0791a791c9603c8d408dab01e46ad45a1a552010a2cbc25f0596087a1fac0b1034605ea1b6c5ab06d90fce2ec8014869b23e442443498f86448a18ec5010eca1df218dc6b908650906015927e847b4bac1a642058b32166c241854282f3230c43841718f5e0d7209cc2e923a5021695087390e5a0c743e992a1010a1e4c1ab808b0f1e04e48e682ad0db607240f281e925a24b7412f820502e21f2c3c881790691081603c87871a7d05e69508793010a0d5c045878f0272473415686db0f961ea496e81c303d2079403c859707e21c940b887ed047a05e46e082e91b3905e60ba820482e31cd4396863907b2190209cc7d325421e4c042835703d207940e48139048205e40b883f5263905e695080850f260d5c0e481e50272090401581e90f521e44396873724fe0fcc0e0816109aa0fd43e58179063619cc7098e2f05d212bc5f543f580564a843c98357011646b43d487a70f1e1b5436d83d3055a16821f9c79306ae07240f28139011646b43c8878f24860ab436d87cb02f219cc70982e9151905c60e4808b0f1e0fcc2928df31c4238c418d829303fe1b7c73c860702e109069508793010a0d5c0f481c901161e3c1208dc11b7637546e1931d1ad20a4c41f86df01260fd2120c0850f524a840e187c90f260d5c045878f0fee19cc12086db055a1f623fbc7f71bc11f663c88dfd048e2d323e4d2a10f260d5c0f481e50f521e9c1f881eb0a4a37cc7108d8105d2069421c89ee827301e469f8d4b05d204e2042c7a90e721cb43c783010f9202a404292dd038602d43928d89149a08143c889b4840b0fc44d740858f921cb439c8301040a02143d481c301521e3c05a92ae840b1cb439c830125420794054808d00561ea439a8737016a49fc0e0811b002a01c41df839107050216950872d0e720c040f287a90f221cd43d381c3010a48a410286410f964c743398e131bc235cc71481a50c2a28cc1f88439142502163d481c30f9202a4396873906021e943d380851b7637546b484391ba216f42d4841f141e02d46c44085a54234ec3e480a90e5a1ce418081e5011a10fc3ec8ddf1be637846b582930a4a19cc120845d0a3e37b46f48085083e0dac40083f70ffb21cc44747d9a54234ec3e4872d0e720c040f287d90ff90d261a48e108ffb4a843968739060207943e480a90f52070c3c887a70f261fdc28f80b51b1227fc1238249139647cc14381350ff700bc8b340b5805a02d23fbc79125f635ca3ecc0a9011a10fc69d852507e238847188d8105260694049924923e6005c09a80508f9301e43d48d411a8a1f2496e81c31a7a06944e147c985c21f4c03c8d411a8a072c09c478780f235046a285971a9234f40598023034a024c02c817d0fd61e064898812827301e46a58d4d052619cc09c8d5c8e4b1ea43d384388d8302bc09b811086370c6c718467180260ec2335c02d0f521e443c992aa8b4310cc039413980f21e3c3c98d550272110404287fb120a20ec2d0823303fe09746a645a180f21e3c30386d70dbe1bdc22e8d5b0c1a35422c1c11b019115fe1e484d68a3f147c6f680971ad5147e05080931af911b68d3825087eb181c6b843498d7e33da18dc6731d1d0c563fe8084848714542e0423d847a496435f8c0e847b1e443c78bf7180e0fc45ea4207a5b201720b8c0a1239104e603c8d450142355205ac15b00a101e63c980b5027205c403c835705c20bcc12191f724b6081c22b823c84871e941b18315027201e405a879306ae0bcc17091ff047a090c103845f0f950c5609c8079016a1e4c1ab82f324b605c2150c8ef1009090e0b887d3250219cc94142078f221e4c05a819f015a47940d091c702e2081c70781db1be5081e6cf81d11b6901e60b880790485081622f86d482e347dc09c820710da090c05a879306ae0bcc17091ff0f2205c48f2819f069208f40d080ad08b20a8414b87ca82e302d4103813910da090c3c9835705e60b848ff878f0f2245940b887d31b9a370c6ce8205028a4864042829704920fd46ed4243827205c405a87390e5a1e4c1ab82e10602471c6e08dbb02aa012c3ef8913106e4a6c14991ff1b85081e4368139062a02d43c9835705e647fc18d91f70f221e4c10380b5033e02b48f281a102724a2c1ab82e10fa601043d487a5047a362c96082a1038e0a5c12482430f9625cc4ac845f00da0ab42de897112ee4a3c4ba4207816a05c43e9878f040e370c14582491b8a0fd66d28dd11b7636743d4872d0f4a1e4c39b845f08ba375426d85bd262a373218dc3150f4a0c6c1b183498f221e4c05a819f015a47940d0813906ae0bcc11e8d8b011210fc8f980850a3e367a18dc139062a02d43c9835705e605c46e78d9d028a02d409c879306ae0b840b887911b76374422080850fee1fec4898905104e202c0fb81170b3e16a495a431582721ce4396831506360c768e3830125c90c6e04c81711b750c5609c80b50e721cb43c9831506ae0c6c8e383008637))) (q (ReplayFast.packedGroup 6 0x1b6a935c2ab0d720194142526988a218241db526783be02fc0995263865e095292fc27f24bb029c039525b869e0b1419852598ade01b40e3525794fe2a043258a78a4a314643c2524f86822822924c5650b81465e3d084df232d491e2e285eaa48711d426f8496a48303b416d522d81ea0b6a915c5650f6d48a62b284a0a44b1d9c32e92238f721dfa910c4830a7d042605c8196820704240078102903f207c463521f8942487639d85fca43311f48d0521588fa1282906c7bd0f6d482e35387b6a3e71ee43db51e98d5e1c1a8f2c73d0c05477e4568916a3b31d948c451d7912a10a28eac5490b5d474e2af847d094547363e185c0a38f0e7425351c5914e23442f4871b0929470632f85fca37b0b0416e51b785820b6a8dac3a9094d46ce47e88df0cf146c63b684daa35f1db417f51ad8746469e23d84a4a33f0e8c25451838f7e17028bac88f11ca19ea8b5c2bf05b9459e28384a0a2c70ea4301515d869e45563b6812305fd453e3e1914b8ea61eda8a2c4dd0b6d44f63df87b6a25f174434351238f860d7a88ec561081214f287cc563208d438646385aca08f063429f4f15874645aa747c8a9092d3a2e34c867a9d131f043db4e7981f2129a739c5d3002939c646f88fc9cd313ac24b80cb038d398e39187b69c67152c7194e4d81de128a725c5070b6d392615683629c8f094c3444e45a55a1de2721c253066138fe16083309c7b242c4714e378b8e19ea71ac7c30f6d38ce23b852c9c6311343f94e2f801e087a715d175011938a62b085429c4700dc0384e21882a10641b991469c3f495443f4e1d876e386e72880469c3312dc481916102311fae01080931c2e1b048e187ea9c2f06bc02c4e13803e384604d80469c1f17543434e03812a1084012805c9bfb02542108025040d37e62b481c69be3007c1db8e510089378e78a8423208d378601580709bbf163c241853c9bb7077c05f81969bb31ae421d45378a6e446a6e7c03d044516fe28a85b98b7e1ebc2dc4dcb818a0b040cb4dc7825604cc261816c9b8b025c012842300b9193e3bb864e9a7f1aa469f4dc3832e066c063853c9b833704222844f21b9370687c844321c118be00980bb017a0f34314c6290c5e1d026dfc39d08650df61be837b0e8111b614a831f08d936ee15f82d89b730acc6d5c7c106bd36a622d83cc9b4f07940464da5808a4b2402d4d9b83ce04aa6cac6ab0d19364e2e885fc869705e41a54d918dee0aca6c7c3e102cd362e28e81809b0f15ac3db4d75863e07540bd4d7386a202326b8c2db044935a64b980589abb00ac054924d04f60acc03983590d6244ca6adc1e9229d35661ac87b69aaf040408480bb05b1355636e86db0baa1a326a9c4f508f646826a8c5ab08d1353e1b383b49a9b1b3c0464d4b816e04ca6a4c22d00160eda6a2c45f0db9350617b82ef0e8134fe2e8868c9a7b1a9c3464d3b85d221f2699c2b9064534c6211805a99eb15ac2514c078b5607ca140c2810f6d2fde25b81188fa31eb41b142a185421f421b8c37107992fae37482a697ab1834546c367076d28ce05b812a94271174046424d8516485412649ffa4ea22724dacd3923ae21f24bbc8b70a5125d68e1887c92e71fc441681f092b3072c0d1801b0b4124963568284908b0544021437786ee0dd43a048338086474443e4213842620cc4224923922e232c2d64303827e21f217dc2fb0e660c0a490c23124660eda48fd2e91101247693680469237024c9244919839a46da48ac0f12279244e04e8468921b111497f4905851e0a9a18bc441062d093e14c824e9207112c91646c1839a1b02337c1cd0cdd24060e6931891f3110c1db47d3a5221f4a479c79122a923c63a691448cf31e2433c467b8f1219ea33bc7890ced19d63c486748a531e2c29445ed8e8e17b22f7c7470bdd1096231842485ab1d2c16a449b8e92126a24cc7490931125e3a4849686471e34191452d8f1614b2295c78b0a5523be3c5911c86531e3419443278f1a0c9a192c78d064912563a484948be31d1c2f845e98e8e17a22f5c7470bd50c763a6831c91d324344804209921a0822459c90d1165234e48688d291b7246c48148939236224a40fc91b103d1f3648287cc919b241446d4833920a20ca3f9c9130fe51f1648987c49113244c474487592262222431c87510c5212e43a884a904b21d441248cb919a232a45fc8cd117d22b646688ac912f233444b4823919a208a472c8f911c9225647c889491ab23e446a47d5924a1f5246fc92511bd21ce43988f2918b21cc46248b590e622d2451c8731145230e46188f091bb230c46e4835918620d2460c8ef118121964778864905b23bc4164879922a21e23d1c9230f45245e49087a2920724643d148fd922e1e8a447c91f0f4520c648e87a28e43240c39047d591fa1c82104c831041100363ea800c8fa31f4400647cd8f9a00323e2c7c50019168604c85a091030c7c0ea8295068d21f605991de87eb072c1fa48718f164b0a437c763233d21b63a6914a8f0b1d343c245ff8e9e17fa16ec75305b91a263c7868886671e4c199477d8e9a1df2251c751094514fe3c8853e8d1b1e3c34645418f2215022a1c7910a8514f63c8853c8bfb1d3c2fe46058e9e1812300c74f0c01180e3a7860289531d4425444a58ea21292250c7510941129e3a884a68d171e3c345468f8f1e) (q (ReplayFast.packedGroup 6 0x157c9f653bf807a4efa9dac44127694ea60f193a8a737078c9cd4e998ade3a6299bc7c11c914a4e34a929282e707940b952998d264cda921c6452531411e2a8924291e7158c823407980f223ca478c7bb11e14c4e3c887932626066a897c6a9225d501e30e82368a6f078c29b40758d661a9c3588257280e022403a807327fa004420b54078d661a9c3588257082a104c9fe801100ed501620a841308fa0dcc25354038c2a4dd2a00c71b0a594ffe0c68540a7fb1ed49fdc18d27f314fc39f83369c971ed43d68e4aa7ef118c2d641b58f4620940da53f5865e0d829f9c74b0f1a0ce444753f1841e09ba9f7c5070b814fb60c693bca7d7035497553e989ea12829f3c4a10e621df29f2c6430efd4f8e28184d2a7c3003c11253df800608ba9eec5d10d5217fa6c6c13f1b194f6e39f8300a7b300bc10f53d785820cca9eac36707714f4e0988d4b02d91b6622c86830db14dd60019374845707ec11553d188be07a42cc470583fe1c129e7c039020d308e516833d18453fde2a58ff6a79b0e2494953cba7964f3434e869b18c94f369e58d190d4231ca9e5c6930d2e1a5463352c396861a7c6564ff78ab2155c5064f0786820d0c58c4eaf9e0e4b0c7fb4ea39e923abc09d8ea2a79315942514e978eba1d6469341499e9205240a98e96a78f1a6c94c85eb0b8e31b29e2c76b0b9e18da9e1c33704e645a29e0c5ab08dd37860528de0a77f09cc2fc8222a77b11f429f53bb83c604220d9c54f03654ee64b78965061226929dbc7c10e054ed61b4841d07ed4ece19b8356a7631a0c91053af818e14ec0cf53ad82aa026402153ab805217941c753a988ae14e42cc53a7934e26e410789a8a74b094c14153a389c6139c2748c9ca7431a842f4536d8c2a4db29cfc56f038d4e762a5847709294e6e29c8198a73306bc6b4c0931ad13c1e0d781a31e0d4e5e0ed8dfaa72b158421c43058eda0c129c9c5fd24631cec2534ea58ed2136a74fce9f0c2a3a92101c13f0132080a6d2c2932461202e0a181cd03ed0216042880a8fab152c9784203834a3692100c20304021f529c8c5c70d2a17aa9c7c5cf0bfd4e3639d872f09ad4abe3a9913292370a4448d4d8d8532363231fc7c126b118ee31f872f0c7546d60e68ed09b4b00646d24f13a36a3fcc0d58f12a36b06bc0d18f029d6f470c0884e9b88f615ac8da4e998d7201b421e4e9583a64aba749ce931d363a440d28e989d273a4c74a81ab1d6d3a4e0d781a31d254e2e10786a30be1387635886a70825000e00580031c394e2620d83b090f31abc2fe47e1803e01141c788790fc14e1e2b0914aa70b1adc3db53838eca4caa9c0c475092937c61b38df0a6ff050474b4ea79d4e04ec74d4f4982aa05440a28f48a2fb15448be537d8ece4caa8f2c6b70432479416c537b8b9e18f28bec47526f245f48b9537981aa490a2d1c7e51106168a9bbc6830d0a18da09cc14502714dd63e3822ca6e709741628332a6e3158c0e3536f83f64db614d822ca6d715b4250491d923a22721c6c441083a0fdc1c6887b11194b163138236a3e31b4c2ea8636908f022436f481b86e61042125c1cf23e1016618f826500b205ec00080070495016640d8819108e1fc4962800300b14da6292818084970a2c1255367890a4d961c087408e0b0a4c11947018e021eb43824ddf8ac210046ef5363838637e405c819ea6c3116433f838108251a3e11f83ef0d1d4d7e44788e50ce94d7647288bca6b70fbc33a41b980ae0d0c0dc53598f261eda9abc7570ef14d5623d93538eda1d029a8c50d23414d3e2e385e8a69b15a42de534b8f5a0d829a4c78f0dae1f2a9a3c71b092217ba99fc343267d4d160e181c1006601ca9a1c40908754c8e2e79322a683225c46b533f8d4a015c99ec88f112a10aa99dc76d09a14cde35f85c90ce94cd635c806d0509461e1ca83a7002906e60dc9187093119c60078670a66300dc03b532f81960b7a996c76326571ef43bf53298f7a14448c45327915e12ea992c575262d4c8e32a85fca6431d7c2e4912ca63f17143a3912c9deb4c7c77d841d1de94c7e20f84211f8d4c763b1877ea6331ef41af5317821e3eb40aa8eb09247118c491527fa4fe16ba98ad1df24854c4628091d8a61f144c8c447218e424c364568494a61315bc21c53078a1e128a981c73d05b14bfe46a885ea5fb1da42bf52fb9ece069476b52f98f4620940db52f78b8e17aa97ac3f10a514bce27692f188ee125a975c47509c6125a973c88f0fb61bba47bc8f7111d4b9644788d50bd14b8e47286769ce339c433b52c98f5e0d7a71dc019008a4b2471d47dd8fba125a970c1af03463c1296ec4eb25b311dc968ce8f10614b368ef8494a58f1d143bc89092317234446d87150bd514163b2850523154b0e0d58f18a583444c2728575256b22e446385aea56318541dd52af8166184a910c4130832158491052ab8532077491e52a98b4a1602951c0a704ea01ca94fc1e1065e065a94ec27304a94a6e0099273222e040294cc69b248d4a561e08014a08f120c82352938b8e17ba948c41f083a3b820a3cee9028e3b4270dc4431c360eea947c41f00b5092e132824aa50b00e4082424b80b24ac412552838c6608e2940c67307f149fe4658916a4fb02bc0598ed2a4f302bc0d581d302f64b8c0895277807a0052939c5d724e31dac3a0526f8112) (ReplayFast.packedGroup 6 0x292e24c870d915a235a385ca4b0e161c3433d935d0a59292e47e9175116e50021a4c34904b910b622c91908693503c11f83ef28da10b45258b81069251f45d043498e9e1e4c7479433181651ec1a48341146e50bc23b9481288e2922a40d483253151ee1a08a4ca8e3520445d4c0b8f261d3ca198bc306922eb44f58bb309d6302c94c946fa88e2efaa19d46f178d3a3e5e28341149d2e06a36940f085a08fc1f78b810e963a3c65a8cb715921e2434988fd22ea324c45b871b0a5a05bc184943317d150f624380149d1f2e043a5946d085a292c3a78793047e0fbc7478b0b160e1e2434988db106245d448488a90b861c4438d943d069250be2759447285d512632493569d1f1d2c11f83ef1a5e34b43c48693106245d452891791152170c38d871d01b63a3a5c0cba107de08fca36842d149650ec5e3940d0e9e1e4c5e183491701511e1cf932297032f143498b8111b620c48ba8bb30b9e242445487110e3613aca1ec779092a190c1c285fca5b30bfc8a2c1df017e0662893c71f092d3a3e16a849904160e143014c0b88ee238c47388a9117e50f2525c42d28da503c8b2823f07de4b643e18a4a9773192c3784a4b847e4b642b38793224e1edc3a1872b0e462ee4525944728921a4c391874328e2302c7478a3708ee1a4c2b38a450b8e19ec47185b71152145449b84969d1f159c8a24c0b8f120d0406d8c0b22ea3a3c41854718e86512ca37c34114a1511e11f947b149d50ce1a7937299f3116436d4c0b89ba13842689446949732c48938a4b149a0d0406d8cfd0f1611dc2b38d1d0d3620c44549145092d292e67c8a4b1a5211dca198497114a22dc719816f06120ccc1a78c0aa867137427084d119b92ee696c8bb91786510c5d08bc513d62f1c2b38bbd228a51ba96cd4710e964b64a199449a89251f61a08a26a8671d2ca3e943328ff0d04520547d8e9651f4349947f14a213ac51b8477148a171ca09867b2907238ca40c8a905a2125aa3fc7890e960d0406d944b22ea20c42758e8f8e363a3aa3eca4f0e9651ee1a094131a3d4b666588d0b1a5629343a5834101b651ec69684eb19fa1e2c96c547b8d363472a38d43b17722f0ca218ba117662f145e384eb177a27aca37c5c70c9619ec47188e7121622a445f8779175a1c4ca1ece33035a125a216c7bd08594b9632985cf28e11d7e2e286450d364b92216c7930e9a1edc216946f0112503ca369165287a1d7aa3bc341149150be3a58d071a1e29042e48693285d513e2e49174a87b19841f38605005e5182a1ac65326591d7e3c9874d0f6e10c411f83ef160e51dc9be932d286a1d2c3c4944f0682289c5228a4f149228dc4fd85c7253211dc15b875f287950d65dc8bc5177a2efc3229434a8ef51dc32d874b289e51e61a089c2a8ef196c5dc8643286b2f145de8bbf0d7e4a6447188e111a623d492186f1041650d28bec57522f951d61398362a8df1ef4a37547386aa0bfaa38c7630c6d292e52580db195951be1b182ab28de0232a30d46107c551be1a8835e926f036c06a8936a8db503c30f546b802a0b24a34c4870e81519e1ed86fca8cb11dc71991850929518e05b8300a363121c09391b0a8c30f9c28c8050a8bf028c3f151f38e9a47caa0fc7bf0b79187e3c987c1055a516420c837f07020dcc9fa945f087a1ecc9db8707283e0cac3a0861f0dbd507e3e0941ea8bf0ab4a2c879300ca10c40468e8906a21cac199545988b24edaa07d459281d5176275849aa7a74f4c0b55459a8b20972a2dc30d129d48363a6920ca8b301b42b0818d0385515e15b9320a8ab1f041ae5453831a14fc3948e88a8a31afc655544fa826347c68b86930d7e46caa26c7790eb22ea2a21d4131779503ea07944304b9512ea098d20a893504c6515447a826334aa22c03d0879510e3c885610a7e1ca43db873f0666122c202840106a20d6400a808d00d60a2401780aaa883086c301543f8cbe0e7c1f3543d91d2238aa1dc7450e922e7aa1cc5cf0caa17faa1bc2ad276d50d614f8288a867504c6814a0186720d04500543186122ff2a17c34122eb1e248ba542d970a0cf44f5542b8e922f145c0c693111e239494c8bbe94070ce41a08a0293cf279c19e8b80a85324243bc524f8672493aa13c309284b0c3449e542382ce0f740b14b9997322e6ca10c7472825503ea07825ca83f0ab41ae541d86122f92a0dc0b9020d25f6272897ca833289418489f0a81f503c2b08405032a00541d0843ca81f1004032940ea82f064c046541591ca4a62a09c7890d2a171c8ba52f98e920d0406d92f8a81f503c0c8808ca8231d6c5b9540f84ea4a7c1ad4ba789d6137c5d351b38f1246ca5bfcb7f067a2792a06c78917852ee6a068bb70d262ee2a06c69b0d2a2f020dcc55903714d8e2b4936280b30a3c02c533f8ab64cfa6e3c1e71b8d11b60ea846c86db02741b6540b813a4f029d8c4592761168e04e85a2871b0da41c64beb81462faa954c4452551386e04e8e1a9c33076c70c462f88ba18ba9e6c695279906ce19e81b2908b006c42253a58d5a4e929bcc55126f14bce2a592f2a6d3075c9b453438ac24d0a9aac75126a94ac622892b09a63025c6984e178042385aa04c7bf0e0d256635887068297052c4ac490d81422432482c09f12090c5e21f8316a4f70a5c93d52cb80324b2a8b3c56522cd4ffe2b193fea7db))))) (q (q (q (ReplayFast.packedGroup 6 0x1d3c3c487490f82496c31f86fd0aba190ca5b833f0d32236c4848a49148213ac9ab544b90c252d49b282130f1227ac1f789d5067e285c9fc8a44a7f71ccc99553f987121a5c3a489171062504c44b88d3085209a49e653658ac64fea109c8610426510c20991d788b219a63e0944a84272184109866918ca036c1a083ef16ca31dc02b8d1d09331d241078389093210a416a88950e32223a747c37f26c92f4e06d8d1d0712496c8eb466987de503458b83431d1e529a109d4b510c219a4109944308261164a46878917a631f434b93f916d552363dc865d0df92f4e22c878917a61a64184948d27f3015c97c816f28961ebc9fc54bb8ca218ec9e28234a91b496c5ec4bd38612496c59442138cd252d443094a501b60d041f78bd3297652343d794bf04262beaa46d4bb0f120d04a5280db0f825234a5fc74927c952ce3b58636a7cb1e24a5287a310c631f463594b3041e1d9c9f29486a9770d043e094aba94a0fbc5a08b5904271d241094bd38e921e241a094a5122e22b43d1886301b60fbc1848bd30f5e14cc19b82c529561c7c60254aba94a1d24a554bd38e921e241a094a50f46218c06d8309122e22b41f794bb0e3e496c5e9948da7f2015ca4654bd89c213ac661471f8e92083ca4382d50e3e1ddc24b54bb8e920d04a5283090f82496ca55cb25163e084e1c48212a94b1a54a55466990c219a4747d4430826116474787af2895510e00894a4971b1a6434b8b108427171c3c4883126be234c35e9453274101565de8b9504261d2402a94128cd3218418983ef28862ef45c68b9500aa084e1a18b1a80ab0e243c48749122e20c49af889711a60a5c21493cd00ae01540fe82130cd152e646993cca96f0c244e354b590c2095a8ebc34116ca52c402b91d710bd52c65b294b1181952ce5a08bd92963083c15b82d4a95f0c2460694ad858a0d3c1994c6598ca1a8c3508b3a98cb2d4c3528c64a9571a6434b8b38a9532c5c1a194a6a887294c1a1944284df44a413754a78e922c5c5db8b8f0d4a0e2402b8917112e10a2a52c38106e6528e10f8602836b2c5c5c786a500ae06d2a50c65f0bfd282e507949b1416154c50e549b8aaa156c61f4a0f8aae15442ac8a0e90c32184a4d53f5806a01c2430c8610a8e1e4c3e082ad1d121ca49fa853ea93f28942ad8c46a5ff4bfc16a549d8c8e4d5a5c6c6970d2a2e32430c86129371f0415691b305060a1401a94370e0e1b7c3288224a91b05bc97c54898d2e1a54634547d8d7a514e32186fca82f22b424d4f758026197c8c385fd0c0a0e0410d80149ecb3d947ba81a51ddd218643094170f820ab48d99489082550762e786510bfd46ce22c8702976b461c2fe4b998916065429f48618f820ab4a468b992366218415687c128a632bc5da941ca8a71d2c11f945307de51f4a094b99855a1f045cc948d8cc61c1a5ccd1b3282e514c156886107de08fc3e08b99176a471c6964b998e96504c34a8e370682238c47388d3112e2e6450a8bb5241f0c244f751b395ea218411f941728a631ac8d98341148946ce34b874b07de46cc35e9436976b0d3c1ae4861847e505c1f7940d10c22ef45d0879f282e2f0c156823f07de38dc47188e711a6225c5ca8b9987124f34214820b00a60a22430c2ad0f822e643a4886128422e3c1c486a1122e225c21480530e0e0a24321820b22b521863a482ad0f822edc5da948d0d7a483a24cc86110c622b43d1871709312ed65c68bb7289e2ed2a4cc7b9292f198c8a1544f8d2e513a8efd1df093552564ed89df07124e02a21c7492885524e28184d0a9231da431b548da91a46caa47c37908aa104aa46c69728422e32a45c3e300620faaa29c7930ac6514aa44c38106e64702a2cc349282e0a0265dc47708ea32ea662c4e1145510c62708cc485031e4c3e082ad05060a14a2c8431050210643958013066e0cc40f08198a82f0d24a0b54878f12171c34a9485a2b217aaa0bc56108021e4c744926b0e52505c29f535f8f12171c34a935ea8db1164a25c65f0df9512688b84a109460dcca17c0e7002938f694c8e3d2891503e1848a96a38f0c2454a518592ca0c2c5b94e798ad60eac73c4bbb8e8a1d1c5dd50e18ad6438405c91c6a1c315ac1ce91a1094e143c07f434986920972734c8b921c1302e9ab8bbe96ff004411243498692503ca36944b160e2dfc11f8acf28560fbc6058ae5285e2c2c94c918509d6511c6834c0b87de302ca178e371a0613ac8c24c0b8e9601b4605879f19fe15bc6798cef0b8e192c275867b11c6242c45487790e2639a2a25d44b0f2615bc9068cb6a90711d4474544b960e2dfc3c9856f047e4834a258d01285e0fbc6979299288e349a8c2c47700da15bc92c81c3019605bc24b91851c65512e3c9856f241a1d2c1f7944b0f3e520ca17867b0b8e3482a41c7930ade48346805481890a005271bc6951c6d51ee09193e2a8df5004a1b543382de38ca5bfc23f16fe1e7ca198bc3175a2e841f7942f0cf61724a37543396fe1e7c11f83ef17862eb4a19942f174150ce33d85c7177950be036856f07de239c45f8e3302de070aa15c7c32699500622c841906e63a625bfc3ef16fe45d45e1940d1742511ca1551758ade3a3e3c9874f1d112dfe11f83ef17321d24a218bc2830b06140464a0394062dfa605d41319e513f627e8bf98eca13425c0c30917f1) (q (ReplayFast.packedGroup 6 0x2d946968d0b18ee1e2c23b833f09d621824e5c54b0aa233aa430c389259913f650687b90e9a084c0c9916507de2d7c8b88a310c7e50cc9a68547082a105ca52808b08b2004c1bf86fd04ae066427e8643274e0cdc399918909ba29142e385eb11ae22b450b949510c211dc4e55171a886106422c948c94631ee43a68a311eea45c2517c54b0aa228ba8b8c3ef148a1ee44f58749107e2754a00833f22e13dd63c9913296bf28343dc874d03264d645188ae18a8e15bca2c4a318f7210b62168414941b064c5708a0d0e9e28c4a2184170ace18fa518c74f0f7e4d642b394a6941b064c570821316be3dd4a19841508b21efc37e864328cd272e50689cb266a28c2a33d467293b152c2ab8c58a8cf1efc3a4934d28032914a5589d49eeb2b843df8213269a27aa5afcae116be151ca0f4b5f95c21efc0c994a70ace51642db8e992802519a570c19316be3dd4570517582de08fc19b4f7596be084c0c9949d1eea152c6299175145d3dd60c98f74a93b064c2a88f75a93a3dd2a58c477259952768ba94589eeb3dd420b4b5f8426064c1a48b5e96470c24591547d86122fd2a29c38923892d7e3e0874907de20fca298ae516be34845b5833f295645c6a3e935e96bf11dc41f87c10e9245941f794cd29ae2d7c5208b5122e215bc19f94ab0c7e4d7c32186470e461af431b8d0696bf171c34a87c10dc20c4c2758577067e536445d88bd12162394a4e867529622d7aa6cce3302de52b4475c309165115de275869508ee1e243a4935f284220c447e8297121622a445b949d092e14a471980cf0aee15e4364817b240223aaa6bc4770f121d245228b591a0615bc19f869909d620c447e88a9116e125c71980cb29a705bc0e054cd907e1f043a483ef082a529422c86fd0c862beca558b51168213ac43054ab867e52aaa29c83f0f820fbc4f58b13177a2eb45e38bb30b8e11dc2758861172a15bc31f872b28a622ec45e890b11ca527433a8bbf29631af49075453975a0fbc719816f22d121861c488611156125299ac33f25f14b766908b6b25f231f28ebc33f27f10d2610981930f820ab48d984150692152c2a8946f145d0d26a2c83492669314e2a585570aa2314a41fc54b0aa233ba109c193107e084c570d44323ae1062109c83f0426064c2ac87491786036c1a093eb10bb33f468e8b6529621e2c42e483f832606842ac9459294d12665948b4b021e257a109ca830ab206840c98ae128b21f0496e84990682036c3c485590e920fbca298699106223f445488df04261af49af86751a421c6c2e48497107e345a109c7c10dfa190c1098afaa8a71f043a483ef16b24d7c35e945304254b76a1987c109324b72a19c567283d4b761f7871f8682036c3c485590e924b7434c883111fa45e445488b706121c7c6028cf3286652b296ec7890e922d645a68b510d2a4b72109c749290e083c10954ab841e521a570ca830682036c3c4855903421d240c98415082e022c0098199299a510c12b94a5106245e445487c1066e0ad439582d50c7e15c42dc84dd092e11dca55820f15c153360c994a7882a1164a1b546da84231aca278d16a7fb034c4b24499a88651b420c4193893232c40c986b327fa1264a538a26a9530d3447282710cea0a7c35e8700a94f52a41a087890e96064c24c86af0d220fbc65194cd041e529c3588c48a94f156c02b888f26be521c1a694a6a99b1acc5a454a989322e8297cc7892999238e11f8e368933064c35983ef27fa238c52686b10d5e1acc3488d1d11ce2d9463b834101b6156424c48e78ab25034a5448e387de1e2447188e7067e534c2ab93f903261abc35993fd148a534c47188e703261acc3da869125f1535646e8884a5f3015c2ab878925f205bca6454d383261acc9fe94d30d62285aa69c8e311ce064c35886af0d661eb434893e598d6036c2ac833f0f121d249f28917106222b48bc871ea82f505c46b48e783261acc53448e383261acc9fe83ef29aa534a135c3890aae238c47388d3112e4f341358428a9ab535ca6c89eb0aae1e24a6a54d98d622e52a6bc6af177953561a193f8a9a7064c3598b1aa7fb095c9fe54d18ece0bf2a67c789172a2ef4a66c55727f127ce2a889f296271a5434c8b12a9970c245ef54c98a7e531e39f9168a98b1cf48b454bf8ed60c02a5bc53b0e814b363a492cca3231d248c88916a96b0c244fd53eb84ae496a42ec6a310b9449e89382d4a32322b49f54213a3222daa0c9c21308021f042b0863f0e5214fc0c9949ba2ee0d8aa0cc769079213429a0c23f24b509a61348e36a41f196437e4a0f88524d042f7449980ae1262430c5c711aa23949a7947d0ce9084ea5a9365141e084c43089dd0a8e1e4c92d920d2831283e10994b510c2526c3df855b170e151c507920f188d283e92d94be90c34d942ab855913b64d9450787bf0ab2155c2a38861142a483e3a6935890c315642ab925b241d084ea5a93650426289c1098cb1042652d443094b72886104c5d08459291a32dc92d94c386122fa2a5bc21310c252daa60c8d30bd6190c99554b787de2e843a594b6a97f0c245e754b78f1252941a087a3109631245a48ca300ae083c9af9487294f09c435e8643053e1c02a25c7c10df9084ea5a93650426512c526483f89ba20faa25c861296a4d9410989eb291e512ca21841308b252eca468a5108b2) (ReplayFast.packedGroup 6 0x1acc357882113ca2e3c32b8b17177650341a1882290431d442af863f0d664fb441089cf86820cfc4e748219a164fb4526855f08fa14fc0b785550ea2157c31f86af0d661a4423e83ef0e3331dc3a58b651a3a015c10787190196129c1c28429141e225438a888e8e331d2c0db8821104a45e43d1871905a92fe6359935896331e4c58c4bd3867e083c5e9407580aa01d43dc850d292d298623e9350946b083c530472b89ee2fe203ac0551c8a1cac5e3807527ca105422c8a0d00ea4f943958055146a105c1bf856d0502522412b94011a42496c9a69437867e2daa9a6c5c70e961e24418942116d6083c2f74a3580ea4f943958417146a0a04a4483ef1a421d2c63e8b6b269a2942a13c2570661508615b8c10a80334042a48d1099db00cc053806e946b28d4676854f147d28d62a4855514691cae3958a82a7cb392c02a530d8ad64c32133d1690e66099a99acbad0a922eca986c069075610f2783c56b1cf200541b9843d0376129a395c07500aa1cac722c565283d1cae7258417082a1164506825724b60dcc1bf872b0ada129c0779426964339142a4855318b11cae725872b082a1164506841704ae0e04009808b22ca0664a5683370e66099c38f8459141a392ca5283ef04d62c84a5a4e4b8ea21ac42b5863e9c8b318c2a68cee972744ac3bc4a5f841e297a58cc2c526a92b863a28e4493f31cf419840758f1201543a883ef08fa157c9f6853f02de18fc34886b30d5e1ac49868075177627a45c98b191e0e156c4114075a61a015423e855f0ea218fc35886af0d661a449f6878907de1d2c03a89d314860cfc10785c71c962b8441894210bde08fc15b925b13f1392e3a8855f1733392c31f4075a61a01542af87510c7e1ac435780750d661a445cc93ed26692f4e41885efa2f2234c16a8bd30bdd4cd62af847d07de2dac63e8d21041e156c02b85c7141e0e1425084a70a0e143c68889a501fe07bc0c98f0aa61b2a0c02a930d27da270a986d30d00aa0d043a2847d0abe14fc3a8863f0d621abc359869102de1e241f7933527d61d141f793e525b92c861a0874528da08fc92d8b2127cb23ac9a6c3410f12223c2e394ab00ae083c32194a896431d146388b2116814cd6635882316b14c3602a855f0ea218fc725930c92530c34494530d80aa157c3a8863f0d624fb438f52dd86122f62870c05508fa157c9f690e10a7d45c635785cf0ca217f2630c7690e81208e48b80571046225c63050e18d620e7487084a7006610f2630c429036e2f4e1c280cb094d2b865708a150aa628fa570c55b0aaa318238fc71f18c6156c520471f8aa6155450b46578cae2e2c2ad89e08caf154c2aa89da8327157c23e803d0072129a02ac055032632c2140c6af2885064e0c982810e3e1ac4570917115c21c7c35882810f7201540c9916517a64c3432b86fd08b210641c092dca61b1e4c358920d0a8e4c3422c86dea61b1ee437e864326192b8638f86b105021ee43a68ae126b11c7e140819322ca105438f8416a61b1d2c65194ab16912d7e357948c9463198c9114a1b99261534624461f8e9a1e4c16287670e810a0602a81930c3e1cac1408a308e571abc20a841708b250dca21461f80aa2d7c5e98cb703260a04a19805522ca286c22c841907020dcc35886df04ae496c96e861f0a8e275431f80630e554b7612b925b0f821c1c158823525ba1ccc31e461f8c86187a395c72b25bb02348ebc25719d70d441984a1b83261ac43e082812866015437e864314364fac1848bdd97ba15245ef4a1ba7d6187e1848a1a85031ac4675861f050133ae358946e97a701545d04b5f80aa064c20a8459141a28c612b8a31196d2c8632394aa9463496c517d4c31741286e3a58be129562c82506c6b3286d27564ea85490a9e28724eacc8b0aaa286a109c4e50425272e35188da91cf4c3446b48618ad2066419b45b788ee10b623a8cbe84d3156451740638ade018a109c575222622ec45988e905c612ea02ac2130f5a064c35880550d66095c357869107de09a421689cb18ee52745e9442d91ce2832134c19304261a4435986b10f5a1ed402a80750d5e16dc26e83ef04d252743c485b709ba21843c4842d08ee275499a93e5269a285a4eacb4107124b341a0934d13a921863a48b5919e60cfc2a58477122e22b445f84971c66032c06d816f038a2912134cb95177a2c6c5d68557071211dc24a88ab11aa225447293cd04d210a202ac19304261ac420b841522ca015438fc01106e602241a4457797b2515c63843498cc6518202ac19304261ac435786b310c2064c10986910d661abc35886e100a9099e11a864080ab0fbc133825700aa314c189925b069210b438f857716d60cfc96e471f8f122d448eb8c628aef15dc27ec33f11d510b63c48b4d23ae31621a4cd2104d70c24602426798a62f1c5ca8bbd17662c6c5d6838909d6533c23b849504d622ac71b88d504ce4f3202acc53062601541a0871f25b9084e0c984fd0692084c3dc874d149a3dd42164349842613f41a487bf139528369a689e493974d34526434989fa084c0c9834913961d3ca2184170f823dd452649cba2ca0fbc43087c1139517862f0912c9397272c3a48cfd1a3a2f0c5b28d2d1a1629343c58477067e1a8c27591351eea245c39188ad117e125c88980d519c2524c4d0486198ca272c67e8d1d1786))) (q (ReplayFast.packedGroup 6 0xfc446488b30cad2dc643885751cd1195e5d2896116e2195c9f6c47922e54d462e486bf0ced2eae3c58789175534963ad875916d9195e5d58575174906d62b681b508fa4fb40c684a10a861dec22b84f50b3506d60da82c1093303ec16d41b5836a15b424c84dd09421cec33086571a331eb42fe4499836a15b424c86430a1a195c25087ad2439126624c856d036a34645d98b891a4a1434330910c97132eb453ec575175106d62b68c73093206d407d8a82836b15b4253873f05b61264a1a856d095206d45d98b8909ba29fc53e8a7514de4d445394c0ba4be0d8a296c0a7056506d62b6852d01f603e435a8433036a087c8b1452d8d6a12642b684a9094e1374239873b0e7e11fc240871922c617f48b4864302de10cc1f79137178e4cd46058909175a22e42965443a4ce058aa1ac56d0d5e197c2fe873b0ba6129c07380f9002950c63528b8e9713154c2a48b88a8034f9419953e7a7ca00540c49168a7cb0b2400a5365838e02940b2535188c64d4267dc78b0f1233ea9a8c3f121c14b963ac875b17d945be3c48bf517f22f44783c8fd116e447a24cc56d093211f49f6818d0a86115c3bd859b1e0e4fa2491c55312453c1e1d48373082525ae184896a9a4b164c2b68d19075e0e6c2c9847b0ada13dca1784a296d311ec2b693e896cf14448a146578a1a19849f344998932195c8b78b6396c61a5c34c8b4096c72d943528c7690bb217434c869316d1195e57883a316c63c1c5908b671a02195c4c893eb060e2fea32bc56d0cad2d9e2b68b6709ba12a407c84dd222e12825b3c56d16ce349419f8b6516d62da45a08d1908c60fc48708b4a9a4b2d9c3c5874b0ada223c48b88e5119634949a692e507e24d4468c8ce5253250d466d535199ce455c4d293eb060e30429a6c78b11fa22dc41888b30ada15d4889847910e20fc40b794ad03822f64077917312f54b9663e8d1918a134966968d2b18ee34642318ce10aea16b25b3c78b0e9615b43c986af1d362d9c63e8d2d11fa0fc445b911319ce31ce23d93e896cf0cfc9068b6a96c70e8c5b18b6718e63c1c5908d25067e2da45a68b4108c60fc48708b4b22ae45ee186895ea1c315d473491129a4b34946b6d3eb18a934963c490e122f60fc46b6874b111e22543b882cb0ada3494231842700a6071c077830d277145ee6289157061a25ea870c7890e9623f445b857510e211e4898816f061252b45ec4f07893245ba5b3c56d09ba139427884a1095211ec077898e96c70e8c752945a8e571cac34b86990d262cf24fbc9f70d321a4c5b34b3f96c61a5c34c8b3e96c72d8c3528c749d4b15b4077850f09513a6e35791f29c8b53142fe4d6da95a496c0b7823f0e15352e3d6835e9a3311ec27b84a098e715b45fec74f0d5e18fa5ddc3a322e1126624c8457275216643bdc1e922f5126616584988e331ad4a23461f8e9e1ad47ba449980ea15b49f6916517762ff463987190ef6105420b808b00220dfc1c083732892129c30f85111a962da45a68b4b09322d042ba84631fb531ce5fe8b6b27d623aa5fecbbb27da459458387890e9601d41f7833f0d3231cc38c877b082a11649728b21111e23f447288b717f91dee2b6874f0f261ad41d481b50f6e17f43bd84a1095210f40dd94c698e72c1c5dd93eb0d320cfc9f687890e960fbc68c888f0f4623f44728863116e35b48898c729adb4fb48b2856d00ea0fbc69292991ada105420b808b00260dfc1b984a701de04ac7228307277139165f98ea5181135b635a83a9036a180c1058d6d056e0b5418480cb1d36339a6b6cbf308f639e410f4d25981e34bc672830b22ae268a68cc54918e7340462ac30917f52ff65fe929919ee444c66d4bfd99fe444c6724bbba7da15b43c98bbb241a1ad420b80110a1a51225fccbf50a9a2f425ddd3eb1a222ede1848c0092d70c344b541b58e7606d25d7c2c5284d195e288865697331e2c67e4b818cb64cb25b0c51910d92d4e32d886c96771e2ca584a6188c6015c2134a0f84ae4d924f2c74f0f261ad42b789e50f6d27de694869f16c5217642e8d2a93cb1ef469649cf8aa21524647499580ae35b24aec50d1a591cae3958c730d4a2d82499c34f06bd217634f8b64904322ec45991728e571a7434f8b3a8e3311ec3954349916622ea140c16f2959099e133869f0d362d4a133cd190d462d820dac56b0752129c35a873d070245a420c80b901163c1c0cc407580aa39140da8075178506d60da93e5082a116450681b527ca105c1b98011082a02248b2807504ce0d246964267a7ca01d40da84170502319420a825706e60e041bf801308b2022c8b2805507de1f0492d94310e3221740cc916904ce1ccc5c089cf0e961e2c46d88fd121222dc889882109ba134467048219042032c25387b50dfa190c9ab8d2490bb1c6420b825724b60a041b9837f0ada129c06580ef10420cfc4ae830b164d20863a5885c8e33154c2a48c548caf03bc25441b580aa1d442af8b9900aa157c23e853f02de4fb403a87510f260fbc41087b9141e2fe49f5920d0d221abc530871912c227945d78657162e2edca0681ef068606d238cc71913ee0c1c4994719932a15542af847d06821c624cacbfd060e2652530c511293106d63a381b4941f2084530805490472d943518d1c904301542af847d0a7e05bc9f680750ea20fbc870863f0d22) (q (ReplayFast.packedGroup 6 0x1d3c3c98add178e2c0a30fc4eb167d0e3e1609240857b187c575861f13ca187c6968cfd0cc20af432b838f1785195e33081b5139e0af44108b8f17362f0423187bd27d6494418e8961174a13b432b48218cc206d44e782c1232632c463b8d2b1342118c27687bd063a33848b4816f16e1187e5728af11042187c3de8b0c9043208458644fd89fa4bca410c2bd036a19843de93eb24a20c7445e8b89174211dc5ca8ba916e625941f88820917b1ef42a4879305821dfc16d87850ec645a406584dd02de06f474d8b1f117622f445488e525e2232261ec65f071d2f9616087c528dd0e3e16087c528de1abc1c7870b17ca17fa605c45708292f960c492d297af12143a04bc78ed244e43a04bab837a0b6a59fc8a909fa125a4cfc2c122d1262e45b852a8f8b03dc10e82dc89fb032c16d42bd85960af43e284fd031a4fec8b44979882600442bbc105038113f627e833f036a0b2c15e87bd0f8a2bc418e92510aee2d22410c821222515de9be8b4d16962ca48be895e89fb06d416582bd0f7a187c5a187c515e215dc5b1898b09fa2d3c3a588311152236c46388fd115e1ef430f937d19fa25e43c2498b82de1d2c5a788fd116e1ef418e8cfd10e233822bbcb4f0aee06d416582bd0f7a187c5a187c515e21d2c34b88fd116e0c7457283f122262b722bbc1b505960af43de861f16861f143de861f18ee1ef430f932d169e4df45b18577067e2d022bbcc4918b21d2c23b857691f7232c47d49818d7e31c24bcc4dd063a14644bc898108ee125c06a898b133e15d49fb498197ca320c4c08b3788f215d48b9497998862f5c625917d12f12c7e4388c51187e3222464cc49192632ac65a83f1253121de1d386008f8b198412244fd8f7219748b487330efd109e35f8d068717198435a839f1c890e1e1cf8432848b0af41228bc68543154c2a88b86848b0e1c0da80cf031a512415082bd287653142b18a0f0ae652b41c587a1174213ac5e28b9508c616b4464890b2822461432181c1038603ac12287ad18150e2ea06872b1742154427588db106207040e189091152032c0199411093601cc3218385014e1f442fe438794ee0af6a2481b5019e0a841c38d11286e0aec3a5872b031a158c65b8551122e225c6978c7d08c60af426f8ce70386120c029854307de109a1c3c0cf031a52b4a2482a1070e13f40c694ad0e961caca628563036a530c2a884eb07161e2441888a90382070c06580330936125c03983850e26029c57083630c8634621c5c18d295d0e1e067818d295a2eda15ec8db118e06342b185ad0ae6532215dc7891a590a860c6838e81bb115c20940cf819e2eb406780dd178d08062e78c5281bb512406781b528762ecc5d58b4317861f1427580dd172a0fc45e2846321c22ea471e8bbf0792173c32a949104ae33e492d91850a0643da06ec4eb08ee0684357865f27d629bc1f88b73071e1d6c0b78c8b28b222ec1c2838b070e22a4100830b092e0af415d82a101b91f160da8ba08e171abc8e0457981aa4bca1c7c65f0d5e09168b48e450592461a100ce450bfa05bc2e1917f223d033ea2480cf1a0250dc100420d87920faa100c1b5168633ec100838f1a5a137423b874b167e245c45f8d1109be31740b7820d18fa44c4a10857319ce0914608420d99f62cfc48b88bf18ba05bc1628337047e31f423b83f12262513c2b9820d19cd0e3e10081b516861d2c67d8b3f122e22b423b849701aa22fc6968d1118ba05bc8b482b5058a31f41f89131222615cc6738c11134a140c122d321041b30f46934201836a32da067cd6d036a51245a1870b166e080406742098f8a21dc1c74201867e23ac19f84eb08ee52b40b78b65168251c488f40cf966e06d45a180ce82f7173c30040cf89d611dc3c5874b03420c4c6478b1f122e23f4418830916764b7445688bf07160e1c24b80d5019e45740b79169056a25bc5948c0d07e244c488985730af22fcc0bd8503102e30f43e69435041a173412282010411457623b911f1819323e2758c8f16c60b1423b878b0e96245c59d88ad117e125c06580d522d205bc7198871223e2684210841d19c2048c2818165009e01340398f36991f2d8c16284eb08ee1e2c3a58917115a22fc24b80d522d205bc438897b22ba3142629c3c929212cde59b833f16a130f61e48769298e134259bcbb7036a2d0c3c5874b166e245c45f8d0b08ee52b40b7911f18c52e36357941c966b1abc302470b836a530c0da8b3516862d2419f94ad02de4d043854b4398a630f258fc309163e1a9434b8b26963f2f5c34c8b1e966b2cd4352869716852cd6621869916692c5e5c69431162d322e7198b9507e22f0a477c47711dd0c16091830498bb38cc63e83f11a5930fe23b911e8e17323c6248c9319620fc43854c3d987e154c2a48c3c987f30fc2a68c8a97331d3c2e79270969f1e245cc4b37969e1a5c34c8b36969f31743528b4e968b4b0c34986991689323e3c58789191d524e34f8ae0a91b45942685489993e13c44c25411a8221de2a37c5d327cd51b61848a9a9d471d5c5df414982923a8aa33c4010865519622b859aa8930e7ca24545d8aa25172a2cc54b28c9515e0e0926702cd512635a94490022174ca5154498ade1ad421e806927cd015602a843292af0c244ab54358eb61d5c6044e69825a0bea0dac3a30369195e2ba90e10b5a) (ReplayFast.packedGroup 6 0x13f60678823159e2c7c41084fc90471a5441144fda7d6490427e8c0d0ec30c2c4d044fda7d64904275876116ce20ec10592f70eca235c3ad88ad09fa25ba3b0d3eb0ea613ac3258b7311c62afc3b08b0a96e749045b3c99106162fea02ac6b100aa10cc2b983ef0a512c7e1028b0c95d71ac4907499f87920f8a4c3c76d233925e61028d1092ef095c71f48b1890a49ca3b0c7c10ec121be9f594ca907f22dc477479b8c8e2ba23c2c7470f1225e23b2c77922564bda3b1c4ef09c2261a3b0c6b11ee914ae1078a6886930d2429546fb8e1a4a4a122c977119d081612280cf1a0608141228aea8af31e2462e4505862a23042be4205a31a08142e386950f1209149f585050af208143de82450e9a033c160899f05b603ec0de935906c61aec37d878509ba33bc63188e3193d15e610293eb0b8e1a543c482450af214163a38cef16a230045d98505067e20c42f78765060e26622bcc7930ade2f0410282450582464c16c82db0416032c07d85790bdf20fc64f45798d2a332c6878999193e4bac45588d525ee490c321932d1a0d15de8ba94128a0b30046658c8d176513de034939e840b1e4c0c6856318ca23cc24191690b1e164410282c1058a0b2428284f6897b158c0c68405174a4f92213c4271a1d09168c684bd27d6033c0d08313048a2dcc6328b4f19a633cc68e8b59177a301423c85750a921a643a582b711b623f499088b1116e345c8b988710ec6266c67c9329194509161228747097a4fac3de874d019e1e4c6328b4f0aee15b49ac86910eca1d846478b2111b620c445885ef0f361d343de856d26b21a443a385c7269a15e22f7ccfd0b8e17ba3b0c7610a922fec18389908ec32d3c3a388db0ec222c467e879b99c2303459b89a08ecb15b43cd47618b8e1d1c3de88db111e20c445888d50bde15e423c85750eca1d84594896f2956190c5b34765a2e62ca4607820f248621bc6044579969615e45f945ef969a2fec2bcc20f056e530439885ee8aef2d3c3a393eb03421e4c1898bc70aee323c47d88fd106222dc4548be50e8e2f1c41888a911fa22dc2e3876519262c7c23b8579191633e48988c50991715d42928b4b25f231422bbcbc7169e1d1c0d0826711fa20c445b88a90aee2f9667e8ce1196221c42ba937919f115de3a38bc7111e0d3447e88b711b622c441887bd0342171c2bb8765191604d41b1829f192611dc477913102de33e45a58c51041e15bc5f24cf9906222a446d88c709be411c93f85ad07ea072c0508da2992732245f48c8d88f21d82645c8a9191611dc2bc898f12de1d8615b876111d1322e6448be927da26125e3c5510a92324a2bbc5c70e8e20c445485770eca15d45a58c8d29551d966608bfb19260adc3b094828aef15dc2ba898f0af232222bbccc119264de44c842458e8e12f49f58577281a2ea45e1869518ca2eb45c4933508f2236c47e8831226222c445b88a9172a0914438856f178e534a2bbc747097a1ef43a682c1133e0b6c0c680cb01f606f45a793590d22322c6608c930aa24c5225ed18d097913de0958e2b0eca523c20984d7002213dc2bb44bd819e12f45b98b59067e2ef25b9d3eb0f7a033c1609193133e2dcc16c818d0b260d8c3fd8cf319a63014992899a96e7499c09782c922d112f63cf8c65097a322c65b479ba6521cc428842e38f361e645d48b7308f221c43b082e322fd32de534833f1505322e2c993eb0f7a1d3406782c12326267c16c82db02de499c1058039019606f407d935906c61fec65b8c8b0d760ac437d8dcf26561e14a30875509ba0ecc58f88bb11a622cc67c84790aea12e267ccc51279a322265bcce1181a4c944d04c8b8f262f04645857510e222ec454904717d24c5c4c24c8b991233944c792f31156235492192f719b6190c99644bd98ca12f46454c8f8ade2f02646c64324a1322e5a6833f175912f663293eb0f7a0b048c982d906c61fec16082db01f6032c16c820b23261e843cf8cc119fa2fec4c88c930ec2139c087847525d622ac45288d5115e4bdc94984bd0c860e141d983e698cb0634a63877a98bb0fc49fc4c3f8a92139c95a911284cf099c34986990d2a2d5261eccff10e233925eec55117b91446077851109452f96138805303852f1e06580ef208e2e825e0c6b123e52eae2e386768ef7158c0c690f90a861deca324ba581d601a40e24b9b8aa215246464b8f911e171c9714b71831a45a2507c3bf070527961ce8ea486930d2425d49cf88b23a3c20c4675a6ba19d24bcd4b91061238e1f88389273a5164455816f11ca238c19b49618e8e52aa47dd4a518c923263a39486917b135426b845b0b310e2e0e081c300660412122cba912ca2dcc5c49172836b02242cd40cf819e063445e8245071622f406781b5141e09140c694c50ac61d3c3c988c90eca1414241858f0e82150c16489789193158c3de818d0ef6166c22b85430e6219843bf48bd819e20860c6899e8caf121489b461f91f616b215ec3ef0865033e57882bd0ee2033c61e8657057a1dc406781b5160e2b9456786b5288e0e7c30f86b50ade10cc27583ef1c7a2c0a30fc4770a920b043e2946f0c3e22ec8b4816f27ce21c47198ce507de12141e083828caf2c1c15e8771019e0b043a786570d5e45a45d5863e8caf2b940da8b43057a1dc40678acf16162afc27583f108c638f48708be50582)))) (q (q (ReplayFast.packedGroup 6 0x12040cf52f98b2611820c4c0150312500274bc48507052f5e3b68bd6974b3a5c5d24f07843a3c1a939c2bf24e54bde123826c991b1e4c64652f38f1a1e2461b4c278f161e3461352f18d9a1a22972c76928d14b8e35794a0997b32f464f855718c54b760f48332a5a7154456752c38f2233ec95a4e8b970a2efc5e18b1b0b92091c7454bdd83162f7295ac48326a5468e3db91a303854a4e0ef812c9b7f17442ff8dbf007a17f2698c0251a6132fe0f0819e94fb32fc53e8cdea4e3070c0e3928b254147ce1b98014a38f46cc54151c1815e044a6e0c44b1b8146ce18689549a670ce4699519d86fe10428c9c73f05b545ee18082fd03ca04b232bc74f22f61d3c74d86569047021c41151858e9650ea8bfc48d017a0b6a85dc237130d3dd6a3285428307060c0e04b6b9eea2daa480d0bb20e2421c76789011fcd45f625b8e94a2f70afc9a95175880a10ca648c699160d12f62b1848b031612f406e8542897b158c29f818b002910b625e842d192145ce0c3853ea2df46cc20a515d8d4a2afa783d1371b463c1a719c76b19f61d025e3c6af1c66096a2f7cbc70bdd44f6180911f81861d0287cccfb05f93dd6696824718753c1e07282da9d371db4a344e45a60617fa719c2550d1938ae2ff873d0ba60b746e7c0e5002936fe2e8821f0bfd368e16180149b37079c0b54d6d897e1d0268cc11b02c933ee163801499f31b7c3804cc3837605b265ec5510aa63122649c183037d323e3b68487058e1d02646c5692279322e03693089903048c17d4c6581da0b7a62ec73f05f931564c88575131d30263b38c08989f02ec05e874098130b1c17e4c058ade37625ffc5630a792fe664791f30ac61042236c1ff08d92fd6046806126c52fb63ac8adc97bb122c29f4bd38d3a2b825d2c75719b5061612985d10d5a1a343448459174a35cc0c2833497831ab43c78bb78ad238d25d2c06105560a1250dd49d14352dce2b491cc96e3228c2354b6589ae366c2684b4b8eb23392591c18d0a852c7e399918894fb0fc4627499388ee11d465e498b861229c24c4c3c909f60fa24bcc355011925ae27d899e91e714548c145278f8615a429346fb8df64e7242fc98b11f9208e044859c8ef71eec28b91888ee71eec98745778a261df225ec47708f2321a217c56d09450d264c984e91985033e0c694ac80ab01540678349163e0b14160826a842713941094349a7d601540678b1f04d6033c02a8b1f24820b8e602830b133509ae1358bbc842713c44c442058eb2334a0e2c4e5190101561718055040a07146884055838a01541628bb6838b01540e2821306920b148e34349838a081469642c981de4c1a109c055038a0b045e141c580aa0b1415a873f163e10bc0e282e30592084c8ab834885930b8c0e28b1f00aa0b1415a88eb0b8e1a543c48747067e0c245ee94ab0ee63154896847717d107162178b1f00aa0b1415a873f031a158c47985430b1e0b240e280cb097a455c2b18349041e0cfc16a885f11aa4a4c1c293e8897b0b14160915723090b2602a8b1f05920b8a1c5c7c129350b260c685630d2a1e2416282c105920e2c0e080cb11d606342b1873f0a860b1415a8747041e0cfc18482d510c61e8c2a88553097a2f3a217cb1f00aa0b1416082b50e7e1dec171842f1046084e2b685c70d2a1e24109854918a910be17180550e7e1dec58f82c5056a23ac2e386950f121d1c19f8c550a9252ac4188773225a11dc64942e380aa0b0454142138e8e2f4a0e2c56d094e0714217940480ab084c68593eb00aa15dc8ab8979042625ac1714577819e01543a8856d16e625e4171821316e24fac5918747041e0cfc1848bed17ea11e453e864b17fe392c5e88bf922de0fc42bb4a7da5ca15b43b2896b09ba03bca2b4979842625e22a6c7890a9a3c1a4abc7690e8221be2eb801489331ac46df40558426342c5b88055163e0b8c109886f14fa152c24c895694fb4faca3e4957a7d62c8a02ac9570d2a2c7c17182cb04261d1c64f8b510bde0154a554957963e084c0c694ad176e0b8a27ec4ef12910a061408948897713a44cc42e3963e084c5d9924113324fac140c30b1801084e1408b1f05c613c42728213174a152427e84991696455c4af44998e8e2f02171c2e30503084c5d28b1f019e13f4140915728b50a062b6875116e62d942a4878b0e8e0cfc1848917117e3384438828118190d26186895685c7084c58f8499040a13f41719157061a4fac9dc42e389fa15b41098ba5163e126417180ef038205bc1a493eb10450d2634a85490f161d1c19f8917117e21c456e42e389fa084c5d28b1f22f61a542a48747067e52ac3258add0a921e2c41888b30aea11e43ac934d097649fc72581411345084e58f821309e2126427e82e322ae2592171c4e51751084e24c8bc3174a2c7c24c84fd181215b407781c102de455c9f585c70f161d1c6928a7d05c6392c5378a7307e211e41098a6a85c734942e386950a921e2c5d48bc508f20d2432582e315c130269f58499230a2c7a5f2c30b12752f063bb94aa974b4fac58f8499174a2dc462a4ba596e229d2483d327120d126624c84fc96e71a4431f826696cf1a543b248e38616250a27ecb1f09fa4fac41040558e8a192c5a78ae515062c2c23b88e3067e2afc47e8b3b0ade22dc1c2805492df0c245e1482391d62c6a410d46d1505) (q (ReplayFast.packedGroup 6 0x20ac417923511460eec23786070dc219926bbcdf507be379a5d1c1a109ba1ecc3d58153009e013406581670f6206bc0d18ba307be35dc6e4806f1bc245140ef8433080253e25d1c4dd0f661eac2e08153009e013406581670f3639ec6c18dd70b5601bc6f0914503be2e8c6ef94f9a69a0d8a0a9c15329f153f63d981c70482350aa7cd4f929f71d344d254f98ea646cc4b254f784a6496a3a1c74d0ea21d0c6575487899652d2735d2a706ca0dcc1da84431cd5328619a816c8e871d3c3a687510e86521c650536588be18da871c7b30f56170273aca2501aa27a23cdc4dd0f661d3c3a6879b29ea2b6c56984eb0c962b448c18ad88f37190c26e874f29f239d427584ef21c61e6c4a5864b0c8e2544a7b894ca1c753e4321874f0e9a1d4c87180db24ae29e4a7b864714f5438e321874f1372192c32389bf29ee26ea3cdc7b30f561704321874f15ce4d943cd4e7589ba53e432180cb0e9e1d343a98a8101aa036c4a989c129f62c048718e750e461eac3d8872901120f148a884d09ceb1eac3d88e750e0d53ee3a684dd29f21d4c54080db138203544a9864326cb032c3d987270e461ca41e484d709a218dc0909364a9ef1c8c39383c90c6e1ca4268845f09ae079c3d587b129ed39d63d98e74a1c71c8c394812121c613529b2c45f011a071c05283eaa1c71ecc9b287ab0f62438c0f19150a9f3190c3a787270e461eac3a687510f621ca45628acd0c96191c5658ac70792135c31b84d103ce117ca7bc08d0e0e02a41f554f58ea22b025d1c7510ea628ac5d180db18fd315662a8998a377028c8dd43298572091c19454f38d5a1754344546f84a6088a94cc6bf28de4a62a78c3ef1c1d53be1bf8535083153b66278014a6ab1d4417e830103ca44f49aa812ca77738a49dd853ca5ef0cec97b51c5a38a50a2a75c7410c820bb411a54e9806601daa73c6b704324e3aa72c6b70bfd538e2b583a909414ca69948014a7ff10249ff52dd83c64b72a70c1d303ae3f92698c1d30396075c7d6409b81361bb469854df88f653763b6812309ad4e6e3a887910abe1eda1cdc55d0ad2066219ac02b073509162a584770b8e0e249d083f104890cc63568253066a0cc439e80c527361a32a6dc45f0db530162ea8c048db31bdc36c54038d6a1812881c56d094d438e3d981c09e0306bc0d18f00a1030a64118507f880a0e0a62ec73118b941f617982349ee31144a014e578962395a7b5c56b09513da67b4907f21c618548814f699ed241f430490809ed3183430590e49ebf3d7c7714f5d9eba3b627b1cee91ec606947b84f5f9ed606947af4f5d9eba06947b44b0195e62be4584864516012bcea6d8af70c922bcaa6dc6470c962bfaa6cc1e1065e370aa6bc457103516860e6813f0b41534e31182369f2f073c7cb4725a6261c92a67c36b08920edaa66c5072791532e0f18196a993079c098537f829a3d249bf54c785e60d6aa62c44708a23caa8ddc29123762faaa5cc1cd297153060e68141297338040884d3185160a9a45ac02f044a087c35b85fc89e716ac69884f3116a1fd23ddc7bb0b81301e0508c06a52702fc94954b588aa0de41e654b1844252be11194ab857e00e416d54a9a4720edc00591c88b5b114c22385aca94f114c36554a5881238a2a51c0b7025d52860f28130a93b048c0b551d58aea4752a4dc44108d5525e6d1801501c20b6aa4ac2bf21755246325869b258f1d1c96387110e1e5212a46c0f50a1e1292a41c0fb231d037639d853f0a860e0406e52738ea649caa3ec78f0d564832a38c73305b151be20e86eea8db15ac21e546986a60d6a4eac40f0a79239619e88da8bd7171c46a88e513aa17aa9c3c791270d51968a9948ca8c300f48f945778f7615da5c7c747171d516ea2b8b0528b31a7455c54578d261a5c55d41f5814607d2a27c21f236e09529d5c41d275551262278d4ea88f110c2588d4ea54f11249535443817e4e6aa1dc1d302252fde0ed8bf6a86f1a0c36d53bd8abe4ef2a18c3a30d6e4c8aa10c88322be044aa0ec299068d39362b68e4ca7ef154c9fb42c98ada0b22192c2b906720c92a09c55f0a7d50461d1870aa80b45649d053fb8ab2126a9bcc50f26f14fe639e872f06014fb623a93e98fba1de29f3c4b70b4527564ea820b047e0a0a37fc6b30f820ab437f53b98a324662918c6b72462180a723c6ad1c8d4de61d19214a6bb0e8c9914e21882a1ac4710534f83d218fc1ab53438c6608da978d18f04494b062a492c097d70a445f54e57826e395a6e0c5731b81301635392f0975701b46024b238ac62c8a288c56d0a21275634a8baa893315ac24c426984d22752990c695269d458e35a91629c2f1aac9a14e0b8126385a18bce0b08860c5a5eec56317b948562af92148ef71d9c3bd51c18f124c824b9c14d12e510de3e19248886b10dc3da84349caf07348e045a3827e168c8af866f0012000472b5359805e00524e5c74713954d4e1e4850307d5462e3a3918aa69b0aac0464d2985860b6a5e9c64917a531e636f86fc98eb31e4694869d18e931e6349869718f14d0612e8286a66b250c1868a70a65b049c180532999f63a6a993cce11a1615d467e532582360c021cdc0a500e502562e9839b0bf9016604a80589677152c59d5317a88606fa98ac73d0e5e0bfa987c1cf1ad14c263188740a60f1dac31e530388fa) (ReplayFast.packedGroup 6 0x181c319930b1db21f7c8e78230a1f33b9c09184430882111c7718ee51dde0de4a5a94c30ed618cc02690f8a9f710fc04654c3888a111c7758eef009e356a93bc37724ed35460e481cd03963b44769815f098602fc096422b81420dac2208d511dba534c115888d113a48f40e781d1039a072c76f8eeb1da23b4c05f94c3225653d6774815f25bd530e22086e10dd23bbc6ad926f0cce0ff428e91451bf24f426a8c0a106d6110405483df2522530c77594f529f6073c0e681cb1dbe3b44769815f1dd2356c6a88eef113a48d495383b70956185493382f31db153eea7a813507be4a44a4d80a1088216ac6a8889f105a07daa7ad4c31dd60f7c9488ee10152028422083e100a23ba40078d51113a48d4953944709563b440f3812ca9870f7c94880a1088216a4234889d246a530c953422b88820284a69822b1dd607442d487f3113253ea115d4d308820dac91a83b70c0e4a9c255927529ea073c0e681cb1dbe3b44769926705c20bcc76c8615045634e47778ed71db635140179337289d53d6a69844101421fcc44c83e10142110477494f51aa1534e14682911db2534c77754fb888611a4a7ac3df252153be1db860d1dd9098e131846ea9ab04cc76854cb888e3bbaa61c4ad29370f84774545d813a011aa20d441076d19ee05186ed08dd15ee1f08eec84c7114447c8dff0776098c772857b0cf63baaa20d4d50c99500e22b94eea75f0b841a9834f1daa4ebc0e6814124fa0442a00d1db23921ff400583fc97d750044288beaa8031854228923524ea0edc9fec00b26d90cae04f81d106554eb62218ee68d8b4eb476d8da5108221cc36286670ce63b949e0c53922c94eb622d81e9011a0cbc76a81cd1da246fc6ed853100c20952195c6e70c160a348e492a5240607fc461825f1db61b1493182550cce0cac8b44f5f8c163d7a9d4ceeb11db074476a48959daa02ac0e78d5b1dbd1f8e2208bca8d8f07340e58ed11da64e7ca21467b888619ec4768889246a22641db81f506ce106c3f18ee08cf70a4437480a308861b1433386c7076e48d444e846f0b3e4ea433d46c786ca1b1c8a947e3a9ae1b1e29c867b9da60dbe0e58ed484c70a4437480a30886476c3f188a310e611bc363855306d60d9c1b780a30886357c6b186970852224444a88df111e19ec1319202a74b2fac30482910dd2110c42688890d9139363728ee680c301840e3493189463934084492d925a24c42758934a7130b648c7937f807204029afc6a30d422d02126c0a304994c867d485a51f594c76675819ca5f724dc4c252ef899e1d02911c76d09a945ce2b19172a43b48747c284211dcd4876211841d1dc9247604e891d1ec547463a78753044944ce0e684b1022d44ae22193c09eb7111c7ad4e3b807a0ec2048c0911c75438e20e8f630ce6226c44583f89fd700ec0834f63883a526a7afc29b17953d6e04e846f25de011203ad2dd00e9184e309923900120ed249bc93727fa27aa7a4c73d0d024eca789c0c5032d3a9e7a4937f1d4d3c362b488f29d970e7ca014eaf88c616ca73dc38928b939ae23a84e1092d39967578f629cb3141c8c14e55874648748b34e53874631ca33ac5650a0e467a294c3f10d2e19d42944d558f5a3552713c74726bd382635c91329c0f1ccc39e86368857015c21547838a321d9c3c14e05a5f63d6a6facf0b1fd606ac7b34def8c1a3b2a6f3c7672445377e0d58f0c9bbb1f048f44dd79e263d7a6e4c7b9263936f676b85e51dc136862cd855d0a8507ce0d281f29207240c71393689b071ad42fe411d81c6047427c81689727004c2448e29299614f251fcb93264128965128551147d351e2aa8551143d350e51b855519dd2ee600a819528012e8e35b83af2881259612993a5108b0a1c3d9c0a700e11d0e3a2864911ed054e41d91b7007251ba0a6c7b50df9052e0a5814d0e8653d20a6c153029621141698bb906122e8c06d8add01961ecc0a6896513552ee63d5836302961d343a88bb9190e1d0e0a687429773211406d82d30296054c065874d15b61ecc3a689c112cb071c24985031c0d124e3a78753092505360658123029921163a98a828f371a6c5dc414d8a06059a0a5c153108a052c0a8814d061a37bc6a18ba30ff637741f08df50e9e1d4c1ee8de70bca29e20a5c7ab06c61d4c4b2884502960b4c06587b30e9e1d443a9933501b6249c0e382411a8d052e42280cb0f661d3c3a8875302964cd411080db04f6071c493414b80360104422830905a6054c6ee8e071c0a052c04c93ad1b7a1e6c3f29293098620b47048d778b5207440fb4d478926351a422c84529f52e8e3d58362908b1eac0a8814d1a8621141698ddd146b1fec1b1484581961d343a88753173e034ca7e89e88f37351c3cd8da08f6344ac921479b908a02bc8e881148e871d343a88acd0ea2530c3a8875314e11c9e1e284d6845f02bc08a41f983f608ba0a9c15309ba032c0fc816c8e4728d4573449384f608820fcc1530f36137406587ab02ce124c02781f9070a53d41af90e30f661c9c39187510f621d4c39481231b4e0f142688d5b0b1e115c2198687168629c43a882d105a6530c3a14493892607e63cd8d7702a6013409a874f0ea22e8c6c18e591cf60f4c2d580a11cca110c0fc882b105e48d44518e6b271211a26c1c74f0e9a0f641ef8e531caa110c2d580a103f2))) (q (ReplayFast.packedGroup 6 0x8d4094811f00a200bc11b916b12aa181c043805100623b840178d6302b23ba41eb83e11dce3b8c776817b088616a41b38dbd15ce510456989b914f2141c37581a70352464456240499daa05540248ed50132010c3f2886505ce08d2187c4451dcd0b9e01482e1023e0c448d9830e809300a46b28d61003a007c76b8ee1046e08d43b582f1024a49da014c34b1da23b5401483b905cd00a6776823505c23b540248eef1da207244448edd013e0a4437381410052045c1538855101d0b9e11a82e105ce3b42024d4b30091545e0a28e90a9673b44a23c1411da90d2e76a8ed11d2204fc1a580491ddd0d2e748813f0132072490b87f9288e000400e92091dae0a4414b834b1dba545c76d5447aa32072404c87f910663614769829d03c23b7a269c01d1dad00a60a0810b010e134c774816709620144771802f00624d0c76b8ee700523bba269c23502160f5c77184b71dd607a498a823707c20124a5943b98286526a173ced507c20f7c1ec8ee91dc23b8c773913322c2511a024c2370c463bb49a18ee3010e134c02483b91d220b9ca908eeaaa47458408b55219daa026402587e5105a35dc77342e783ce07a476882e71da90ee6776805107ba00bc0bd8dbd129501267768235023e3b4402484b71dd607a476a952105cd012611a811f1da20b8411b86070392045c408915f110e1f94a918e91009200141dc5523846a047ca90c88928d1134e11b93431dc608d4170860703923ba4269811f1da212c408b8811110e4eb41dd44d3a6863b8c11b86231dda3ba411a82e10c0e021c26995211dd6079c7688ed505ce12c48998051102200c444393d51dc154869a18ee3046a113c2569521128a04a476844d39dd207940f48ed109a63bac2578944aa4312bc0e48237046a4d0c30382e11dc6045ca8fc811110e19baa24c1591da9160625694490b022304441551d9dd2055c76a551b828a3b42a8cc1551da9485e2238ee68cdf12dc1dd434b85ce3bb47488099046a4b1411b8ee30c0e188c77784511be23b8401e85f925e10b9e76f82e706963bbc748809926863b8ca8c804b1dd61f7c0f191c306070c0c769434b9d2219bc76f82e71dbe02640e4834b242d546604c84b7089e168c773539784e60aca337ce9100f60a5c14e82911db63b7c76e81e503c207a476a8ed11da649f4775813f2a2e3b5c00e804310661f7c3f382e12386237411c866f272e181c2578ee31dd20f3c6de8e4d0c99545e11a835525391b2614d843f0d91544e22e83cc83fb0a5c777828b1dba07f4a89536583ca04ca974c2f31da2051497452698c1a4f7a71bc4571dd522267688ed504c202a417082370c0e1dac4448051026a059ca1183d71dc23b9c771836708860edc441915f10fa045c0888ed3096e02b4775801503c6175c9b294b691230284899912b11462042444ceed005e00c40bd8031005e36f47688ed5028201344a546c388860074a2e87e911461f9c46e87df111247d404e95171dde1b94304926908de11ac3268dff06ce154c35084291122237c36186c9052e38daa8bc45f1dd60074a2e87e5105a3b546bbc09d02aa35da246c2f10e820ddc0619117091920be37292c51dd900a677080292a323b8c22380a10b56545c415882f24da228ca2e846f1d221b941ec8eecaa33511c441882d1daa545e05085ab1015517e77685a90cf526d622c8d5b011a3bac0f084b71da626d474a8edb051a1b6476e53afa80e0bd46b28d6105da1d041ef8ee106ce4eb476a822b1dca0edc441915f275d480e1eb8ee2a3c30f5c7744e1b83b20bac91e926524ea001c1194d518dd2517a130c1cd039e3b441798ede83fb18cc77186231dda023c044808703fa3a44a5b8ee71daa3b7422186ed0516098490182a303a2215c77588a31aa244ac77441fd811e007402381fd0fbd24663768ee683fb3b9c0fe8443088e3b8c3198eee83fb3b54773808f0112021c00e86071aca35840fe8ee31c36517425587e5105a246403f8295052e3b7c777862b0c62502c768813f096e3bac8f0859aa8170bcc099911f8182447a48cc9190fe63b440e581cf1da63b7c179926683fb3b54773801d28ba181c10587df0fce1fa48e788dd114607f476c86330c4e3bbc77686e50c9a502c6de83cf1dd107f60fe82930459544e04780a91d223b54a899515846e3b62a89c1cd052604e2a88c135027e04ac76854d5895612dca6a550f9aca3584062950f0e823a6c3b48238aa1f18ac11b55039dda1bb414f80ab009e0f5c77485ab02b2540a89fc445227d543676a8e911dd2055c025550b83d21a0ca84cda10b39541e09c8ed8aa0b3b5477380a91dba013c1ec83d71dda3ba437681430b56540e4a889492a031efc38387b5230553fe333825ca9fb0f641158ee2a987181c30686dd0dee3bb2a5bc0a90119510e6fc94429ca3023c02540418082058c87c812302da04d4773808f10ea0f3c7718e511bfd21d67738ed5011e02240438ee125224c2c3ef87e910ea228c9da84690a3a167c2d485951dd54ba61db8e519ca2012a4e7c2f31dbe0bc417c90f90236047c09a82e11aca358422c808d011e3b541258edb0d06530c4e793730c5652da125c1cf052a0c5412592e9034222041a38ed30626065aa61c683108d43e687c816d21f23a4403e8083024604d41708ee7088611042238ee31dca3bbc1e794b51dc2) (q (ReplayFast.packedGroup 6 0xa6476f87cd065e004c00793e50c360a6c77780071aca358434083fb1dd6168c243946b099a03222d1d50b091616721fdced905263b6c14d8eef0d063b9433382991dbe1f341978ed306260a3476e80070c3652dc7488ed51dce020c056852526d2205c40e926d0ffa0ff41fd800506d64a4477183cf0b463ba23e6ced9051a3b74003861b011a0a4c364cedb0556095230dced91dce0a4c76d82991dbe0a6c777807b015a001c6b28d6108be3bac30d835704ba0b841638ed50d0216a489e82f729823b4230dc29b1dde1164772845d1dc60dac22f8eeb1dce0a4c76d828d1dba0a6476f8083015a004c007831327ca0cbc769852526d2205c40e92350ffa0ff49da86671dc24f0c76b81fb0f9a007474883df29dd169622c867f244114162d284dd088a0d2c0038d651ac248f43f9926d11324c2c4898853026a051c20d837908aa136428e850509560f3436481310c36003c2458e328d9316941a58007247a141493684af26163894768422d8c160a6c116884110e61b2233ec66516023bb230cc2951db516060ec834b0fbe47d400487f305323b6411b86070c6623e47714045869601122bec1d90696001400081111022484411b88870c0e23e4771863309933bbc261c447053a48f2238c5a903a23b8c22184c30c1211c2261c5a903a23b8c1b38443076e48d444e890d0dca11c677683e10b023ba2126c00708ae52dc1268eef1daa3b8c7708e9108e2181c30a951488e3110c1a581551be1093622b8ee31dc2001ca5b83e707ca3b5437b800708ae52dc7488443069635946b08d450c0e37c409a813f1da2130c96f94c9001e004c06186191c65055e46288871dc20d2c0ab8ee3088644ac1b38d4f0dc21ba41db84ad1dde181c6a28eea82af16ac1a581571dd611140e8890d0cf611a43748eed08363bbc26c86210a3a52d4255857c82af3b842d5824d07b2201c7488eef003e055c3748f5a849b0de42d584dd069635946b08eed07da1bb433d8471088e106c777948f26c2136440586670d0619f46c985351dae3b6c017824d2a2618a46d188b4849b00bc3768d651ac2132496193590e824a0c16182271db2097c0ff824c90a70d2c772921d088211a2405c80b100f0f6414f880690170a7c4058807912a201a405ceed04160f4c7708dbd10163b7ca818d5a90171bb42d5834b120a21444298857119a20b4451864d101611c43038ed1290e4872403ce9102ae0db2375c45d0c27001ca5b45a38132055c02243f986963b540e891ef1aed0c0e159844308ae08cc7728dff110a230c1818edb052e19cc365430388ae3b946ff88870fd20d2c13993331dad08ce30395150c0e18546a28eee835348e41da41138962184a024c007052200a6a5b8edc800f3b9c1a58007088a3bac01483031d2100a60d48ee323c200a476c8ee7000e111477581e91dbe079c76882eb1daa078c93e834b0b56050ca5c40079dce072476a80071dbe07940f081e91da249f4775814100923ba4257811310222314954404987f23a440d49202800f3b9c1a5804907f23a4476a81a91dc600a476c81c905320c5441680071da2079c77585a903ee0f5ca248ee8800f00a476c8ee70696072414c923d24ea06a477182eb0466001c1eb92090af7050c77443f99dce0d2c02480291db207245e582991dbe07940f086eb1da23b4c1dcc04b0fbe470c69d434b81423b52024c60703523b8c77380291db201247488ed507b20f4c1eb8eed1dc23ba430585ab1dde06a47718ee703920d2ca5a84ab07720c543f988c1113211a420d84d90a3a16442be8eea877306a4771837900523b6414c82931dbe3b6c0f081e927610d2e77380291db20724772921d06d211a444e889b113221ec44587f327560fe4149828d1dae199c76d8edd045309cc12b4049869600a476c829904523b7c375880700910d2e1a58ee92a3a0ee21a5c1a91dc607241e78ee1003e489a0d4cee700523b640e4808b088606a476881e503ce3b7c7758ed5053202841a58e91227e1b842bd8eef26ea181c36e457b9dce0d2c74880291db206a47688ed50142110c0e481e51dbe0a6491e926d246a546430a91eb00890d2e773844303523b440e480291db23b5405081e51dbe0a6491e923503ce3bac045913f0dc215ec77484ad07764ac430386dd1ddd06a6773844300523b640e481a91dd23b54050834b096e3bac0f481e31dbe49f414c82eb247a482491a813f1d2215ee1f083dd1dda2f54770434b9dce3b54050844306963b7c0f08ed30af6050474a457b8af63b9c76a834b1dbe07a477585a9088602842d18e9103523ba40148ed901160a6c1498eef1db60f741dd8ee1246a2274234846f243a1b84a1b457b86963b7c0f08ed303d23bac7738ed5088602842d18e9100523b6404386070c1a18547768eef04563b940a0917d045226d21a5cee71daa110c05085a31d2206a477480291db20a6470d860d0af506a676a8ee7039202842d581431c02050c0148ed9226606a41a546eb83ca546a1dcc0291db20c0c775804b0fbe49b48e192ab1dbe07940f08ed11da612bc93e943a860700a476c81c903ce07a476883031dbd0d2e1758ede8623097420c83131b150c0e6c68ed485cf027c76a41a9839207940f081e91da249f46fd8eea809307940f08ed506063b42014c0870052077c0f38ed3037e3bac76a80491d22) (ReplayFast.packedGroup 6 0x3b9477781d70a4a38c433991db0fbe1ff4113430f855e3b6430c82e51db607fc21f80bf1da605cc0568d5f1ac60c3c777845f08b23bac77281d70a4a0dac18a923d23b6472440c92350ffa184430b936902fa4a9c1fe83f706320c84259866d1a690c3e0ff843f017e3b4c0b9936d0c2a2104612888703ae0c3c775836b08ae3b92172c0bf1da60dbc21f82af1db202fc7698173062a4a9491e91db1032472c91a87fd02fe3bbc17284551dc618549fe830f887e0eda172c0bf1da605cc21f82af1db20c5440c91db0ffa05fc777923d246a02b4772830f04ba0c4c9b482e4861f3b94777843f02e6476c3fe923d24da48d433382270a4a0b96775845b1dc618549174227887e0ff41b583691dc63b841e983cf2a1905fe21f80ad08ba117c22c8ee31dd63b94292936906d6089a005c0bf1da603040b980ad068a07540058619061e20640bf843f08ba117c22c91db1dc63bac77287fd0a4a4da41b5831f05ca0ff20bfc30f1032002c30c80bf1da607541a282af1db2030c0608173000e35946b0817f0c0e18a477184cf1db618d423686670d063bac772844f0a4a5002267c1d502e602b400981ff063e30946d28181089220e428e8ee524961064333825088db18d434086830e821da46d0870482ff0c3c40c800b0c3202fc76981d5068a0abc76c80c3018202b4009844b099e11b477285a50c6a454c76d851d02fd11b6009800b099e0ef47718619017e3b4c0b981d5055e3b6406080c30896476c3fe836b0dbe001c6b28d610cce0ff428e87050e821a042364705899a1672267c00b0c3202fc769817303aa0abc76c80130182030c22591db0ffa0c3c40c8345015a35946b08eeb0e0a3b942929369063e3b6c31a86810cce1d041fe836b1dc6133ca8947059da61694342c4190826158429f45a58cce1a0c236c46d1db5112e6b28d610d0a3bac227844b1dc63b94a8985a525dd1a161de861ba75a3b8a1dec4cb2a250c3e0058619017e3b4c0ea80c3018205cc6b28d61062a0c3c7758ee7088611047718ee5099618a4a5a400b8c32002a172c6670c6a3b6a005ceef017e3b4c0ea82af1db205cc3428705254a0c5491e91cb118248d417284ab0c363b8c30a83bd001630c230dc4ab017e3b4c0ea84cb098a3bac77492a91dcd0b9605f8ed302e607541578ed90e0a476c3fe92a511860b94775861b0c2a182c7718eed296a3b941e88ee70a4a4ed4770461b82e6529c333861a85cb0abc76c80bf1da605cc0ea8705247a48d495291cb002636a4771861505ca34da382c0c1017e114c228844d1dd63b8c77284c729691a1677780bf0c0e186c90b86670c0e3bbc76981d502e64a9446186ca8c3702fc7698345055e3b6406086351db60b9430d46358666097230dc705123e20f2157c0bf1da6030c06081731aca358411a82e105f20bcc3a08edf03aa0abc77182370f9a1754777880b04ba114476d861902f34a940bc88808c330d2c77342af817e3b4c11a82f31dbe075406080c31aca358417c8741024e0b840b980130c5a0f3421f8ee706964bb214ac62d0c6a1d02113c3fd062653fa0b9c2af046a0a5477782271dc605cc1578083015a001c6b28d6105c20b1c30c86070c561b4c3e68e9b0186122c768859d1dd6547c5fb4619846e0aba14ac173055e1af414e82971dbe3b6c14a8235046e383c356834f04a90a56157823502e60a5c76d868505223b7414e8edf0d7a089c77182af010601fc03d80ad05c20bcc17a8ed1046e181c31b82951d224ebc7734295828a37c40888ee122be4efc3f2931b1dad089e0b982af1aca35841138ee50c323bbc14e82951dbd186600992830c6619fc163861a852b0abc11a8ee7044e3b9422a8173052e3b6c3428049055e020c03f807b015a35946b082e1058e0bcc17a87411da23a9c245811109b22044417841b16e1089e0b982af07de186416382951dbe0bcc11388171dde0a5c76d82550d5a383c11b4817802618cca8984872a1e032214ac2c702e60abc0098d651ac20a7414a8eef1db618cc340861b9d36544a113c3130c320b84157807f015a0bcc76882271d223b540a081111012480430d845d08b63bbc775829726d23b6c1978ed28c37001ca82808c844f3b9c03f8619055e0bcc76882e1015a0514088915f0fca46dc1f7822709a74d0c777422782e6003c35e8297225e3b6c1298045044e134a30cc235055d05ce157823502e63bbc14b8edb04ba0a741a78ede8233205c08c4173855e02b430d845d08be11647718eeb1dca05cc11c82e10c323b4425b8bf7102f45849534619855e05cc11c80bf05e63b7c9b9861890170b1c05f82f3066505ce30d845d1dc61164772836b08be3bac1578083015a004c0078d651ac2181c1db887f240205cc18993e526d21f340638ed282e7186c30384591dca117c775845d1dc60abc056800704ba3b6c14a8edf06ae05cc17088079c323b4230dc2af010601ec009800f000e35946b0861b04ba3b6c14582951dba3b7ca5b8e911daa08dc303862b0c663b8c11a82e11c660bcc9748155018e3b4400288331da5186e1578013001e35946b093e50c3608dc3e6c62b2611186e0098313055e02b400380c30916031c2438ed108323b4c77286df0c0e18cc771890307f7167477542af800e3b6414d828d05263bbc76e8edb0c360fec12b82af0db50fee76c82931db6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bac76f8ed309961334771822b1dca115c36385390822067c196936682b308f40ac8edd07be09441278eeb09960932128ced529fa3b92127c1591dba001c1258eef07b20f7c77084711da9092e22c94b6847b002c003812d02be3ba41ec8ee31dce05fc11e8eeb0b7212b4568423d9dce0f647718ed504563b9411c81591dba0f7c12642399daa001c0e881cb1dd63b4c22b94430a7216520acc159044f0f64771417f9daa002c2d485ab29ea3baa0acc3e11daa110ca69834b1dd216ac0ac91ec82f3110c54641779daa110c22c845f1dca3bac115945e821b3b8c76c828d069610fc005800717d63bbc22c845f1dca3bac1b588ed29524a943f9923d0c1a472c3ef92351dda0ed4a6a84ad05c204347744173800e023204cc15504c20264170800b000e092c90b8eef1dce0db42218441088a3ba47718ee51dd618cc26094b4828f001ca7d410f9b8e3baa062c28d05ce002c003926d24ea012c1288135028e0b84095407d8ba2180a022c235008a3b8c11b83670c0e3b9c1a5844325d1011611a82f31da20bb411b876b05c2181c0058d651ac24d0c962837d052a3bbc7768889242e39347488015028a3b9c00b834b008a20cc3f387e91da62374451864f08d63ba420d83cf1dc2487422a853b0821002e03e8ee3275a18640058ed10462002c76880c51db20ba400582271da1043615783e11d2103160bb8ed3018e03140058ed102e602b46b28d610c3204340878eef0f9a08e4170823124c9043e0868ee700fa3b8c0058ed1015a05fc74882370c0e0eec441915f046a0b840a28114821b002c7688179021a043c30c822683030b84904417f82ee3b4c063807d1dc6002c009800f1aca358411a82371c6618747768889274a3b720bcc00b1da218640b980ad0462148a0bbc07d1dc6002c768817303a6093c76e817905ce181c0bb91b91dd505de03e8ee3275a05dc76f824f1dba001c173817f011a002c76881d302de05cc0568013001e4b5c900823d05c20d5c18993e50302032428e830e847b093c76e82e7047905de1278edd05ca3b640058ed105d605da127c2e51db2002c76881d302e6001c30c817f296e04e4748417f86223bbc0058ed103a601f47718173087e116422f91db1dca3bac443836b260905e60058ed105ca3b64174807d1dc64eb476e81771dbe0b9c1888eef00163b440e9807d1dc605cc056800724ca12ac25b84b11dd63ba422f8d5b1a8a211c353859b015616d41f0870682ef0b9c1888eef05ca3b640058ed103a601f47718173000e0c6496b824f02ee05e4900888b095612dc76d83131dd605fc12e808d0cce1a0c772836b07fa1474411431980fa186a188c61900163b441728ed905d20c4218acdff1dc90c4603e8ee308a2002c76881d302e6476c44392a523960b9476c86151a6d0c3e243882285cb05bc03e8ee30016001c30c823505c20b1c064848b090e08f421f844f07f508f60058ed103a6089e0b980ad288e48220bcc00b1da2074c0b9823c82ef002c76881d302e605e20abc0c5018e0a5203ec07d00163b440ab87f900f9055e1748ed880fb002c7688173015a01f421f845b08aa11747758ee51dce3bbc0ed834b23b6499445184af1dd20f3c1ea8ee11dda1b947b1407d8016089c8af87e502ae3a4403e8ed902ee3b741728147079e384c77042e585ce012a0bbc177242e134a03ec1571d22089c8af87e5101e472c0b9825105ca3b7403e817682af089c40888a307a60f5c76a8ee71dc23ba42d5885302ae3b740bb86eb29950b960b982af9af6011a128cd7b1c21089e0058ed1044e08c60e68ed4844f002c76880ad0222545c1eb857b1da905de0058ed102e602b4003808d296e023c7488ed5027e0734904400b9daa05dc7779217017e3b4c0e5823100163b940bb8eef000e089c046808f055e3b640b980ad00260c549528819118630943658edb0cce0c42118c2311dc6002c77281771dde0abc76c80bf018205cc303860b296a3bb426284c707a20f647748eeb1dc23b9c2828e90846305dc7778007044e023404782af1db202fc76981730c2a114418f400b82ee3bbc2268007044e0234047800b1dbe02fc76980c102e602b41188ee304a2049c26383571dd60c4c0eb91e726d109461188ee302ee3bbc22683ef000e089c046808f00163b7c1578ed9017e3b4c0618173015a004c1e6860706325424775423182ee3bbc1578ed90c2a0c820bbc007044e0234047800b1dbe0abc76c80bf1da6030c0608173002635946b082310cce0dbc772846d05ca112c3a086811e923b6c170812703fe34e441c92752496222c91e825102ee0c3a172c22708da1b743708d611aca001c05f80c10186002c76f823106de3b94046808f1da605cc05682f705ca0d5c18991771dba0a9c427920126d23bac26685a288db35846b28007017e0304061800b1dbe08c41b78ee50c0e18a41908ee286df19fc34182e50e8108c60038227011a023c0058edf055e3b6406180c1017e05cc0098d651ac21b7c36d86070c521b8477183211dca1a1420c84131c3a14bc20d934f1dce0b84221846b13fe08c2190c007044e023404782af1db202fc769817308920c7e1b794a88633075c6b7831505c220641ab831326d10c3e33385d507fa544c1b58ee285cb0bdc9d942278c320b9476d843f017e3b4c0b9830f1dc6116c22a845d1dd6) (q (ReplayFast.packedGroup 6 0x4cc87c813500060f3c05588751dca0f5477694b50c0e08e4770808f26161f7c8e782e105e60bbc76c8d3903f23d7c76d8ed71dde4a74341832f2785007e0058007025a00a40b6400381363b8c001817308b64ea2001c147000600fc76c828d05ce48f40148e91000600fc76c8ee724da007c770809b1dc60f3c062401f803e517204dcee70766000c01f8007021a0232023c531033100fe7738007007e023411b8eed008e0f1c77140478c0e00a474880030dda0b9c9d28eef08b21b4c7728dff110a215404d82a91db6097c12b403f80064b1477182370c0e188c77782910dd200fc17380291d22517400b8005003e007447c8ee11dae22142fc88550446097c151403f8dd2110c17387df0fd247d4451826280073b740a68eed000600fc9628ed8807f00fc76b80471db605cc1498ee71dba000c0148e91087e116c1fc8eea808f3b9c76e8003029a3bb40148e91000e02349cb93bf08aa1b847708ee5003e247201fcee71dba000c01f8007008e1f7c8e7936f14263bba023c0291d220074a2e400382e63b8c01f80291d22000c76c8ed51dce05dc777845f02b23bac023888282ef0a6c0148e9106963dc20acc459062a3b9a001c237029a3bb43118eef00060ab421f80291d223b9c1a583031dd6056476f823505e63b449f38ed482b30a7401f843f00523a441a583031dd6077491d4003829a00fc21f8eed00523a446c882b31dde1b84773834b0f8e000c9b68ed902b23b5c00e945d0fbe1fa48fa88a31bfe11bc77284571dd616a476a4159846e08d432894b0808f20b46bb403fa6023b640a68eed000e00fc37b8eef1dce0a6c30a81591dc500fe15993011db2053477680071dce011c771803f1db60a4c0acc1591dd6116c046415987a23b841ea8ee900523a444768504807f053477683d10052002c0038273011a00fc1df8014808f05349808ed91dce0d2c3038eed00523a4400580070c2a110c1198eef1dd6056433e81771db61b641398ee51dae007402387df23ea4a9c25584b7095a3b447748519025905de775802902ee3a420accee70886097c0148e910bba056476b82731db605de14983f882b307ec00e945d042a20d43f3414d829a181ca8a814d000e182c3068eef14263b8a0a6c14d1dde001c0bb81591db105de0bb814d0c86001c04683c71dc6381c77380291d22002c6b28d61044e3b5c11a876b24ee3b840bc801f110e1fa4a2e417782ee5452113c0291d221b0c7734177829a3bbc0038159811a0a6c0148e91087e18649ba8ee308b611547738eeb1dca1b943f1822d03ae07740ff8ed31dbe3b6c197929d03f63b5a0a6c0071dce02341a5843f08ba11647718ee51bfe221444391cb0fd2056411b814d1db1056677380291d221164772845d1dc637fc44387e9110a472c22f8eeb087e0d2c0a68ed90c62011c0148e91001635946b08001003e00747708ed7046a49dc17082f1100d05360148e910016001c934804b05c2544476a40298496181c0ac802904563b72014cee702b2092c303814d1dc600a477780070886023422c81771dca22740bfc36b256d056612580291dde089c76c86310c56056477680a91dba3b9c376814d1dc6110c3038ed5000e35946b0824d1da205fc33d889d114248d442a83bb120a12aca058ede849b056477680a91dba3b9c0a68ee30886092c303800b049a19ec44e9235076e05e41b58ee11dca00c48f9424d849600a477782271db218ac77380a91dba023c044814d1dc605647768ed5000e35946b0859f0b523bac126828f1dbe08d49e882ed256a166a126c1cd08861fcc3769252844f053477181591dda3b9c22180a91dba023c12586071daa0a3412682268497053477181591dda3b5411b8ed90c1a092c04780a91dba3b9c113828d088609360bf91b52951092e0a68ee302b23bb411b8ed90c1a00a47778ed5000e09341278edd04963b9c0468ee50886117c1b58eeb076e4504486424f829a001c046810d1dcd09360a68ee302b23bb411b8ed90c1a08ac48c8edc8457053477180291dde3b54003824b1dce0234772834b0886117c1b58eeb076e07442d48883246a20b444e81f708d204d4948803100a105360ac80291dde1bac76e814d1dce540c76a414d80523bbc22e81728053056477680290c0e182ca8a40299dce00a477181591dda4e9476e80a90dca0d2c2288ed5000e02340a68ee107ba3ba4895889d246a0edc1dd836b095a38dc772414d80523b8c0ac8eed000e4e9476e80a9011a1b941a58ed502f211c491a8eeb113a115c7b18ee480531af401481591dda3b9c3728ed508b63bac77385a902b20f1c57f8ae9283e01263df814c8053001c01480491db23b5411a8ee704c2111c8dd404982b23bb40248ed504563bac0e8824f1dbe184c76e82e70dce0934482424f88a605647768ed5000e0cac014422b82b23bb40248ed5045602040e781cb1dbe3b4c72686c48457056477680490c263b7417386e7045609360058851109a49d4718936f1dca3b5c1bc935884570b9c1534227851a110c306867b113a48d493a8d4882b3089c1158edd29a605647688ee71daa0d2ca4d823d888607340a18112845708ac11e8eee84573b9c76a80070dd6092c771822b1dc908f61ef8ee11dce3b541ec8ee308e208ac775824d1dc90566773823d1daa002c0038d651ac205640e881cf0396) (ReplayFast.packedGroup 6 0x1f224fc1230496087a238c4e50ec911b626f810e88a715b40e3444ba2ee515220cc3f31a790ff60a78c0687f71cf4163918710f10fe6911933b024e4a521fbc343067a2cc21e8c74923bd0ee60cb819d03c614f200fc44d003d0ece77a8fc48033006401180251d850e062118421214d0dbe07b80e510dd0db63c688e4869710f42b0841908690d1e32f93dc82b3091c0ac432b90621c542f44329817a5202190c7bf1c9104761e083a507a6047400a431f8172066218cd05d08423c5a038c03300e10b9e18c82e70a1a13d467342e7863215ac173850d18f90b9e2b2855f063e0c64173832107e21434688850f134a15d40f78c3e86431434680431f92ba0c66173855f0aca0c646858cfd0a1e26840f78321118e22e418f830b181a21c40b78175295a30da190c4dd23aa0c7e27a8ce086330c7c2b58321093e143c4bd830b061a0c645ec43218abe0fc4190850f13210c861f8855f093e0c8218fc5650abe15ac173831f0d2e1d1424f832919de13d42878ccb133211e41868bb3068e15340ba832a868f159419e832ba36e30aa194c55f05ce0ca42b2856b063e1d1424f85470f5e1ed426e84f50a1e164c62a8991131e11e496090e1226206c423183431f0e268c4af82ad22dd0ca624f8329061a13d45d4830b231e2fca194c1ef0abe4b04190c30d175a0c2c8c78bfa863f316463184f50a1e31444bd81ef25810c668c78b9485cf293418c8a450b8e15942868a510ad6285c2af8a3707e229042a387af0f6a137427a8a2d08f215d4870852908c61af41738a4f241e292218cc5650a1a29442b58a170abe28dc1f88a410a8e1ed427a935d145a292423c85750b920b9c29443158916122489b43118f7e0a62187c7531b464a843a043038a0615fa175c58922e50b9e272875908f2444c2ba88bb121622cc3bc860909710b962758ae0855f003c11142a98d5a094c14342a788c61bba151c381082d0a763df922a85331e3c9054295823e0b14a3942938f821acc1568706851f180439e82dc84df0e249d042638b9e195443b4261a95636ea128c2bf05b246bc10b81270029093e389870f0ab24b42126c239049700e401781688473005407092f084670afc4c3423187924dea116c013002203fa115d3a3045613bc2788c7e84574e8c66493a309da321a113c57519c9085610a89971306137c4c64215842a1d8c4bf421589d625f20fec1fd1f5a051475e41fd82aa050475841fb8e621cfc17f41f98e9a1d9c9be919929a20bfca038d6d252507763c794db0f9505de15c86950682083c194824727e206ac16a417386861a9402b855b04dd05663499350829b0e747b541478746129439d870a827f1adc30141398f82452a099c72f0e623c52095c4e1021f11d41c48557092904360f4859a818b1ab4129868c813710246ca4099842e03f416e4081944a15642aa8c9c80b71aac35c805480971ae464540458e7a1cbc17e4043814e00d4039924d0ade3a241594041888a025c20f852502fa207440c87fd0fe20fdc002805a807f1ebc0e34029846a08dc15994b122e200f48c7821e803f0da4940401d886a1ae48b285610879002e36b86dd08b21a32003c76b05fd000e3558e0e8003000417080410189000600f8ed100523a4476a813f0002000c047800b000e007476e828b051e3b6c76f804b008a1f7c4ba8ed2803b010476c8001003e3b4400180291d22002c6b28d61046e010c76f801d1db607f414b8ed71dde08d431882ed007d00760218edf003e3b440148e911daa04fc001808f0016001c0228ed31066005c00e8ed704e6513a021c0031dce010476c801f1da200a47488ed5027e0004041807f011e0a742be8eef00861f7c2c08eb6808b0cbc94f9263033e158c03040418002002c003829905263b7c76d80411da60cbc94f9371033d010600f8ed1000600a47488ed5027e023c1dc40018002020400f8ed10006023c0148e911dce541c9d68ee3088e134a01fd277008a3b82000c01f1da200a47488145003e3b44118803f1db2007c7688003011e00a47488d850002148a01fc01f1da2000c04780291d223b540e68138803f00a47488ed502aa007c76c8041239e026c1708d391db6000c01f82ab04aa007c76c809b05c201044358ed506260d3c76f81cf2839007e00f809b05c201044358ed5005235946b0823705e60bc41308edf01320c4c1a3829d1dde18cc3e68623097e0faa04cc0291d22000c01f8ed501360bcc76f80990d91026e04d80c5846a3b6204dc007001604ac00f8029013601048fa8003007e3b54773801f0956023c0148e910016110c95892a707763bbc77286070c1a3bb436c8edb0526183c0e8810e813705b42628ee280831f7c0018ed5011e00a474881550095007e00f803f800600a4055401f803e3b8c0058007026604b487c813505c2000c04780291d2200fc76f82f31db2012c3ef91cf27be000c044809a807f000c00f8ee30016001c099812d21f20b84044803f1db2010404dc61529863bba020c003011e0a6476a81cf1add00fe0018ed5039e00a47488ee70016001c099812d026a023c11b860700823b9472889cf24da132200fc00b000e04cc09690f9026a0b84001808f00523a4400f83cf1dc23b9c98588750fbe49b477291cf296a08e4303803f1dbe420476c84c3139e3bba01fc00b000e04b400f80291d22))) (q (ReplayFast.packedGroup 6 0xb1c01782411e7608dc0d28531173224bc072822491db0be405c80ad002625ec0bf81cd046a0b841ee83d3005e0444908882b11da43c480b85ab180e07cc0d08f2d014a09040388915073e0892476c0ad039a0b840888811110e028405e80b9058e00bc8e88443046e181c1dd84b11d0a23b43e6898d22221fec14890b485f305fc11a82e112f60f741e9946105f21e4c3c88e851cfa399c9508cbf0286110c11b860713050be601791d105f225d24c1c97d1106457c40b887d205125f61dd922f096243fa476c1cd088608f490480b320510be64c1823482ff08d44bd83dd07a600bc8e8897d02fe056c05b82f90ff639044ba417f930e073c1a2802f23a236dc7ee8fd111da3ef422180a10ff608dc09a86070ed64c54627946103ee3f5c0bf882a930f00bc8e889871b6e3f047de823705ea0bb43fd9277131b02f40708b99044925f611a897b07a600bc8e8809f12fa261c6db8fdd1fa23f04221823705ea0bb44c680b9017a3e6c5cc87cd0396088c7f4825f0522481a4c6cdb724ed261e01791d105e602dc17882f91c9e49da4bec235005e47441a2897d016e0bc417c92a124ed25f611a802f23a225f44c1c76b046d25fe0ad80b7242604b24bec3451b6e4c54627897492f708d41ee906b07a641644bd815b1f5e12c409a9065088600bc8e8823705c237dc303876b0776220c8af8115015a25d24bdc3d320b2419422183dd20d637dc01791d10ff608d4028904105c2023c11b876b12ea02b416380b7017202f47d78ffb0f9a12c40e99073052249924bad277230e0b5c112496792ce25b601792f092d312c408c4967a78a173c1e985fc92c70d8c3d6828504ba13b44728e0f06f218da4aec76b278a173c1be88e4800f02a411b80b5000d07760ee92a0926b031422c8e46924b0cf419c89e892431e3461d491f990a343467184df1965076611e900a83ab07540e981cd03b23fc20eac91f039607547d2491f9f2e3e4a48ec91d1f62072c7ce491d83a607347fe491984a62492489c7050b79243600a8237046a122c5cc490788b208dc40d848b0f99241632a93c48ffb1ff4481ce1f1b890cb60f0832d1e2523e63a88d8691db3f8c2d58fdc91cb00b4a7648cd8a562a0a463c0df037d00c601883b0918b527c2ac85571429230e5d484e1174123061a18b2a89c72304271896d09c225a2271c4e309de2fc2460c96717b613a45f348bf888e3542132d0951e76099485748bb810e07946dc4899913206fa459c1bf038e158c65f489b87221baa44cd37103bd22563a082db017a49da444ca8f153213ac54448818f7e159c3838439014e2202442c5570712505c137488188724ce4219487b88b2206a43bd4e30e76458a2c1c2c70b0521d6287814c90e7143c90c48718d364c7a42bc4630de902ee281812302ce215c24380bb060642ea435c6cd15d5219627587d490c332b434b8c4490bf0f243f340d1926e4bec51380d11741041e0098011020d215e0918167293a00b40834855a0161ba48154853970a282406d8c1c81a7214c73a80d301a22e7a429c983126a036c4b14851944e155464f484f8d362e42426cc430d263112420c73d058e2ed241ecab710731a6c55d48359a561a5468f482f93ce0ce41a08a04903f0d0419e8b78818303049b2481d940220744f043b98772150a40eca01067a2dea40cc75b17e519be07180f3002907ce0e581f28b4b1a842d242e78ada0b9a181c7690605113e227866e847b028411e4817828644ca407c4051725202e34c92f683eb111c0fa405983aa0162284c5650a1118662878618900f02a405a47fd8886353a3f9c2750a591fc613b91948fd300bc11147e789f2537a3f2c4f523591f8e3b88ba48fbf1aa46c941df83be46fa3a4c75717a51c863a487208f8f0b1c89e47859c3a2fe22bcc54b0af11d9635087848ec71554530470d8a1610da25ec00f09791c162ae88608dd715848ba42438ace090a36cc039002907ce04981f2808709ec02146cb8ace17043d684328d93048c17c848c80c30cbc65f825501720182023c1e3017206f40234529853614a2363c73127b51b1636883c729751b0e2b383878d6a0e1a260c7bd09811a161ef8e988b13171432384e10b1119fe2a9838909d6471233ec56d01de143c8cf466d8aa63aba236c5c508da1914386826e8ccf1ad41d4809510f21cec8818e79285d195e32d937c8ca71f0415886af0c9f197c38345898b124e0231ac871034e47521b8c3ed06e20faa314c7c12735186e23e82c88c3303cc1d284a4854f1a7415346178b9e536c31b46138cc24e0a308c74925a1142628484a28c1f0e4c25045b5920e1de22d7c54f02ea217a2d2c55728a513461e4876908f613422d1c74f270916460f0819a8b131c342f44581914e39aa14ec751053915fe22f8c788afb196c5b041938326088a2bdc65326f9153606d93fa8a7b083c923453b99fe05d452745399a4e34bc35f8d2c8a631da426b452f83ca0bcc519452988a218544904525a92e03c48c745238b2245ca282c34300ae156c894827089db175412e44d3873e1c2a267c4092776122c080803b0066385a266cc8909de263a265c6dd0d0d13262b584a0898f0ae419c82d4898708dc18041b38366207c8ea44c1963e0b6225fc33502c506c645f88b9122e231c0d885ae89730afc32b44b3869e0b148aa407d8d52) (q (ReplayFast.packedGroup 6 0x7ae39a92870c6d077611a802f046e1dac12087fb23a249dc0a1cc4f0172173c111822501d219c435c8285295a13b208cc1f10962050c08c8f6c827b04f40f840718882110c7bf8f2921be41440d783fd257a1b0202cc2c7057e461c1124005846e01641ee8071073e461c0028de101be059a09bc6ed123d001600283df005201c4017823507a604542fd8395073e104467d862b0f061dac02c804f07ba474417f8d5b27c604dc4728166800b00bc1ee83df00b208d43b583d3022a01c41ca91870a4a087c12f85fb073e104431586bd05c204d48e881f7118e07cc00288e528450016370860722764b5428f81dd000a118c578400590921e4462c81eb0356202440881c924aa221c002805d1af2113c6c041eb83d636720fbc2f90f5249c498941f3805e08d41ef83d3022a01c42fd8395073e104467d91870ed60b843038059009e04d41ee82ff02ce356c4c691f91092147c0f981f7083e11ac44e9235242248bc0d58dac83ef37ac6d78e6f112239720f9cd671ad635fc4488d7883e3259c08841d5a13e40e48038f250b5607ca0e7c4e109d62b42020c6ed1f2a1bb47dd8f4f1f463bcc7db81a3008101c601783df07a600a411a81150c561e0c3b582e10c0e0164027813507ba474411292f105ae466c126889505fe0d941c8837306ea1e4498992d51ab601c42988137109207240d58d9d1b6636d46cf8dad1ace07ac25681a5145107264089211110e20ac1db8de91cc235e46e681a5180d06ae43e81171ba612bc6ea41378f221e3c72f8e771b6239b4258877714f904563b593c50c6e08942eb852481933f547e7836b288102fe221844708824392057c23d21490166017815b046a4bc408d9186804302fc1ee83d3005e1fec11a805104820b843b5808f022a05fc01080c903aa04dc0ea80af1fea4184829903d1e2e41140d5813d0962016493c8119206a0c4c82e814fa6ee0972064c3d307ba02fc08a802f0ff609040bf8021015e014404782350ed60b848e882ed235649dc064873b0c6e241c0a78ff520c2414c82e81d312d1053e0e681378d8204dc908882b25c207c2010cf991fb23bec7d481cb029e00820bfc02f046a1dac8e8907d05e24a8493b80c317324bc208ac241037e08d417087fb005e3d847b78001034a0454a638f52822b072c7c08f89021602cc2588143023224bc7c28531090e47ca05fc0bf046e365c01791d1046a4bc42fa82f8817f00bc8e880bf022a08942fa8395230e031c11a8ded1c6608da08ac115005e08640be4115814a4f6205fc0bf07ba04543f493d902ce461c06383950bea02fc1e9802f0ff608d411b876b278a0724187411587a600bc8e88235022a0d1411b92a10ed6073c31582f9044a0afc0bf41cfa78a25b208ac23505c2097c05f811528461fec1208fb90fd63c9a08ac23505c202fc1ee83d3053e045448381c91f7e42f486190c1015e07344b441c9846e18ac318802f23a20bb4a11928702ff1d040639276822b0f4c132896c817f00bc05f402987ba00bc0bf811503923e2c8838fdd20ca053c0149023017f02fc8c3817d844a02968c78234805300bc832907d218a073c7c591d10346008479d80a5048205f43c0882703e2027c857827b005105f60d180b1039e39f46ba817d07ea425428e8313046e08d427686c88043068c05880930042200c2cb8d68839305fc11a896d11da08d411b862b0c0e18c4414897b07a60f740bf811503ee110c01791d1072a17ec1cf81c923fe21048c38c8f121a0be42468f571fae3ef47cd922f014621fc92a89831dfa09dc19a4983804206ac94741c98bf60e544768235046e18ac414897b07a60f740bf811503ee00bc8e88841230e072483e80c3254238ca0e4d187072a08dc3158607088636dc7eb8fbd1f6a323c48682f9245e028c1458f9b246a48f40e494e108be16724bec6e9123d25ee0bf890711db08d44768236920f0dcc01791f323a2116411a8e1519f6241c1cf896c8823104422c8520905305fc11a802f0ff64bc41ca9205284507de87590f11f063f4483e9059217e02840a785ab039e07dc414925512f602a4014827b04be382c796497ba98e08d24bac4470dd211ba08ac115046908be22892b8822b05fc1ee83d3005e474417081151f16441c8758e7d027a12c411792f1102217ec1cf8887254e43ec8f98841120e09969e28236822b08dc13283dd0c0e25d422181151022221c4bd83ba822b0b84132817f07ba3dcc83580af027a12c408a497b896241aa4bac26507a64162208c4590822210448642f9872a461c0638e3284cb05fc1ee83d3005e47440e68265046a0b8417c91ff046e181c476862b12f61b044089211110e20ac4ba90f107fa06840d78f2d04ee4a324bac607088625d422783bb06e61a0c2588e33280644324bdcf8f1f06110c40b896789624ae217cc3dd021605fc17c81670ff50be611a817f05f2463c9ec42f987ba08d4085817f005e25b42fd896705f125d6221897c92cf029414248ed8ed605fc1ee83d3005e4f144b3863704461ed435c873b0bae128c1d842f982ce0142132c23507a643ac1ee9107096205fc7c58e571022221c95390fb02160b840b387fb04823cec11b87eb0ed6097c132937704ad05fe1ee83d3005e25ec11a817f02160be4163814111da441c8758e7d096225d44c6823692eb02e48118e7d017a) (ReplayFast.packedGroup 6 0x402484d8f2702820e040d2892a89db1dac2ea891903ee13b447244d78052042c052800507c200bc0b08051046e055c11a876b091615dc02c91d105ae0f5c3fd81eb08e2088c12080210b3e097c04482e10db6135a276cbf52535135e303810b0c6e24742eb886f082602b427685972032432c82d84d71e5d165e22494cf110648d48af889d0222050483390430cf641ca276c10b123a433c82f8f35203a135e0a08025034a35a2245c02f23a200140528161046a014411b83e102ae0b5c1eb87fb0ed607ac014810b05fe11c4111824109160a14257876b0baa08543a0849d26fa146a257c34f04b912b60a08c54891b05e443f923524aa22746e28f631e65113684e8f2b21ba414c148844d039a37f2245c0a502c21fec3e8447187c24c8c4ae91710d5249ba234c6e70dd24192221c76d09ae4e3439b873f04290296052823688831d6440c405d804a110420f846925660172208c09701423c621fec5070aca12a21fad117094d08ae1b38060842b2f5c994417d84560852057c0af2085029601780a50caa05f21eec3dd0962247c25790a121d21ba487a43dd87ba12dc882910f117e42ca1eed0e721e622fc84f43b389621ff2052c005014a055a014c029046d0c4e35f8b06822b0a9411a406188a248da014c313000a01840ab8029005e08d408a83c3292d0c4e189800500c218cc1f14313800a01840ab802902c20292152c76b033d077633784a4833f0afc17f4061846e00a402783e107b2001401791d10c0e189432d86550c3a188c112819f046a4bc407080f500c215cc9f185bf03ba0a947ec8db31f9e3f24222836b02f23f5491a841d113a11a40508faa854b34442b982bf05fe466c29281f7054a28ac65c834f06a632fc60f808d02ea11846ce8142854b138464f41dd8ae607742d3932083bb0a947ec4061846a067c0178655044a00a431282bf25e203d411186230c3a196c32c83e107b200148e88061062609ec0f981f70b2607721bac75908e10c4e017865504460c4c3d6837384fa0d8a189c235005e19541128029000a0c4c21a843d0f520dae0a18524862700bc8e8800500520f641f086250cb2196c32a861d0c46088c112819f046a018415f83130a4a07dc0a1878f181636d2189c235033e00a4038c623005e19541128625057e0bfc30e804f07b247441a981f303ee4be40464061857e0bfc8cd825f009e16fc89d81e90e8211cc29b807104e609f4021833729e6451c6ac835928064f2c2ae8061061f449417cca1725e6304c3a2833d0b5e3162178c33d119101c612f913b0b3e466c30381350a4a02341b28143087e1b2c6f0806100e23ea47ef8fb91f8e3e6477d8025123501c6038809701423bc2038c07108d2227444f9235105a0edc0ea8fc31dee380c7e641f78f2207da152c5a91f55099688b948c840f1ba44ba82a5114107de3a081bd891606f20f9c303090a50f20eecfe11fb63eec4be8fe6837b122400a419f805e1954014815b02f905fe2758aca805300bc8e887fb046a090411b876b00520bc40bf86550c3a088c6b891fd12fe22c4472417f846a0bc401782370ed61fec00291d102ae0b6c05b897f002a0f240f588b0805308d411b86570051055e01782250b9e22d20a1c37f24e503261e181570029018677a83b301923be2014c235005e014411b876b010e4744014805907b2195430e8623044a0afc16d82ff01724a2ca758015253612240de8061026f496c0cf4059846a001402c873d057e22d202cc235005e08dc3b582ff00b2173c43780b91ae101660178051235608d411b876b0112021c00291d1116a1d0416d80c7222e23941948101078612241bf81bd07c618dc030819f1046146c489941f1aa900a611a802f046e1dac12087fb000a474401486230c664a1c31583e3116a0afc3e6911705b6313c19481012302146a014c02907b20102014c029046a00bc11b82410ff600148e889050446089412f82bf231e47dc02c929b038604663d783628193108c7e940718fde1fd491a88a3076e11a47e785ab1f4d016611a802f00a208dc3b5808f011209043fd91d111ca18742ea8fcb1fba3ef477e8faf1f363fa402c80250396111c14882068053190c020802880b3106c77a84131f8a108c77c4041846a00bc11b876b0ff600148e8862d078622d467d91f711ca0b6a014c643046a00bc11b876b0ff607ac4828e07044635c417f8235005e08dc3b582410ff647441a7896280431ae48a34005805e47441ef83d3000a1fec11a8241046e1dac02c81eb24ee050c0388005046a00bc02882370ed60f7c01491d100b20f4c3fd81eb24ee02b41bb860704820f74010817f10da35c42ee85f507464f140fb890d191e241c0df8823026e513c8c7829300823f847aa877701a501062dc811903a237042d48d11008232140644137805e014469f865324dd04667d181371f5501c60028235005e08dc3b583df00b20f4c3fd81eb03ba01c42e78d7080e30f7c017800500a208dc1e983dd005208d402c87fb0ed607ac0ee802123a249dc05682e1048218dc3a08c8f120e1204063848b12da208c09e8071023104f608581cd1a62076c7fc411987ba00bc02888230b720f7c4368241037e181c3fd83d3023204f40f9909f2152386485941f3845624b208cce650232375a09ec6ed048206fc01780510ca626fa08cc13d0231)))) (q (q (ReplayFast.packedGroup 6 0x89407080ed012e002413d925b06a6065c00f807106d624540468e5f062e06aa038c0290082001c11a8237022215cc2df810b00e1007e0ed84b72a46113a004c09700820294017811100ba08dc32a822501da03d4311861d0cb215f4303823505c20bb417a80070ae616fc1ec802902164f8c0ed8135004200148e891f729d606a41eb891506ca02846f0841b07ba045c40488111116221c227800921ba027c864801f2119028632a822501ea188c30e86590afa181c17085730b7e042c9f181db026a474405080af001207d40308465123e1042050cdc10caa088c12f860703b604d404f81eb040e02cc96d4097814a00bc088805d046e195411186230c3a196411a82ed05ea001c2b983d90082013c8e891ff0fe24e5c13c81a9039211844bc405d822200a4085802f046e195408a8224801300240518096801311140ed921b2032055c7f986e9227d001e11b805d0d7a001c20d811107b202940208135004200a40858005005e474430386250caa187411280ed05ae378405f84470226073405081d903021d0400483d704690026003841b00ba1af401791d1000a00a40528021008204d408883d90c0e189430e8655044a03b416b8de1017e111c0858113039a076405087f92436476c904888700120edc809841f1e0506068ff93130fa608d4059818083b30104052802f0222195411280ed1bc20b5c30e862507b204d4010802923a206a448a81f70f1e4c4c6058415035608d2089c1131bc607cc0d481f72276164c6f941a98e820dfc4724113883e107478840bf8836044c6f6904920c61d0405f8318822707340898f2b298a3ce479b8d7d09624afc3a080b30a6e3c12089c1cd012606a486890c908a2044a0d4c41b084208ac8748e5f21ba1d0405fc53508ae467202ec007083604441ec8041004202940148005005e474411b86250caa1874311822501da0b5c6f0805d1cfe442c88490ed20ce435479e8741096207341b38093084206a487e843f0a6a467202ec05d017e08f486c84231e8502fe86584231e5d017682784231e39001e08883d9008200840148005005e001c02e8235017e08dc04fc6550c46089473f910921da419c85890d506d612c40e6809f06ce43f422481a8817f001c02e811107b202940208021005200bc11b80af85c204d408591d10c0e189432a861d0c46089407682d723ee1d041b583d7017e247405780a303b24404872823d20bd02be05790b683b3476c90488870166533c80c41c98d0e47ea02ec111014a010402780290216001401791d1046e08d4a03857d0c4a195432c8623056608949cb825f04f609f492d80ed05ae0a94a7987cb06b21d041b58d5908e610d49e58071224a157417c400782220f640528041004200a4002802f23a21af411b857d0c4a195432c861d0446089407080ed05ae076402e94f306aa08d4003834f06a6065c1a9834f04f6111c12f82250d7a04d408581f3049a07dc9a681c9027a06aa0e4c3592576164c22b87410d9611cc9e5830e83570d94170860708c2050c0e481aa86ab0b5c8e8823503eb111c0768607026a0b848fb874106d60f5c0fa83550776533c0bc84b121990d561aa9013201a0da41c043d7a24207dc18f4381888e055c7ff9013201a1ba405190e286ab111c0e980b3117e482404bc0a12071017622380a5005e044432a8225008203b4070822304be187432c86250c0e0f640278135004200a4085800523a247fc9cb82350fe2239417082a506d60d9494f80710b3e07d41db805d03a602cc45f9209012e3c9202ec1572026403478180a300b907d6441923522be227443e81f502ad0766052802f022208dc32a822505ae010407680e10446097c30e86590c4a181c35e83d9009e04d40108029021600148e881d923fe4e5c11a82790fe2239417082a506d61a1c1b2929f04ba0d54046843f040e0edc441915f10fa407c40b8ff4840f113486441eba01e40247828dfd2035076630386bd29e607640fb931d033107660ec81eb03a6081a0f5d01f200640548078dd1096211443a083bb280621fc0f5901a840f02cc103908d2192397c3a0940321ba007c44692111085081e22892bf096239dc86890930e820d9ca0183b721ee21fc0f5c88b003d0766874910521a6408409e84b127aa02cca104157a00e07647f74111846e00bc02080a5000a055c070802100b100960128d68815b156c4644059802a0f0c1f14041846a00bc02882370ed6023c04480a5242609043fd80210052042c00291d100820f6432d86550c3a188c2218223044a0b5c17f81f723fa53ac472911706fe0d9402c88230b71016612f86230c0e16540be80ad00b242cc256903e80b30164877910f21ae1ba4246405983b631540a0905500b241b2056d061095a441202cc29100c10106010800500820f8a010c0a5000a00bc8e883e107ae05843fd823500a208dc0ab876b05ae07ac238822300421c046f386b3281218ac3e68215093a146a010c02f23a200140528161046a014411b83e102ae0b5c1eb87fb0ed607ac014810b08e2088c12f8607011e022417092130482122c2cf85770042016427684d70d7a18dc2eb886f06de104c0568381040e11a40e6846f10220504088446f888e221c451846f0dca428ca6790aa88d340ec787805d206d081e148820687030e04a60904908d20c6455d4381a07a) (q (ReplayFast.packedGroup 6 0xc344ce47818ab63102364c64311e60e2c2df845f009118de00780728a471e047c644b58aae325206ec0dd064f2bec3238b02830f158c0c393448547120c29140dd8cf61f043e986430fe20d4c1c586d10dfa1ed447987f10cf6190c3e9835307161b443e086fd0d621ed43488089069e1b241a2872305261dac1e383030c6e52c42e18dbb054603740b78327096a491419a83e68547164c15143278efa282c0e78bed25e61d145678add08ea23f441888e925a2219c42982cd064e2f0c1238b1a8efb1df419f833914ad142e28592488fe336ac33d46c98cf61f0436487ef86a60d7a364c6430cf61f043e9876b07161b4437e87b50c86143c1e386c90c6d1fae23e855f0fd30ee405c85428fa719ec3218293238e1f36a578dba83631ac40d888808f9729145ac805718d51e0662a830d00111df6536833b14a51d7e52f8a748b33021c0448598836b021c0da47238d4e1b3437e41258ed60bfc092808c8e431d443c8847d0e811c463a891171c6512d62eb81c7097a03ac437411182220f9a151c6d1078e12d41518636896b1b4425a470f87420d2a0e7c1cf0e1d07160e28c948e1f2b042728ac28ddf047c17d46ed80224a6a373c3eb29160142372c2bf025a02dc16d465781fa195a365c56b0756128c25083970cdd0eae2b5847f222e19bc1d584a88d931cec2eb866f09451b062ad8940891b0a0c24682848d672c4c5e1468b8f7e1ac437e44a78db2129a266c4cd09c213a44c244f18da20f1c31d44bb8976332c278898e8977139425d430387921db40918503060651ec9c6848303f64f4431b444f858a0d3c22794ac833b02e40ce467f858a0d3c96c94ac8cf72bec3258b0a88a703bc22946718d4a141232bc0e9002918ce2ae85c08c63208c2df462b858e4c92312c51516e517ae2c3942a8bc7154c2a88c408bc31dac31c93070bbf0f1c36d45b18f8e45ea2d4c3530119169e6a385591471165e1948c608b2b1ed42504589890a255a2bec0b9020115de1a189ca8a6f1efc2b385c08a6b448c1ab81e9285513b607682df266e1fa40b644d781da0b7c99b87e902c512fe34a85ea896f103c343446b81f611ac9e444b180da15bc0e144ad8ace113224ec6d30119115636991f108aa383a246c0350449122e232916888e315d42d8446f83ca136a235c0fb232511a60f081c088cb066418f82af2379113e94982fe889b1ae48a5444987e6391a223c47509c22cfa222c3890b1110863a98298883b370c2a041a98352177c2f1872088231ae490641ab8aae0e240d587110e26239c9d043dd8b4a50a20d8c06f0022454a0d6c56f28f9069e2ba81ad0faa465c45281a7107d06b60d681b111dd0f5e45588d527210cbe8bc84c6850f1ae4036828680bf52940ca911d08121a9c19784190d16356c02f93948777094c4fc80c48137026c19794a481371aac204809b0d1617546a243b3a23a4ffc39d83b2876f032c8db43b38ac2102404d94d90a810e060de89d500290dfe1f9874086d31ab43db4355896e1ff218cc0f71b9d0c5e3df86fc861f02dc09642f9a23e04b217ac10105b50b5e75981551f5d0a960a281411d7d0a2e41d835684cb1c3c38b93e8849b11d4308422f84321adc722422b8d6a07d2103c6ab03eb159c8a741c983920b720f8c6b1027107ae15981db8f860d8a0ecc51323310756105932e839b157418841c98e7e129a0d7c06d0d720a220d5c6a10cfd06a62f092cc83471a842e29404830303ec8c9910282f31a4c35f86ee82ef153c1b641578b8a19142f441178aca396208ac7470ebd044e46788d910ce212c4318176817f11f488d40b386760cf44e940af8e7a1ccc66340a5a45a027e39f809e8147499c25f40a1963a0d0c4f6409f8c32525c1c98264812f1ad41d4856b2725020e06381c080ff19841d1850d0efa1eb43d7921e80f719746e4405d8e5e1cc42868f148083143c0a340298e4629da010ce051bea06bc0d18efe80132e245d940078fbe51ba002c02f23a20014014810b014a00840208135009e04441ec800700fe020c11b82350c0e189432a86590c3a188c1708223044a038407682d7054a0174051800904f609dc6f0891523ee106c1b2814300f6025c2589523076d025e04b90a5052e422204bc28b0522424203dc08300f6025c04f909f0516423a04bc883246a457c44e887d10aa11aa004c02f23a20294020811107b2001c11b82350c4a18743118655044a038407682d70052042c15280a3004204d4027865900ba088c12f82e10c0e020c03f80050012025c05090f321b23d0c481809e81430284059887d03e220248658f2f24aa3712050d01920220ecc7844097810601fc14b8291014202bc05f84b1012d02fe80393971ffd02be059887d03e220249089255105607549cb8f231b8a422a050c0a110fa204490888871056027c0ea9397211d028e8ee83d729d5028680593972009027e0bc94cf2199025e117811680bb0b84303808300fe474402e94eb07ae027c14b8291012e4e5c84e90ad00e2402204fd025221201c48764097a126400c8468071816607c202ed1ff0f960a5c7164009808200a40858007046e08d401781110caa08941528623010601fc002836b0f4e1ea48ff87cb087a0a5c0ec8e2c800f04441ec8041009e04d401080a5005200bc003857303b6017411a823705c2181c32a86230446) (ReplayFast.packedGroup 6 0xe406e86390bf60074253801b113b14540b646398eee1dac30080dd264600f431c91870c86212406e9323018703741ca876b0036007432180c30f1e1e943d4889d1025030e06e85cf0ed61d3c7198c4f0186210e75389548c73180400d851501ba4c8c1ca803d19f6173c3b5874f0c862ed43bb88428c03180406e864302f60e149c786b50f6a1e9c34885cf29ca4f743b5801b0e9e098c1ca8e3319f611cc0fb9187042a453406381c122d2228426e863891431df45a793351fee4b3244fd38f0f6a1eb40bd93dd0b82227614985bc91232abc2ad89b0911b155c4d74639a71e1ed43d685c08c030374321938f0f4e173c0bd876b0e9e18e22cac6010c0a1cec2ca417f82fe2bb2147c6430c020a3c2e98656910f1adc5da488387a629fa04bcd831066025a43fc087056520ce397873d098602dc09681e5111520b64a6864912a120a641683e68037006c401c01d0e232c2c1e9c649160505a63c48b0682531d5c58140c9a22a299a00fcd230d322d7200dc01d01ba190c3b585cf00360e8c3ef8601003e148c06e86430b9e006c1d1860107ce0f0c9ae87a70e22087400e91c7003f0e8c32184a70a1e0fb200dc76b003a03743218129074e007c00d805107a6212404481692789006e3b880dd003a044400f851b039e04a41d3839519f6173c3b5874f102616c43b580dd0b9e1d3c09483a7072a00740888771003e146c0e78813002a313c8c780dd003a04443b8801f0a36190c1f5876b0b9e1d3c09483a7072a33ec0fb81cf102638cc00a80c3189e0324170801a803f007406e8111039e04a41d3839519f60e1438c85cf0ed61d3c321801f109217fc9ee94e51b761a443d3801503ee38cc0638b43169e11cc8b488868d93457453441498ed64dec2e7814882d34f7436d401f81ba04a41d383950b9e1dac3a78015023605a406e876b0b9e1d3c09483a7072a33ec0fb801d0222164c00a811b026a181c17083cf003e1dac06e85cf0e9e04a431cc3a7072a005462785df8236508a094c0dd003a04442e7876b0ee2190c3ef86010252146c1f68523805e0144002926f0c7104a600e80dd0252129e32185cf0c021f7c3b5800526f605262ef86388253037432185cf0fbe00742f080dd0c86173c2fe87ad02520bcc1af41298c860f9c06e85cf0bfa1adc30083c30a4a4b3c0b141118b9e1dac32183c926f602748c381290c2e46c204ec1110c01006e2c981490a4631548138fe11d9a441400d809d10650a4e1e78616803b190c149801c833f13ec106401d894e03743578643003a0c5ca04829f0ca609848c78dbb041603fc05b80e5017252b40cf823710060bec26983531a9a4bcc333c74516c6135655f8a690a0a270a0cfd18f0d5e098407f80b70ca61dac362808d06a6067a253c0dd003a199c253808b0d92471a262c6af0c86502400783a7291622441f385150ff5129e32186af0f7e36fc63c43af875e190c04a85fd0e76129a1fdcc7309ea157c44684d482531d3c3c785d1191d007632180dd0d5e007404a882902510f1679f9027034a41a207fc643098900763b880dd003a04a435786430ca6098407f83fb0a360f14262d1871ce617f21e2c7c10c86004c1e243fb84c2190c2928883072a21e207fcdbb04c2194c32183fb0eda525407f8051226e461c1e083e6878b227c3734129825203741d1801d10fd04a6262801d0ee2037435786430252022445083c50a361b9c3e083bf113d0f1632183c5052638bc8d4889c9143022432180dd07f61abc3b886050bfe22441d383950e5e0144093851b07d61f0444fd5130df9049e09384c282534cdc00e84c50ee204a428d889f01ba194c32191a9079a1b9a44fc0dd0d5e190c9ee801d0f8231e244ec64326b222568c383e691231abc32191870c0904a606e801d0ca61db44488129011913f6a4484eb09f9224632183fb0985209e1d1850f104d22360f488bc911708dc02247278a061c9a377c3530ddd131600e80dd10fe0e9c44184c525c5221e3be92cd159d220e401811b1ce521fe99b86530f82190c1fd86af0bfa2cd4397880327b2205c6d386fd10fb11741f3401d81ba1abc9918b8d072a21f4783876b0c861dc406e801d07f61d3c2e786af26460e9c43e81f7177615c436286af0ca604e40468353254121f632180dd052621b63579323074e087c5c64855982a139460b40858f4a02148f4485381be3462424c3d3000a4dea421c11b060200140b4c813189e05a241fccc51439199e3579323074e2e34262d337043d007e3e48805003e205200ec4d30ba61cbc3218ecb0e320fec00e913701ff463c05b84c2803b20fc269872f0c860e7c3ef8ecb0e320fec26180ff098a0fb41f18241003a4f62262c4c50a3503fe3578643012e199c07f44c589a6174c09384c526b250fa41fc4d30ba61cbc321839f1d9620fc1f680050c564d6241fc4d30c863b2c38c88030a06134c2e98719073e046c0af8015287e00d4416d4b5086903fe05b80ff00720eba415d3f5050920a66dd918f01d244da413c643012a17f439d81dc90071cf440143af8c8618142ff83af1ce5206606583d0902f08dc17e48038e5e130a345c68b0d62200c4404335a6620cd41f6481187120f42404c00507d1200e35e935a8ff30d0406d8610860b0b1418247b78aba1eda182c23706091fd600882228fe34a4c17d47d3977e))) (q (ReplayFast.packedGroup 6 0x88a095c12b0d8a1c648b88395074e00c43578b8d1776006c32186530f82023411a80530dfa18e497986531b461abc07f820b0ee2190c3bb949705b601441c59409053e199a1c5c6530ea6190c28d88130c5e1b9a1aec35d164a1a54593435d8d321a8c601434d8b4e19e4123805684db0b6416d82af26fd04ae4e1803100360d742f08643006204ac037853700360e2c14f80a50036082c26a88fb02d21d14447834d14d21d14282826d0b8e091c55c45c7861625c21c5c64305b20b7c05783c30cad04ae018801b02560d761a1833d14ae13543e0864306ba08d41a884f107151356321823504ae13c42f291768257210c0b485370e8a190c48b88ad0b8e135435994090f6a23cc8c184fb061625044a1894b02562512359c7c10036190c11a84f122ee0d7c0f485bf0d15135626a85e08d170c2c4aa45e18f820d8a26ac5c702d200c43a2829f0bc2082c26a45e18ea6006c3b8864305b20b7c39c87330e7a02bc1e483c31b46239401d80f10a360fb22e3c5c7160d06c635888811c4206c4a1945c78c861f043588aeb0da22564158808d053e00c40b48745111e0d3400d85c7041617844058a688bcb0d4471f45e19b56178455645c78c860b6416f80af25120f0c3878da28b4f006c542406f8f821ac44ac8aeb11f215ac1ce849905621b44290843d002201ba2cac01b150d15e600d820b05be2a1c5488a8f019639ea29bc01b1535129e1a1833d161d10a6287921486971e24606403190da00c2138c271069610a418489dc8853156c1848b86869715642ab830913b509c61388bcf0ab627c2138c5590aae27ba118c8910ab22232029c769046100c60298030836f351c2d38c9480a701d40db8053061226a42ad8a6e836f0c244d485590aaa29c42838a7680a7190c29b805302971c4442840758036190c4d585590aaa156c4018a8f150e141c029403180621acc03a830900ad01d634c83090cf100c601880570612294a02bc01b14a9014e1ce84992432129a018c77700ea22d4425807500a600c42878643066a212c11087450b2a0c245e189a914de1e2402b87a3122e3c7c41288970bca10a41f783f114ea11f42af81b723a500c600d8643131625bc3a2878910620c244548a7914de0e242bc812b093629d4539814b0f221da41e48503133e4d4c0578377006101d6029867900361ddc45287890e8a212c41888a911a6088400d864300ea200c2878335135629ac5488a87041e015c78f4075803601d49d389f5279a27ba03ac01b14d62a4454383890a99014e42686790c8605a43e08aeb0d7a2564158884b00361dc43a288fd11be09c41a5805309ba138c1e486e680a7006c42587c115d61af433c87450c8605a447e88df04e20d2c401807500a61a2c38d85c70ff22dba03ac92913ad014e00d884b0f822bac35e86790e8a05a447e88df04e2200c41888a900a60e142a68a6a80a7006c42587c115d61af433c87450c861ac40b488fd11be09c41a588030da22564158808d053e1dc40298075086a09041f683e70792146a138ce4b09320fbc138484b867e20ae1a189a886971f04121801b0ee2200c4158889069520ae19f834313ad200e00d8a88869719e43c487c115d61b443218959056202341a5838507a2032c45d942286971d1433c878911fa237c35887c115d61b4432189590562023435e829f00360d2c1f780751c4e014c4fa467980362a5203ac3ef00ea09c21a5c435251a4a2445d816284e3389c33c82471791014e3a287a31096006c32180af07920f0c401834b00a609c42f28a908a871d643ad8bee86c320ac14141119ae60d82061c0c3022106de2a180cb02de06da474c7eb23a5239e1f88f308a7714ec61c40a38ada455c07781c70146070246cc8a5116b0c245f248b18cae0b6a452d42514d5228e35a9386914326fc1a18a66903305ec1c2883b05be20643c68789186921862ac87f8909b0c245414843992229a2401d2cd07a211d406d8b6c8e2315642a88a408c730d444bb46178ab227ca0c8c1bd032238a2300c33d0676269a2f0c35107150f2e16c82df01e2190c05783cb1b4516561848a788a47313c08040c980ca10e200fc01f0c920322197c84d0d3a2182099c0350072071a00fc133003d0c5606e864928ae2c12176c73d0985037606e8d230d2e31ba0a4c32f106104ce349869f16b5044658a833b06862df402a89e281bb1a4c34e8c6c81870cfc19c8341165a01544e6401d8f1234aa00dc0dd0c86006c00e80c30cea0e8c28391670b2a04cc39f83ed000a25fc18040c38aca394c06e401d90060bb415f801d01ba190c3b580c30f4e1aa45cc81110292148c2fd83150bc20f0c8bf45e18b9e0272291c5cf0e9e190c0bd826305ba0ddc0fb914c8187007406e82ed0c864e3c10e80ff0222148c26685cf0bfa1dac42480c28b7b4e7424a855718ad148e06e876b05da0afc00d801d0c8636ec10e85230f4e1eb43da86a91732525c1bd86170b79148e17680dd0c86173c6dd821d0ed6006c2fe851501fe21240708d18894f45941f142f3958e192456542ed803a1c4417686430036037430086390bf600743b586a90b9e129c291898901ba18e43d386010d6e38bc25392850c8600743b586a90b9e148c3a785b11a960bcc42142ed81ba18e400e86a90b9e1eb4321835f05da1782253c60101ba18e435b821f0c02) (q (ReplayFast.packedGroup 6 0x495a017c01b01da190c92082df015e03641e4802f006a4c5a117c64301da490416f822f0586087407f87ad0f6a0d8c29681c688d7141c23544d183d20d5a1bdca9706162542149c4fb04020f2493786e6810f09ec92e40738ad201cc8a793230e5a2124a158293102501ce0bf94e70ad21c642fd80870382031c4b58072818f031c1bd9136810f0d8c18c82b301520f0c1f340738ad237e40e080730482497c043808928560f9c9a5859d27822c8c1ab437b86f6446218ac0310036134454b401f8062190c26a8315003e086476544d58e32539c39544d1861600c44a8447789ea13421e5c01b00620d3400682b58a2a190c89182b5033e007215ac643009a036416d82d9000a0ad41e18914856b18eca6d85be803b4f4c0f2816a801b006c321800d046a006c1a6800d02fe036400e87190062190ca73872b0b9e169c3a282db05b2032c0709137230e0f0c88c838307de05a441889171152225c0d48e6b159d06a64d98ab115a21d8c52e40d98c86036200ec00d0c86006c11a801c82ff0874131401d806232141a6800d0e32190ca73872b0b4e1d1400e883115b22b2c38c80310c86539c395801b1032111c10e80d8801b0034066c64b15f500362d3834d006206a43c4817f019a26fc00683c90c86006c05787690e8a20c43a98acb09aa0f2c16d8b3f042e038423b886f03ee2b8a006c031190a06a43c485c70eb6181c565800d15b106a60188b04819b00c40668af681b302bc1e18da2819b00c434a8b04801b1d1441888a908ea111c73582b5019a036489681a90b9a172c32688dd001919ae4df86491375199e28a91cc8c5f120c2c294188c531f0c12144a7894e271419d89d88803158435c843d086601ac03284011ae62ee230bd3811365169e0188a0b0c2e169c38c864b036d185e2d386490c1f183c2a885591475183e64b85551441155e30789dd0aae276a307c5590ab62e1a2fac0db1cd517960c0882b1635178e34994588b8f006c54b4459a81e192422c45bd80622c2a2d3c5a71446155464d45a78aa2156451e4595932616f22bfcc4d0d2e337211ac23500a515e60b680b702d5150e1d18b348a6b0e9401c84a88a0b143c251850f0c1e19ba278c7d51cd63302276c4eb09ca320a26dc40127291316321822e897b24548db4031a66e00c2090c12125ba4f8a25ac04f01551266323813889173d747808ddf1fd9116622c830914f5116600d8a92827325341858a9280df01bc09c41c5a97a0712225c7570a8500c622580310d5e190c1a681470f8a38ac07f80131e0d051e39e82c30263461c38540a388ee4bd2045caa50c8e2a9a042c5e3096a316a018c08b0c8600c405187bf08961abc18b8c7908ba051c262845908be211c72a801b0ee208ec2dc8051010a13ec1f3876f072a368c3a782db1c8a04042fa8c4e8117190c01880a30f7e112c357831718f211740a384c51caa006c08187bf0d5e0c5c63c814708be022c42385b900a213ec0988ea712760c2449e42e789de25320a3c7bf11e61ed42df857f062d04e63c08a1e8147028c22594110e6a1abc0a382e70272112c05186af104e471a225c031064d051e32186af012a0e8c0a38b350072195c10f418186820cfc4d340a38062028c00d8327047606041a640a38f82190c358895918f21bf41938459014510d64d5834314a90cb6160848a85432bc42758ace83c30d0c59941818ca61abc3e086431c8a087407f80130586525c16d8051017202f40c081390ae21bf463c845f08b215120c0c791082e0212084c32d03c2030608482da81473b2c1cf924d086900c601880c1014603ec0c082db02570e941c98da2814700c4060812b0036028c46c412b80620304358839d00c64c3424c89e50c8601441f3862922c9030609585470062006c32180c10e9e1abc38c86c522e22e341ca841305423c34a0487fb046a021471a42a181822e348b8839500621c64095801b1686112c25e913706120a845cb8557171503063bb801b006213b4060444b88962f442ab8bde8897154c2a88bce8183030465e812a8183006c018805508961f0409585470ee2190c3588aeb12b244d4368917709e204e406084db0a36204c028866b247d136e39684da89e321341af880303d215442a5917315bd136e1e488bb06be07a426d412b806204ac00d84ed8c86076c276823509e113b68918535056235ca26bc73f05862d921aec2d905be03dc6d142dd86320b720c3d0311d8616847d9412b825600c402a801b08960d743629171171a02341ca924509ae1df43bb801b06ba2e34018805508961b140469171072a04ac92284d7030e0e145b1801b109a28bc59d8bfa89af44dc18c8c9286bb00c402a801b06ba1df406080578d16015c19d85a686bb00c4095835d0699112e043808906ae112a060c7c101810d763e0805500360d74060d24109ae13b41af850301810d7697988fb0e8a245c456868b003619e44018595152215e43b2434d803620820d8cda306320b6a095c6b1006215bc38c87c102564abc39c82d90266088a095c0310f822bac35e871900aa2134979801b0cf2015c2d3834d06ba0cec5c78a9080eb185c5ef855513e101be2ac8557142100c6018812b0c8606c4052806f00ea0c2c3608926836304ac01882310f82190c3588aeb12b24e1c36882b1036209a226ac643015e0b6416d838b8072) (ReplayFast.packedGroup 6 0x195a422c0fd0fd5210e6cd93d2848f30b41238b5686fb0df400a43ff87fe11822a8cc3d1a1d109e113871b0d7e4c9a0cac82b0aa2109c0ca4645995e191460d46498e7e192241fc88f07a24b3446a9346906709543b2482d81121b7220ac0111d1e07dc3c784148d071a0c12d482b996a5144658471b8e36341a412c78b17f5206e207838282430f040904819993a32cc2318c46901f109c685437986f20efc265480b908a0a0a404c64b0355200e132824e8fd7445c11747b78f221eda308c74729090ee6009855f081e0ee22dbc5b70c211f1620787ea8f43131400a47999192456c9e39247071232923c2cc5f09d631123c0d29d0cf11dbe12a868a88df1ccc39f81e908dd1da629c910e8ecb101c6ca4523a22e148a3b1c6bf1a2d18f67ba853e86ef0f0c1bb88090c791d863b0869f0d3a1a6c59c47618ec22d543528c668ec31a843518b3c8e730d449eb471b99ee15d466d47119a2234042ba8ce689af0b6416f8dbb09ae13d46ab43f78fa2180a1aec35d042e06c2059c0b307ee281a316c2bf0ea6148c31d862c8e1f45945b2801328c919ae87f866b212d1c2604482b28b131e3c2ea85888deb1a9c3834589a5ca162400a46c19036132a359c6950d262bda145cdbb05151a662e788328d2f0c2c543432d8c720cb2304c2a50d2e1822264d1170991182e6d188b08c13182c76386091d911a5e1528155028a18367d3860d1f411a2e00586888cf319d41f9800a8ceb0fcc34446738f7a0d8a336d4712655182e3058dee85af024c8f642a5854a0b5a225c44b15c119ae33991108203004c00881008c9b355c16f42e785ce20c2174c14105d23aea113c2271a1d192639e83828c8b091c5a34227844e33fa30fc61f0de918ee16c82db00724522316c62d0601180623a85598ab21e3419e86108baf26f419e8aa8807700ec16f45cd86c60d7c43f83568b9719142e288848b471e442b185a289d3334c274899a849f093c57045ad8eb21394570432b9212242c468832a8523143c1d186030e7612920e8c4630d3a0a9c33693f70dea16b414881d123c516ee27083dc8183372c06042358caa08d22c2c55d0b0a16ea2e3c55f1ca5152e65184e119a50e6635a82d90e7a0b0c3018399075a0052063c0c71736152c67445bd8d6a145438c839f0d86451ca5a928d07c916be10c91e505b20e541d38da287570eaca7145a7a96a0f922cec33719d60c7a1fec51502cd00c601883fc8b2f461c09f454f8cbe3b2a2a1caf50d362c1229bc3ef1c7903e619d82e481cf03e40738e728a633a648f9804a8a5b4a6451f45218d7e0a9a26bc73309ae0f046d144d58d6e17fc39e87c51c5506ae27581aa8403195410044cf8cbe150a029c65500a5081e3c7820682af1a6c0ab405d8cc20172262c561101d11fe3c685ae88d71e24738423984720892195c747065511662b084ce849f1c2412742e58aa20b92223c2bf27110fd614888be87a74c0c49843a58d5a259214dc29b1ee10d363548dbe869314843c243158d4a1d8a17acf0706b90bce41f84eb09ca286201dc03b1aad0b9e173833d11810b9e4fe833b139104bea518d29025d0a4e19e89c6851f0ddc01d83b0845f00c48b341959a161544658417f9a8615242a78a40819b13742e0817c818f2e6c64a405795c21c4c3ad82d905b6082c06594910c222f82018c3a50726195c88b94cc801b006c01880cd001a015c2628459110501ce5ce83391831016653f83391555015e32180cd001a539c1a6400d801a0d3200fc33f14d10036066800d0062006c00f8a69068619ac117837b0062033400f800d14d20d0c335822f00361924549830b1059007e066800d0062006c32185cf02fe036402b8073045e0b6402c801e80e70c5402bc01b019a05fc06c85cf001a00c43218057045e0b640f0805985b645a431c80e1230e0054063831f07860e0c205808d009e0f9a02bc01b019a05fc06c80310c86016402b87c308d60a4c03982d880af003402c805500ad016600d80cd02fe036400681e100b20bcc8b4828f032a0bd2147c00d03c2006c066817f01b245a431c831f05b5016600681e1003603340bf80d90c861dc414782350a3645a41738195230e0162173c01b086a0c2c17341e18c0207844d642e7899a1e843cf87990e8a25144a18947124e069c4a4428f82fe190c1d1935d051e1eb43da83f50cae0f0c51a83e681071ed43d38741189e020a066c0cd0b790ad6077856d0381084e88b82c8803f007c502833b13a1007e19e8343165d003629b801f00621dc426a800d014a1a2a017c21306910036006801f00621dc426a400d856a0b9c345802f00190f2e2eb83c30722122483f42b585ce007c2de864b0062006c18582b512950b9e00f803115e5007e1a6801f07960e8c0bf9117291a1a2a00fc169003e0f2c38c8cbd109a006c1e5817f01b216f432482e7003e0f4c920800c87a71d1448b88ad1062173c3a7830b1286252416d80cb088e21944a289470f22165a1e5c3d30b790b9e3498afd0e32178a00fc34d003e0b9c179c3a30cea459c14780e908fe44da173c031079608bc34542938c9200c432184cd05260b9c17943cb8b7a192429683cb160514b629687890ec114b6018852d04621c64335855905e514b63a2883100360c2c416894302fe036422382db128a040419484fb079202dc29844d58612))))) (q (q (q (ReplayFast.packedGroup 6 0x280c41787db0de21afc71c833d1865117604f845d0a2a471a27cc88b25c5117601b8697013e02bc891834f030a4bcc22e872b04622b8438987550eae1bcc6558bbf0ff22922106c201041a098c937805087a715b4a3480ef07a60702253c0ef1942114a0c5c7e70316523c4744495997e18dc9b1434780aa1df2161c56926890856445860283cf1d1448b8ae1115a1c4c24a8ace831711ec27c876d024622f20c2c181094d00de03e83a3006d060e0f393bc80b34d5c3e940378ee2016401b84dd113e174403e93dd0f1e1a5c3a783df074e0e5467d9187042a214c0be4059806e227c03e93dd0d521e3c34b809f0e9e1dc40c19439074e0e5467d80590ae23564333817d0eda205a0c1c5d100fa4f74354834700b2060c1448e2301121954360418380b21a5c1a386a92872174448e834f025352b411b914505f5016634b889f006e01f42e8874f074e0e5496181ce806f04a401b818500fa0e9c34b839519f64f7435494390cbe227c1c285d10f1e027c057874f230e08540c187e3197a1de448480590586229c2ca88c0830732f40c285d10e9e158c0de81f703161d5431e87790306242402c80cb114e126c4604037825201f41d38697072a33ec9ee86a92872197c44f83850ba21e3c04f80af0e9e00dc10a87e30ef224244538a0b00b22044460854d0c2d04a634b807d112623e4354943927ba197c44f807d070a027c0578129117d2476354876e91f30d3c16e48bf997a20643be88be9153158c1d39187037a062c31e489f80fa0e8c354878f0e9e2edc449c07d27ba027c33391c690a329dc538877d05c91bce32a889e85bb0e9c1ca818880b3204402c83390de50b0e48488a705ba0b0c561939d15bd204653f8a6f058629da379caa305862a72373c56d027e039c91846df99fe4e7465a46b38d6e39cc0339340814731ec65a8a1b1a56028c67f42c3921e1f6c484889305851a5e54d8309013e2a0a22ecb8d0d5e1f0432f86530dfa1b7c22e845f0b7e1b9a333c3df07b605b42bc8fea8c7f207c4ef45af93ba0db45bb44e78a1e0772271c55f0c7d109604f91c687331e345564037874a00dc15442dd955e4e7455942c3884a0a9c1f786bd225d027e2d7883b013d05ee32a817a841b1954106409f8586246c6dd809f07321cf42e982dc87331acc161c09f072a0bd2087cacf09c22b7204fcdbb1076027a07ec7c30f6d027e3b883990117027c16182df01fa032c0f08afb26be08c408787770c96022c3c684d7957e204456740fd85be029407e84d6821f213454d8aad09321d6c3c680a501b22b3c1728af081170034321808b10a22aaa057c64327ba003204fcb0d05b2043c161809f05be032c48a80f1089602ba06cd12309a216fa057c1e101b22ab43c6884d09c60f0c057865909ce073c47c44e78f861732271c84d11f211142a5444b8a8e199c50540d981b20c9a222cb03159e2afc2228adc82571a9c3668659062d027e087809f05b1043e161812b05c6175c48e82df0f1a032c22582310e8a20c445484e706161a5c54484e3021e2a2a273c9431cd6251224cc95506162a6a225c6a10d461bca095c2c308821d1416c873f045e04ac22582e30e3e247416f935f11b603f448480d909ce1de2225c2d9058604ac39f822f05c64d7c38f891d0932112a48ec5d701420cf4149444b89ce112a095d2f30256309a161c2c305b11ace30187ad0b990b0e39e82c3230e180c3d681470b990dfe3c7837e8287039415f8753063249dc0a18baa87d325fc1f445b58eb216d22a1c6b30a85246e32f8b3492331abc32f9408848309043fd8284922713e48d3490d8b3a46da273c4bb12a62b6c2738aee87e331a467883f11a35241e52e8e6b14b51196160833719d6119226cc4d907cd137e6148c1b09be3082404caab153e2a945518809153920f692080ed05be0b0c1b1835f1166021e01a80868f8b2bdc3e28aba8327064c41e8af6920731bc3508d1291f726e44db89b1035626ba149c30b124d0286050833b052520f634e883c91f31d144188ae111521c4c3ac875b092e2f6a47bc65529cd23be90a884723a521163a288f68a432aac5518aa9154e148454e45d7950a0c2c49f452d801a1de448787db121223843c6874511b60db42eb89bb137e14b44d74031908a00c20d1c38903451f165658ad9088a2bfa04cc0990c15064e350883c8257064c2af87c5025523b626e83ec91cb52d41f144318862326246eccdf1a12137c65748199032299c3528aba91832abc565869d117f1de457089090f1a1c5c4538495153d22ee0e78aef15b6137c56641319ce604c245acad915c6444c57648b18ac207c2452c6430fbe0032448cc5f18ae444c62648198d3e1a7452c46f38d2e256a1e8c88f07a21f6c65988190de5091e1238d1a9037206c00a488d99b232a426f8d0491130e9401982a88fe31de448488a711a22d9c9238cd518da043c65245918b220bea199c7f106651a266a68688903706f440d484da6be2132419c3f31066005225bc3f3096e00523e2c7c50cad1e668ac8798910b1e3438b8c1304de3072441c7590eae333215ec2bd1c79220622f84ca8b4f169c219485590aa13842758c1e81f711f42af80fb0fd1214636685d518a5213663586a516b1212e8b491d7063d0bae358839d28d909be1c48a4b04dd0726175808c825704ac0e448478726) (q (ReplayFast.packedGroup 6 0x22e6dd91c680b31a8c3508b10805700dc02c867b093200ac05288208057126401b802b011620ec06c408b84d6022c1848441150e2a2c2dd8a88811729c45378d2507ba1384539402b8056208416c883b22460f242378356805b1c54442402b805600b4891851501560a2a01dc1930f8900b616c873f107608bc39e8771286a020c16f875300b200dc33287c300760dec171864d0bae1a6c019802d0462022c9a0852d0f6a13742e0408b8d5a1edc26c868710fa132a015c8d90e1a00ac01b874504e22a0c1848a89150e2a4c54889ab0696022a015c8d90f86142c01540ab83d216e2015c7c311b202ac1af85bf03d223643e1835f00560d5a055c27100b200dc3b886650e8a2a0c184818114aa2a245438a931522083c70681a281170d040d140739212155c34d832b0b5e0e241614059a66e020c02c80730da2236432c85152a0202ac8bb407380b2020c46c8659009223ca02cc05901061f0c46c88f30b7e14543da845f03b61bdc055807280b30164041c7711076022a02cc11711b200dc89188f30a2a02ac02483570cce2364138805901050fde1c7883c877311f41dc43a9875213220c8c00f0321026e0f2809a84cb1e5c13243bd8f2222c21d9c21909a901fe2ec876480bb017403f41a78f16069a04bc3a9012d04961638124874b11ec1fd43758d3a248a08ec11d0fcd0db619e847e868f1a541ba433587be212204dc6e52941017e02f809b07650cbe0e9921a8087124c021427f8672202205cc7b504fe070c0e380b9197d0c9656c91a715950b0e4ed836d16e90aa6350884e8533342c0d58cb085232b3c0d58af084c71a8441c41c98bd60722015c3a511120aa4015889c842b190c193800d0cf61b3437f420d94820db4615417799fa29340bb8c3683cf283435e84be8317143c253417b88f61db409187e70c32130c0b7c3c119f505963e0872282b32b3c57881ab157d04465a88b4103562d22073c51511e619642df855d066a41d483c94d71e42107c83b40e394c6191c53240af8f820a62055c5b903d2448a041c84d088a2bea039d1770e0d01662df858d0b1623cc3da84ff0f8645dc02c93b7009e02ac1f294e907820ef40b24059a2ee0442022c72f0c5639ca01bc697008a00dc2e7817b04c650e43b583950e9e33ec0419186806f011403983a30dce01cc1d1804516d219f4267856d006e1a5c04f80af01ce0d141a783530fc6056425d80590ef2038c5908909121e1c2423e863d10d21f6c2cd816f17fe0fbc0c583250a41062e4708e8a81c7011403983a301c60fda0acc56d0f864fba073c073008a0e8c0718d4b0c05038e39d80e72205037604682c32856161c24a407380e6109202cc72b00aa4bcc3a280590efa4ab2039c697008a18940718037013e02bc0ac86b703160d3c0f3829f06b2168c10680dd070a073c3f18b430ef2242448788a70fb601ca06ec6b70c0608dc397862b0d6501ce3f192f301ba2b84039939d27023302106c5030eda048ca4e82ed09f1079e34b818b069e056401b86da83171a5c02286250c2e073c34b81590d6e01141ad821506be062c30b87e3015e1de4484890f114e1f6c0578037053e1a5c02280e30c4a32f497987e30f5e027c1c280dd15c201cc24d80cb0382508c0ef811f115101ce41586f100e503763cf832f01ba4e042bf87490d26312a0c5c6b705ba08520acc0e30d2e01143128037013e02bc0ac85030eda048ca4e82ed009e13e415987d082b31f8c0e7805525e61cac65e834715c1038e3798696808b00dc34b809f0ee21174022834f25e6038c2e78b8d02f61954a1c8385074653943488a0b030a079c26e8159041a05f20acc697006e1174071817b0746282ca1c8691070a01141a792f3013e173c32a94e5030a079c5c681cf024608041e494db27c5038e04f91c70b2e133c1d18697008a0d4c1a7845d006e027c057850f031610a407186b70fc64bcc3a2872b030a17fc47a89090ef21c7c47e88b711be03cc0ac8cdb09ca341a0acc52114d2056458340f38a761542071c3a30522180c07980e31ce5165e2128697008a18dc04f80bb0fc60a7c22e8037069e02bc37981cf14164bcc3bc890f0fb6516c2cb8ae08de74b8c48d82370e5e174c1d3864f8c56005231bc4250d2e117431b809f0176073a31bc09f238e1a5c0228637069e117401b809f015e193c36dc6b704ba0a0a327ca0b069e4bcc395818515c202ec3f146378d5e1f0432740458d2e01141d1817b1a9608522ffd2f30e8a1c7c31b413f911604fa022c0451a9650e2022c4250d2e11740228617039d079e05781e6808b027c02291c689f3180c1ef85fe808b1a5c01b84f9008a173c5c6817b287215341e7934b120a1c2436d44f98d2e11745058037013e02bc02285cf02f61954a1c94e5070a3a0c3488baf030a079a022c45d0d2e13e45058037013e02bc3a2835b053e011497986170fc61de4484890f0fb6516c46d859794062074417885713021bc2022d25b046e011417d811b0b2e095a31bc72b030a236a30bc2371901117634b845d09ba185c1d191a522ce05ec398873b0e7e1c3411b93548c2f027c8e3869708ba027c05d810e8b2b0acc319863088bb117421bc507086d153609f83db29c9117622e86b72872076c156829f006e1a5c04f80af22460d3c2a687e30176471a2a6c23125e6516c3bc8ae1121e) (ReplayFast.packedGroup 6 0xcfc07341658ade4e7c0e180df197d04e61e18378825719941e383e4821f0f6c74c40e3a8ce0232064c72d1cc502be07584f6815b1e3419c88da81432444465890f0fb60742041c29918ed015e0508c70801b015c3258b0b00ae003404185dd0f8221ac19340758f624d5a02bc0831042126431480a50542208424c80a5010618a4057883b236e082c01c80cb01c2015c3ad8acf1386052c132877916ce2424583857707e602b45344057904202bc8db80cb1076082c1608499014a020c31485dd00ea30045f482650192303c34d8057086a12f41c880c517f60b5443283d7181903264108499014a2fa40418629180246dc06585dd077a2fec16a8865065a303407188aa815f208424c80a5010618a4057875b155a270c0a5878d067a2b8434d86a316164cdc53440af9042126405280830c5227ec5e6807517d20cf43c680af266e303c34d949103aa093a057c821093202945f480830c523004594810f0d460b9202fc7c3095a18a413640038d56158402f80af0812131400180150322032424e410f8eb62a6a071c6b9055a079a062c6b911361002056c2c1015902be03583a11c2d017e20480c507761cec02f40ad84a6390c49a926b1ae5020e2ee8abf021e0854410810f015a191c325800d0c86020c24780a504e2059409c40ad801a1e34193867b155a054c6024083821e1ddc41080830e3e191c32586a10056082c3a280ad15960e24450883e815b00ac157800d0ea6082c3a280af0ae21784056829f253a301407186711375043e41082df01060a42056c2c1236e054c01c84190a660cda050cd07035632aa041cabf014219ec041800c8143208416f80a1104200ac056812b159e1d6c3e1802b07ba137408789c303b6161419e827305c62ab2095c7f503c20b048db826d0072525a056c8210462028409586a10ea600ac10580ad02d21ab407e81a922b60e2456741698d4200ac10592c709ba1dc43fa8e3b159e0e248ad8e5b03521994317810e82570284410802b041604ac05681690aca141c29a87ea82d30c8415781e1058218e48b4826d073623ca056c169061600ac1058173014a0a4c056894e82e71a84015820b046223248ad8389159104ae3a9878f0d4e0c440e6812b266e0a742a381a9034605cc0f041a98f162b920d1c6a10c22456c2e28389158d02860d188210f8600ac105826f03520aa4050821713f6126419e9497224614540ed8bcd002609cc2e082c106a21c12050c7530d76028407e832c84df20843a9802b04de10d435680fd13f60cf40ed8bcd04e60b8e160890c84df06a40158821041609bc16fc0a5093109be16f87150f1a1c5c5f4826f076e2f3216fc6a122b60e2454442d5a36e054c160859c8347208401581a90416068c154933708690aa64648a948353156c4d541a38ea61e3c3538311039a04ac14e8547104a4cdc0d181730141068e350861122b617141c48be282e7054c232411382264e42045c5d51c65020e0958326805700ac01b8afa8057020c0159479034501dea3f8a7680b323ec19e880880572afc03b802b05be020c6dd871f00b2022c8e382a9003616b400d829110be2b7203bc2e30056020c6dd871f00b22bc403b8a6f14b22aec186820f12820c14a484077806e00ac02c80831b761c7c16f82e315e2471c00d8a8302e608bc27284dd13860a4403b8adc82e7006c0d585ad045e13740b98a5d10be296a0b9c745122e225c46d88f51062234c8bc85ad0356083c4b0938b0c220e142e1871d05aa032c19282a70d7a05cc48984a903522b5c3da94f082e71d1447d8ac9062a1a3c0b942e3a66e020c02c82df005636ec38f801b15e20b8c537830d045e2504182c4eb09ca2abc42f8ab085c700ac02c80831b76006c38f8af105be29a4541829112c208bc58384e50baa301456e8b1904a90b7e01b8193266e2132041c0371042020c99b867b0056208424c8abf014a0a42138c37b014a2b2a02cc02b006e01641388dbb266e0a2e0c9871f15e2471c14582a98f1a05a4a7b8aac8517006c2d68abf15ba0474148427180b200dc3b888211076022c99b8b0103260e64a1a82e509320294567408b80562bc202cc02b006e1dc43a2808b00b22c04332876105521c7c0d1822f15e213ac272827111aa223c2958e0c84e309c4145811d82461db430b811d07490166045802b006e0aa46dd801b0e3e0164426822f15e213ac2728acf02f62b72145ca5d0a7a2b52138cac70a7a296a02cc71f00360a2c3ba8bb309ca29cc02c834f0609016600d82710516139400d805902f629ca02cc05910a10a2e02c8ea305150aa60418820851708bc570827184e202aa045c08b0106236203bc78b08f6186403b828b169a485408e88ea8517083c4ca40bf817e1412138c7510f161e34a068bad170a1a9c27141178d421a6c3c240e7a58e083c08840ab97662e840d58b94805702ac386803715f600dc0158dbb0156039c08b823103261f0c499924f0176006c087826b97da0602117c52b258d045e5de807381761f0c499801b055201cc31f87591186155c3a28779121216bc2d282c280e702ec3e189330036230c03940e7806e2bec01b802b0156045c1178231266e21346dd80bb00362afc2958445159e0e24073422f8056068e6dd8a8280e71d14a2680731789060657092c70e2a0b4c44240d99bc2388c1f240ab8056))) (q (ReplayFast.packedGroup 6 0x496c13741a38bba04ce1b187af0266089209bc01b0fc601dc0e787791212234499b820b023a2bfc92387e3196a08545e2411d803601d40d140bf859e2a0a05ac01b07320aa203bc11d00c201dc05f80b50056114c75280ef0592186ca1182b504ea120408f8136816b0aac28787510d7221d42b591a1073a1cdc1f68d59016a07ea05fc50f03a61b2c0154077a66e177410587e30532064c03b827304f6496c229871f0516207492781e709ca18fa03bc5dd0532143c99b946903a60a2c03b882f069e52b40b880be80ef177414c93370a1e074c145871f03261f8c105801b00ee01d4a3b81e683a70d6c1a783d280ef177499b828b00ee139456e41a38c1e5244a3b8bbe8287239418d40f18f1e0da2030c0610b3e03c40a18dbb042e1f0c51a81d309f62dcc0d184fb16e636ec10b87eb022d074e0a18dbb00c21f0c8c780f1146a085c3b8859f0bba090c3b5844f0172068e3f581d2817315a40ed9123034602e48a7827b2516070a0e9c76b1b76463c15f87530c76111ca5f82ff0c46189c30e8345189e1f3c39291f70f9247fc402845104f6074c3ff87870fb20a5c0a082d684874cdc332414381e2471a095c727011903c603087710bba050c19086650ed6448c1a985150f86090c0ed918f01c203d40788dbb057e1d4c292886f0b824d341e187a90b7e0a3c22f812b000a19020a1c0610ee217743e181db055a0d7c1a986290c4a145401593e116fe1c349a6866726b204aa08bc76d057e18ec261407989ea23bc23d82bf05b200e4305884707f20f042cc805107c9018699b85dd0ee2199408b80610496463c6dd8217028609fc03c82d381ca14c203cc6b91b76085c8c78329057e1d4c2c483c90ed6111c080863b2362094497e94bf0ae6536c1ed83e10c3a53ac03c87a9086509fe6dd8217231e050c13f41d7888614bc9504143879213d423b80e911de166402883e507260052030c0611b76092a030c1170bba1dc4332876b04960afc8c7806102fa146c0eb80e522f60014409814304ff006c0ac41d7857e1d4c3b5863b088e52fc05e861d000a204c3a040618496463c15f87710ea6045c2ee86650ed6520c074917b0c464b1430e80050e42164c03086b90ad60e7432b86ed106e2054406843d044e1ba4926880080c30afc10b918f29061dac074917b0e42164c3b582bf000a1d4c3038657108e445c1b286ed070647fc41b8725102a20143ff841503ae0a5c044806127ea147a125d1c7022f17743b88665022e0f24281812329ba121c24281fb049609fc0f9804d07420f9213fc02b069e09be13880148497092c00a4117822e36ec2ee877104fe0a6435c8665000615bc036810f0d0a02bc2bc843d07220052001c6b90ed6000c16294ad069e0bfc08d9145113600541d084008007052c0e7801b0bba09bc0d380030a864bcc15482cf2859069e0d381cf0d36179c5a587791212229c36f41a7984e052c0e78747034e0aa65f68ae08533143c365427f822e00ac14c826b0bba045c015919b0ee2199414c801b039e064c0d081350ed6097c92d834f058a53dc067893306b60bfc5a787af0fe6071c065880702ba09fc65e80ab059e135a13fcf1f25963b12135c5dd0056466c65e801b039e064c13f80ab059e09aa13fc1cf04fd0a662878298822f17743b88665022e0aa40ccd18f01c202948cd820b0ed6006c2ee891507220f2c0cc807f02ee0b3634d883482ef09a407692c70e8e308c3ac8b670ef205dc48440ed90aa0bcc17880ec80ff101c03f827704e604646ec42a9822e17743b8866527c22dfc15482af0db24962157c5dd27c21ae4105876b00364f3c137925b058a066413b8d710ac25112137c14b039e1774157854304dd0abe0e78003055e1a6c5a58779121222e407942af84d2073c3a392c7034f2074611924f174227ac0d38bac85532dfc3378874822f0a4c08b81cf0522496c1a794f704520d6a148d19b0416006c13fc5dd032632f4055827f258d09c603380eb009a22640b1408381064b1a08bc5dd032617743b8866504160a4c14e82170ea61dac15f918f01c221bc0fb81690332045c505801b00b30164963408384e2020a08bc7530ed60afc8c780e110de07dc505801b0e8e045c42a82f3067a232447e861101da219c38e878f0d5a0dfc1b582911c1e08fc3118323068a317214eca0b0416006c2ee8193039e4b1c055834111f50a662298ea507be330c15a4199a95a0a540cc42938bba02945bf866f0a1e0a4c026816c852717740528224852353cc34686d3233909c65b38759184509be963881d14060d1c40f8a2c849f15ac03f8397080e09dc21d41818fc61de448488d103020b3c9238056842b229c34d879d0f2a1e7c10a85c5049e179c169849a849f229c42d88d10e8e17b489382cd092223fa10accd7148e17d465341e780361de448488d1248e462c5b389e3067a2f0ca7b8b7c83ab17742f685f10b8a1a6c48141d1a22e14120b4cb4f29ee309a034c56f00d25112088c8810d0d00fe4718a88801b12640888821001a1774632803f02d1044641085dd001a044424c41cd9756101c1ae41ab8b26199438d910c83471f0c3a9837301f903b62768430807f208400680ed071e0fdc01f87af04f60d6c234835683234f2c3f841738ac62f741c0416987ee088c3d78132822303b463280af24b2088a073c1110156) (q (ReplayFast.packedGroup 6 0x1cc0bf80658006006c2f2806480e717740018057044221cc01540578c4a000c02b80678d4629a202dc12303e5015e02b84dd0006016c0e7812302ce032ca4e84b30eda1d1c030877d009e019c61387a310c601cc5d984eb174101ce29584c71559019e15184830255016e077814d094d015e02b80030036018407380650ade02bc3be834f24b624cc02a805b06b606243e087f3080e10e2032c22f150501869698af080af000c025c9e5031500eea5f80b722f5008e3538688800700ec0018dbb00c2006c011804b0d721f0c0fa8a350da9012e01180570076000c6dd918f057e1d4c030801b0bba1f0c51a86d500961db427d828f16e6262408b404b803636ec3e18a350daa463c01c82bf0ea61774025876b089e0a3c05c862d07cd012e99b84cd003636ec10585dd0fc606446dd87c3046e4cdc15f87530d5a2f0431d93f928ea1a2a011c03b000636ec8c78039057e1d4c030801b01c2149403280230ace14541c8804b0285008e00d80610006463c6dd80650a4a03848cd80570076082c01c82bf0ea61d1c2ee93370f86448c0ed844b0a2a24cc1a9829f0556008c139804b0c66023403387e302d216fc22d93cb0ae60f8c1c281d5119e235446888b7121e23d405187790f321e6c61184e11055012e3b5886f07860ddc025930680af00ec0018dbb231e00e43f5403b800636ec8c7803900ee0b4c0308003007601dc02b80730d7236ec105918f00720afc00d84470c7615f408094ad00ea045c128825d07920d4c120926b236213f4046858f07ce0a941c2899113421bec4c240758076015c00182bf0c76018403b80731b76082c8c780390ee2006c0be851b1d0a01fc3b594bf0c5a00141f54073a66e36ec8c7803929ee01cc0d88391039901ce3b88dbb0416463c01c875300361774223810108b202f4039811702fa146c2c981ab221a01d4113405780ee1ae40018061007636ec105918f00720afc3a9801b2906182c07480571aa6020c03f4077803605640018061266e00ec6dd820b231e00e415f87530036520c30580e9222e01e4423808300fe1ab403b40838ed61bb4025917a80ff1f8c25d8b67160d01de00d878f29ee0fcc1bf86ed077204e43aa83e309ba1de44848911119622e446887470e3e098c10692c7248e308c67b8635149101ce3c7808a80af093c305403b800636ec105918f00c203d499b805700761ae4356827924b601ca02bc303292900ee0018061266e463c07080f5233636ec10580390036019401d827324b6019c03981990f4208dc377805680e7466c00d85dd08964f2c076808280cf1e3c1f9867906d61a3201dc01b00c2000c8c78dbb00ca149499b80e101ea466c105803928d200ec1c8805900ae03143d040578bba0b3402b4059872201fa01dd46900360184001918f1b76019499b80f52336082c01c85dd00764f2c1b187af00ae06f431e80c1069e0d6a02bc01b063e52b40bb403b8006466c8c780f50896006c0308dbb00ca149499b80e1041600e415f87530bba1e3ca7b83f306c61ebc01d80570ed60ddc26e826300b1015ea7b918f01ea466c6dd820b0036073c3f18779121222e402b807501e501960708039057e1d4ca4a82330652255c025c0050da900ee0de8381081e12dc0da8d5b06621fa2011c6b904fa00aa001d1c70006008c31480648047008c3b5800300c24cdc3e1835f06a6076c15589330036082c13e827b0e1a4d3422a8629007601cc927823111922c1a011c0030046012c032c625005500ee2b487c30075012e31480028047000c3e1835f06a6076c1558933266e09f413d870d0c52008c2b4803ba6c6468c39481c8804702ec2ee819304621112001c06100760c0c02580030076019c0e78077055601840d0876b026a097c00d80ab0d7215bc143806d015e4964011815d017e019417f83c307221924162814e817f0d3c1a9808d09b60592011d06b1d0a41ec7408f411ab2008c98790c681570aac2ee806100ce1dac99b826b0f260b141a7925b052a24cc17f87f3011a1eac3d781c7078e0a3c0ae83e880ef000c0258067266e0d6c0d7834f04d5019e22980670425012e01d806106061774001804b039e01dc139925b015602bc11240ab8bba012c99b829080ef177409980028097114c077806725e1000e01d8061060600ec99b804b00ee000c0154077809600ec99b82af053901963b58cfb240a0bfa025c293053200aa01dc03b0246140ca4e861706a6013c3b6808d0e4e08dc363403b80ee4cdc00d85dd039e04dc03287e30ef2242446880ab017e2bfc2e2803b0d7215bc03682370dde4d3421e804b070a100c2a185e88077177465e803a817f01dc05f9259015e3a6402580df23e502fe34d8cbd088902ae03b81cf266e006c2ee835b035e0d3c65e8193030202aa032c13700ee073c99b801b029600ac3f187791212229c032829f016a006c3f181cf0ef2243c3ed890911a24cdc08e879b017e055c35f8385160e53dc8b681a6817f1f8c0e787791212229c0a581a280cb006c09b87e300ee073c3bc8909114e4cdc0a5946900ca02d665a89bf14fe17d456c40658296006c3f181cf0ef22424453933700561ae414481a300ca234408e8157070a05c405a834f01c604a205ac69b017e02d20b8c01b0ac205c41a781a6834726ec56a8a7b0bea2b1a09bc5dd27c22dfc09b81a304e6) (ReplayFast.packedGroup 6 0x30e3b68cfb024e005205ac2370091006609b80b526f20062055cb0b160e1a4c30f4019803e04dca18801880e30d7c1b183532699006600c817f003e164c0b480bf016a04d424781370d6e1d3c12f82e101860eac41383a3234a02ac067850503ba129430c87af0ba606741af8363046e0d4c6a0829f269a1ecc21f83bf00e203460bf87110012089c92785e3030e2bc2038c6d7004a03440388ab515da2ba440e869d101e1d0a038c4e501de16ac8419021221643a47ed8615039601c2077d057209a3c6c3fe906281a31b5c29c907122163d1c81790db034a13ca012cfe120d23cfc1e290d7027a0092067c73b1746445a055c3a30ba22e8c11b81d1222e139c37787af015653e2061c50f016b0064057d1c7161901263b680ee80871e2c238401f815e007c02080af0086007c312862900560884024804b8c4a18a428a81050f86012a057d1c70085025654089c110c22b32024c65f0091012e0f585150b2a12d2021cb0d03b2007a020c4ff16e603ca00fc01f02e204dc8e385030302127c01b401f82e2060c057804100c22bc40b88183015e01040e7801b0002007ca26890911c22bec021886d0fc60254068940d162e2f0c35e8ae10186172433b823f24b61df200fc171030602bc0208001003e033c57d80430d9101063e0804b0a1e0104110802b0d620e7443a82eb0ad64a3467683e507da169c3108702815f2bc40578549026e060c030817126f20532057c17102ee073c09b81830036040c40c87190fc61de448488a7073e2174534807d0d3e02bc05a410382e205dc65b8a83019f073c00d8add159e1d642d6810304ca06a406d80cf138505de0b881370306006c9bc81770cfa02fc6138819030a061e2d68adc8307471c0b84181873e1c6435a876d0246140c176849f0c050416946810482ef143c43b92cf10e905ce05f80ec81a31abc33440958ca6197c3e082370dde0342021c6af0cbe1f0438c839f0a9e134c4ac873500864f6441440418d5e197c02080950cdd02be057821e82e3050458640ed9a5a2dac0768d2682cb2b0c56885f5136d05662e8868a82070e6457040ed8b9211aa069c0d3020603b20aac2590d021a0c5e3414fa7a246c20a6cb2102fe29d44f2830d128d050e3308782825b04b465a4141a6fa198409bc00115f504ce6688763199d04b64158c49054e327a095ca45185e340c679899b19a607bc0d9412992fe0bea05cd18f1b76015c05c411d8ea60afc3a082610a46463a01dc76b0075045e99b94b080b7098402d9494814f029c5284029a31e0dbc3b580e5290636ec15f87530a3605f48bd8029000a0d74409837682231ab4207811102e5044e61d833d14a10416a74816c81ef16540ed40498f86145447985bf2a0201241af82b11ab503ce38680ba81a31a9c6a686fc80974cdc02540c5924253dc15d40bf869e04a43b5867e814f30ec1b68d0080af0b14227834f0ed6000e11b8332800300040018b0c80031d9c3b980570002151c00c85ef0f22104465e40a3968601b40b24057a772015c03fd18f057e1d9c3de937d2622196c00b40578032000403f8bb30ece28c403f919909ba1ef4988805717024df45d08bbf17522f145c2847508da1a6c5ca810f126e15644f5407f8f7a4c4402b8b810ece28c45678b0315ba2ab4585875d08ea1e3419c82b910e1015e3c980be805b08dc8bd40299b76463c07b8222802f08dca31917a8003466428c85dd0f9a4df433180170002466428087bd06c60acc053937d23320f843f793eb0bba088404788cd12aa03cc75c81451f3d008653a84c71541005e9be86630ce621fc9be919907c200049f585dd0442137432187bd0ece1d3400c81030cb64c4400b87ed018a3a9c493893b127e24e403f894e802f17741338021002e3a9c3c880c4803314348cc40178bba00a49d3802103de177401493a70aaa06143af80190aea2b72000d37d0cc61e3c05f877d170246649be8001035a17743de87ef03421e3c05f822109ba190c3b3874d262214341f083db197a19cc11b80a30566029c04793f90f8e00b44598105002e061c02b80d101e705040aa8ea881a325041c4894280af2afc81984231e1500b60108ea7019600b42ee876100ae083c538824d14e5023e187889880af17743b080f314b5008602b893880032e040004019984e1d1c2ee927f005100068cc937d0a1a040c1ed83e10f7a4c443c780bf0ce621fc0478197025a3a9c15980a701a21774110800112be006402b8e9d1ece00842d08f4a811f1c2436e91990bba4df4286810307aa0f6c1f087bd26221e3c05f87670e9a0b841638237056616c49fc808f014e376c068822102264e9c7bd8f791eee3df41b385288227375c2458e9305363d92079c24d14b903be163932c81db1c447c640e7a5fe490a062c2f90bb604b205fc2c5069e07e4a5640bd895e0a12055c40d0726283a051cc091cd1022e36b876881071aac09c84070705019e949818300cd01fe107811280f324945c18341140d01de5d88ba7173d019e2af806680eb15ac2194073823616442c1406788fa18f2032c2a512a9015e107893a8007015c6dd85dd000652ba02bd1c70006177402b8dbb04c21fd411c40578006177402b8065044218a401540658006019c03982a100ae01cc0a5806480e7000c03385dd0006015c110802b00e61374365407380ae)))) (q (q (ReplayFast.packedGroup 6 0x2c23083ef082e004c45980cb161a1f8c3bc8909121e216c45388b90fb622d401085e30faa20ac37840598012060c00f806b069e09c40a081370e9e0d8c3d2805910a605ac17b82ef00da17e41be83e480f3229c24b8ace80db06bc01bc0371619016600f800903060d8c3d7806b069e09c41a9864302824cdc09b867d0d6e1d3c17084dd021e0f6c1ea8059046e17cc036827702b201e40b186c70196037c0dd863d002a164c5a1809107061f8c3bc83ef1212229c09380ee80f30574039c2f705de07040fb81de80db0d3c0e181c7017a037c40d8cbe80d7007c0048183026e0d7c1ad87af00d6214c0b6816b01d6047c445934d00da17e4139827b046e005492d81c318ba0efc1c1840b03bd01b609b800910a6007c8c3813e80d70f6c09f823704f60bec0ae81c680b31adc141807d095d00ce35c806d0ade468a015c6b70bfa174c03940198d6e033a004c01f266e002400c80bb001204dc30980ae804f05bc22140258ba6030a004c019026e00242bd85cf0ed6007c35b874f0caa50e49918841110e0cd410d81f70b2600cc0128c4f0daa205400d8710804b046c0b140098032007c09b86b70e9e060c0a18025002600441ca85d3020e03fc2fe86030056038c085802704e609dc1ad91fd069e0bdc1778d4103ee11cc0b48009161a073c0354027830600640128107003e04dc35b83950ba617f4071802b046e1bbc3018013002203fc1b281430e9e097c92d819700b20bdc177815903ee4bcc2c9857101a2009c6ac827b1baa36046c48df31b32072c04989731c15009e97980d1021646140008361050a013c6f2816d1a821374239802700d716d456e4027a5e601e40138d2f06ea2bc202cc183003e04dc35b8025005608dc377801324b6065c00c8107072a174c2fe80e30c06004407f83650286052c8c28135000231741af835b0f5e0a7c3c0934d04f618f400592f3077e164c068838307de01643f181cf0ef2242448888cb161602b455a80950156057c035910e815b1a749fb881d11b502563f18779121222e42c98ab5112202ac233806b21b61f84767406b8dc6304c05682c280b3164c29c802721b6442c2118f468057007c09b86b7004a0e542e986030bfa0064083818301c6047c02c86d700d612bc008801324b649ac3d08593005501ae1af835b0f5e09ec21e402b811a0efc1ff40278b261b5c29c871121b63e448179099210e009c05881ff0411009600c8183026e050c0a5801f004a08dc03586ef068a0d3c04a80730c8600ac11f84af00fa086c139801506c6046c31587af0d8e1d5407180cb283618f406281cf0ef2242456e8581159d031603e820b018a01e4069807709be34cc42c84c681a71c448c28d111a5e0dd463e40738d6e17f4302872f0436193a015c137003e1adc0c180250032050c0a5806b02b202541a78237230a01cc015821b002a046c9fc85fd01a6032c071cd8f02c5034e0e787e30ef2243c3ed8909114e04b47358adc80e74bcc0a180790a7231d446d88f501a60a7c03940d38dde050c35b82e105060d841b1821b011206d402787af002a104c08d841d0121025600f81370306009400c814300d60d3c35b82370dde04d417083a7230e046c9fc86c701a612bc333942329ca506c139827706c61ebc31e81690b261b0421f800901c6006c21688bb157a2c2434e80948013052c3888009044e1c6c0e7924f0e922afa071d02d1e8a41bc8428fe52172024c146832e81a71adc0a1814b046e18ac3aa811b27f20e9c1c2834f0d16202c979820b0bf2508c065941b01a60a7c08180e3003603ca081c14b230a073c03b84df00f231d40a440f38296038c3bc8909114e126c56740e3a5e6461403c853918ea0f42069c34f02364fe434592f30c561d54363814b05c20d841b18089036a013c3d7853f06e2024426e801b0ef2034448488a701dd01ce3788d2e80d708dc17d811b002a461c10d813e804b00640c181370286052c00f86b705c20e7c0798353069e08dc0358015023618ac9fc86c70eaa17f4301864301c6164c0cd80730196040c36b84af24d6023401287af06b20e1ca5a814d02c2034c0e784df0a721c4446e813d0209034e36b85930836034c813910f220a42cc69883f4829b164c2d384dd01221de448488a701de034e069822681df1b5c48084f11055024636b85930a721c4448040258dae046c363834f00e60d4c0cd85930c8618ac3aa813504be02441ec816106c6118413d83ef01de00940e784df0a721c4446e813d9fce43d484c910b049208f2012c59301160094093c2270e3638f458340ef8b2604140e780ef004a3eac825905506aa3c62048c62b02361b1c1a7807301960d4c0cd87550836052c09a825f0af20d8c26e827b0122049c3bc8909114e13c456741278dae164c29c87111fce40bc76782031e8d024636b8593024e024478d84271e39049e36b85931d82109c75e41058dae164c29c871120e1040e345827304ee046421e40e386a645b42b084af24d6038a079c01f026e0e7c0c1813f0436005408d823705f503be0a5808b0ef224244878911114e1f6c46585b315d205945e1817915d9022e388808a81a72c3458182bd160d01ae35b821b075a01ac067403382fa146c2c991c701a5006600f8137003250c42e387e5074602fc019817b045a030a019c6b7043600cc067c07d2681) (q (ReplayFast.packedGroup 6 0x1e9c3d287a904ba1b543ff872b26ba006c32288c5016603342db40038006005c00d8009002a466c6dd82bf231e039401687670eaa1cb40658039290600043e081310fde0d7c1a7802f266e2b1400c8021010a009a017c56f03e1000e0048015233636ec15f918f01ca00b400b801b0ece1d54397872d019600e4a418753003200bc0158003006624740208cbd0e564bcc3bc890f0fb62424453803715c1010600d87c303b62edc51a87ef010e023c2fb8064806f148419d8906806703948c3856f0d6a08ac031851b00a2169a017c017001200548cd8dbb057e463c072802d0eaa006ca41876700321de448488a70e5e032c01c8001158a1994017835d0172146c01981110dae44440ca8e6b026500ce06384f0805f1f3400440278ef224244538e6b15a500860ed82b101b9006626e8b7302f9005e00480152336463c15f80e5005a1d9c5864015806e006c0108009005e006410e80150f82197c09880e1016e28d403240158012009c01b87e30036005c010802f0032032c0158057002a1eb435485f70bf6095c118925b0066012c02f4033a5e61f8c51a88ed0065005602b8009004e00dc3f1801b002e00840178019019600ac02c80e10896461c00a804b0082017e45d805e80830afc020405f8e5607843bc890f0fb62b84132812c80b31f8c00d802b0d32000c3b792f3046213340194057806e006c00b8021001200bc00c821d005603d43f583a30006015c354801480af1f8c97984bb0e3e00ca026c139103501163e180f6802b00ac2e8801500061dba020c34f284d005610e80e11ce617f40158015103602fc3b74037804e2c32001c2bf069e000a00bc021001200bc00c821d0196009c01586b5073e00dc020801701c216f448a813100361bac05f8833039e309c13487e30e8a1de4484890b114e13c45a282e6802f1ad410e802b057e005c34c857d0e5a134c3f1801b03ea52b40be876f25e6052c0194041806e00641cf86b500420024017821d004e00ac02080e10b7a245409880810dd6164c38880bf106602cc36b89f70a723a340b94041843a0afc00b86990afa1cb426986b5005607d4a56851b02fa0204089876f0dae27dc29c8e8701d900de00c839f0d6a0084004802f043a009c01582bf05c203d43f583a901d2025c32b91170ad601d41d78699002e13741f08131010610143aa843d169e212c6769289046e0c3c048817f00671de4485874503c22174418402f9b760022015c2191b75009e00c800900421d9c15f8143002d00868c78008803300240008dbb04c2463c06580192772029407080210f8618a40ed91230a2a08dc2e087b306a60d3c08486330f6a4a7431885bf011a116c6ad84570cea009c190802b0f9634746798c6b0a96239a015ca43185a33c41f8824702ea4002013c6652796009c6698a45194630bc2a58600804f34541f88f688043002400c80a52772463c06580010f9a4cdc5808d21110607143bc8909114e340c669904719450066004918f019609846dd82bf000200643e181d9046e0d7c51a809b06a60d3c18086c701821cb43aa802104da040402f824300de0ec499b83ed07ce2c0426e94b51b52151457c8ac50ef232ec3ee4021886e0066004918f01960afc00087cd00fe005c3aa8019266e06dc0be8b0119a6328c9f68d20803f00bc3bc4019800200248c787cd00ae01fc06580191a4213a40954019857e02648c780170e62015c07d8067081608dc17d8109021a504a004c00903061dec00f87c300821c340ed933700e224cc14f81370e9e1adc07e81690a2a18a431285c10b72151c2b9845708b6117c897890500320974583802100362c2c581866b0d261afc461924f1089006600f80090f86060c03885150b72116c09b845f120a115c89781db055618a431280d90ae60d7c2e085470d6e1d3c07e893302d20a7c99b870d00821dec3218667003217cc01383fd01962c1c0108b0b16062b3c34986bf0de2211447a8581184500862168020804f16e422b845f225e15cc89d874f0ef6042c6a08473160e00845858b03159e1a4c35f8743184613842da4021a30a31d405340158caa52d432f81392a2644ba004c01f026e00240c1802106060052010c0090306048c3b6801f026e1adc3a786550a060bb401086032176086c01340218a060f7ca4e40158d6e002c30285fd04360092005c0b5230d002600f81370d6e00240c1800b0b9e4c8c32a8015110d002e0048183026e007c00582370056461c00ac0df0bbd002e0048183003e04dc35b874f001601341ef8033069e08dc02284f9002a046c0ad803711661ebc3d48d5d06c5005600f81370d6e002c0c1804d07be00240198237008a13e4105804f06a602341a783d90d0a0f843218141266e19f407186c70196037c00a838307de115c206840b014600840e7891f00ee137c44688dd18ea50549f9402181161f8c3bc8909121e216c45387db004214843ea84c7174100de0ad807280670d7c1ad813f0f5e08dc13d8129038d002e3218141003e00240c181370cfa1adc3a7806b06a60d3c138805906b2168c01980a30016214c0b6816b1ce6032c01b827b23462c343d487e3039e1de46a0890908e601e2005c01f0012060c035834f026e19f402c83590b46164c3a7835300664d3414f82710c86050499b86b709ba0f5411b80450a9a082c139827b02b2) (ReplayFast.packedGroup 6 0x543e185cd0036001400a88190002149c04f821d0fd608c43b891b7019600ec01f89550052009c18584ef0c8610d4401403b85820014007949703b6461c1e081210e1252dc01d401580360054006403b89f60f9201ace9f1d4100b601680f0805f1584572402d805a1d34586402d8ea6006a012c65d24a2489400887b90cba1b8418e807b04760064018866d025e0124009803b05ea25541528035005a0094017804103de183456a40198032255201dd51316bd009601289b280631ef433680211469007e32f86af001e0124722400f801e007a010c51900210076289801080130224158800880231ef48a18663008a00843de91890e5a450c8ec8b0b00221304330820b007600f45b9801d095a00c457d82312486235c4568add12aa4bac567403d8022130410587bd228619845858045004247648cc8afb15362b745789243119e235c45788ad007a02944778955166e2b9201ecadd15e2411c567403b8f7a004426091890e660b6c8a18661071500de1c8808280230044541401d8f7a462439982db098246642dc912303b6010c01e81e906ae011c9e14011802252645854011803a0e1437082cb008a00843de91430c864624397873116a647643308add15f61a6c0ab88d711aa234444b88ad11ea00dc0278af1208e2b3c1ce85110e3e2afc4e193f308c601441538aad14d2004401d403780a600da027c7bd228647648cc85b907be210a01bd199153500768cc8a9b0f7a4624398805d0dc201148a1872d23b246643a68661060e255401b936b263200741b1804f0566382402f8afa806f1ef48a1866115f61ef48a1866123121cc402e859f00b60adc3a582cb008a008432187550e5e2d4c8ec947915ba039c01b821100ae2c1c008839910e211d423c8acf242a2b9202fcadd157e11b4567405d8f7a450c33086e10596190c8c4872f0e622d4c8ec9199060e255457892290c5216e42b9803d0aba046496484d10b2a00445838acf157e2bec1228ae480b7151c25080608023004449a86dd1c8d01165a98b02808713043de91890e660b6c01c91430cc646645a991d92246038402285b91a8a112426840218f7a00848ec8adc80430084567805b0f7a462439980cb05b61cc428484a319ea474c2528547070a06a45788a8300322afc572874b05a2035ca4c8b0b08c61a74021933f267a07b49cc405b80421ef48c480cb0e62270c2178ace8043526402d80d501b6032c4aa80211385016e3de91890e66032c16d8a8280431ef48c4873323b2466498c801d06c6059c01080a924ce079400788c7056612c495193b280431ef48cc802106bd016694e815304510036000800c80af1afc3c4869b2382045471392e708ea11e41c6402f9616009632e87b900ba146401280570cda012410c821d0efe051c00981b10e5e0b6c43c80cb070a255455f8a69159e00bc4e14057950600b428c8053860e2552028c55b00a100fe000803e80a31a942154049843a04c2020c14505d100f628b87ba80770c4c5854035a4a200d2005c7790aa60282002c65f000a15744798028800b001432f85bf0051001600580051046356c3df835e800b1abc3df80050076162c32f8c78807719442c686af0f7e454438380a9033d002e357865f062d00162e884d3123217443c786af0e9e001432f83170e16002c43d855d1ab100162e886af0f7e1a3489786f727ba09cc1a684210aba001201bc8cd15f500d60148af080670004140400d801a2bea017c47503de06e2016c001153500a6015802911e22692015c001093100a6000849911e200a40008c10805323c41858b0c804f009c18589c0804f00044d540258cba4cac39784d280434d940b3401f8026525a00dc001104100660008a83060e2a6a00bc51d0b25005610c809e80231a9c12982ad0919002e32f8ddd00161be41af400b8d5e512a004c6f519f1001e000800c800b1efc002842104ad0016003865f0006001416a8254800f1ed43df825528120c5c12b87230d9e002427d85150ff6001c1f3803d044604c48bb818f0e71001e1e795130022001a004c6cf22ee1ce40f185b8800b0cb412d400380061ac4034822309a6174412b400384aa002c00280090005002e0048223006a00e46fc40098e9e1abc0048c8d04a9002632f80050fbe002416e929d02aa1c02004c0050cbe1abc3ef8395007a498c12a8bfd0f5e1c1c04381bf0632087a002c05504b5000e0a98220800300243a982bf0002000c00282db1b7600e402d81370f221e9c1e4805304024c8c0eb9187254213ec0a740058006000400481370b9e12e46dd40038002002402d8009000204dc0018dbb057e1db401587930f1e096439a87a509560b8411b8a350016012417e87f70ffe1c2c89b934906ca0f044028451076a48cc93d4003801204dc0008dbb04c2009425c400180120984001918f000203844378dbb0ed604dc32a9187226e0f0c04e937a800300241308dbb0006000408b81310ca61b142d481248003000c00482bf231e00ec6dd8005002a039418c83c30002195444a400180061dac00482bf231e00ec3a98261002a0dbc0fb8b81290600646dd800501960004a5880b90a3600a406388130c861d042398d21158a125c4568911040a007a00ac00300120afc8c7803b1b7600140658b8104c21dac3a9813711ee1a6432a871903ee047405f8c270f1e))) (q (ReplayFast.packedGroup 4 0xb0400e83370036001441d80590ce5000e00280110a1a00845c0801d004a28c43318009266e1ccc397866d04da000c003835100460152003c0050cc619b499b800714621ccc008850d0042009413692610692463400e84d100621cc44aa812f252e003c013c01f03f9006e00291870cc2006a00ec01d0009007e56e857515e1006e3ef83b300a9005629f8ae480271504572400f8a8a2b92006c18d15c9002e2448ae480131f040044005800a2c32003c01300921fd2002c02b000a002c003801500962bc2002c00d0016006c00f80050065002e00585550b3e009c00d800d0002001c220801514d200ac56e8343014a003c00f8acf230e2c2c23a88a529264fa41db83988017006c006809f043a00040038441002a1dc40058013072a22940248b0b14d200ac4e1869f014a0e3c567839901f22ab2013c007003612ec05281ce801706c4a4b802712a9001e0038afb0052006c000809f043a08d40058b07160600ac052800f003e525c56791871ce62c2c1e08e9709d614da005c00b026a00aa005c5d10d52000400d809f046a50d400a9139043a00a44aa80a5001e007ca4b918701fe2c2c01b804d103206a45348abf159e0b942758343001500a60068af10036000489c87c309f600a43148567040e1b0c45186b501921c3a014c0050002) (q (ReplayFast.packedGroup 3 0x54009844d005a002c2094009800a463400e8017003e00bc002800f00062c2c330800d0011003e002918d003a005c00f8003170208ec010812f000e498436e84d112aa4cac018873100124a5c00794b50c11005e002918d170208ec010812f0006001c2688955002e00c40fe4017800a000c5c0823b231a0084097800709a2255400883e103f9003600280110a1a137457d8abf0b962b3a004c00517022c0a003c005058200442868021236e20ec01c80070afa0cdc08087bd146a25545c0918d0ce64e5c02c8089105a19841e686091605001e00280210f7a20ec51a8955231a0074003800d002e009a003d1b701ca) (ReplayFast.packedGroup 2 0x1400080210031000600080050f7a0d7c0028011004225548c6812f170208ec001800724c21b7400783e107aa0024581800b027605447568eb50c2a3aaa005c035028a3d347ac86151ea1002600287bd170208ec8c68021025e000c00392970196007400b801f0fae134493085cd0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41998 : (runProg 6 (evenMask 217) (s41998,get4 s41998 0) p41998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h80 h81 h84 h87 h94 h96 h100 h104 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have good : Claims4 f s41998 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,Z7337,(R u1 Z5 1)⟩,⟨(R u1 Z825 1),Z4972,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1899,(R (R Z5493 u63 63) u127 127),Z1899,Z1899⟩,⟨Z2610,Z6376,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z315 7),Z3645,Z7622,(R u7 Z315 7)⟩,⟨Z1121,(R (R Z5086 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u121 Z2119 121),Z5755,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2758,Z6694,Z2758,Z2758⟩⟩,⟨⟨Z488,Z3837,Z7839,Z488⟩,⟨(R Z1391 u92 92),(R (R Z5185 u20 20) u84 84),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u100 Z2276 100),(R (R Z5837 u63 63) u127 127),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z2927 u104 104),Z6919,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R Z625 u5 5),Z4864,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u65 Z1704 65),Z5337,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2426 u63 63),Z6092,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨(R Z3120 u92 92),(R Z7153 u104 104),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3454,(R Z7389 u104 104),(R u1 Z40 1)⟩,⟨(R (R Z912 u81 81) u84 84),Z5016,(R (R Z912 u81 81) u84 84),(R (R Z912 u81 81) u84 84)⟩,⟨Z1931,Z5557,Z1931,Z1931⟩,⟨Z2645,Z6440,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z343 7),Z3694,Z7715,(R u7 Z343 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5107 u20 20) u84 84),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2183,Z5777,Z2183,Z2183⟩,⟨(R u62 Z2789 62),Z6741,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z526,Z3878,Z526,Z526⟩,⟨Z1464,Z5212,Z1464,Z1464⟩,⟨Z2304,(R (R Z5862 u63 63) u127 127),Z2304,Z2304⟩,⟨(R u57 Z2948 57),Z6957,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z652,(R (R Z4900 u63 63) u127 127),Z652,Z652⟩,⟨(R u100 Z1751 100),(R (R Z5381 u63 63) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2456,Z6178,Z2456,Z2456⟩,⟨(R u62 Z3193 62),(R Z7189 u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨Z141,Z3506,(R Z7442 u80 80),Z141⟩,⟨Z1025,(R (R Z5041 u63 63) u127 127),Z1025,Z1025⟩,⟨(R u7 Z1981 7),Z5711,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2665,Z6528,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z427 65),Z3754,(R Z7782 u104 104),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R (R Z5148 u20 20) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,(R (R Z5795 u63 63) u127 127),Z2220,Z2220⟩,⟨Z2829,(R Z6792 u80 80),Z2829,Z2829⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4757 u20 20) u84 84),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u62 Z1519 62),(R (R Z5267 u63 63) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2345,Z5968,Z2345,Z2345⟩,⟨(R u121 Z2964 121),Z7032,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4919 u20 20) u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u100 Z1793 100),Z5412,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2506 u80 80) u104 104),Z6244,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨(R u126 (R u96 Z3305 96) 126),Z7263,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩⟩,⟨⟨⟨Z287,Z3569,(R (R Z7479 u80 80) u104 104),Z287⟩,⟨Z1077,(R (R Z5066 u20 20) u84 84),Z1077,Z1077⟩,⟨(R Z2024 u104 104),Z5736,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u100 Z2706 100),Z6640,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z469,Z3803,Z7820,Z469⟩,⟨Z1341,(R (R Z5166 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2245,(R (R Z5813 u63 63) u127 127),Z2245,Z2245⟩,⟨Z2878,Z6893,Z2878,Z2878⟩⟩,⟨⟨Z587,Z4795,Z587,Z587⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z5307,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R u126 Z2382 126),Z6030,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u57 Z3034 57),(R Z7063 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4945,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1864 100),Z5467,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2563,(R Z6304 u80 80),Z2563,Z2563⟩,⟨Z3352,Z7287,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R Z7348 u104 104),(R u1 Z16 1)⟩,⟨Z833,(R (R Z4978 u63 63) u127 127),Z833,Z833⟩,⟨Z1905,(R (R Z5502 u63 63) u127 127),Z1905,Z1905⟩,⟨Z2619,Z6390,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z322 71),Z3661,Z7636,(R u71 Z322 71)⟩,⟨(R Z1128 u94 94),(R (R Z5092 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),(R (R Z5760 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2767,Z6700,Z2767,Z2767⟩⟩,⟨⟨Z492,Z3859,(R Z7845 u104 104),Z492⟩,⟨(R u28 Z1398 28),(R (R Z5190 u20 20) u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2280,Z5848,Z2280,Z2280⟩,⟨(R u57 Z2933 57),Z6931,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z631,Z4870,Z631,Z631⟩,⟨Z1729,Z5365,Z1729,Z1729⟩,⟨Z2431,Z6108,Z2431,Z2431⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7163 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3470,Z7393,(R u1 Z45 1)⟩,⟨Z935,Z5021,Z935,Z935⟩,⟨Z1949,Z5570,Z1949,Z1949⟩,⟨Z2651,Z6468,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z366 71),Z3710,Z7719,(R u71 Z366 71)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5111 u20 20) u84 84),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2188,Z5781,Z2188,Z2188⟩,⟨(R u126 Z2803 126),Z6750,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z538,Z4736,Z538,Z538⟩,⟨Z1472,(R (R Z5221 u63 63) u127 127),Z1472,Z1472⟩,⟨Z2316,Z5869,Z2316,Z2316⟩,⟨(R u121 Z2952 121),Z7016,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z656,(R (R Z4905 u20 20) u84 84),Z656,Z656⟩,⟨Z1755,(R (R Z5389 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2463,Z6192,Z2463,Z2463⟩,⟨(R u126 Z3198 126),(R (R Z7197 u80 80) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z3531,(R (R Z7463 u80 80) u104 104),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨Z1038,(R (R Z5050 u63 63) u127 127),Z1038,Z1038⟩,⟨(R u7 Z1990 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2671,Z6580,Z2671,Z2671⟩⟩,⟨⟨Z436,Z3760,(R Z7798 u104 104),Z436⟩,⟨(R u121 Z1280 121),(R (R Z5153 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,Z5800,Z2232,Z2232⟩,⟨(R Z2850 u63 63),Z6817,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4761 u20 20) u84 84),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R Z5276 u63 63) u127 127),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u62 Z2351 62),Z5976,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7038 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z705,Z4927,Z705,Z705⟩,⟨(R u100 Z1799 100),Z5425,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 Z2518 57),Z6262,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3319,Z7268,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z291,Z3591,(R Z7483 u80 80),Z291⟩,⟨Z1082,(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),Z1082,Z1082⟩,⟨(R Z2052 u36 36),Z5741,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2722,Z6652,Z2722,Z2722⟩⟩,⟨⟨Z476,Z3818,(R Z7824 u104 104),Z476⟩,⟨(R u28 Z1349 28),(R (R Z5173 u20 20) u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2252,Z5817,Z2252,Z2252⟩,⟨Z2888,Z6897,Z2888,Z2888⟩⟩,⟨⟨(R Z596 u92 92),Z4804,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1666 1),(R (R Z5311 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2390 126),Z6040,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u121 Z3058 121),(R Z7069 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4950,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1868 100),(R (R Z5472 u63 63) u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2581,(R Z6324 u80 80),Z2581,Z2581⟩,⟨Z3359,Z7292,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3430,Z7376,(R u65 Z23 65)⟩,⟨Z884,Z5006,Z884,Z884⟩,⟨(R Z1919 u69 69),(R (R Z5508 u63 63) u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2629,Z6400,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z335 7),Z3671,Z7672,(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R (R Z5096 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,Z5766,Z2145,Z2145⟩,⟨Z2772,Z6713,Z2772,Z2772⟩⟩,⟨⟨(R Z514 u3 3),Z3863,Z7851,(R Z514 u3 3)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5197,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2284,(R (R Z5852 u63 63) u127 127),Z2284,Z2284⟩,⟨(R u57 Z2939 57),(R Z6938 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z638,(R (R Z4882 u63 63) u127 127),Z638,Z638⟩,⟨(R u100 Z1739 100),Z5370,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2440,Z6136,Z2440,Z2440⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7171,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3481,(R Z7403 u80 80),(R u65 Z65 65)⟩,⟨(R (R Z942 u3 3) u20 20),Z5030,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1959,Z5577,Z1959,Z1959⟩,⟨Z2657,Z6484,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z392 1),Z3718,(R Z7726 u104 104),(R u1 Z392 1)⟩,⟨(R u96 Z1228 96),(R (R Z5139 u20 20) u84 84),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2198,(R (R Z5785 u63 63) u127 127),Z2198,Z2198⟩,⟨(R u126 Z2812 126),Z6761,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z544 u67 67),Z4744,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R Z1495 u94 94),Z5233,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2325,Z5890,Z2325,Z2325⟩,⟨(R u121 Z2956 121),Z7023,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z664,(R (R Z4911 u20 20) u84 84),Z664,Z664⟩,⟨Z1763,Z5401,Z1763,Z1763⟩,⟨(R Z2478 u64 64),(R Z6216 u104 104),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R u126 Z3204 126),(R Z7201 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z3547,(R Z7468 u80 80),(R (R Z188 u67 67) u84 84)⟩,⟨(R Z1049 u5 5),(R (R Z5056 u63 63) u127 127),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u7 Z1996 7),(R (R Z5724 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2693,Z6600,Z2693,Z2693⟩⟩,⟨⟨Z452,Z3776,(R Z7808 u104 104),Z452⟩,⟨(R u28 Z1300 28),(R (R Z5158 u20 20) u84 84),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2236,Z5804,Z2236,Z2236⟩,⟨Z2857,Z6884,Z2857,Z2857⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4765 u20 20) u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 Z1582 96),(R (R Z5297 u63 63) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 Z2360 62),Z6004,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7046,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4934,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1847 100),Z5457,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 Z2538 121),(R Z6276 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3323,Z7276,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3611,(R Z7487 u80 80),(R Z295 u69 69)⟩,⟨Z1102,(R (R Z5078 u20 20) u84 84),Z1102,Z1102⟩,⟨(R Z2056 u36 36),(R (R Z5746 u63 63) u127 127),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2732,Z6664,Z2732,Z2732⟩⟩,⟨⟨Z480,Z3824,Z7828,Z480⟩,⟨Z1381,(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),Z1381,Z1381⟩,⟨Z2261,Z5826,Z2261,Z2261⟩,⟨(R Z2900 u64 64),(R Z6902 u80 80),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z605,Z4815,Z605,Z605⟩,⟨(R u65 Z1689 65),Z5323,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2396,Z6052,Z2396,Z2396⟩,⟨Z3071,(R Z7078 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R Z779 u32 32),Z4956,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1879,Z5479,Z1879,Z1879⟩,⟨Z2586,(R Z6336 u80 80),Z2586,Z2586⟩,⟨Z3376,(R Z7298 u80 80),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3446,Z7382,(R u1 Z36 1)⟩,⟨Z908,Z5012,Z908,Z908⟩,⟨(R Z1923 u69 69),Z5548,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2640,Z6424,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z339 7),Z3689,Z7686,(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R (R Z5100 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2161,Z5770,Z2161,Z2161⟩,⟨(R u62 Z2781 62),Z6732,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z519 u3 3),Z3874,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1455,Z5206,Z1455,Z1455⟩,⟨(R u100 Z2288 100),Z5857,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u57 Z2944 57),(R Z6942 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z4888 u63 63) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1744,Z5376,Z1744,Z1744⟩,⟨(R Z2451 u127 127),Z6160,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨(R u62 Z3183 62),(R Z7183 u104 104),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R Z7437 u80 80),(R u65 Z69 65)⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z5036,(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨(R Z1974 u104 104),(R (R Z5585 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2661,Z6508,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z418 65),Z3735,Z7730,(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R (R Z5144 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z5789,Z2210,Z2210⟩,⟨(R u126 Z2818 126),(R Z6779 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z548,(R (R Z4751 u20 20) u84 84),Z548,Z548⟩,⟨(R u62 Z1507 62),Z5262,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2336,Z5918,Z2336,Z2336⟩,⟨(R u121 Z2960 121),(R Z7028 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z678,(R (R Z4915 u20 20) u84 84),Z678,Z678⟩,⟨(R (R Z1789 u3 3) u36 36),Z5405,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R (R Z2502 u80 80) u104 104),Z6232,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨(R u126 Z3301 126),(R Z7243 u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3563,(R Z7472 u80 80),(R Z268 u5 5)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R Z5062 u20 20) u84 84),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u71 Z2019 71),(R (R Z5731 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u100 Z2698 100),Z6622,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z458,Z3783,Z7814,Z458⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5162 u20 20) u84 84),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2240,Z5809,Z2240,Z2240⟩,⟨(R Z2874 u87 87),Z6888,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u28 Z565 28),Z4770,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u96 Z1641 96),(R (R Z5302 u63 63) u127 127),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u62 Z2367 62),Z6020,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u57 Z3021 57),Z7052,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4938,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1854 100),(R (R Z5463 u63 63) u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 Z2550 121),Z6288,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3328,(R Z7283 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3633,(R Z7559 u104 104),(R u7 Z304 7)⟩,⟨Z1109,(R (R Z5082 u20 20) u84 84),Z1109,Z1109⟩,⟨(R u57 Z2095 57),Z5750,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2743,(R Z6680 u104 104),Z2743,Z2743⟩⟩,⟨⟨Z484,Z3830,(R Z7834 u104 104),Z484⟩,⟨Z1387,(R (R Z5181 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2272,Z5832,Z2272,Z2272⟩,⟨Z2913,Z6911,Z2913,Z2913⟩⟩,⟨⟨Z618,Z4855,Z618,Z618⟩,⟨(R u65 Z1698 65),Z5331,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2405,Z6076,Z2405,Z2405⟩,⟨(R Z3092 u64 64),Z7087,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z784 u32 32),Z4964,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1894 u5 5),Z5484,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2602,(R Z6348 u80 80),Z2602,Z2602⟩,⟨Z3384,(R Z7304 u80 80),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,(R Z7338 u104 104),(R u1 Z6 1)⟩,⟨(R u1 Z827 1),Z4975,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1900,Z5495,Z1900,Z1900⟩,⟨Z2611,Z6380,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z316 7),Z3647,(R Z7624 u104 104),(R u7 Z316 7)⟩,⟨(R Z1124 u94 94),(R (R (R (R Z5087 u20 20) u63 63) u84 84) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2121 121),Z5757,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2761,Z6695,Z2761,Z2761⟩⟩,⟨⟨Z489,Z3840,Z7842,Z489⟩,⟨(R Z1392 u92 92),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 Z2277 100),(R (R Z5842 u63 63) u127 127),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z2928 u104 104),Z6925,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z626,Z4866,Z626,Z626⟩,⟨Z1706,Z5338,Z1706,Z1706⟩,⟨(R Z2427 u63 63),Z6094,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨(R Z3121 u92 92),Z7156,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,(R Z7390 u104 104),(R u1 Z41 1)⟩,⟨(R (R Z913 u81 81) u84 84),Z5018,(R (R Z913 u81 81) u84 84),(R (R Z913 u81 81) u84 84)⟩,⟨Z1937,(R (R Z5558 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2646,Z6448,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z344 7),Z3696,Z7716,(R u7 Z344 7)⟩,⟨(R Z1205 u20 20),(R (R Z5108 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2185,(R (R Z5778 u63 63) u127 127),Z2185,Z2185⟩,⟨(R u62 Z2790 62),Z6744,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z529,Z3879,Z529,Z529⟩,⟨Z1469,Z5215,Z1469,Z1469⟩,⟨Z2308,Z5863,Z2308,Z2308⟩,⟨(R u121 Z2949 121),Z6975,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z653,(R (R Z4902 u63 63) u127 127),Z653,Z653⟩,⟨(R u100 Z1752 100),Z5383,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2458,Z6180,Z2458,Z2458⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7191 u80 80),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3519,(R Z7443 u80 80),(R (R Z162 u3 3) u20 20)⟩,⟨Z1027,Z5045,Z1027,Z1027⟩,⟨(R u7 Z1984 7),Z5713,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2666,Z6532,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z428 65),Z3756,(R Z7787 u104 104),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R (R Z5150 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z5796,Z2222,Z2222⟩,⟨(R Z2846 u63 63),Z6798,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z553,(R (R Z4758 u20 20) u84 84),Z553,Z553⟩,⟨(R u62 Z1520 62),Z5273,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2346,(R Z5970 u80 80),Z2346,Z2346⟩,⟨Z2965,Z7033,Z2965,Z2965⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u100 Z1794 100),(R (R Z5414 u63 63) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2507,Z6248,Z2507,Z2507⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7265,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨Z288,Z3570,(R (R Z7480 u80 80) u104 104),Z288⟩,⟨Z1078,(R (R Z5067 u20 20) u84 84),Z1078,Z1078⟩,⟨Z2044,(R (R Z5737 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u100 Z2709 100),Z6644,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z470,Z3805,Z7821,Z470⟩,⟨(R u28 Z1344 28),(R (R Z5169 u20 20) u84 84),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2246,Z5814,Z2246,Z2246⟩,⟨Z2881,Z6894,Z2881,Z2881⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4797,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z5308,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨(R u126 Z2384 126),Z6031,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u121 Z3046 121),Z7064,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4947,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5468,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2572,(R Z6308 u80 80),Z2572,Z2572⟩,⟨Z3353,Z7288,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3425,Z7349,(R u1 Z17 1)⟩,⟨Z864,Z5002,Z864,Z864⟩,⟨Z1908,Z5503,Z1908,Z1908⟩,⟨Z2620,Z6392,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z331 71),Z3663,Z7660,(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R (R Z5093 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z5761,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2769,Z6704,Z2769,Z2769⟩⟩,⟨⟨Z493,Z3860,(R Z7847 u104 104),Z493⟩,⟨(R u28 Z1404 28),(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2281,(R (R Z5849 u63 63) u127 127),Z2281,Z2281⟩,⟨(R u57 Z2935 57),(R Z6932 u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z632,Z4872,Z632,Z632⟩,⟨Z1730,Z5366,Z1730,Z1730⟩,⟨Z2432,(R Z6112 u80 80),Z2432,Z2432⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7165 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3471,Z7394,(R u65 Z62 65)⟩,⟨(R (R Z938 u3 3) u20 20),Z5022,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1950,(R (R Z5571 u63 63) u127 127),Z1950,Z1950⟩,⟨Z2652,Z6472,Z2652,Z2652⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z3712,Z7721,(R (R Z386 u80 80) u104 104)⟩,⟨(R u96 Z1222 96),(R (R Z5112 u20 20) u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2189,(R (R Z5782 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u126 Z2806 126),Z6751,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z540 u67 67),Z4740,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1484,Z5225,Z1484,Z1484⟩,⟨Z2318,(R (R Z5870 u63 63) u127 127),Z2318,Z2318⟩,⟨(R u121 Z2953 121),(R Z7017 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z657,(R (R Z4906 u20 20) u84 84),Z657,Z657⟩,⟨Z1756,Z5393,Z1756,Z1756⟩,⟨Z2472,Z6200,Z2472,Z2472⟩,⟨(R u126 Z3200 126),(R Z7198 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),Z3534,(R Z7464 u80 80),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨(R Z1044 u5 5),Z5051,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u7 Z1992 7),Z5721,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2677,(R Z6584 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z440,Z3762,Z7802,Z440⟩,⟨Z1288,(R (R Z5154 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2233,(R (R Z5801 u63 63) u127 127),Z2233,Z2233⟩,⟨(R Z2851 u63 63),Z6868,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z557,(R (R Z4762 u20 20) u84 84),Z557,Z557⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5284 u63 63) u127 127),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u62 Z2354 62),Z5980,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7039,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4929,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1805,Z5427,Z1805,Z1805⟩,⟨(R u57 Z2524 57),Z6264,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3320,Z7270,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z292,Z3606,(R Z7484 u80 80),Z292⟩,⟨Z1093,(R (R Z5073 u20 20) u84 84),Z1093,Z1093⟩,⟨(R Z2053 u36 36),(R (R Z5742 u63 63) u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2723,(R Z6654 u104 104),Z2723,Z2723⟩⟩,⟨⟨Z477,Z3820,(R Z7825 u104 104),Z477⟩,⟨Z1358,(R (R Z5174 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2254,Z5819,Z2254,Z2254⟩,⟨Z2890,Z6898,Z2890,Z2890⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4806,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u1 Z1672 1),(R (R Z5312 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2391 126),(R Z6044 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u121 Z3059 121),(R Z7075 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4951 u63 63) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5473,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2582,(R Z6328 u80 80),Z2582,Z2582⟩,⟨Z3372,(R Z7293 u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3441,Z7377,(R u65 Z32 65)⟩,⟨(R Z885 u20 20),Z5007,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1920 u69 69),(R (R Z5541 u63 63) u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2630,Z6404,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z336 7),Z3672,(R Z7678 u104 104),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R (R Z5097 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R (R Z5767 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u62 Z2774 62),Z6715,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R Z515 u3 3),Z3866,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1447,Z5202,Z1447,Z1447⟩,⟨(R u100 Z2285 100),Z5854,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u57 Z2940 57),(R Z6939 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z641,Z4883,Z641,Z641⟩,⟨(R u100 Z1740 100),Z5371,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2448 u127 127),Z6144,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7173 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,(R (R Z7406 u80 80) u104 104),(R u65 Z66 65)⟩,⟨(R Z943 u3 3),Z5031,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1971 u104 104),(R (R Z5580 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2658,Z6488,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z398 1),Z3719,Z7727,(R u1 Z398 1)⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z5140 u20 20) u84 84),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2200,Z5786,Z2200,Z2200⟩,⟨(R u126 Z2813 126),Z6762,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z545 u67 67),Z4747,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1496 u94 94),(R (R Z5234 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2330,(R Z5894 u80 80),Z2330,Z2330⟩,⟨(R u121 Z2957 121),Z7024,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z675,(R (R Z4912 u20 20) u84 84),Z675,Z675⟩,⟨Z1765,(R (R Z5402 u63 63) u127 127),Z1765,Z1765⟩,⟨(R Z2480 u64 64),Z6220,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R u126 Z3205 126),Z7207,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨Z247,Z3548,(R (R Z7469 u80 80) u104 104),Z247⟩,⟨Z1058,(R (R Z5057 u20 20) u84 84),Z1058,Z1058⟩,⟨(R u7 Z1997 7),Z5725,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2694,Z6602,Z2694,Z2694⟩⟩,⟨⟨Z453,Z3778,(R Z7809 u104 104),Z453⟩,⟨(R u28 Z1302 28),(R (R Z5159 u20 20) u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2237,(R (R Z5806 u63 63) u127 127),Z2237,Z2237⟩,⟨Z2863,Z6885,Z2863,Z2863⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4766 u20 20) u84 84),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u96 Z1585 96),Z5299,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 Z2362 62),Z6008,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7048 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4935,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1848 100),Z5458,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2541 121),Z6280,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3324,(R Z7278 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3613,(R Z7488 u80 80),(R Z296 u69 69)⟩,⟨Z1103,(R (R Z5079 u20 20) u84 84),Z1103,Z1103⟩,⟨Z2083,Z5747,Z2083,Z2083⟩,⟨Z2735,Z6668,Z2735,Z2735⟩⟩,⟨⟨Z481,Z3825,Z7829,Z481⟩,⟨Z1384,(R (R Z5178 u20 20) u84 84),Z1384,Z1384⟩,⟨(R Z2268 u36 36),(R (R Z5827 u63 63) u127 127),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R Z2902 u64 64),Z6906,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z606,Z4818,Z606,Z606⟩,⟨(R u65 Z1692 65),(R (R Z5326 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z6056,Z2401,Z2401⟩,⟨(R u28 Z3080 28),(R Z7080 u80 80),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z780,Z4959,Z780,Z780⟩,⟨Z1885,(R (R Z5480 u63 63) u127 127),Z1885,Z1885⟩,⟨Z2590,(R Z6340 u80 80),Z2590,Z2590⟩,⟨Z3378,(R Z7300 u80 80),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3447,(R Z7383 u104 104),(R u1 Z37 1)⟩,⟨Z909,Z5013,Z909,Z909⟩,⟨Z1924,Z5549,Z1924,Z1924⟩,⟨Z2642,Z6428,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z340 7),Z3690,(R Z7707 u104 104),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2162,Z5771,Z2162,Z2162⟩,⟨(R u62 Z2783 62),(R Z6733 u80 80),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z522,Z3875,Z522,Z522⟩,⟨Z1458,(R (R Z5207 u63 63) u127 127),Z1458,Z1458⟩,⟨Z2291,Z5858,Z2291,Z2291⟩,⟨(R u57 Z2945 57),(R Z6943 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z4893 u63 63) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1746,Z5378,Z1746,Z1746⟩,⟨(R Z2452 u127 127),Z6168,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨(R u62 Z3190 62),Z7186,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R Z7438 u80 80),(R u65 Z70 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5037,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1975,(R (R Z5586 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2662,Z6512,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z421 65),Z3737,Z7731,(R u65 Z421 65)⟩,⟨(R u57 Z1250 57),(R (R Z5145 u20 20) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2212,Z5790,Z2212,Z2212⟩,⟨Z2821,(R Z6780 u80 80),Z2821,Z2821⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4752 u20 20) u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1509 62),Z5264,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2339,Z5930,Z2339,Z2339⟩,⟨(R u121 Z2961 121),(R Z7029 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z683,(R (R Z4916 u20 20) u84 84),Z683,Z683⟩,⟨(R (R Z1790 u3 3) u36 36),Z5406,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R Z2503 u80 80),(R Z6236 u80 80),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨(R u126 Z3302 126),Z7245,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3564,(R Z7473 u80 80),(R Z269 u5 5)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z5063 u20 20) u84 84),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u71 Z2021 71),Z5732,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u100 Z2700 100),Z6623,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z459,Z3795,Z7816,Z459⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5163 u20 20) u84 84),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2241,(R (R Z5810 u63 63) u127 127),Z2241,Z2241⟩,⟨(R (R Z2875 u87 87) u127 127),Z6889,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨Z574,Z4773,Z574,Z574⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z5303,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨(R u62 Z2368 62),Z6024,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u57 Z3022 57),Z7054,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4941,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1858 100),Z5464,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2556 u81 81),Z6292,(R Z2556 u81 81),(R Z2556 u81 81)⟩,⟨Z3335,(R Z7284 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3635,Z7562,(R u7 Z305 7)⟩,⟨Z1114,(R (R Z5083 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u121 Z2112 121),(R (R Z5751 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2744,(R Z6682 u104 104),Z2744,Z2744⟩⟩,⟨⟨Z485,Z3831,(R Z7835 u104 104),Z485⟩,⟨(R Z1388 u92 92),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u100 Z2273 100),Z5833,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z2917,(R Z6912 u104 104),Z2917,Z2917⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z4858 u63 63) u127 127),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u65 Z1700 65),Z5333,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2408,Z6080,Z2408,Z2408⟩,⟨Z3114,Z7088,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4965 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1895 u5 5),(R (R Z5487 u63 63) u127 127),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2605,Z6352,Z2605,Z2605⟩,⟨Z3385,(R Z7305 u80 80),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,Z7339,(R u1 Z7 1)⟩,⟨(R u1 Z828 1),Z4976,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1902,(R (R Z5498 u63 63) u127 127),Z1902,Z1902⟩,⟨Z2612,(R Z6382 u104 104),Z2612,Z2612⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3649,Z7630,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5088 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),Z5758,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2764,Z6696,Z2764,Z2764⟩⟩,⟨⟨Z490,Z3854,(R Z7843 u104 104),Z490⟩,⟨Z1393,(R (R Z5187 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2278,Z5845,Z2278,Z2278⟩,⟨(R Z2929 u104 104),(R Z6927 u104 104),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨Z628,(R (R Z4867 u63 63) u127 127),Z628,Z628⟩,⟨Z1712,(R (R Z5339 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2428,Z6100,Z2428,Z2428⟩,⟨(R Z3123 u92 92),(R Z7158 u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,(R Z7391 u104 104),(R u1 Z42 1)⟩,⟨(R (R Z914 u81 81) u84 84),Z5019,(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨Z1945,Z5559,Z1945,Z1945⟩,⟨Z2648,Z6452,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z361 71),Z3707,Z7717,(R u71 Z361 71)⟩,⟨(R Z1206 u32 32),(R (R Z5109 u20 20) u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2186,Z5779,Z2186,Z2186⟩,⟨(R u62 Z2792 62),Z6747,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z531,Z3881,Z531,Z531⟩,⟨Z1470,Z5216,Z1470,Z1470⟩,⟨Z2310,(R (R Z5865 u63 63) u127 127),Z2310,Z2310⟩,⟨(R u121 Z2950 121),Z6985,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z654,(R (R Z4903 u63 63) u127 127),Z654,Z654⟩,⟨(R u100 Z1753 100),Z5386,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2459,Z6184,Z2459,Z2459⟩,⟨(R u126 Z3195 126),(R Z7193 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3521,(R (R Z7456 u80 80) u104 104),(R (R Z163 u3 3) u36 36)⟩,⟨Z1030,(R (R Z5046 u63 63) u127 127),Z1030,Z1030⟩,⟨(R u7 Z1986 7),Z5714,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2667,Z6572,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z430 65),Z3757,(R Z7789 u104 104),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),(R (R Z5151 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,Z5798,Z2224,Z2224⟩,⟨Z2848,Z6802,Z2848,Z2848⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4759 u20 20) u84 84),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1553,Z5274,Z1553,Z1553⟩,⟨Z2347,(R Z5972 u80 80),Z2347,Z2347⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7034,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z703 u94 94),Z4921,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1796 100),(R (R Z5416 u63 63) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2509 57),Z6252,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3317,Z7266,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z289,Z3585,(R (R Z7481 u80 80) u104 104),Z289⟩,⟨Z1079,(R (R Z5068 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2046,Z5739,Z2046,Z2046⟩,⟨(R Z2714 u84 84),Z6646,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z472,Z3806,Z7822,Z472⟩,⟨(R u28 Z1346 28),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2248,(R (R Z5815 u63 63) u127 127),Z2248,Z2248⟩,⟨Z2884,Z6895,Z2884,Z2884⟩⟩,⟨⟨(R Z594 u80 80),(R (R Z4798 u63 63) u127 127),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1659,(R (R Z5309 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u126 Z2386 126),Z6032,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u121 Z3047 121),Z7067,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4948,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5469,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2576,(R Z6316 u80 80),Z2576,Z2576⟩,⟨Z3355,Z7290,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3427,Z7370,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z869,Z5004,Z869,Z869⟩,⟨Z1909,(R (R Z5505 u63 63) u127 127),Z1909,Z1909⟩,⟨Z2623,Z6395,Z2623,Z2623⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z3665,(R Z7668 u104 104),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R u7 Z1135 7),(R (R Z5094 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2131,Z5762,Z2131,Z2131⟩,⟨Z2770,Z6705,Z2770,Z2770⟩⟩,⟨⟨Z500,Z3861,Z7849,Z500⟩,⟨(R u28 Z1410 28),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2282 100),Z5850,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u57 Z2936 57),(R Z6933 u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z635,Z4874,Z635,Z635⟩,⟨(R Z1734 u36 36),Z5367,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2434,Z6120,Z2434,Z2434⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7167,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3472,Z7395,(R u65 Z63 65)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z5028 u63 63) u127 127),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1955,Z5575,Z1955,Z1955⟩,⟨Z2655,(R Z6476 u104 104),Z2655,Z2655⟩⟩,⟨⟨Z387,Z3713,(R Z7723 u104 104),Z387⟩,⟨(R u96 Z1223 96),(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2194,Z5783,Z2194,Z2194⟩,⟨(R u126 Z2807 126),Z6757,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z541 u67 67),Z4741,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1485,Z5230,Z1485,Z1485⟩,⟨Z2320,(R (R Z5871 u63 63) u127 127),Z2320,Z2320⟩,⟨(R u121 Z2954 121),Z7020,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z658,(R (R Z4907 u20 20) u84 84),Z658,Z658⟩,⟨Z1757,(R (R Z5396 u63 63) u127 127),Z1757,Z1757⟩,⟨(R Z2475 u64 64),Z6208,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R u126 Z3201 126),(R Z7199 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3545,(R Z7465 u80 80),(R u100 Z182 100)⟩,⟨(R Z1046 u5 5),(R (R Z5053 u63 63) u127 127),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u7 Z1993 7),Z5722,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6592,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z447,Z3763,Z7804,Z447⟩,⟨(R u28 Z1291 28),(R (R Z5155 u20 20) u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2234,Z5802,Z2234,Z2234⟩,⟨Z2852,Z6878,Z2852,Z2852⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4763 u20 20) u84 84),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1579 u63 63),(R (R Z5291 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2356 62),Z5984,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7040,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4932,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1817 u67 67),(R (R Z5430 u63 63) u127 127),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u57 Z2525 57),Z6268,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3321,Z7272,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z293,Z3609,(R Z7485 u80 80),Z293⟩,⟨Z1098,(R (R Z5074 u20 20) u84 84),Z1098,Z1098⟩,⟨Z2054,Z5743,Z2054,Z2054⟩,⟨Z2729,(R Z6656 u104 104),Z2729,Z2729⟩⟩,⟨⟨Z478,Z3821,(R Z7826 u104 104),Z478⟩,⟨Z1378,(R (R Z5175 u20 20) u84 84),Z1378,Z1378⟩,⟨Z2255,Z5821,Z2255,Z2255⟩,⟨Z2897,Z6899,Z2897,Z2897⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4811,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u1 Z1674 1),Z5318,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2393 126),Z6047,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u121 Z3060 121),(R Z7076 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z762,Z4952,Z762,Z762⟩,⟨(R (R u100 Z1870 100) u104 104),Z5474,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2584,(R (R Z6332 u80 80) u104 104),Z2584,Z2584⟩,⟨Z3373,(R Z7294 u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3443,(R Z7378 u104 104),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R Z887 u20 20),Z5010,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1921 u69 69),Z5542,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2632,Z6408,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z337 7),Z3675,(R Z7680 u104 104),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R (R Z5098 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2157,Z5768,Z2157,Z2157⟩,⟨(R u62 Z2777 62),(R Z6716 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z517 u3 3),Z3868,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1449,Z5203,Z1449,Z1449⟩,⟨(R u100 Z2286 100),Z5855,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u57 Z2942 57),(R Z6940 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z644,Z4885,Z644,Z644⟩,⟨(R u100 Z1741 100),(R (R Z5372 u63 63) u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2449,Z6148,Z2449,Z2449⟩,⟨(R u62 Z3181 62),Z7177,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R (R Z7429 u80 80) u104 104),(R u65 Z67 65)⟩,⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),Z5034,(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,⟨(R Z1972 u104 104),Z5581,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2659,Z6492,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z405 1),Z3732,Z7728,(R u1 Z405 1)⟩,⟨Z1235,(R (R Z5141 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2206,(R (R Z5787 u63 63) u127 127),Z2206,Z2206⟩,⟨(R u126 Z2815 126),Z6763,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z546,Z4749,Z546,Z546⟩,⟨(R Z1497 u94 94),Z5258,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2332,Z5902,Z2332,Z2332⟩,⟨(R u121 Z2958 121),Z7026,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z676,(R (R Z4913 u20 20) u84 84),Z676,Z676⟩,⟨(R (R Z1787 u3 3) u36 36),Z5403,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2486,Z6224,Z2486,Z2486⟩,⟨(R u126 Z3207 126),Z7236,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨Z265,Z3550,(R Z7470 u80 80),Z265⟩,⟨(R (R (R Z1070 u69 69) u81 81) u87 87),(R (R Z5058 u20 20) u84 84),(R (R (R Z1070 u69 69) u81 81) u87 87),(R (R (R Z1070 u69 69) u81 81) u87 87)⟩,⟨(R u71 Z2016 71),Z5728,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u100 Z2695 100),(R Z6610 u104 104),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z456,Z3780,(R Z7811 u104 104),Z456⟩,⟨Z1313,(R (R Z5160 u20 20) u84 84),Z1313,Z1313⟩,⟨Z2238,Z5807,Z2238,Z2238⟩,⟨(R Z2872 u127 127),(R Z6886 u80 80),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u28 Z563 28),(R (R (R (R Z4767 u20 20) u63 63) u84 84) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1591,Z5300,Z1591,Z1591⟩,⟨(R u62 Z2364 62),(R Z6012 u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3018,Z7050,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4936 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1852 100),Z5459,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 Z2544 121),Z6284,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3325,Z7279,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3620,Z7544,(R Z297 u69 69)⟩,⟨Z1105,(R (R Z5080 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u57 Z2086 57),Z5748,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2740,Z6672,Z2740,Z2740⟩⟩,⟨⟨Z482,Z3827,Z7831,Z482⟩,⟨Z1385,(R (R Z5179 u20 20) u84 84),Z1385,Z1385⟩,⟨(R u100 Z2270 100),Z5828,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z2904 u64 64),Z6909,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z609,Z4819,Z609,Z609⟩,⟨(R u65 Z1694 65),Z5329,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2402,Z6068,Z2402,Z2402⟩,⟨(R u28 Z3081 28),(R Z7081 u80 80),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R Z782 u32 32),Z4960,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1888,Z5481,Z1888,Z1888⟩,⟨Z2596,(R Z6342 u80 80),Z2596,Z2596⟩,⟨Z3380,(R (R Z7302 u80 80) u104 104),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3449,Z7387,(R u1 Z38 1)⟩,⟨Z910,Z5014,Z910,Z910⟩,⟨Z1925,(R (R Z5550 u63 63) u127 127),Z1925,Z1925⟩,⟨Z2643,(R Z6432 u104 104),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z341 7),Z3691,(R Z7713 u104 104),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R (R Z5104 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2166,Z5772,Z2166,Z2166⟩,⟨(R u62 Z2786 62),Z6734,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z523,Z3876,Z523,Z523⟩,⟨Z1459,Z5208,Z1459,Z1459⟩,⟨Z2295,(R (R Z5859 u63 63) u127 127),Z2295,Z2295⟩,⟨(R u57 Z2946 57),(R Z6945 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4897 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u100 Z1749 100),Z5379,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2453 u127 127),Z6172,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨(R u62 Z3191 62),Z7187,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,(R (R Z7439 u80 80) u104 104),(R u65 Z71 65)⟩,⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z5039,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨(R Z1976 u104 104),Z5709,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2663,(R Z6516 u104 104),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z422 65),Z3738,(R Z7777 u104 104),(R u65 Z422 65)⟩,⟨(R u57 Z1251 57),(R (R Z5146 u20 20) u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2213,Z5793,Z2213,Z2213⟩,⟨Z2825,(R Z6790 u80 80),Z2825,Z2825⟩⟩,⟨⟨Z550,(R (R Z4753 u20 20) u84 84),Z550,Z550⟩,⟨(R u62 Z1510 62),Z5265,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2342,Z5956,Z2342,Z2342⟩,⟨(R u121 Z2962 121),(R Z7030 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z685,(R (R Z4917 u20 20) u84 84),Z685,Z685⟩,⟨(R Z1791 u3 3),(R (R Z5407 u63 63) u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R Z2504 u80 80) u104 104),Z6238,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7246,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3566,(R (R Z7474 u80 80) u104 104),(R Z270 u5 5)⟩,⟨(R (R (R Z1075 u69 69) u81 81) u87 87),(R (R Z5064 u20 20) u84 84),(R (R (R Z1075 u69 69) u81 81) u87 87),(R (R (R Z1075 u69 69) u81 81) u87 87)⟩,⟨(R u71 Z2022 71),Z5734,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2703,Z6632,Z2703,Z2703⟩⟩,⟨⟨Z461,Z3799,(R Z7818 u104 104),Z461⟩,⟨(R Z1339 u94 94),(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2242,Z5811,Z2242,Z2242⟩,⟨(R (R Z2876 u87 87) u127 127),Z6890,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z576,Z4780,Z576,Z576⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5304,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u126 Z2377 126),Z6028,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u57 Z3032 57),Z7055,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4942,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1859 100),Z5465,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2560,(R Z6294 u80 80),Z2560,Z2560⟩,⟨Z3337,(R Z7285 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3642,Z7612,(R u7 Z306 7)⟩,⟨Z1115,(R (R Z5084 u20 20) u84 84),Z1115,Z1115⟩,⟨(R u121 Z2115 121),(R (R Z5752 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2748,(R Z6684 u104 104),Z2748,Z2748⟩⟩,⟨⟨Z486,Z3833,(R Z7836 u104 104),Z486⟩,⟨(R Z1389 u92 92),(R (R Z5183 u20 20) u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2274,(R (R Z5834 u63 63) u127 127),Z2274,Z2274⟩,⟨(R Z2925 u104 104),Z6915,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R Z621 u5 5),Z4859,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u65 Z1701 65),Z5335,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2423,(R Z6084 u104 104),Z2423,Z2423⟩,⟨Z3118,Z7094,Z3118,Z3118⟩⟩,⟨⟨(R u1 Z817 1),Z4969,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1897 u5 5),Z5490,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2607,Z6356,Z2607,Z2607⟩,⟨Z3386,(R Z7306 u80 80),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3422,Z7346,(R u1 Z15 1)⟩,⟨(R u1 Z830 1),Z4977,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1903,Z5499,Z1903,Z1903⟩,⟨Z2613,Z6386,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z320 71),Z3651,Z7631,(R u71 Z320 71)⟩,⟨(R Z1127 u94 94),(R (R Z5091 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),Z5759,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2766,Z6697,Z2766,Z2766⟩⟩,⟨⟨Z491,Z3858,(R Z7844 u104 104),Z491⟩,⟨(R u28 Z1397 28),(R (R (R (R Z5189 u20 20) u63 63) u84 84) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u100 Z2279 100),(R (R Z5846 u63 63) u127 127),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z2930 u104 104),Z6928,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨Z629,Z4869,Z629,Z629⟩,⟨Z1717,Z5363,Z1717,Z1717⟩,⟨Z2429,Z6104,Z2429,Z2429⟩,⟨Z3124,Z7160,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3469,Z7392,(R u1 Z44 1)⟩,⟨(R Z915 u81 81),(R (R Z5020 u63 63) u127 127),(R Z915 u81 81),(R Z915 u81 81)⟩,⟨Z1948,(R (R Z5565 u63 63) u127 127),Z1948,Z1948⟩,⟨Z2649,Z6460,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z363 71),Z3708,(R Z7718 u104 104),(R u71 Z363 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5110 u20 20) u84 84),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2187,Z5780,Z2187,Z2187⟩,⟨(R u126 Z2800 126),(R Z6749 u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z535,(R (R Z4733 u20 20) u84 84),Z535,Z535⟩,⟨Z1471,Z5218,Z1471,Z1471⟩,⟨Z2313,(R (R Z5868 u63 63) u127 127),Z2313,Z2313⟩,⟨(R u121 Z2951 121),(R Z6987 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z655,(R (R Z4904 u20 20) u84 84),Z655,Z655⟩,⟨(R u100 Z1754 100),Z5388,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2461,Z6188,Z2461,Z2461⟩,⟨(R u126 Z3197 126),(R Z7195 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z3524,(R Z7462 u80 80),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨Z1032,Z5048,Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z5715,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2668,Z6576,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z431 65),Z3759,Z7792,(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R (R Z5152 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,Z5799,Z2226,Z2226⟩,⟨(R Z2849 u63 63),Z6811,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z555,(R (R Z4760 u20 20) u84 84),Z555,Z555⟩,⟨(R Z1574 u32 32),Z5275,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2348,Z5974,Z2348,Z2348⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7035,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4922,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u100 Z1797 100),(R (R Z5417 u63 63) u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z2512 57),Z6260,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3318,(R Z7267 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z290,Z3589,(R (R Z7482 u80 80) u104 104),Z290⟩,⟨Z1081,(R (R Z5070 u20 20) u84 84),Z1081,Z1081⟩,⟨Z2050,Z5740,Z2050,Z2050⟩,⟨Z2719,Z6648,Z2719,Z2719⟩⟩,⟨⟨Z473,Z3808,(R Z7823 u104 104),Z473⟩,⟨(R u28 Z1347 28),(R (R Z5172 u20 20) u84 84),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2249,(R (R Z5816 u63 63) u127 127),Z2249,Z2249⟩,⟨Z2885,(R Z6896 u104 104),Z2885,Z2885⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4803,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u1 Z1663 1),Z5310,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2388 126),Z6036,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u121 Z3048 121),(R Z7068 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4949,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5471,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2579,(R Z6318 u80 80),Z2579,Z2579⟩,⟨Z3357,Z7291,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3428,(R Z7372 u104 104),(R u65 Z21 65)⟩,⟨Z882,Z5005,Z882,Z882⟩,⟨Z1914,(R (R Z5507 u63 63) u127 127),Z1914,Z1914⟩,⟨Z2625,Z6396,Z2625,Z2625⟩⟩,⟨⟨Z334,Z3670,Z7669,Z334⟩,⟨(R u7 Z1137 7),(R (R Z5095 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z5764,Z2136,Z2136⟩,⟨Z2771,Z6708,Z2771,Z2771⟩⟩,⟨⟨Z503,Z3862,Z7850,Z503⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5194,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R u100 Z2283 100),(R (R Z5851 u63 63) u127 127),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u57 Z2938 57),(R Z6935 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z637,(R (R Z4875 u63 63) u127 127),Z637,Z637⟩,⟨(R Z1735 u36 36),Z5369,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2438,Z6124,Z2438,Z2438⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7168,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3475,Z7396,(R u65 Z64 65)⟩,⟨(R (R Z941 u3 3) u20 20),Z5029,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1957,(R (R Z5576 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2656,Z6480,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z389 1),Z3716,(R Z7725 u104 104),(R u1 Z389 1)⟩,⟨Z1224,(R (R Z5138 u20 20) u84 84),Z1224,Z1224⟩,⟨Z2196,Z5784,Z2196,Z2196⟩,⟨(R u126 Z2809 126),Z6760,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z543 u67 67),Z4742,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1487,Z5232,Z1487,Z1487⟩,⟨Z2323,(R (R Z5872 u63 63) u127 127),Z2323,Z2323⟩,⟨(R u121 Z2955 121),Z7021,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z663,(R (R Z4910 u20 20) u84 84),Z663,Z663⟩,⟨Z1758,Z5399,Z1758,Z1758⟩,⟨(R Z2477 u64 64),Z6212,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R u126 Z3202 126),(R Z7200 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3546,(R Z7467 u80 80),(R u100 Z185 100)⟩,⟨(R Z1047 u5 5),(R (R Z5055 u63 63) u127 127),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u7 Z1995 7),Z5723,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6596,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z450,Z3775,Z7807,Z450⟩,⟨(R u28 Z1299 28),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2235,Z5803,Z2235,Z2235⟩,⟨Z2854,Z6882,Z2854,Z2854⟩⟩,⟨⟨Z559,(R (R Z4764 u20 20) u84 84),Z559,Z559⟩,⟨(R u96 Z1580 96),Z5294,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u62 Z2358 62),Z5988,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7042,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4933,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1846 100),Z5454,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2535 121),Z6272,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3322,Z7274,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3610,(R Z7486 u80 80),(R Z294 u69 69)⟩,⟨Z1101,(R (R Z5077 u20 20) u84 84),Z1101,Z1101⟩,⟨(R Z2055 u36 36),Z5744,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2731,Z6660,Z2731,Z2731⟩⟩,⟨⟨Z479,Z3823,Z7827,Z479⟩,⟨Z1379,(R (R Z5176 u20 20) u84 84),Z1379,Z1379⟩,⟨Z2258,(R (R Z5822 u63 63) u127 127),Z2258,Z2258⟩,⟨(R Z2899 u64 64),Z6900,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4812 u63 63) u127 127),Z599,Z599⟩,⟨(R u1 Z1675 1),Z5321,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2394 126),Z6048,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R Z3069 u127 127),(R (R Z7077 u80 80) u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z771,Z4955,Z771,Z771⟩,⟨Z1871,Z5476,Z1871,Z1871⟩,⟨Z2585,(R Z6334 u80 80),Z2585,Z2585⟩,⟨Z3375,(R Z7296 u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3445,Z7381,Z35⟩,⟨Z907,(R (R Z5011 u63 63) u127 127),Z907,Z907⟩,⟨(R Z1922 u69 69),Z5544,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2633,Z6416,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z338 7),Z3677,Z7683,(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R (R Z5099 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2159,Z5769,Z2159,Z2159⟩,⟨(R u62 Z2780 62),Z6731,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z518 u3 3),Z3873,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1450,Z5204,Z1450,Z1450⟩,⟨Z2287,(R (R Z5856 u63 63) u127 127),Z2287,Z2287⟩,⟨(R u57 Z2943 57),(R (R Z6941 u80 80) u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z646 u69 69),Z4887,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1743,Z5375,Z1743,Z1743⟩,⟨(R Z2450 u127 127),(R Z6152 u104 104),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨(R u62 Z3182 62),Z7179,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R Z7436 u80 80),(R u65 Z68 65)⟩,⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R Z5035 u63 63) u127 127),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,⟨(R Z1973 u104 104),(R (R Z5583 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2660,Z6500,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z415 65),Z3733,Z7729,(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R (R Z5142 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R (R Z5788 u63 63) u127 127),Z2207,Z2207⟩,⟨(R u126 Z2816 126),(R Z6764 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z547,(R (R Z4750 u63 63) u127 127),Z547,Z547⟩,⟨(R Z1498 u94 94),Z5261,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2334,Z5906,Z2334,Z2334⟩,⟨(R u121 Z2959 121),(R Z7027 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z677,(R (R Z4914 u20 20) u84 84),Z677,Z677⟩,⟨(R (R Z1788 u3 3) u36 36),Z5404,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R Z2501 u104 104),Z6228,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7242,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩⟩,⟨⟨⟨Z267,Z3551,(R Z7471 u80 80),Z267⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R Z5059 u20 20) u84 84),(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,⟨(R u71 Z2018 71),Z5729,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2697,Z6620,Z2697,Z2697⟩⟩,⟨⟨Z457,Z3782,Z7812,Z457⟩,⟨Z1322,(R (R Z5161 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2239,Z5808,Z2239,Z2239⟩,⟨(R (R Z2873 u87 87) u127 127),Z6887,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨Z564,Z4769,Z564,Z564⟩,⟨(R (R Z1605 u87 87) u127 127),Z5301,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u62 Z2365 62),Z6016,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u57 Z3020 57),Z7051,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4937,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1853 100),Z5460,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2547 121),Z6286,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3326,Z7281,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3632,Z7555,(R Z298 u69 69)⟩,⟨Z1108,(R (R Z5081 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R (R Z5749 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2741,(R Z6676 u104 104),Z2741,Z2741⟩⟩,⟨⟨Z483,Z3829,(R Z7833 u104 104),Z483⟩,⟨Z1386,(R (R Z5180 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2271,(R (R Z5831 u63 63) u127 127),Z2271,Z2271⟩,⟨Z2911,Z6910,Z2911,Z2911⟩⟩,⟨⟨Z615,Z4823,Z615,Z615⟩,⟨(R u65 Z1695 65),Z5330,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2403,Z6070,Z2403,Z2403⟩,⟨(R u28 Z3091 28),Z7082,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z783 u32 32),Z4962,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1893 u5 5),Z5483,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2599,(R Z6344 u80 80),Z2599,Z2599⟩,⟨Z3382,(R Z7303 u80 80),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3452,(R Z7388 u104 104),(R u1 Z39 1)⟩,⟨(R (R Z911 u81 81) u84 84),Z5015,(R (R Z911 u81 81) u84 84),(R (R Z911 u81 81) u84 84)⟩,⟨Z1928,Z5552,Z1928,Z1928⟩,⟨Z2644,Z6436,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z342 7),Z3692,Z7714,(R u7 Z342 7)⟩,⟨Z1182,(R (R Z5105 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2175,(R (R Z5773 u63 63) u127 127),Z2175,Z2175⟩,⟨(R u62 Z2787 62),Z6735,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z525,Z3877,Z525,Z525⟩,⟨Z1461,Z5211,Z1461,Z1461⟩,⟨Z2299,(R (R Z5861 u63 63) u127 127),Z2299,Z2299⟩,⟨(R u57 Z2947 57),Z6955,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z651 u69 69),Z4898,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u100 Z1750 100),Z5380,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2454,(R Z6176 u80 80),Z2454,Z2454⟩,⟨(R u62 Z3192 62),(R Z7188 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨Z87,Z3505,(R Z7440 u80 80),Z87⟩,⟨Z1023,Z5040,Z1023,Z1023⟩,⟨Z1977,Z5710,Z1977,Z1977⟩,⟨Z2664,Z6524,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z424 65),Z3739,Z7780,(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2219,Z5794,Z2219,Z2219⟩,⟨Z2826,(R Z6791 u80 80),Z2826,Z2826⟩⟩,⟨⟨Z551,(R (R Z4754 u20 20) u84 84),Z551,Z551⟩,⟨(R u62 Z1518 62),Z5266,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2344,Z5964,Z2344,Z2344⟩,⟨(R u121 Z2963 121),Z7031,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4918 u20 20) u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u100 Z1792 100),(R (R Z5411 u63 63) u127 127),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2505 u80 80) u104 104),Z6240,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨(R u126 Z3304 126),(R Z7260 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨Z286,Z3568,(R Z7478 u80 80),Z286⟩,⟨Z1076,(R (R Z5065 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z5735,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u100 Z2704 100),(R Z6636 u104 104),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z467,Z3801,Z7819,Z467⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5165 u20 20) u84 84),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2243,Z5812,Z2243,Z2243⟩,⟨(R (R Z2877 u87 87) u127 127),Z6892,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z581,(R (R Z4783 u63 63) u127 127),Z581,Z581⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R (R Z5306 u63 63) u127 127),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨(R u126 Z2380 126),Z6029,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u57 Z3033 57),Z7061,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4943,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1860 100),Z5466,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2561,(R Z6300 u80 80),Z2561,Z2561⟩,⟨Z3351,(R Z7286 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3644,Z7621,(R u7 Z314 7)⟩,⟨Z1118,(R (R Z5085 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u121 Z2117 121),Z5754,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2757,(R Z6688 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z487,Z3835,Z7838,Z487⟩,⟨(R Z1390 u92 92),(R (R Z5184 u20 20) u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2275,(R (R Z5836 u63 63) u127 127),Z2275,Z2275⟩,⟨Z2926,Z6918,Z2926,Z2926⟩⟩,⟨⟨(R Z623 u5 5),Z4861,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u65 Z1703 65),Z5336,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2425 u63 63),Z6088,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨(R Z3119 u92 92),Z7152,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u1 Z823 1),Z4971,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1898,Z5491,Z1898,Z1898⟩,⟨Z2608,Z6368,Z2608,Z2608⟩,⟨Z3388,Z7336,Z3388,Z3388⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41998 ok41998)
