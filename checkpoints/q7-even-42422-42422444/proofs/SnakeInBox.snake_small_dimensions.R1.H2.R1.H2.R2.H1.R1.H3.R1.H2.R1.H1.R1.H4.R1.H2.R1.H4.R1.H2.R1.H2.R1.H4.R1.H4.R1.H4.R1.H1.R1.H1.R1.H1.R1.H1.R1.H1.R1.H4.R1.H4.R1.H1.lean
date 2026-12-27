import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s39176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293463) (lf 7305658340891777351716) (lf 57349)) (node (lf 1318945) (lf 1144030862041055243) (lf 1318945) (lf 1318945)) (node (lf 175926223028272) (lf 1026937269984591924) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 5903624711100845686792) (lf 15772442819) (lf 15772442819))) (node (node (lf 1138699) (lf 3547567) (lf 972878685991010346) (lf 1138699)) (node (lf 15503581351) (lf 10469408796) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874249) (lf 1053947873035092032) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093924) (lf 8191291192222633558024) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11879587985) (lf 3252619) (lf 11879587985) (lf 11879587985)) (node (lf 8707709976289488437388) (lf 9372062967922403770396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 1144042956669141064) (lf 1744981) (lf 1744981)) (node (lf 1007667) (lf 936849886958714892) (lf 1007667) (lf 1007667))) (node (node (lf 972878684649324680) (lf 327691) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12819161239) (lf 864785691287486508) (lf 12819161239) (lf 12819161239)) (node (lf 15101305045) (lf 1144040757645852758) (lf 15101305045) (lf 15101305045)) (node (lf 1810621) (lf 7305703369191469744150) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1335429) (lf 3244321) (lf 855785095276511268) (lf 1335429)) (node (lf 15100813469) (lf 15033524320) (lf 15100813469) (lf 15100813469)) (node (lf 9445602264933595545760) (lf 1117018059967332404) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892455) (lf 5903651732698609958920) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 3178833) (lf 7969930285327948841008) (lf 6346382602072256233604)) (node (lf 58827831894059) (lf 85767007830044) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928820162573) (lf 1026926274868330560) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407411765419) (lf 7674512144379207122956) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 139646432870440) (lf 11745452199) (lf 11745452199)) (node (lf 47834326425623) (lf 1026943867054456908) (lf 47834326425623) (lf 47834326425623)) (node (lf 991349) (lf 7674521155976508391444) (lf 991349) (lf 991349))) (node (node (lf 18143888236557) (lf 105557411659787) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751532957909034) (lf 1144008871808434220) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862863) (lf 136354743648356) (lf 140202833862863) (lf 140202833862863)) (node (lf 1153061708849987774) (lf 6272613645666841002010) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 2483101701) (lf 3309867) (lf 828759099599880230) (lf 2483101701)) (node (lf 15235063971) (lf 17046683659) (lf 15235063971) (lf 15235063971)) (node (lf 15369674947) (lf 1008908577555447866) (lf 15369674947) (lf 15369674947)) (node (lf 135805324288167) (lf 7969732104954111623176) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187975) (lf 3277151) (lf 1044949475108126800) (lf 1187975)) (node (lf 8633913991695749628042) (lf 1144000075715411996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448519) (lf 116553870311496) (lf 14027448519) (lf 14027448519)) (node (lf 15906726061) (lf 7305604284502109274124) (lf 15906726061) (lf 15906726061))) (node (node (lf 14295408773) (lf 837755296490422283) (lf 14295408773) (lf 14295408773)) (node (lf 106114751766673) (lf 125351037075496) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865737) (lf 16643981388) (lf 66526426865737) (lf 66526426865737)) (node (lf 2040055) (lf 828753600833699860) (lf 2040055) (lf 2040055))) (node (node (lf 121506572230797) (lf 1144016568389681163) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107373) (lf 128654404042796) (lf 12685107373) (lf 12685107373)) (node (lf 123710025212121) (lf 1103463281961631756) (lf 123710025212121) (lf 123710025212121)) (node (lf 3285391) (lf 7453376403172240179226) (lf 3285391) (lf 3285391)))) (node (node (node (lf 188423) (lf 3522869) (lf 7674737338654227218470) (lf 188423)) (node (lf 125905692565667) (lf 774704902646890524) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 8412724206189379584058) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 8560081958509419560968) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731789) (lf 3309929) (lf 8191327260602071187536) (lf 2214731789)) (node (lf 97318390292621) (lf 8412724189696705167388) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292496) (lf 128649974693960) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203773452495) (lf 7453232280287582666764) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12416376969) (lf 1116978478555529244) (lf 12416376969) (lf 12416376969)) (node (lf 1387172460461703204) (lf 1117018059967332392) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14161633435) (lf 126458065109076) (lf 14161633435) (lf 14161633435)) (node (lf 1040507) (lf 8560181044298291658772) (lf 1040507) (lf 1040507))) (node (node (lf 2080595991) (lf 622599) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405487) (lf 12885426228) (lf 106115691405487) (lf 106115691405487)) (node (lf 9445746397716005191840) (lf 134705745166440) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293453) (lf 828759099197227040) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548869) (lf 3244315) (lf 8781397866791225835556) (lf 548869)) (node (lf 53330676293661) (lf 125351037157387) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421873) (lf 1144030862041055284) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134604257418583777378) (lf 7010429355525432049672) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 614411) (lf 3260743) (lf 7674755355251759988778) (lf 614411)) (node (lf 57727112241189) (lf 837755298369716252) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098593320968) (lf 105558888251456) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 61030076604459) (lf 8781695088973470040072) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 1008900880973791272) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486623764) (lf 116554004594764) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 111830139851395718072385586) (lf 7674737324360576057356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404098780955983101962) (lf 139646432772107) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 855785096216887446) (lf 105564659515436) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332690001999) (lf 17046683734) (lf 53332690001999) (lf 53332690001999)) (node (lf 14093884496544902529118) (lf 972878684648833046) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335431) (lf 3309861) (lf 999900283352629284) (lf 1335431)) (node (lf 12953329809) (lf 1144037459110920203) (lf 12953329809) (lf 12953329809)) (node (lf 1597507) (lf 15704342580) (lf 1597507) (lf 1597507)) (node (lf 61029808365639) (lf 6125039683181291503624) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 774704907278172292) (lf 3342673) (lf 891817192172601406) (lf 774704907278172292)) (node (lf 90068884532267569981440010) (lf 1053928081825792028) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 1144019866924793920) (lf 1695823) (lf 1695823)) (node (lf 1071986469458493610) (lf 8781316788803793485836) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 1144016568389681192) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 1117015860944044108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2040053) (lf 7305604288900155785236) (lf 2040053) (lf 2040053))) (node (node (lf 51129237020685) (lf 5771788299) (lf 51129237020685) (lf 51129237020685)) (node (lf 105016045559979) (lf 116559775957036) (lf 105016045559979) (lf 105016045559979)) (node (lf 1144037465621381278) (lf 139653412798566) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 17249067233) (lf 6493992588950267789338) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 9463472261) (lf 3506477) (lf 7969786164642314584102) (lf 9463472261)) (node (lf 12013887651) (lf 864776894657396764) (lf 12013887651) (lf 12013887651)) (node (lf 15302410372) (lf 12482871354) (lf 15302410372) (lf 15302410372)) (node (lf 127008828350631) (lf 828753600028393480) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302667) (lf 3440993) (lf 1071975470918910040) (lf 1302667)) (node (lf 24741897609229) (lf 8486457122796149047324) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 126450682921032) (lf 14966972619) (lf 14966972619)) (node (lf 69826438324327) (lf 828750301761896460) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10256777031044682629126) (lf 954848888546885639) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105564995960976) (lf 116554004594728) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101272277) (lf 1026937269984608340) (lf 15101272277) (lf 15101272277)) (node (lf 2039929) (lf 6494019607249497178132) (lf 2039929) (lf 2039929))) (node (node (lf 103914386137229) (lf 1026926274868150279) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 9372062976718496792620) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490649) (lf 1103490769752735756) (lf 141302345490649) (lf 141302345490649)) (node (lf 3449251) (lf 8560199061995336056858) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1237127) (lf 3473723) (lf 8781541983078813581350) (lf 1237127)) (node (lf 1026915284114751620) (lf 8264916049926136627228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113263053914246) (lf 9371972912422530613306) (lf 113263053914246) (lf 113263053914246)) (node (lf 57731273269289) (lf 972878683709308936) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 3288473609) (lf 3457387) (lf 3288473609) (lf 3288473609)) (node (lf 130303739125925) (lf 9371954881531346681884) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027440272) (lf 1026943867054456904) (lf 14027440272) (lf 14027440272)) (node (lf 1076488969238724782) (lf 828755799320117260) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12416458901) (lf 105557411561483) (lf 12416458901) (lf 12416458901)) (node (lf 12819308723) (lf 16643981352) (lf 12819308723) (lf 12819308723)) (node (lf 120960373571738) (lf 136353669906516) (lf 120960373571738) (lf 120960373571738)) (node (lf 1007709) (lf 8560262109091584475156) (lf 1007709) (lf 1007709))) (node (node (lf 6375596055) (lf 139646433067019) (lf 6375596055) (lf 6375596055)) (node (lf 17114341567) (lf 589876) (lf 17114341567) (lf 17114341567)) (node (lf 1859683) (lf 1044953869060997208) (lf 1859683) (lf 1859683)) (node (lf 3244303) (lf 936849888300892192) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548875) (lf 3375389) (lf 8560054952304818077732) (lf 548875)) (node (lf 10625756967207516225552) (lf 136348502523990) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197744801) (lf 704564) (lf 141300197744801) (lf 141300197744801)) (node (lf 13134604257418583777316) (lf 8191020976244990836744) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 1663115) (lf 3162443) (lf 972878686393663536) (lf 1663115)) (node (lf 26940786647049) (lf 8633913981795782049820) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175328513094859710474) (lf 12885524544) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 109412288167125515646877738) (lf 6051198665889813790732) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5570207763) (lf 3187075) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 1116987273641295912) (lf 7449468971) (lf 7449468971)) (node (lf 14295916693) (lf 1053958868151468108) (lf 14295916693) (lf 14295916693)) (node (lf 2007219) (lf 8191264172823892541452) (lf 2007219) (lf 2007219))) (node (node (lf 102814874558611) (lf 94563100622859) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107989974287171734) (lf 1026915279751938092) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825498701855) (lf 9371972933313251541088) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358953199) (lf 7674737329858134196246) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1597579) (lf 3260711) (lf 7969885242734605287460) (lf 1597579)) (node (lf 1335331) (lf 1144039658134208523) (lf 1335331) (lf 1335331)) (node (lf 1663171) (lf 1144050653250650164) (lf 1663171) (lf 1663171)) (node (lf 108203214755541699262988326) (lf 7674566185375712411656) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 253963) (lf 3473749) (lf 936857586492899398) (lf 253963)) (node (lf 129204227498147) (lf 954848888547278876) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449747535) (lf 8486529200181396406336) (lf 7449747535) (lf 7449747535)) (node (lf 7315742821) (lf 7305586270103599759372) (lf 7315742821) (lf 7315742821))) (node (node (lf 46732801187861) (lf 9060024331) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622121) (lf 12885426216) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348821) (lf 1117018059967332428) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523817079) (lf 828750302298767380) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478164982626875768844) (lf 139646432870411) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 105015911211163) (lf 8412724198492798189612) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 9372063010803357253738) (lf 53332689952801) (lf 53332689952801)) (node (lf 17248821441) (lf 7453232287984164061210) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 909828290939273254) (lf 10000375941)) (node (lf 29139809902627) (lf 1008892084880736284) (lf 29139809902627) (lf 29139809902627)) (node (lf 1630279) (lf 8634031091878768312378) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 7969741112153366380552) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433735) (lf 3391845) (lf 8560262132181328658494) (lf 1433735)) (node (lf 59926672416781) (lf 9371900838335818137628) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040845519) (lf 139646433067080) (lf 16040845519) (lf 16040845519)) (node (lf 13503516619794991923246) (lf 828752500785184780) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237139) (lf 85767678558219) (lf 1237139) (lf 1237139)) (node (lf 3557187619) (lf 14227767336) (lf 3557187619) (lf 3557187619)) (node (lf 14967087307) (lf 1117009263874195540) (lf 14967087307) (lf 14967087307)) (node (lf 1693419988130267224) (lf 8560081965106489327636) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 8117414157133615939724) (lf 123151745351691) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738356244511) (lf 954865381221548084) (lf 35738356244511) (lf 35738356244511)) (node (lf 141302345490593) (lf 1103490770423824406) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211529) (lf 7674584212968361459744) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134926016521) (lf 3277119) (lf 8781587019075087368230) (lf 40134926016521)) (node (lf 1368103) (lf 9371720694350722990108) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 136351925076026) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500509225) (lf 8560145008904202862600) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5436219409) (lf 3260783) (lf 5436219409) (lf 5436219409)) (node (lf 130304007577765) (lf 9371972895929856196636) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 1144037459110920264) (lf 1728595) (lf 1728595)) (node (lf 1007733) (lf 8560054939110678544396) (lf 1007733) (lf 1007733))) (node (node (lf 14564139157) (lf 116553870016523) (lf 14564139157) (lf 14564139157)) (node (lf 12819308695) (lf 1053936877918650412) (lf 12819308695) (lf 12819308695)) (node (lf 6510321741) (lf 1053965465221333078) (lf 6510321741) (lf 6510321741)) (node (lf 2105581) (lf 7674566193072293806102) (lf 2105581) (lf 2105581))) (node (node (lf 12819112095) (lf 116557561380948) (lf 12819112095) (lf 12819112095)) (node (lf 12819325087) (lf 123151745384500) (lf 12819325087) (lf 12819325087)) (node (lf 7181459491) (lf 6124949611188743929864) (lf 7181459491) (lf 7181459491)) (node (lf 3178773) (lf 7674737335355692335136) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 7453277329477995986980) (lf 77978150488493595035746308)) (node (lf 12953329823) (lf 1035951068658057312) (lf 12953329823) (lf 12953329823)) (node (lf 141300197695665) (lf 1035951066443415604) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906709733) (lf 7305586267904576503816) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000833945388945089052676) (lf 3342667) (lf 7674737344151785357360) (lf 81000833945388945089052676)) (node (lf 10920940892388331929636) (lf 864776896133988380) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15772278987) (lf 116561118134336) (lf 15772278987) (lf 15772278987)) (node (lf 131407546245291) (lf 828743704692031500) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 5771788328) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406036) (lf 128649974693964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1859795) (lf 8781587004781436207116) (lf 1859795) (lf 1859795))) (node (node (lf 12550627475) (lf 11543085063) (lf 12550627475) (lf 12550627475)) (node (lf 2039993) (lf 954857684640301100) (lf 2039993) (lf 2039993)) (node (lf 12913288357382309134366) (lf 139653010145376) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 140204310257855) (lf 7969930271034297679894) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 8781695104366632828964) (lf 7158066364012550996100)) (node (lf 6644097059) (lf 15704612970) (lf 6644097059) (lf 6644097059)) (node (lf 14161600707) (lf 9371810782835944980538) (lf 14161600707) (lf 14161600707)) (node (lf 135805726957799) (lf 6493992579054663139336) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 647199) (lf 3408215) (lf 1071965575314260038) (lf 647199)) (node (lf 6862972516324592599178) (lf 1035913683047907356) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 9371999937318829768768) (lf 6375989319) (lf 6375989319)) (node (lf 7315693613) (lf 6125012663782550487052) (lf 7315693613) (lf 7315693613))) (node (node (lf 14295408787) (lf 1105931) (lf 14295408787) (lf 14295408787)) (node (lf 11215841098488869093392) (lf 125351037042728) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769431) (lf 1144040757645852748) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800663) (lf 6493992585651732906004) (lf 8523800663) (lf 8523800663))) (node (node (lf 121506840682651) (lf 954865381221548043) (lf 121506840682651) (lf 121506840682651)) (node (lf 855787295844155546) (lf 125355869110316) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12986944728738600517664) (lf 666607519896076296) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195139) (lf 7453277323980437848090) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1220741) (lf 3391797) (lf 1044936279760633894) (lf 1220741)) (node (lf 29139809902597) (lf 1116978477548240924) (lf 29139809902597) (lf 29139809902597)) (node (lf 47834058006599) (lf 1026922976333447226) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076843046387410583718) (lf 7010555456314998652936) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695919) (lf 3539301) (lf 8781587036667273412678) (lf 1695919)) (node (lf 11068532857727317475340) (lf 1053928081825906716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750395921) (lf 14227767368) (lf 53331750395921) (lf 53331750395921)) (node (lf 131407411994831) (lf 6272640659568023879692) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14563860629) (lf 1026906483658555403) (lf 14563860629) (lf 14563860629)) (node (lf 1466531) (lf 1026943867054456872) (lf 1466531) (lf 1466531)) (node (lf 14832722075) (lf 9150593983432754987092) (lf 14832722075) (lf 14832722075)) (node (lf 9445854497302812360920) (lf 7305766418486741418004) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2214846491) (lf 1138760) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893935505438) (lf 12482723892) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123709622460577) (lf 101166210785318) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326217) (lf 7674593220167616217120) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205152082650513412) (lf 3408193) (lf 828759099868315690) (lf 9740205152082650513412)) (node (lf 10847144907794660253702) (lf 954848888547082268) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 48933166964745) (lf 954868679756546112) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835916005) (lf 8560181037701221892104) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14026940557) (lf 3482023) (lf 14026940557) (lf 14026940557)) (node (lf 8707709976289488486564) (lf 128653330300956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916739) (lf 1144039658134208584) (lf 14295916739) (lf 14295916739)) (node (lf 974931) (lf 7969786150348663422988) (lf 974931) (lf 974931))) (node (node (lf 14564139145) (lf 123151745089547) (lf 14564139145) (lf 14564139145)) (node (lf 16577405079) (lf 837764093791649836) (lf 16577405079) (lf 16577405079)) (node (lf 6241755165) (lf 1035953265466703958) (lf 6241755165) (lf 6241755165)) (node (lf 2007261) (lf 828753600967917590) (lf 2007261) (lf 2007261))) (node (node (lf 14966579355) (lf 14227767303) (lf 14966579355) (lf 14966579355)) (node (lf 17114325151) (lf 622644) (lf 17114325151) (lf 17114325151)) (node (lf 15369789603) (lf 7674476113383164837896) (lf 15369789603) (lf 15369789603)) (node (lf 3162391) (lf 8560226086891635212320) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 90117) (lf 3326231) (lf 7674593222366639472676) (lf 90117)) (node (lf 35736342749213) (lf 123154362794070) (lf 35736342749213) (lf 35736342749213)) (node (lf 175926223028256) (lf 1035944469373550644) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 6124985639985762959368) (lf 15772442787) (lf 15772442787))) (node (node (lf 106507) (lf 3162439) (lf 1044936280029069354) (lf 106507)) (node (lf 1035923583015338118) (lf 1144000075715215388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745161) (lf 12885491776) (lf 57730333745161) (lf 57730333745161)) (node (lf 16644907238) (lf 8560226073697495678984) (lf 16644907238) (lf 16644907238))) (node (node (lf 14027071633) (lf 3375481) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 837764092583575592) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 16643981384) (lf 51132995624981) (lf 51132995624981)) (node (lf 811091) (lf 1044936278015803404) (lf 811091) (lf 811091))) (node (node (lf 972878685320429704) (lf 1138728) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 16577454247) (lf 864785691555921964) (lf 16577454247) (lf 16577454247)) (node (lf 15101304989) (lf 15704342614) (lf 15101304989) (lf 15101304989)) (node (lf 1153055660864929980) (lf 7674638250666331865110) (lf 1153055660864929980) (lf 1153055660864929980)))) (node (node (node (lf 1597573) (lf 3277089) (lf 891813892295540772) (lf 1597573)) (node (lf 106113677893777) (lf 1117015861950873696) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595480224) (lf 1144039658134208564) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029942616135) (lf 6272586614173472079880) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 702640716170477700) (lf 3211601) (lf 8560226095687728234544) (lf 702640716170477700)) (node (lf 90067113590792198824411146) (lf 1008892084880998428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124504285802504266) (lf 1053947873035206720) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 129207851638955) (lf 7969660049559096819724) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 864793387331960872) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 1035951066443415628) (lf 52232641372183) (lf 52232641372183)) (node (lf 958565) (lf 6051225691885624573972) (lf 958565) (lf 958565))) (node (node (lf 15944730714125) (lf 4832264203) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104751532957909018) (lf 954857684774584364) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862815) (lf 139653278580836) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153061708313116862) (lf 828750302701420570) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1409392645) (lf 3391789) (lf 7010555472807673069606) (lf 1409392645)) (node (lf 11476983971) (lf 17046790270) (lf 11476983971) (lf 11476983971)) (node (lf 15369674885) (lf 1026922976333365306) (lf 15369674885) (lf 15369674885)) (node (lf 128108608413863) (lf 8560027915313891016712) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302673) (lf 3318163) (lf 1071971072872398928) (lf 1302673)) (node (lf 1417261) (lf 954848888681562140) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 5771984968) (lf 14966989007) (lf 14966989007)) (node (lf 15906676909) (lf 7453178237092054122508) (lf 15906676909) (lf 15906676909))) (node (node (lf 954848892909928580) (lf 864776894657298443) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864788446912544912) (lf 622632) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769417) (lf 17046683724) (lf 66526963769417) (lf 66526963769417)) (node (lf 17114783975) (lf 7305658332095684329492) (lf 17114783975) (lf 17114783975))) (node (node (lf 88521223348365) (lf 954868679756480523) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107357) (lf 9371999926323713490988) (lf 12685107357) (lf 12685107357)) (node (lf 123710025212113) (lf 666609718919331852) (lf 123710025212113) (lf 123710025212113)) (node (lf 3318163) (lf 7674737332057157451802) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 3359035) (lf 7969885243834116915238) (lf 319495)) (node (lf 125905692565637) (lf 774704902915325980) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768226848774) (lf 123157785346106) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498665) (lf 855785093397463048) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288473613) (lf 3359083) (lf 8560262142076933308496) (lf 3288473613)) (node (lf 130304007577771) (lf 8634085118581622439964) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396644407632502259728) (lf 704584) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140203773452463) (lf 7674593209172499939340) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14563860617) (lf 1144000075715018763) (lf 14563860617) (lf 14563860617)) (node (lf 1387172460461703188) (lf 15435874344) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122060556353738) (lf 128657088397396) (lf 122060556353738) (lf 122060556353738)) (node (lf 1007723) (lf 7969930269934786052116) (lf 1007723) (lf 1007723))) (node (node (lf 4228112411) (lf 1105996) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405471) (lf 123151745351732) (lf 106115691405471) (lf 106115691405471)) (node (lf 9445746397716005126304) (lf 1103490773108179006) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326221) (lf 7305703374689027883040) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155655) (lf 3277083) (lf 6494019616045590200356) (lf 155655)) (node (lf 53330676293649) (lf 1106006) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691389105) (lf 123151745466420) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076773038304280612) (lf 7305577260705321746440) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1155211) (lf 3293511) (lf 8560262121186212380714) (lf 1155211)) (node (lf 26940786663433) (lf 8264979100320919928860) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 1008911876090331200) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609034) (lf 5534689831825006821388) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1543675923) (lf 3473785) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 1026915279751708712) (lf 7449485359) (lf 7449485359)) (node (lf 12544308438262509879316) (lf 1008922871206674508) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023669) (lf 7969885229540465754124) (lf 2023669) (lf 2023669))) (node (node (lf 10404224882845061103626) (lf 94561490010123) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1107989974287270054) (lf 954857684640268332) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 69825498701911) (lf 1144050653250650198) (lf 69825498701911) (lf 69825498701911)) (node (lf 14093884496544902529086) (lf 999900282413105174) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597575) (lf 3162407) (lf 1044936279626416164) (lf 1597575)) (node (lf 15100813457) (lf 15301640199) (lf 15100813457) (lf 15100813457)) (node (lf 5033746499) (lf 1144042956669141044) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 6493974564656153624584) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253969) (lf 3375445) (lf 936853188446388286) (lf 253969)) (node (lf 102816082665643) (lf 10469572636) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465227) (lf 8412724209487914467392) (lf 5436465227) (lf 5436465227)) (node (lf 1062978719843958954) (lf 6051207673089068548108) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 105557948629032) (lf 16040583343) (lf 16040583343)) (node (lf 103367511405016791359471638) (lf 1144037459110920268) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007269) (lf 7674539170375017906196) (lf 2007269) (lf 2007269))) (node (node (lf 10478164982626875818004) (lf 125351036878859) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 103916399583387) (lf 11543429164) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 9372063008604333998182) (lf 1843297) (lf 1843297)) (node (lf 17249067201) (lf 7453223280784909303834) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 10000343173) (lf 3522861) (lf 8560081975002093977638) (lf 10000343173)) (node (lf 15235113123) (lf 85767007567900) (lf 15235113123) (lf 15235113123)) (node (lf 125358554235012) (lf 1116994970222952506) (lf 125358554235012) (lf 125358554235012)) (node (lf 135805726941383) (lf 7010510420318724866056) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433739) (lf 3490145) (lf 7674737351848366751806) (lf 1433739)) (node (lf 59926403964965) (lf 8634031075386093895708) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714443) (lf 128649974612040) (lf 16040714443) (lf 16040714443)) (node (lf 61030076833871) (lf 7305631306099873546252) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1252047976952643590) (lf 954848891969896476) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 105564995944592) (lf 1008922871206674472) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711885013) (lf 1035944469373567060) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164312) (lf 7305676346494193844244) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6936696433977169445004) (lf 12885426187) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 864795044787617948) (lf 864793387331960884) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123710025179297) (lf 936825696562053132) (lf 123710025179297) (lf 123710025179297)) (node (lf 3514795) (lf 6125057710773940551712) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 3506491) (lf 8781559997477323096102) (lf 1368199)) (node (lf 125355399856260) (lf 8486276978811053899804) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035941177349128326) (lf 126456320278586) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500738633) (lf 999900281473581064) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5435957257) (lf 3342701) (lf 5435957257) (lf 5435957257)) (node (lf 130303739125901) (lf 8486529180390187106332) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159329751184) (lf 1053965465221333064) (lf 123159329751184) (lf 123159329751184)) (node (lf 1144045712696787118) (lf 7305676342096147333132) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14563942549) (lf 9060286504) (lf 14563942549) (lf 14563942549)) (node (lf 12416606375) (lf 17046683688) (lf 12416606375) (lf 12416606375)) (node (lf 122059885199514) (lf 139652204838996) (lf 122059885199514) (lf 122059885199514)) (node (lf 893021) (lf 8560289130689348747284) (lf 893021) (lf 893021))) (node (node (lf 6375858207) (lf 139647305891916) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117039) (lf 136347495497780) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913040483) (lf 5460866824533992112136) (lf 6913040483) (lf 6913040483)) (node (lf 3260687) (lf 972878685319921696) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286739) (lf 3391773) (lf 828759099465662500) (lf 286739)) (node (lf 10805829789) (lf 136348770959446) (lf 10805829789) (lf 10805829789)) (node (lf 106115557171377) (lf 136347495612468) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638241507) (lf 8559955857719852957704) (lf 15638241507) (lf 15638241507))) (node (node (lf 1155085) (lf 3195211) (lf 1044936280431722544) (lf 1155085)) (node (lf 57727649128485) (lf 102265050841116) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175328513094792527882) (lf 1144019866924712000) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 109412288176132714901618730) (lf 6124985642184786214924) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 1144008871808172072) (lf 4228243495) (lf 4228243495)) (node (lf 14832836821) (lf 14227767372) (lf 14832836821) (lf 14832836821)) (node (lf 2023651) (lf 8560199054298754662412) (lf 2023651) (lf 2023651))) (node (node (lf 10537361555) (lf 954857684640038923) (lf 10537361555) (lf 10537361555)) (node (lf 1107989973884518550) (lf 1035922479140896812) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825364418639) (lf 126458870415456) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304358887647) (lf 7969885235038023893014) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1335443) (lf 3309863) (lf 8560181053094384680996) (lf 1335443)) (node (lf 2617548835) (lf 15435874315) (lf 2617548835) (lf 2617548835)) (node (lf 1728707) (lf 864793388137316410) (lf 1728707) (lf 1728707)) (node (lf 131407277777123) (lf 7969714090555602108424) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 385035) (lf 3490133) (lf 972886383511928902) (lf 385035)) (node (lf 129205167038635) (lf 85767678951452) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302214727) (lf 125357211287616) (lf 5302214727) (lf 5302214727)) (node (lf 7315742797) (lf 7453160222693544607756) (lf 7315742797) (lf 7315742797))) (node (node (lf 10182836931262867980292) (lf 105562176487435) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737416605737) (lf 1116998268757737512) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106603593) (lf 1144039658134208588) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147495) (lf 7305631310497920057364) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223397525) (lf 864793387331960843) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816351084699) (lf 123156845821996) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555735073) (lf 139654620758136) (lf 53332555735073) (lf 53332555735073)) (node (lf 1157564758855778496) (lf 6494019610548032061466) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 11074117765) (lf 3309873) (lf 936849888703545382) (lf 11074117765)) (node (lf 55528894275619) (lf 1026906483658653724) (lf 55528894275619) (lf 55528894275619)) (node (lf 43435608825923) (lf 116560715481146) (lf 43435608825923) (lf 43435608825923)) (node (lf 9076870068535266394310) (lf 8560036922513145774088) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695879) (lf 3424613) (lf 8781560015069509140550) (lf 1695879)) (node (lf 59926403915789) (lf 1008892084881113116) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 116554004594760) (lf 1712209) (lf 1712209)) (node (lf 13503584176538181550126) (lf 7674584201973245181964) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302679) (lf 1008892087498440732) (lf 1302679) (lf 1302679)) (node (lf 3557187603) (lf 123151745466408) (lf 3557187603) (lf 3557187603)) (node (lf 14967087259) (lf 1144030862041071700) (lf 14967087259) (lf 14967087259)) (node (lf 136905775456473) (lf 891813891221798932) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8117414155484147122316) (lf 589831) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 69823350956091) (lf 102260353220660) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709890961617) (lf 1103490771094913056) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227913) (lf 6494001599448057430048) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740061023700435124228) (lf 3309887) (lf 8191327237512327004198) (lf 9740061023700435124228)) (node (lf 56627600613411) (lf 837755296490618908) (lf 56627600613411) (lf 56627600613411)) (node (lf 57729796874311) (lf 139650460008506) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282128667113555558440) (lf 7674737322161552801800) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9731940489) (lf 3285391) (lf 9731940489) (lf 9731940489)) (node (lf 130304007577741) (lf 8634112140179386712092) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 1053967664244621384) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 828759097855049740) (lf 958563) (lf 958563))) (node (node (lf 12416458889) (lf 9060401192) (lf 12416458889) (lf 12416458889)) (node (lf 16577454265) (lf 11543150636) (lf 16577454265) (lf 16577454265)) (node (lf 6510321693) (lf 15033172054) (lf 6510321693) (lf 6510321693)) (node (lf 2105565) (lf 6272631657866327261206) (lf 2105565) (lf 2105565))) (node (node (lf 14966595743) (lf 1008922874092453972) (lf 14966595743) (lf 14966595743)) (node (lf 17114325179) (lf 125351037075508) (lf 17114325179) (lf 17114325179)) (node (lf 15504023779) (lf 6493884492663606050824) (lf 15504023779) (lf 15504023779)) (node (lf 3195157) (lf 7969885240535582031904) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 7674638258362913259556) (lf 1106053)) (node (lf 15100813471) (lf 1053965467167572064) (lf 15100813471) (lf 15100813471)) (node (lf 141300197630113) (lf 15033172020) (lf 141300197630113) (lf 141300197630113)) (node (lf 15638241445) (lf 7674521149379438624776) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017446539126980612) (lf 3391821) (lf 7969885249331675054128) (lf 81000834017446539126980612)) (node (lf 10920940888539839889416) (lf 8412580074508629049372) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15772246211) (lf 9150539929242110165056) (lf 15772246211) (lf 15772246211)) (node (lf 130307900137643) (lf 7010429357724455305228) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12013707411) (lf 3441021) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 123151745187880) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 704588) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 8560262104693537964044) (lf 1859763) (lf 1859763))) (node (node (lf 6862900449933387776138) (lf 11543085067) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711688377) (lf 1035922479140929580) (lf 16711688377) (lf 16711688377)) (node (lf 15101321423) (lf 9372063005305799114848) (lf 15101321423) (lf 15101321423)) (node (lf 140203773386943) (lf 8560226081394077073430) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1089541) (lf 3195179) (lf 828755801064947750) (lf 1089541)) (node (lf 11208532131) (lf 16644104312) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 12482838586) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 828752500516749320) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647215) (lf 3424599) (lf 972888582535184458) (lf 647215)) (node (lf 8633859947400709554314) (lf 1053928081825824796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731143) (lf 136352327729216) (lf 7449731143) (lf 7449731143)) (node (lf 7315497005) (lf 6272586616372495335436) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108525670547) (lf 774704900767711243) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215908654132681342992) (lf 589864) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882121) (lf 15704342604) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986798679) (lf 7305649324896429572116) (lf 7986798679) (lf 7986798679))) (node (node (lf 86322065875085) (lf 102260353220619) (lf 86322065875085) (lf 86322065875085)) (node (lf 846779546229620890) (lf 9150611975841031946284) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12986944728738600452128) (lf 134702523547656) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227907) (lf 909828290133966874) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1351813) (lf 3424565) (lf 1071957877524906022) (lf 1351813)) (node (lf 55528894308389) (lf 1144000075715117084) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687899719) (lf 1053944574500323386) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266164902) (lf 7305703361494888349704) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600842271574581133446) (lf 3457383) (lf 8191327255104513048646) (lf 7600842271574581133446)) (node (lf 11068532859376786243596) (lf 10469687324) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750363153) (lf 1117009263874179144) (lf 53331750363153) (lf 53331750363153)) (node (lf 131407411994799) (lf 6494001588452941152268) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805764233) (lf 1053928081825431559) (lf 10805764233) (lf 10805764233)) (node (lf 1466515) (lf 15033172008) (lf 1466515) (lf 1466515)) (node (lf 14967005387) (lf 9371954912317672259668) (lf 14967005387) (lf 14967005387)) (node (lf 9445854497302812360888) (lf 7674737328758622568468) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214846487) (lf 116553870311435) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719620923834398) (lf 1144016568389681204) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 141302345375905) (lf 134702523793446) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178765) (lf 8560036935707285307424) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205152083120300038) (lf 3440961) (lf 7305703380186586021930) (lf 9740205152083120300038)) (node (lf 10847144907794593103878) (lf 1008892084880834588) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 105558888218688) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093924) (lf 8781541966586139164680) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10805715081) (lf 3359091) (lf 10805715081) (lf 10805715081)) (node (lf 8707655931444491223180) (lf 9371999917527620468764) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916691) (lf 15435874376) (lf 14295916691) (lf 14295916691)) (node (lf 974899) (lf 8560081960708442816524) (lf 974899) (lf 974899))) (node (node (lf 828750302433935496) (lf 126453166161960) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12819259559) (lf 8633913990591875072044) (lf 12819259559) (lf 12819259559)) (node (lf 1843421) (lf 15301640278) (lf 1843421) (lf 1843421)) (node (lf 2007229) (lf 7305658333195195957270) (lf 2007229) (lf 2007229))) (node (node (lf 12819095703) (lf 14227767307) (lf 12819095703) (lf 12819095703)) (node (lf 9371810785588751483038) (lf 136347495530548) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15772475619) (lf 8559919828922833928200) (lf 15772475619) (lf 15772475619)) (node (lf 3211543) (lf 8560262115688654241824) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 155653) (lf 3162395) (lf 7969741127546529169444) (lf 155653)) (node (lf 53330676293663) (lf 123151745466379) (lf 53330676293663) (lf 53330676293663)) (node (lf 1441187619047604256) (lf 14227767348) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1876069) (lf 6493920521460625080328) (lf 1876069) (lf 1876069))) (node (node (lf 221195) (lf 3211591) (lf 7674737340853250474026) (lf 221195)) (node (lf 26940786663461) (lf 837755297698627612) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101532535098593321030) (lf 1116998268757803072) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16644907236) (lf 8191327221019652587528) (lf 16644907236) (lf 16644907236))) (node (node (lf 14027202705) (lf 3408249) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 94563100622888) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262711230546) (lf 17046683720) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 811059) (lf 7674701295563557027852) (lf 811059) (lf 811059))) (node (node (lf 972878685320413320) (lf 136348502523944) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16577454231) (lf 7822284272944942678060) (lf 16577454231) (lf 16577454231)) (node (lf 14832803997) (lf 1144042956669141078) (lf 14832803997) (lf 14832803997)) (node (lf 2089087) (lf 891813891356016662) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1138823) (lf 3326241) (lf 936849888569327652) (lf 1138823)) (node (lf 123705863938193) (lf 1117015862219309152) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933327044768) (lf 15435874356) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029942616103) (lf 7674539163777948139528) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 774698310208405636) (lf 3244369) (lf 8191327243009885143088) (lf 774698310208405636)) (node (lf 90068884478223274941366282) (lf 1026906483658915868) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285601153036) (lf 12885606464) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1071986469458690250) (lf 8191020978444014092300) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 1008908577555300392) (lf 16040452267) (lf 16040452267)) (node (lf 65426780905495) (lf 1053965465221333068) (lf 65426780905495) (lf 65426780905495)) (node (lf 958549) (lf 6125012668180596998164) (lf 958549) (lf 958549))) (node (node (lf 18143888187405) (lf 5100699659) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751532957843482) (lf 8412670155297269645356) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17114587343) (lf 128658296356966) (lf 17114587343) (lf 17114587343)) (node (lf 1148553160883421374) (lf 7305631313796454940698) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2483134469) (lf 3440941) (lf 7305703377987562766374) (lf 2483134469)) (node (lf 12013854883) (lf 774704900767809564) (lf 12013854883) (lf 12013854883)) (node (lf 15302557890) (lf 1035930175722324026) (lf 15302557890) (lf 15302557890)) (node (lf 131407143526599) (lf 8781388844198808289288) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433745) (lf 3342687) (lf 999917876880851032) (lf 1433745)) (node (lf 26941055131685) (lf 8265096193911231774748) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 123151745384520) (lf 16040730831) (lf 16040730831)) (node (lf 130307833233580) (lf 6051252709085342334988) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1237015) (lf 85766739034123) (lf 1237015) (lf 1237015)) (node (lf 105564995961004) (lf 136347495530536) (lf 105564995961004) (lf 105564995961004)) (node (lf 12691792317210438565960) (lf 1144050653250650188) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2089207) (lf 7674593213570546450452) (lf 2089207) (lf 2089207))) (node (node (lf 103914654638221) (lf 1008911878707740736) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559213) (lf 136350985551916) (lf 12953559213) (lf 12953559213)) (node (lf 123710025212065) (lf 738667312957390860) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326211) (lf 7969903251635556663322) (lf 3326211) (lf 3326211)))) (node (node (node (lf 581639) (lf 3391803) (lf 8191246172719034187814) (lf 581639)) (node (lf 94569074278532) (lf 7822194192156302082076) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821735768159698950) (lf 8634103149472806371386) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755017) (lf 891813890416492552) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5435957261) (lf 3391851) (lf 8781695128555888640080) (lf 5435957261)) (node (lf 103915460059301) (lf 123155772080156) (lf 103915460059301) (lf 103915460059301)) (node (lf 15034097870) (lf 136347495612488) (lf 15034097870) (lf 15034097870)) (node (lf 1144045712696983758) (lf 8560036924712169029644) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14564139159) (lf 3489988619) (lf 14564139159) (lf 14564139159)) (node (lf 11363716796102272647188) (lf 1117019159478976552) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122060556353690) (lf 9150639019429028773972) (lf 122060556353690) (lf 122060556353690)) (node (lf 1007675) (lf 8191291198819703324692) (lf 1007675) (lf 1007675))) (node (node (lf 6375596059) (lf 622603) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117051) (lf 125351037042740) (lf 140200686117051) (lf 140200686117051)) (node (lf 9445746397715736690848) (lf 972886379418288198) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3162383) (lf 8560081971703559094304) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155659) (lf 3293467) (lf 828755800930730020) (lf 155659)) (node (lf 10625612834976808796176) (lf 704523) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691323553) (lf 125351037157428) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134604255219359170596) (lf 7674512142180183867400) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 1269899) (lf 3342663) (lf 891813893100847152) (lf 1269899)) (node (lf 57727649128487) (lf 8412553052910864777244) (lf 57727649128487) (lf 57727649128487)) (node (lf 12175202411205714526218) (lf 1035933474257207360) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 109412288176133265261609002) (lf 5682263784414951669772) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1812111379) (lf 3506553) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 1053936877918584872) (lf 3154468903) (lf 3154468903)) (node (lf 12544308438262711230484) (lf 1026937269984591948) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2007267) (lf 8560181039900245147660) (lf 2007267) (lf 2007267))) (node (node (lf 102815008792731) (lf 837764092583575563) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107989974287270038) (lf 94563771940908) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332690001951) (lf 8634103170363527299168) (lf 53332690001951) (lf 53332690001951)) (node (lf 14093884496544902398014) (lf 1044936278686892054) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1204363) (lf 3211559) (lf 1071957877390688292) (lf 1204363)) (node (lf 15101075617) (lf 15301640203) (lf 15101075617) (lf 15101075617)) (node (lf 5570617411) (lf 16643981364) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798918) (lf 828750301493461000) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385041) (lf 3391829) (lf 972881985465417790) (lf 385041)) (node (lf 129204361732267) (lf 1116978477548503068) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465223) (lf 123158187999296) (lf 5436465223) (lf 5436465223)) (node (lf 1071985919098699946) (lf 6272568601973985820684) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 29139004465171) (lf 3539327) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450033) (lf 105558217064488) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215052822) (lf 1035953265466703948) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007253) (lf 6051252713483388846100) (lf 2007253) (lf 2007253))) (node (node (lf 10478164982626875817996) (lf 425995) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 105015911276715) (lf 1116987273641639980) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018385) (lf 136355146301546) (lf 53332690018385) (lf 53332690018385)) (node (lf 17249018081) (lf 6272640667264605274138) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074084997) (lf 3178801) (lf 855785095410728998) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 954848888546983964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125358554235012) (lf 1144016568389828666) (lf 125358554235012) (lf 125358554235012)) (node (lf 135805726941351) (lf 7305658325498614562824) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695883) (lf 3514795) (lf 8560181067388035842110) (lf 1695883)) (node (lf 26941055082509) (lf 116558702215196) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 622664) (lf 14966972615) (lf 14966972615)) (node (lf 61030076833839) (lf 7674566187574735667212) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1252047977422446598) (lf 954848888546885643) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1466419) (lf 1026937269984591912) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 1053958868151484500) (lf 16711950553) (lf 16711950553)) (node (lf 1693419988264583272) (lf 7674611227969055965204) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8117288054694580748428) (lf 1144019866924613643) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564735) (lf 102259413696564) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 1044912087619141644) (lf 141302345490641) (lf 141302345490641)) (node (lf 3383707) (lf 6493992592248802672672) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 3522875) (lf 7969930279830390702118) (lf 1630343)) (node (lf 1026915284114751620) (lf 8633850931400998748188) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 126457193447558) (lf 128655343566906) (lf 126457193447558) (lf 126457193447558)) (node (lf 66527500738601) (lf 1044936277747367944) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288604689) (lf 3162479) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511141) (lf 8634103132980131954716) (lf 103915728511141) (lf 103915728511141)) (node (lf 123159329751184) (lf 15033172040) (lf 123159329751184) (lf 123159329751184)) (node (lf 1144045712428351662) (lf 7453250294686092181516) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12416360585) (lf 9328721960) (lf 12416360585) (lf 12416360585)) (node (lf 12416606359) (lf 94563100688428) (lf 12416606359) (lf 12416606359)) (node (lf 1810525) (lf 9372062998708729348180) (lf 1810525) (lf 1810525)) (node (lf 1711434936395595868) (lf 6272586621870053474326) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10805829787) (lf 116557292945492) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117023) (lf 116553870311476) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181475939) (lf 5682227753418909384712) (lf 7181475939) (lf 7181475939)) (node (lf 3293455) (lf 1044936279357980704) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548883) (lf 3440925) (lf 7010555471708161441828) (lf 548883)) (node (lf 106113677910173) (lf 139646433148939) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557105825) (lf 139646433148980) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474425509) (lf 5903633718300100444168) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 42334217805837) (lf 3260747) (lf 7305766433879904206896) (lf 42334217805837)) (node (lf 57727112224777) (lf 864776895462899740) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893198019) (lf 954868679890862144) (lf 13893198019) (lf 13893198019)) (node (lf 131407546245347) (lf 6272559594774731063308) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 5570224147) (lf 3375485) (lf 5570224147) (lf 5570224147)) (node (lf 7449468967) (lf 4832264232) (lf 7449468967) (lf 7449468967)) (node (lf 14564368533) (lf 1117009263874179148) (lf 14564368533) (lf 14564368533)) (node (lf 2023635) (lf 8191291194421656813580) (lf 2023635) (lf 2023635))) (node (node (lf 12550643867) (lf 94563771711499) (lf 12550643867) (lf 12550643867)) (node (lf 1581241) (lf 11543314476) (lf 1581241) (lf 1581241)) (node (lf 12913153249393488019486) (lf 128657893703776) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 140204310388959) (lf 8191246163922941165590) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1597587) (lf 3326247) (lf 7969930278730879074340) (lf 1597587)) (node (lf 2885984291) (lf 15436177510) (lf 2885984291) (lf 2885984291)) (node (lf 1859779) (lf 8412580091001303466042) (lf 1859779) (lf 1859779)) (node (lf 128108608643271) (lf 8560009900915381501960) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385031) (lf 3539285) (lf 999907981276201030) (lf 385031)) (node (lf 129205167055019) (lf 1008892084881031196) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989323) (lf 126456722931776) (lf 6375989323) (lf 6375989323)) (node (lf 7315742765) (lf 7674521151578461880332) (lf 7315742765) (lf 7315742765))) (node (node (lf 10182981046450943836164) (lf 9060401163) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737416572945) (lf 116553870278696) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526426882133) (lf 1053968763756265548) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 7674566191972782178324) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223397517) (lf 102259413696523) (lf 88521223397517) (lf 88521223397517)) (node (lf 855787295844221098) (lf 9150593961442522431532) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332287299617) (lf 666607519493423112) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162371) (lf 828755800259641370) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1155205) (lf 3326257) (lf 972878685722574886) (lf 1155205)) (node (lf 29140078370853) (lf 1053928081825529884) (lf 29140078370853) (lf 29140078370853)) (node (lf 47833655337027) (lf 9150539925943575281722) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266394278) (lf 8781397851398063046664) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433759) (lf 3457381) (lf 7969930297422576746566) (lf 1433759)) (node (lf 11068262641749675245580) (lf 1026906483659030556) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53331750412361) (lf 1008922871206674504) (lf 53331750412361) (lf 53331750412361)) (node (lf 110621361574202983892762670) (lf 7969732107153134878732) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10805764245) (lf 1008892084880637963) (lf 10805764245) (lf 10805764245)) (node (lf 3959840803) (lf 128649974693928) (lf 3959840803) (lf 3959840803)) (node (lf 14832787659) (lf 8412724220483030745172) (lf 14832787659) (lf 14832787659)) (node (lf 141303956185305) (lf 936849887495585812) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8117414157133615890572) (lf 1105992) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 69823350956063) (lf 1026922976333217844) (lf 69823350956063) (lf 69823350956063)) (node (lf 123709890896033) (lf 792723702625468452) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260681) (lf 828753601639006240) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740205138888510980100) (lf 3350935) (lf 8560262118987189125158) (lf 9740205138888510980100)) (node (lf 10846892702916925472774) (lf 864776894657495068) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 44535120453641) (lf 9372062984415078187066) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751456828358694338600) (lf 7969885227341442498568) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10805715085) (lf 3309935) (lf 10805715085) (lf 10805715085)) (node (lf 130303739076749) (lf 126454307012636) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151123) (lf 15301640264) (lf 5839151123) (lf 5839151123)) (node (lf 1007735) (lf 7305703363693911605260) (lf 1007735) (lf 1007735))) (node (node (lf 14563942537) (lf 5771689995) (lf 14563942537) (lf 14563942537)) (node (lf 12416508055) (lf 1116987273641361452) (lf 12416508055) (lf 12416508055)) (node (lf 6241820749) (lf 1117015860944044118) (lf 6241820749) (lf 6241820749)) (node (lf 2105533) (lf 6493992586751244533782) (lf 2105533) (lf 2105533))) (node (node (lf 10671579287) (lf 1026937269984591883) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866543) (lf 126450682921012) (lf 140200551866543) (lf 140200551866543)) (node (lf 15772459235) (lf 828739306377019400) (lf 15772459235) (lf 15772459235)) (node (lf 3227925) (lf 8560181050895361425440) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138821) (lf 3178785) (lf 7969786163542802956324) (lf 1138821)) (node (lf 10805813393) (lf 15033491552) (lf 10805813393) (lf 10805813393)) (node (lf 7121298999747529801888) (lf 1144037459110920244) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906676901) (lf 7969669054559328321544) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293082253) (lf 3457357) (lf 8191246178216592326704) (lf 95118293082253)) (node (lf 1400875) (lf 8633941003393546321948) (lf 1400875) (lf 1400875)) (node (lf 1053955576127045770) (lf 9371900858127027437632) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407411962059) (lf 7305577262904345001996) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161191059) (lf 3473789) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 426024) (lf 12819243183) (lf 12819243183)) (node (lf 52232775720983) (lf 136347495612492) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 8781695091172493295628) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 1144008871808172043) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 11543347244) (lf 1531963) (lf 1531963)) (node (lf 17114603743) (lf 126459138850916) (lf 17114603743) (lf 17114603743)) (node (lf 1153061708850118878) (lf 6051252716781923729434) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 872488965) (lf 3244331) (lf 7305676356389798494246) (lf 872488965)) (node (lf 11476967587) (lf 16643981323) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 954865381221695546) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 7305649318299359805448) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723245044590002182) (lf 3490135) (lf 972891881070067792) (lf 81605370723245044590002182)) (node (lf 8633913991695816810634) (lf 10469605404) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449862223) (lf 139650862661696) (lf 7449862223) (lf 7449862223)) (node (lf 13429720636300764741676) (lf 828747003226963980) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10537312389) (lf 85765396856839) (lf 10537312389) (lf 10537312389)) (node (lf 11215908654132681310224) (lf 116553870311464) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287332425) (lf 1117021358502264908) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114800375) (lf 7674584206371291693076) (lf 17114800375) (lf 17114800375))) (node (node (lf 103914386186389) (lf 1026922976333217803) (lf 103914386186389) (lf 103914386186389)) (node (lf 855786745484361882) (lf 9371972904725949218860) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944728738332016672) (lf 972852294557827080) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3252619) (lf 936849887898239002) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3473717) (lf 8560145025396877279270) (lf 1105927)) (node (lf 55528894341157) (lf 774704901304713244) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 12482953274) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 7674638242969750470664) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 3178857) (lf 8560262136579375169606) (lf 1187857)) (node (lf 97318390292645) (lf 1116978477548617756) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 1144030862041055304) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140203773485263) (lf 828753600296828940) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12416458903) (lf 10469212171) (lf 12416458903) (lf 12416458903)) (node (lf 12550824099) (lf 1117015860944044072) (lf 12550824099) (lf 12550824099)) (node (lf 14967005339) (lf 125358553464916) (lf 14967005339) (lf 14967005339)) (node (lf 9445854497302812229816) (lf 7969885233938512265236) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 4228128799) (lf 123151745384459) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719070832476190) (lf 105558217064500) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9445746397716005191888) (lf 101166210834470) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195149) (lf 7305676353091263610912) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9731907717) (lf 3506497) (lf 7969786166841337839658) (lf 9731907717)) (node (lf 11745419427) (lf 1026906483658752028) (lf 11745419427) (lf 11745419427)) (node (lf 57730333810761) (lf 1008911876090298432) (lf 57730333810761) (lf 57730333810761)) (node (lf 136355080093924) (lf 7674755336560062316552) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11879456905) (lf 3391859) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488486540) (lf 136349911810076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728707) (lf 15704342600) (lf 1728707) (lf 1728707)) (node (lf 1007715) (lf 891813890684928012) (lf 1007715) (lf 1007715))) (node (node (lf 972865490509791368) (lf 128652189450280) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12819259543) (lf 102266124582956) (lf 12819259543) (lf 12819259543)) (node (lf 1810645) (lf 1144039658134208598) (lf 1810645) (lf 1810645)) (node (lf 1941725) (lf 7674593214670058078230) (lf 1941725) (lf 1941725))) (node (node (lf 14966579351) (lf 14228217940) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 139646433067060) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 5534689829625983565832) (lf 15504007363) (lf 15504007363)) (node (lf 3227927) (lf 6494001601647080685604) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 286725) (lf 3195163) (lf 8560036937906308562980) (lf 286725)) (node (lf 53328528777233) (lf 123154631229526) (lf 53328528777233) (lf 53328528777233)) (node (lf 175926222913568) (lf 1117009263874179124) (lf 175926222913568) (lf 175926222913568)) (node (lf 59930162520101) (lf 828743704423596040) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 352267) (lf 3227975) (lf 8781541985277836836906) (lf 352267)) (node (lf 22542605918217) (lf 7822257242551085383708) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 954868679756578880) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925227) (lf 8560262102494514708488) (lf 1925227) (lf 1925227))) (node (node (lf 7674638256168252833928) (lf 3424633) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 954857684640038952) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400632852) (lf 1144050653250650184) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 679987) (lf 7453376395475658784780) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 139647037456424) (lf 1269787) (lf 1269787)) (node (lf 16577257623) (lf 864785692227010604) (lf 16577257623) (lf 16577257623)) (node (lf 1826911) (lf 16643981398) (lf 1826911) (lf 1826911)) (node (lf 69826438225983) (lf 936849887629803542) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1204359) (lf 3195173) (lf 972878685588357156) (lf 1204359)) (node (lf 123708011454621) (lf 1144037459715145824) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602263833815416992) (lf 1144040757645852724) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731273252903) (lf 6051252706886319079432) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 774704907479523466) (lf 3293521) (lf 8560262124484747264048) (lf 774704907479523466)) (node (lf 90068884532267570048622602) (lf 1035913683047874588) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12249124504285802504204) (lf 1116998268757917760) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1071986469458690218) (lf 8559955859918876213260) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 12482723880) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 15033172044) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958517) (lf 828747003763834900) (lf 958517) (lf 958517))) (node (node (lf 51129505521685) (lf 116553870114827) (lf 51129505521685) (lf 51129505521685)) (node (lf 11585104749883086422042) (lf 8634031084182186917932) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114587295) (lf 136354877866086) (lf 17114587295) (lf 17114587295)) (node (lf 17249067257) (lf 7453205266386399789082) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 2483200005) (lf 3457325) (lf 7674638259462424887334) (lf 2483200005)) (node (lf 15235080355) (lf 837755296490520604) (lf 15235080355) (lf 15235080355)) (node (lf 14228668548) (lf 1053944574500241466) (lf 14228668548) (lf 14228668548)) (node (lf 131407143526567) (lf 6494001586253917896712) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695889) (lf 3408225) (lf 1044953873154637912) (lf 1695889)) (node (lf 26941055131661) (lf 8412670146501176623132) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 125351037075528) (lf 13893198023) (lf 13893198023)) (node (lf 1957999) (lf 6125039685380314759180) (lf 1957999) (lf 1957999))) (node (node (lf 1252017190627065862) (lf 85767007469579) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 97318457409680) (lf 139646433067048) (lf 97318457409680) (lf 97318457409680)) (node (lf 136904298930389) (lf 1008922871206690900) (lf 136904298930389) (lf 136904298930389)) (node (lf 2023655) (lf 8560036929110215540756) (lf 2023655) (lf 2023655))) (node (node (lf 121506840682637) (lf 1008911876090232843) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559197) (lf 139649520484396) (lf 12953559197) (lf 12953559197)) (node (lf 123710025179345) (lf 792710508485935116) (lf 123710025179345) (lf 123710025179345)) (node (lf 3350935) (lf 8191264180520473935898) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122439) (lf 3440955) (lf 8560181054193896308774) (lf 1122439)) (node (lf 125355869642914) (lf 774704903586414620) (lf 125355869642914) (lf 125355869642914)) (node (lf 127007486173379) (lf 125356808634426) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500754985) (lf 936849886690279432) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2214731785) (lf 3441003) (lf 8781695132953935151192) (lf 2214731785)) (node (lf 95119232770189) (lf 9150593952646429409308) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159329751184) (lf 139646433149000) (lf 123159329751184) (lf 123159329751184)) (node (lf 1144045712696983726) (lf 8781397853597086302220) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10805747849) (lf 102263909990440) (lf 10805747849) (lf 10805747849)) (node (lf 1387172460461588500) (lf 15704342568) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122060556288154) (lf 9371999948313946046548) (lf 122060556288154) (lf 122060556288154)) (node (lf 1007725) (lf 8560226080294565445652) (lf 1007725) (lf 1007725))) (node (node (lf 4228112407) (lf 1138764) (lf 4228112407) (lf 4228112407)) (node (lf 12953575583) (lf 126450682888244) (lf 12953575583) (lf 12953575583)) (node (lf 9445746396616225063072) (lf 972891876976427088) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3211535) (lf 891813892027105312) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286731) (lf 3326235) (lf 7969759141945038684196) (lf 286731)) (node (lf 10625756950164884652048) (lf 1138774) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 141300197744817) (lf 126450683002932) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134604257418382426148) (lf 7969660047360073564168) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1400971) (lf 3457353) (lf 936849889374634032) (lf 1400971)) (node (lf 57727112241161) (lf 8486340029205837201436) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291179273090748661770) (lf 1053947873035124800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261412394) (lf 5903624713299868942348) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3422724115) (lf 3539321) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 11543085096) (lf 4228243499) (lf 4228243499)) (node (lf 14564368595) (lf 1035944469373550668) (lf 14564368595) (lf 14564368595)) (node (lf 2007251) (lf 8781541968785162420236) (lf 2007251) (lf 2007251))) (node (node (lf 10671595675) (lf 94562832187403) (lf 10671595675) (lf 10671595675)) (node (lf 1107986675349635222) (lf 1008900880974020652) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 69825498701903) (lf 125359358771296) (lf 69825498701903) (lf 69825498701903)) (node (lf 14093884496544365527102) (lf 7674701301061115166742) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335435) (lf 3227943) (lf 7674737337554715590692) (lf 1335435)) (node (lf 8265006124671624773776) (lf 15301959780) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630403) (lf 17046683700) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118798886) (lf 7305631303900850290696) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647185) (lf 3424597) (lf 909835988728627270) (lf 647185)) (node (lf 102815948431523) (lf 1144000075715379228) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 9150593972437638709312) (lf 6376005711) (lf 6376005711)) (node (lf 1941613) (lf 6493929530858903093260) (lf 1941613) (lf 1941613))) (node (node (lf 29139004465157) (lf 85770966892555) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737416622125) (lf 105558888153128) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777753) (lf 15301640268) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 6125039689778361270292) (lf 2023543) (lf 2023543))) (node (node (lf 10478164980977407000588) (lf 1138740) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911276699) (lf 1144008871808516140) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018337) (lf 139653681234026) (lf 53332690018337) (lf 53332690018337)) (node (lf 17249018049) (lf 828753601236353050) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1122437) (lf 3211569) (lf 891813892429758502) (lf 1122437)) (node (lf 1351717) (lf 85767678656540) (lf 1351717) (lf 1351717)) (node (lf 15302557828) (lf 8412670162993851039802) (lf 15302557828) (lf 15302557828)) (node (lf 131407143297191) (lf 7674593206973476683784) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302663) (lf 3539297) (lf 7969930293024530235454) (lf 1302663)) (node (lf 59926672416805) (lf 9150539909450900865052) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714439) (lf 136347495530568) (lf 16040714439) (lf 16040714439)) (node (lf 69826438291535) (lf 6493992581253686394892) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10256777031044682629126) (lf 85770967367708) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959857203) (lf 1053958868151468072) (lf 3959857203) (lf 3959857203)) (node (lf 136354476007636) (lf 14227783764) (lf 136354476007636) (lf 136354476007636)) (node (lf 1693419988264583256) (lf 7305703368091958116372) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8117414157133615939732) (lf 116553870278667) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356244527) (lf 102259682132020) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025113761) (lf 1103490770289606676) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178761) (lf 7305649331493499338784) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3244351) (lf 8560226090190170095654) (lf 1122313)) (node (lf 125355869642884) (lf 94568469331996) (lf 125355869642884) (lf 125355869642884)) (node (lf 1035941177349128326) (lf 9371999934020294885434) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731139051561) (lf 1071957875511640072) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5436088337) (lf 3244399) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 125354795368476) (lf 97318390243469) (lf 97318390243469)) (node (lf 15034097808) (lf 1117015860944044104) (lf 15034097808) (lf 15034097808)) (node (lf 9372022478413690945710) (lf 7969759128750899150860) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14563844233) (lf 9060319272) (lf 14563844233) (lf 14563844233)) (node (lf 12819308711) (lf 1008900880973856812) (lf 12819308711) (lf 12819308711)) (node (lf 6510321749) (lf 1026943867054456918) (lf 6510321749) (lf 6510321749)) (node (lf 2105589) (lf 7305631311597431685142) (lf 2105589) (lf 2105589))) (node (node (lf 10805829783) (lf 116554004594699) (lf 10805829783) (lf 10805829783)) (node (lf 12819325103) (lf 5771984948) (lf 12819325103) (lf 12819325103)) (node (lf 7181492323) (lf 5903588682303826657288) (lf 7181492323) (lf 7181492323)) (node (lf 3326223) (lf 7305766425083811184672) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548899) (lf 3473693) (lf 7305703376888051138596) (lf 548899)) (node (lf 123705863954589) (lf 1026943869403299936) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288670369) (lf 1026943867054456884) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789605) (lf 828744803935240200) (lf 15369789605) (lf 15369789605))) (node (node (lf 80999653353768227677749252) (lf 3293515) (lf 8560145030894435418160) (lf 80999653353768227677749252)) (node (lf 57727649128457) (lf 7822284264148849655836) (lf 57727649128457) (lf 57727649128457)) (node (lf 129206509461699) (lf 8265096213702441074752) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407546245323) (lf 6493920523659648335884) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 5100699688) (lf 7449600047) (lf 7449600047)) (node (lf 14832803989) (lf 1144030862041055308) (lf 14832803989) (lf 14832803989)) (node (lf 2023603) (lf 8560226075896518934540) (lf 2023603) (lf 2023603))) (node (node (lf 12550660251) (lf 1026915279751708683) (lf 12550660251) (lf 12550660251)) (node (lf 16711688377) (lf 1116987273641525292) (lf 16711688377) (lf 16711688377)) (node (lf 12913288357932668928030) (lf 136354475212896) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 140204310388927) (lf 8560181045397803286550) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597603) (lf 3457321) (lf 8560226089090658467876) (lf 1597603)) (node (lf 2886000675) (lf 15704342539) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 105565599039546) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643239) (lf 6125057697579801018376) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 385055) (lf 3359063) (lf 1044943977549987910) (lf 385055)) (node (lf 129205167022243) (lf 1026906483658948636) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731147) (lf 128655746220096) (lf 7449731147) (lf 7449731147)) (node (lf 7315693645) (lf 6051225687487578062860) (lf 7315693645) (lf 7315693645))) (node (node (lf 10537312403) (lf 123154362793995) (lf 10537312403) (lf 10537312403)) (node (lf 91880723694654925561987088) (lf 5771952168) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348809) (lf 15435874380) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800679) (lf 6272631656766815633428) (lf 8523800679) (lf 8523800679))) (node (node (lf 103914654638235) (lf 102259682131979) (lf 103914654638235) (lf 103914654638235)) (node (lf 855787295844221082) (lf 9371954890327439704108) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12986944728738600517712) (lf 1103463281693196296) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3187075) (lf 7453250302382673575962) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 999900283486847014) (lf 11074183301)) (node (lf 55528357437477) (lf 10469310492) (lf 55528357437477) (lf 55528357437477)) (node (lf 56629748359235) (lf 9371900854828492554298) (lf 56629748359235) (lf 56629748359235)) (node (lf 8781695141208057757862) (lf 828759097586614280) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695903) (lf 3506533) (lf 8560226107782356140102) (lf 1695903)) (node (lf 11068532859376786292772) (lf 1035913683047989276) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750395977) (lf 1026937269984591944) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485287) (lf 8560027917512914272268) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10134659209) (lf 1026906483658555399) (lf 10134659209) (lf 10134659209)) (node (lf 1532083) (lf 704552) (lf 1532083) (lf 1532083)) (node (lf 14832787611) (lf 123159530176596) (lf 14832787611) (lf 14832787611)) (node (lf 136904835801273) (lf 1044936278552674324) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1302559) (lf 589835) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 1053944574500094004) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345441489) (lf 972867687720615972) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293449) (lf 7305658338692754096160) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605864921497911300) (lf 3375425) (lf 8781695105466144456742) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 85767007666204) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745223) (lf 105558217130048) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196222757367775272) (lf 8191246156226359771144) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11879456909) (lf 3342703) (lf 11879456909) (lf 11879456909)) (node (lf 6936768500368374268044) (lf 9371981903129110954012) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1745107) (lf 1117018059967332424) (lf 1745107) (lf 1745107)) (node (lf 974947) (lf 7453277316283856453644) (lf 974947) (lf 974947))) (node (node (lf 14564139169) (lf 123154362794024) (lf 14564139169) (lf 14564139169)) (node (lf 16577405095) (lf 1144008871808237612) (lf 16577405095) (lf 16577405095)) (node (lf 6241820701) (lf 1144037459110920278) (lf 6241820701) (lf 6241820701)) (node (lf 2007277) (lf 7674584207470803320854) (lf 2007277) (lf 2007277))) (node (node (lf 12819095707) (lf 1053958868151468043) (lf 12819095707) (lf 12819095707)) (node (lf 17114325167) (lf 128649974612020) (lf 17114325167) (lf 17114325167)) (node (lf 15369789635) (lf 7305541231908302716936) (lf 15369789635) (lf 15369789635)) (node (lf 3293461) (lf 7969930276531855818784) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 8560081973902582349860) (lf 1204357)) (node (lf 12953329821) (lf 15033171979) (lf 12953329821) (lf 12953329821)) (node (lf 9445602264933595545776) (lf 15301640244) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074085041039229092) (lf 8191029983444245594120) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 95118293049477) (lf 3490125) (lf 8560181059691454447664) (lf 95118293049477)) (node (lf 58827831877675) (lf 9371810766343270563868) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 1008911876090413120) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 7453151215494289850380) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10403111059) (lf 3506557) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 136347495333928) (lf 16040468655) (lf 16040468655)) (node (lf 48934106488855) (lf 139646433149004) (lf 48934106488855) (lf 48934106488855)) (node (lf 1108019663920054450) (lf 7305586274501646270484) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143888236565) (lf 102258474123275) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 1116987273641558060) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321375) (lf 128658162139236) (lf 15101321375) (lf 15101321375)) (node (lf 1153061708850118846) (lf 6125039693076896153626) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1409359877) (lf 3260715) (lf 8781415882289246978086) (lf 1409359877)) (node (lf 12013838499) (lf 16644137080) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 102260353368122) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 7674584199774221926408) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187979) (lf 3277145) (lf 999913478834339920) (lf 1187979)) (node (lf 8633913990596238000266) (lf 1116978477548535836) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448523) (lf 9372062987713613070400) (lf 14027448523) (lf 14027448523)) (node (lf 15906726117) (lf 7010456379322219577356) (lf 15906726117) (lf 15906726117))) (node (node (lf 14295474325) (lf 85765396856843) (lf 14295474325) (lf 14295474325)) (node (lf 106114751783085) (lf 123151745384488) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769429) (lf 1144042956669141068) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130791) (lf 6494001592850987663380) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914386186381) (lf 12482723851) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559227) (lf 126455380754476) (lf 12953559227) (lf 12953559227)) (node (lf 12986944727638820388896) (lf 666609718516678668) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260675) (lf 7453340374375221149722) (lf 3260675) (lf 3260675)))) (node (node (node (lf 73735) (lf 3506485) (lf 7453376409769309945894) (lf 73735)) (node (lf 88255274378863047984037892) (lf 6862963500321660567580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 1116994970223034426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 7969786148149640167432) (lf 1908841) (lf 1908841))) (node (node (lf 1140957193) (lf 3228009) (lf 8781695123058330501190) (lf 1140957193)) (node (lf 103915728511147) (lf 1144000075715493916) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396576851988690042896) (lf 123151745466440) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140203773485231) (lf 7305658327697637818380) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14563942551) (lf 10470121500) (lf 14563942551) (lf 14563942551)) (node (lf 12550824083) (lf 15301640232) (lf 12550824083) (lf 12550824083)) (node (lf 14966939803) (lf 9371972926716181774420) (lf 14966939803) (lf 14966939803)) (node (lf 9187586568371679461560) (lf 8191246162823429537812) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6375612447) (lf 125351037075467) (lf 6375612447) (lf 6375612447)) (node (lf 12953575611) (lf 105558888153140) (lf 12953575611) (lf 12953575611)) (node (lf 8302034753247350751392) (lf 1103490771497566246) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244301) (lf 7453250305681208459296) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79174032212100) (lf 3522881) (lf 8560081977201117233194) (lf 79174032212100)) (node (lf 15503515811) (lf 1035913683047710748) (lf 15503515811) (lf 15503515811)) (node (lf 48933703852041) (lf 1035933474257174592) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638249700) (lf 7969930263337716285448) (lf 15638249700) (lf 15638249700))) (node (node (lf 14026940553) (lf 3506547) (lf 14026940553) (lf 14026940553)) (node (lf 8707709974640019669132) (lf 139648446742556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728659) (lf 1117021358502264904) (lf 1728659) (lf 1728659)) (node (lf 1007699) (lf 909828289194442764) (lf 1007699) (lf 1007699))) (node (node (lf 972878685320429716) (lf 1105960) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12013854871) (lf 9371783753541599313964) (lf 12013854871) (lf 12013854871)) (node (lf 1810589) (lf 15435874390) (lf 1810589) (lf 1810589)) (node (lf 1941693) (lf 6494019608349008805910) (lf 1941693) (lf 1941693))) (node (node (lf 14966841503) (lf 1117009265149542484) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 1008922871206674484) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 5682263782215928414216) (lf 15504007331) (lf 15504007331)) (node (lf 3277079) (lf 828753601907441700) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p39176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36a8f5c1e3010a47aa92ec0c701b20d1a92dc03d0135496605e87ed118623d43695257818e0d2292ad1db107948f607484b324794946255805f08564942929c05f24a311d422f524ba49602f2927c32b0dd5493619286eaa4971fa48ed8076a49317642765247801201d23f7c7ef0179491602f8148a487030c06a8346a4831a24249523fa3b6229291ec29708f6472602f91c8a47702f43f588f310e20f6291cc523029d48de3f280bc87bb0e7c1ee5235a32609da47ec91911fa1c22919c05f050e01040395231901601ea917c0e705160c1c8cf522d87fe0cf2915c5b109c548a60eb80c301aa1e1c1ed922787fa0d228cfc05f2382230c41982750026001c8cf51c180be1f5c40091c0a44b1e1c1ed522391e621c2910c2c3068546a600c80bd23521ee2420c8c31081487e06c84eca43b08f417e488d90ea223290dc40b06912036461880ca43308f413247e78fce02f2884c0bd09c644243f2521781ee0d0a90ad1dd0419479e02b91e6a427017c06f809700ea48468ed87dea41f044c0a342a3873e0a8a906c31d07f5480606a9200a417021c15151f38e4247ca904c3d30801481e493886592322192902c05f01ce076c106814724071ff4410520181860d228ffc101069147f645488750fc511a603684c1085e11a23f0c84111861f828e8c08b01ee0bbc8e851fb920e21ea3e1c7c3115147e63a691f78eda241448c8916906f23e441b47cb8f9622ca8fac4ef0b7147ce398874c920f242448351f18fda02f28f7c8bd119a24aa456c919115944fe393834f06c520e641c913f066d1e3639c858b0f1947b61a7836092472494491917aa3d7044c0a751e9898a036a8f3c23b04c9476639391d8a3cb031c37551d9869e47628f1c2a5107702f48d4883aa3c3244441c51df846e18ac13d482f920220ba8eec82123b724043e951d580c60a2c8ea51b580c2051a0a7c061017a46d40a751d986c245941d14863924a218a8ebc72706c245e43a6484f9076213c19c51d5807e01ca3eec9130fb9463e8c783388f9b1f343c651d38e421f348bd51d180a602823dec0bd0fd21ef44178278a38b021c0318237238a0a9441691cf922620ea8e6c063238946ce07182cd067120ae5358a7f04ba2baa3e3c88d0f8702f43e387ee8f6f20ac41987b70f861f3c44591b2a3971fa405e51c9817a1f943f487b70f7a1f3c44391b3a36601da8e3c901110d471611b8276a38710ac2918464a38301cc0028146a37f013488751bd8fba213e489884ea377024425f80daa37346d405e51b78f8202f23fec9010ff946d63fe89010fd11f063e087ea90a71f0c42951b38012117a3fcc9110ff146c612d8b72a35f018402080e7231b01cc405c0bd231a1f3a3ffc8f310151f063e087ff028d466e8cd882aa35b07840a351ab922220aa403c913100d220e4888882a353244c3f351a7881a0fea8d2c81d041d468e10680bd231a20728d0c7ff11e620c28cfc14700e646763fc919b92221f3a8ccc81f0fe7244c3f9426f811e09ba8cbc7c31065465649388e5923223928c9c833017a1f0c3f6426f86460af2133c267004209ba8c8c23704e9463e05e884d231b24443f2518b8e6a2eba8c4c7310f16461e878874aa30b01b4217846ca307008c01b8264a303013c88347cd92461f3448ac9150ed943ce39890f2a2ff035c1fd5165a2ca218a8bec245048e1c7a3e5c7cb121945ee3989166a2bb45744315179920a216648c88588f93241c3e4887b080145de1968400a2eb1edc45084dea2e703642d4516d8eda16ec8b68916a2e31d0439487af072e1d728b7c8cb0f9621f4201516d9232231a8b5c209080545a610e813f039d459e3b0878c90b7216c20187c910f545964928856a2c70d8c894c76d2252216a3a7c7210e9d458640a88af921222ba8afc73d0f3d45764928902a2b7089c2f348ab915622de49288b6a2b3242442d515784960c9415d5155878e1e0a8a9c3230571454619082baa29f16dc277c90712122322272c4e5018e13ba8a6c7a70eb5452e392853309e614128a4c01f006a111a11fc23f047a0eea8a3c3b70776023c11e83230575451611e82e50571450e6358667164d44de89b8e7f08e639d289bd1371d0611dc7395141867220ac89fc911109944f61e083baa2771eac89cc3c50f0544de23e84711cf144d60368468800300240028001095a11c428f845d029244ce444913191e61ffa31fc6350c7e1c7a897c0cd01a600e2896c7230c2244ae3b688d32253242448d5127847e090438f512580da131c234512389a2036a890c73f0ebd447e25584e0a23b00d40a1511b8182033c11751198e521cf43ae51178b9e445626184eca2270354117511180ce03f403f510f80ce01fa886c1012217105c1a45109922222822edc31f0dd917562ed85d50f05170e2e685c30f0511ae036842f08d5441e03380ff00fd441603384c108d5440e2608468a2031db42008917123221e234cc69921ff0c9415e50fd84860ae287dc7210e9a182c87cc90511a3246446842d785ae43de3b6884711f2247287ac11d024e073a879c74d0f1643c648190ef924a248a875d0eb1aae43b629a8d72a1d714e429f8d4ea1d31c8433885430ea132be27c84fb0071327e29b84d7090931f664f85390a7631f264fcc7b0a86327a642cca7195e14dc642474b8e421d2a242c45b0909) (ReplayFast.packedGroup 6 0x4b6a975c38506fa1c7a974c4cd08dd4b9e18386250da1448e1959122a5cb133423552e38bea1aaa970c7f50fbd47768ee820ea5bf10bc96ec4cd22694b6e3cd92b8a5b300f403952d7869e0e8296ac20f10421ff40a352d39e0e189c78952d1806e09aa967d1ab23214b3631d846ea59705248d0827a8f7f052489887bea59303d427452c78c361d5c34252c5885e44d2961c03708914b0646687ef0f9e223403b800908b94afe47a8132a57b0c1c312914104ed4aee2918148a34b23348d252b986561bb295bc5c709d94ad611f8264a56700a413252b185860292957c85306794ab6267846aa5571f3c8d58274a5531b0417c52a786560bee26780da85ef0bec3bf82f6a4ff1e6c2d4526da48a1f6a92dc61b0895494e45e8708a3bf477c03a52458ff246b2920c11303b21f7c3fe91b4a47b025c3ef91db00e548de07c80a4a46b10bc225522f8d820bf241cc087058a08d441c484f860a213a916c76d245721fc2014435886a10cc38f521380a60bd405251eb80e6477e8ce91aca2331e9c88c51d98f9e474e3fc91b4909f08d442782a48723245c46585b687130e2438b839090730c1441c51c580c648d23dec0630f791f363b087cca23b016488e51c3811248f28d7c4b324d91ede03287b6a313076c8d742a3810e0a8a89bc4af245543ce184922c990b02249204599897a166263ec31323d5249603291de924312d48e1491f8ec2474a48ec0832425246e3b090f29233197c89b491398fa32120a3c1db028d01fe036807e922301b493f490983b64912480c1db245d23fe256925291f3020c92d48f7861a471247ac76523b123b63b0918880ef017c03b407380be01ca03cc05f00f101d602f807480f7017c03d46938ec61a4a347c7630d1d1a463b186908d1b1d8c346468b8ec61a2a306c7230c19183e391860e84eb018c13a409b8106026a152c087054906260428188831702140c5446180ca118222fc06508bd025e0418096891f0224247445d80ca1172232c06508c9118e032846284f7018c13d427780c609da13cc06304f105260308148829701840a5414d80c20532246c0890919124604484908133020c04c43658e4e0d921b1c72706c50d9e39383668a131c94284450d8e4a1432285c7250a15141e392850686c31c9c1b044938112124a3a6c7210e991e263b0878887431d941d043a78eca0e9a1d2c76507490e8e3b283a28ea31c843a845058e4a14123c5c7610f151e3e3b0878e854f021c15346118e461842304c7230c11182e391860a9177242445d48d39212234a474c91911fd226e48c889a9087246442148139232204a3ddc9010f75237e48088de8feb24043fa48cd922248da3dac9110f69224648888ec91032444448487f910221fa436c88110d92186440886090972204425481b9102206a465c8cd119522f646688bc91672334459489f919a227a40cc8cd1031238e47c88e891b723e446d489d91f22272447c8f9111d235647c88d48f8b24943e24875924a238a35ec8750d7923ce43a88f6918b21d446248a990ea22a2461c8c311e9238646188e09053230c41448c191e6230245fc8f3117d208e47988228f73244c3dc48279226209a3b6c9210ed9245e48f876c91ff245c3b648fb923a1db2475c91b0ed91c2647f87088f8b23ec38446bd91d61af200cc7c500311efe3df80188f771eec00c47b98f7200623dac7b500314856073805f242946460319190a35b044c03091aca2d316148b451ed8e4e47b23c6c7610f19455e0479156a2a3023c8a85153811e454a8a6c729229944863949120a28b023c8a2510380da440a952c103222d02a604580a8814b022c052461f8e56187a24ec09109390a0e03582828583023c16042b9811e0ae215dc08f05750af604782bca1fb023c87e42bf811e0afa3acc7290eb1146639685188d33023c34c40a38116028a050c08b0141029e04580a68eb71ca43ad475f8e521d7a3aec7290eb9066e046819a88db01b42365125886e4492888c04d22214a8e07f91bea5431ea43c1483990720a9290ad21500e54a7e1618264a3ab180401c484791f2211a3e9c7d31202214491641cd81d247520e5c1cd0f02072a907c30901da0ffc19b520383c6483c901820ca41f078c031920ea53b186c224446f80da11ba94dc7fd10dd4a662e5929783e616a2439d1c11067230c439480d901a20ca212c7730f02107a20ec4250eea107244cc875113120164888804a52b464c13d52938106038c1668045012d051e0858146a5230bfc947c0f706914a361ca8348a51702340fc927ca513096c87d528783de036a942c23b04d543fe0a88128907708ec13442a990760aa2438c39508411fae04790fe817b02f43f588f310e20f6a941c7eb01794a060b08392a4ff041426080daa4fb041493dc4c301b549e618f8348a4ef087c21347c180be02f402f87c0a4eb0b0c19c5273885e00e2938c3ff041945d6145919e8fcb02f48ba87e4a473042491c526f91061f3a936c05f01121f1c92847ed817a1fb446188f50f0e1b4a935d203042149062159240a3230c348c85269820a4992933c8851127244c4495265811e0c6406d526380be02f43f289110f9e01dc00392348b331e1c2cc524780be491a443c05f24c51fa605e87e50fd2244448087cf110e498e03a800908b949866238c4d0d92311292fc06b0636)) (q (ReplayFast.packedGroup 6 0x1822a5bc6f90df651b2a5ac5830bc551963a283e928c952ce3358608a96307c4a0854af8e621d2a9efc56f27bd4f5e2fa92e327ae1a929e7c61f00b64f3aa56c5f5055a1a9aa55c8fb113a129aa54c6b904ae0ccc16d54a78a924f2aa52c05501514be6048808f25f144a63939128a94740ec828868920b5528639f949f8f5e1d6aa4ec8eb22b20d82a4dc7af0a961d72a4cc08b011a087c0e55329a65201daa4bc7210a8615cc9bb5083a1063c0c1639092a92b15343ae5493859a3ba2a48c2570c21523e048808d0afe159aa09d4130b7152361168426a91708b421047098e1252264598504a90f1b1c3c54f279e623c9c0d08e98a8eb15eca3a5485920a216489f548386c62184487874ea903022c04782fd05ee1b0ca2f547f91aa2172a39c3c701160234a39547d9e5a06847485129a25247b2a3dc90528f321648f654778bda182aa3ac091011a16742b354738b06089c0e85471812202342be9466a8df15c4475546d8a0e51ae1b1946990c222d2a33c4f70ad151963d587a08c6718cc38f546391c621a2a30c8fb11aa18229aec4b326b9517e00e802f04d551763b288e8a8b719b44c154478eca511aa28c86128a148461a7916291f300f403a921111f1516610f8420a8af08840e85455819602fc1a353a3a74623aaa29d3cd0a095146487874ca89f0c841218282a89b0c6ca20544b80aa0292a24c6f70e06149a169c72710b223a41698366a88f1ad414f891510c60e82a22c24904961c7aa21c087060a47c2a20c23b050550fe91b83c90145499e259842b08ca499c249543d80c608cc3da543b896e10ac3158464a873022425a88cca86f0a5c82c5435862607ac8e554338b5e16d4740543181ee0b84052542f83ee0ec40cd542d8e6e1e2aa15c101285307c406d5427882e0d12a12c101284707cc06d542186320d1aa0fc31905ba507611e82b89247248c48150e78cca439c83a862b21b9506e87c874ca83317b4307534ba696117200cc8990031505e08180f51d41505601e849f01311f8611b80970fc2482a248c7db1102124291fd23f09bd504e4658916a823023c19180daa81f042c0898e8ca81b17140e3822ea8171ee43e85255a4aa482aa04c2c7046e482aa03c05b280b186c135540380b600e2a00c7a90f394ffe2fe93fd8e8e1c7a9fdc305046a0b1415253f98976188c22f53f781b2031c1418021221d113e263844ea373076c8dc814ca7eb0ec48a948c7918e22b428653f38d1a4fc61e6829d07694fbe179834b81ee02921a2c34b018a0d129f6d15910f54fae1ef835707694fa66168b1d0cda307a9f3d3e7084d4dc61e69370a7cf4bf42f353e58bd6182a9f1c4f30a62141a9efc4f327bd4f86465892aa7bf14c43c68507115e24a29eec7af0f054f6e08c819aa7b3204c46353d7864a45129eac54727954f4e26886ec889f10dc2374445888a008c22753d180aa4f3e2188446a79b22cc48b53cb8afa13dc28c53c98d624db29e3c7050c114f1645688d10c121c0c28253c38aea12929e0c3d307494efe0ca81d2a77b162c29c85b8a77723ec4718690a7731c6430f805b0866111a9dbc86722b244fa9dac2b322794ece2c38564a74f14d49d38506a76317d435253af844e10829d4c57f27514eb640c8916a75722b42c588c70b6d4ea60ca8564a74f22cc9d2c90d0e9d4e8e4578506a7431cc43a7539f86460fea9cec5f90bee00e29b9c57326e54e6e29f8504a73313dc2b153978e2a158a9cac3c10f0508968fd8402842f089410b80daa72704fc28c5391826206ba9c7c53526ed4e3647188faa7170f34201538990c620429c3c2b30d4d4e1640a881b120e4e0e3b686f50e9d4e0648a834f10c60e9a9bfd1f70e954df615983b4a6f70d3c1d35379847a0aea9b6c089010e4db29bbd1f70e9d4dd63cc83b6a6e7021404181ad841206b29b8c20108414dbe483874ea6db17b4348536b80c6222c8e3919726d3472c0078276a6cf022425b88cca6cb022c07a80daa6c7007c132536180aa028a9afc05704d54d76215847b26b7117c9378076a6b307cc081927aa26701842918921226605229abc04300c203849a9814726ab1fe43ed5353834a025a9a8c30907fe0f629a7c5fb0d4948ee18483ff24754d362c181d4a69749bc03a53498092028a9a3c4c50dd14d160fa811f03354d0e31186d08bcb17943b985dea6830c741a3533f81fa4cf6027910ea6770ffc0ee9214a673079c8da5337823207b40d9819aa5c71afc97153358336049c2b15333868e4cc606c84e8a65f04141a351d58c064752325c4c30b511916322864b0e3d4cb62c28782a6571d143ce443b887610e438f42a9810e0c3c1cf82a8a653466c13b53278bb21392992c435088d106e0e39325082b106c20a8782a64b07142ea921f06914c8e260846ea6430bcc052531f87920bfa98ec31d020210341a1531b84664aac9195241a482025a98cc10506914c5e0809302a62b186c342531388261e0a988d21101314c3e45484e2a61b0fec980c3c326014c2e18f8342a6130c7c1a3528780d24a1a983c31d23fd4c1618891caa60710341a4530186ae0eea97fc40b063a0d221f1c3e301b54bf618e81ff24f9448e0ff9122a5f71bb437592f98bf61aaa97bc5b509b94bd636082fea5e7016c22352f1841e02643ee881ea5df15d43b652ed84ee005c22f52db89a2) (q (ReplayFast.packedGroup 6 0x19c015801b04723d0c7058db51eb612047b083ab0892186c6dc8f3a875708e403680671c1636d47ad84811ec211fc7ae80eb1b9e3d7c0348f1f00d63d0c2de80c10056006c2e585c10b923ccc0ed854924b654742258f3b0f0618140208233050e48cc3e887d5104e208c12f820f04220b0c0ce83fd0796028474e81a105923ca41d58f4a9b6f01b40338e0b08fe28447ae4db580ce01b411c8f5f00d236dca79423981a6030411c847508f611e46da8f691ece4adc7b54db5847216f46da94f31c01382614589769c0311d470094f51e7938060358f451b730a1c4bb4db58472550423c84750b7a030403580690056006c6da8db91e423d147b185cb0b82172479a80e703b6152492d951d08963cf43c18605008208cc14392330fa21f54413882304be083c10882c3033a0ff405083cb1d4206841648f2b07563d326dcc06900ce36de2e385cf02f936d67b28a1b81a603042744a179c1e11c4706423980ce38440348dfd1c0e16f411c8e0102ee383c238851f1c1a173c501423980ce01a4100817d0472019c034820102fa28462a494f8847314bc03480671bfa076c6dc806b1c0638446da8db70b7a034c067806d00ba3e2c49b8a030b52288c2a7845b0a42149422c84f714321d0ca798e0d2a4611cc077874b120a2344508871f0cba0d343cd88fd1c1208e41899294942317a430985fb142e286c35886088b7b034c06080670b56278c2de8a1109da3832aa1c889238e44c48e5800d029128462d58f8b1422278c2de80d30182019caa184ed1ccd550e0b885bd00ce034c06089e309da39faa9dc5ed0d62182a852c5f30c3d39867308e528cb7034406086850d860d1a2dec65b0b7a05c4a9d45bdaa86197c32d89e30052551c23c95490ea2243446585bd0b6e15cc9af90a4aa9f224c416554d8626467a852c0d301a20304035806909da3e64836903503b60104143921507fa4294035906d00d2552e4808f98aa93551c23c95430cb6278c7c580d3018201ac01484ed20da4d7c81a828713094d7e30d935eaa8f3e2c50889e301a603040369548aa87196ca9d89e301a6030403695432a8e120c0b8954989da4352aa3cf8b142201b40b890dcaa8711e423d865b2a76278c06980c102e213b4871465b93c6034c06095430cb611ec2768f66aa8b21641b3465b93c6034c060806d2a89195e32d87130cad550e4f180d3018201b4aa1954589da3d6aaa1c9e308f253ccaa18f8b0d09550e0358f450cbe3e2c30d8f3d050e26144b787510ae2453aaa0c02b00361cb4395844aaa7b076c745553b93c6034c060953b09da3d52a9dd53b02d6278c06980c12a7a3e2c508553faa7e120c23c90b6aa7f42cc23d90c6aa7701a4033953b030554f627690bcaa773e2ca9d525b8056006c92d553b8a2a153aa9cc1350a02153aa7ac61b29e94b86060801b01453e960d292e09d833b047d281a31d953b060d2819f1d8154de3a885ed0d625312a9ac931119954ce3988788aa630c4c8dc4a118a8614dc50849e389ae278aa97cf8b0a9d54b61e9917aaa57143c2a7448d88561232a42c9051c4321641b04dff84b647b26f7d4850ea137b66f68e011bd606846ff4ded9bda37bc0d18e209bdb06940cf8decaa53097435c8610a5c302649708134aa4f24d40a7552580da019c73284731cd9548e03680671c2611cc70555218ade16e29adc017000e4d6a8a6c73d2299547e100817aaa230f0ca8854918d725242a8ec02b00361864225551b8d8644eaa4fc741072e527aa8cc6c30f05545e2798504a00301b403580671c9a40041489044a08f01b4035806708e211fc726500380d6019c72790030522411aa8ac9d50a7a2872a89c285050e397aa7fd47f06c142961a490a09f170e647c5509da6324292742d3192139387e036806900ce3a1470f851f1ced3e2ea7f9513218a01b485a80691f16147c505551381a6033ca8987a70b51544e06980cf0eba1cf42d44e61850a3982a88c57f032a073aa87d159119154362c28446aa1738a41468e2aaa1303440608348aa0f0a3c14b8fd2aa0b0efc2114f518afe1e0a702cf511c0a0a3c79f48ab8a5222ac282550380d6019ca81950520060a3c71f550580d6019c14482951c9d540e03580671d0641bc1439036aa030a2c1439012a9ff152ca7c54fd80da01aca7dc5f30cb153e6015801b088d53de03680671cca0a2c84654f5803600a413554f381a6030427648878faa222423a8886a9e31a843518652a6a307749a854ef860e47123dbc7b704ed53b6092811b039d53ae1ab94e987820edaa73c57f03a9539611994e3862a09daa70d12f08dd3f96267846e9fb73f941458fdaa9bf1d143cf54dd8616038c8e554db83c2044c0a454d980c207a48f854d7887e1c7aa6ac0c1017e10c402c8038a9a70c3413d54d183ce0522a67c0f3221d53361128750a997132c34e843f0939518e3d487330e6a1cbc6bf857b0b3a1e843ce83cd07e61b1c36b8c5d1b06532c3b5946309ee353c2ba8d1aa8c71bec37b85650ac6061c24583a328c61a2aa65c57b0e6a1c84a6586b31a35532e37d86f50dee1db448a886d10ea0e8c34581870916159aa64c21729694fae1df93eaa98f01ac141802f01b5531648288d10c11530e1df8782a9831d0c3ce54bf8e661d2aa59c6b7296544e63d89138a97b13e422454bb8e8219fc3ac54b98bda) (ReplayFast.packedGroup 6 0x121c240847f034a01b49708efd1e1a372478587570826196c4808ef49c7f01b4013830706260c3484a942f20f5387e29785490a9a252c4a7896109e61cd429388bd2749254e4f189529c3305a4095806900ce05ea51dc5c702f924e649c806d20020a1c80b4a1d80364aca4f6c0d1018210641a1448780da019c0b48e65090e27b47178a1d1476286c7394a3b8b56019c03680691c32076c08581490ffa2084060801b01de28ec1074e1d834a038404c49ed80da019c4f681771ce927b6015801b13da383e280844693db04ac29793cb13d9121e0b484871b6d382e9e584469bfb010c0d181349bef04d43fa88089b6f04ac9e594f8890f05a4033806d1cca287424381771ce638bc07780691c32076c2d5805d25aa019c03681690182006c51dc19d034a028c6fb497f834a4bc2243ca1d02d204ac2438db70a9a01b40338e79147619c44bf4db79b6e019c034817c890f05a40338069143a36dc095848702f936e602180e11f49121e32f806700da134c732852f0eae121c447890b0ea228ea6dbc06700da01a470c85cf0bb239dc28e8e74943b034c06084ed00ce01b47398a1793c62872505c51d0a6e14ec7c58a2292e744c40a64937a3ba01ca2dec2cd013508e62ec94f282d305a4015801b088e145411c85bd01a60304034893708ea13a45058f20926f05a400d802b00ce111c28a85bd047201a46fe465b8cb624d6a84841988324c4a3e1c7c309c116f62de8169047201b449a89731eb624dc2d881771e6524de03680671c1612047b08a17095e01a478f806b1e8600ac00d81771e6611246db861b126e3cec14391889b6b08cc13a4a1780d601b47a1830706263d3c7ac8a03881654224b9c5bd02e205a23e5c7cb0ea124d60b485df942253ca2e0c86106cd16f6a7c85bd02d2034c06085150b82492479845c180d2019ca8f45bd82d201b403394f90a2a381c7a984751ea9104e015801b0a26111a0b4c4130056006c0b48581088d0eae39a874e82d353cc20982390b0e01b40148919142e17040b485bd1c3e36d41d585df21aa3fcc2d88db88bbf01b4034951508fe3e4428b851d13d916f62c385c102d216f4a8a851b0a2e27b22dec5bd00d601a40148f2b08ea41b47cc935f0a4640d414389728b8305a42f24413847201ac03480670052104c50d8919142e170470784b90b7a177c72f8e7f1c3a394407883070a4624d49af94d91c82465c119828504e9177e707858700ce11c428d85df140605a47414e0f80da019c2c380691ce639d470c85ad0a3a177c50145c1923201b40348e3f1b6a170423f8f912132147470745c180da0eac6da858700d200a486a909b1f2612bc145830726be17042ef81691fe616c449b91888bbf05a42ef4e3f80d601a423c847520da3e6471f90a09e8b1d348bc83629d0b03a41458307119a053c3e7800500e538fe2918e0f851625ca6feca0b1bf9104e2098a1b142f01b450b8e0f1eba11fc7ad4e0f88f211d47b14a1780da019c50b8e0a882708e47078e3f08262462741c5af1c61104e20995089c7f1dec3ba877f0b0e034c06880c109da178420a93189c1f383c499ca1b123301b47a6891908f211d485e4919a16611fc85845bd80da019c2de8919126611c47414e0f8472383c20c95089417148c5054e0faa82161c3c181690bc2383ca8445bd88f216f2707d4f300ce102c71f8e851e5611c41cd865b1c1d3cae03480671c6639fc70e85b10a46280a742c4b900d601a402e847508f23fdc8368f99219e039c29189352a6138fea79806d1c3e0eac1cd865a9c3f161c036806900ce38bc73a94331c3214745014e0f88ee11e4741493380da019c48c8e868b7b11d423d90e2847308e479585bc8b9b08dc8e245bd847216f470789330b9a387a71ed47f0c2117362e68a1b08f211d47af90bc9c3f08e42de8e0f126617340368a1b1c3e11fc7b290b09c3f01b47b290b2930f0c348e64985850e4c6a49cc32d051640022e6c0d100da1ec449c8985130e1734742498780da542484c847f213526163d880d108ea11e44c285cd2a1242824c2d09d21c124e606980c100d624e423a8479130a261c27490e0930f01a42e885cd2a963fda4c2d0730b9a41b249cc06d00d624e483285cd1b6924e6183828b1c3e03a40368985120224e24c2c483130a079c8cf49858f5a1ea44c38f671309387e03680691f263e5423f85cd1f2124e686d85d11fe524ce70785bd047201b40338029143624647a689331b6a39e49af8e3d1eca1ec4a848f451cb524ce7a6806d00ce246470f8029126639fc74384ad1e564d7c7208f5f00d6019c728823300d2387402e87b10ba254247198e5f03b603bc183828504ea20bc49c91ca92673d3403680671232387c0358069005211c47278e1b1d06147c9af8e3f1eca1ec43d487ad0ba254247188e5d050a261c4c280ed00ba1cc48f9890321de1e248b384bb07fe24cca984f67924647ca7b2cf2b1ebf05a42f34f4d80da019c7328e6908e2399a7a5c2cd231d3d16142897e9e7b0a14a774f358e7a1d6270fce1f14153cae015801b0a2e111a794c0d101820d1a708c19506ae0eda707ca110b7938367f484751fcd380614390248b7b16f450e4dcf8df60d8a6dcd35f1b7217026dac06d00d6418c82390608b8340c423f902e87570eac23f848121b90eae86a848321ad08e62de806d00d6)))) (q (q (ReplayFast.packedGroup 6 0x1f443f99538926f196c80149198eae039c23a9541007e042c02e845712320734499c65b2035246602e894e88af020c22b483d88ea11ec01f810b00d601747ec8ff9107a3b3404180df29ea3f4422bc23308ae48cc22a940a907b20f4a7a8fd0907b01ac7ec803f050e1fde11987f688af08cc143808301be48cc3e787f9235650f40a48457016e09da3f0c4131271121e20385bf119621f2208c067082205a40348e170216121c48c8e67014212b43f081e90a4624cc72b883d0ff61fcc70c95251b7600ac00d84470892140428986190c36105471d8047026a06742a4911a9267019c0348e1700d6392418380f12a4d1f8670c841100ce02842438e6708e624640358e4900da01a473585cb13c63e2c5118389079a1f8241ece190822019c05084871cce11cc48c816900d2385c085806b1c9201b499c8e63080a39ac2e589e31f16288c3f0cf67144e1e6c3cc8e6f0c56286432e871b071d104620880e701d2037c05084750fc2423c77989371fc11f8606980c109d201b405084750822037c78080e70fc238323fbc0c10056006c22480a5125e181416187f71052097a3f0c0d10182006c1a4821f01451046050847b08ea01ac2088a1b20a6430491994f520491046050847b08ea034c060806d082254fc86092491c3110463e787f90fa2028423a816900d2386424389191f0e042c99c90ab0822172c20290be882305a4050847500d23e1c08589192a821fcc01f80cf0056009c00d8447089224bc28085130c323c0409a8dfd033a446c7de84110fc1121e70c80d301824924499440583d24aea050c953090e01b441e80a101a6030420290b70902492485847e1a986066a202c95300da20f4243806b209e028400d8029047242c407584050f9e48cca029022880b20f40b4806900da3e1408580a112a610142e590b503d2474a202c487107a01b40b480a100d23e144a98239216203ac035904f00ba101485a81e9095e258484687e1060e0734a9a87ce92c320f4050896101a20304981496180d201ac1c44405907a01b4050806912a608e4858865f0a5e01ac2c38f8b13c6288c4b08405079a0e22202c06d211a0804854840d138a10148fd875092c3121c036883d0142254c11c90b113c601ac704904e92a705a4034883d00ce04ac0c0483d907a24e66db8168925f0304015801b0146111c0ce892e926f034c964483d82ee0282295c2cd012d0f661768a1c838b07143c140a1890e05a4036806b0a563f9c7eb80a11fc60f6479482f305de3f3c14380c10036028c0368dd301a624d44b7858309ce25dc26b8ff087b301b40348f6f021601ac7eb803f0056006c76580df07b220f43ef8097058628747e792330fa21fcc7078134907b0f640368ecb01be01a47b7810b00d63f5c01f91db0fea01cc9198135051e3f3c280925b1fe90f660368ecb01be01a47b7810b00d63f5c01f80d1019e0304013819d1d82066c1ce89371fde079c1899339233e200414388331f9e0f641fe834305860b7441e8fdc926f009c067819b073a0344060806d081650bc7ee9221107b01ac0368fd7046e0c3406f802b0036482c41e91db00e648cc1478fcf253a3fd2050c16900da01a42958f6f021601ac7eb8487019e009c0e683070f9e47843fc93391fde24dc0ce80a11d963b04a17819b1fba0e74a0440a182d2121c295806d126e06740358fd7039a1f5c4298307051603a4060801b24ea028249bc06d00d23dbc085806b1fae07343e887f3007e04d428094f88a5705a4243803f00da01ac0348a1b1b9214ac49b80b703b63dec7c081cd05161f3c3e891ab0fe653e42808135002609d249bc48702d2039c01f806d00d601a449c90611f22426408581cd05160c1c3e789370ff216ac4848a0b21aa24c471f4939890e05a4073803f00da01ac034848113c6083c41091db0fea01cc49c8961039a3dec4a9906692c301b4034909f1f02254e92d810b125f140409a47e180da01aca7b904e8a5738640b484871b9224bc240852b08fe1f8403680690056006c6e88f931f2e1d5ca86865a925f372450d848702d201b40348f910fc3042ca8483fd240914ae6e48a1b090e05a4073812b00da01ac034806702f605f43f0852b20c23e447e1892f07fa102c90190ca925f01a40368f91007e0174497894f8f9e252e3fc8146925f01a40368f9100d6418407380d1018248cc817834305de0b0c9208f088a5714bc243816901ce017424089530b5615242a68e1f1296253c4b081df09e61cd4107874b1042240c3fe88b7028e14aa3f0c92f090e05a4073805d0fc212046ef8a0312a616ac70f81df095e46926efc06d00d6377c72f906694070c4c501806d1bc6433472fc4130eae196a3f0c027019e066c1ce892f00da01ac83087e106260c34865942f21091f86034806d1f2201ac83080e7007e006c0148e3f246640bc13282c305de0b7478487e1210938fe0ed810b01ce00fc02e87cf0fa21f543fc88cd0fe6208c4848135041e14042d585892a5d372650d848702d2039c06780c100da01ac0348027003606740d2819f1b9241847c88f091f86076c050819b05860e7471f91d105c240bc842923304660c3492a4e3f80d201b47c8806b20c2426471f91749b9305a40d2819d00da0304034801b1b92028c7584dc9833a05a40d2806d018201ac00d8dc901463b7a6e4c169033a) (q (ReplayFast.packedGroup 6 0x1504671508d8e9e3d764828859115a3d72842d4690a0d41eea4287509f271d847c95073920a1d326e7c8e911d624148ac8dcf0e9941b610481b0a0cb04c457a506382620d9a823d3cd0a1540de3ab8e2ca06b45641b350318d923582817c6c91849334e29c854319a5406eaa28904a007016c13550018cda4a227fcc40723f61d327e7c4f31f9d3fde011826a9feb1c2c3c14ff186820c027f7c72927b93f8e9bd916523d93f86491874e9fbb116c31646938bde1b243494fdb87a631727ecc73518293f5e3c693e12a413f4689a865c9f9f04c439a93a69f8721841b14fa5920e47ca7cdcafd026235a27ccd15906c53e5e3908725180d3e561d38bda9f2723a448291f29f2301848dc4f8b87a623d27c1c76111d22414a574f8186320d227bec9050e953d3e3918f4e9ef708240d54f7784860c841604f31826208247984f718e7a1e827b7c2091975339629e853f0a6233927afcf5f15f13dae0f6822e9ecb08f41354f5f8d622bba7a7c7630d623d3a7aec5071eb71c1c1b14f598eca4e027a7c5ed27753d363b0873126ed3d0e8fb875097af1d943b18bd698571d843b18c2a9e7b1d8c9bb4f3b8a724dda79ac72127093cce02d929c8553078c15440a18cc20282295c0ed0a55174e07085d2910f03ac4434f2baa0e3f6a794c08329b90cf6078833c9e43018ca1a4f1f81ce083a78cc1e922650f7618783dc9e2f12ec9a14f15851a4af232dc0eb235d16f6360865a808b01142de4f0b8efe4f5a784c1e503153c1635894b89deb07cca064ee3863a50aa769c04326a50a8e18782a29d9b03bc89b4ecb81da43ca642c4b3190916660f58598924b0c44492492180ca248248ec03d1239246e390891a9c3715fc70d4dd18afa37424a7c05b129d38760218e1c9d831b04a564eb58d625062758c39b29353a0e2b793e29d0303e4a1f4e7f81f24c820a3c061028d39f607e807e9b771eac6dd4e778d7e4ec23fbc3230fed39d63d38f349ce70124a674e5f8d3e455a72ec7a722bd389619090fc9c1b1a6c1758e0d1c4a0292423c8470d7e28b44d689e50106022435780870d82266c12e82d91092393e44f84a49c7f10c424e4e258042008c15d80d90939387e31587b69c3706542b34e19832a385e2b2871d07753856042808726f5383606280c7057600dc24e4847946e211c4d64e0989a20c9406d48478e4e38243b186af133623ec0418087108e0b6412a89809c131d8c35786c3145a4e349b64dfd8e4e1d9447d4df98e2e0ed26f1c25d05b1377e483874c9ba7089ca5a4dd1832a24e26e4c357071536ee1f494de9b6f00cc00f826a8fd31fa40018011269536ae2fa86bf0c3d289e07487b694471c741c74a1d81f2029a50dc2c5241d286626583250d421ba23dbd35b0f6d285e11b94d294231ea43d04a0b80ae050a501ca031b3e1adc69d4a038d661ac469749ed8b0214624f1c73b0e6a1ce46d549c58e8e11b24bfc7470be6194a4bbc0fd069125be1dd82dd228d258609893de904f00f4413495381e64d224a7c2dd0c36252e11e8268927313dc2b249378e3e10d449ac5ff007124ce39891870f1124be31d8fe49233090c8a842e98c36016c13482e505d2115c272482781be48f2373d32b07f51b9637280d90dcd196e15982f88823087c1e387ab084105a618480f12211034e35b860881431ccc2f594c50e99017635b90fa805718aca71401b927201a4033805d08220284508801b005605dc70a402b81a60304276847500d205dc7b8401b9422017420880a102d22464aa080e708f611d401f806901a60304035802b0036139c7be8f9b088e11243ab85130c0a186c32d8f771f060a1c11992330fa21f74413852b04be4ac475a491980ce01740348a1129e6285c70d452b834a14aa41ec7cf00e51fc60da80a28bbf1e24878874e8ba7010c4bf441384663cf202ec939142201720e6c7c90ea101760508169082224e40e685d3142e05dc085806700ba00ac00d84130086177c71881a5088e140409a894b0fe1104e2ef817700ce38c46fc883d1cba104caa0801b27de24d241ec1db00ce39f4259808900d6393c085805d01da20f22e9c1cd127210440bb81690216028409580c100d6019c015801b0bbe111c28085130a92285c7278e3103b6174c72e8919060e03b46fc80a501460f240e7855f1d0212e429195268ba7006c015844901a6127435f8939088e144c2e949198086042c71881db034a04d43f887f9100a10140c48e810abe38922e9d541126a104222bc5d308ad20f618391b68fef0ea48a247e183b603b40a744578bae1e0a0e6c1cd0bbe24e20e6c0a108f611d40b4803f127210440bb806b2a8228443f0883d01ce115c0e6906f0eae24bc039865b29ea400a0e6c0e708ea550402e81cd12321fdc3ab892f246624ca497c03f02161f443f9892e8fef11ec23a803f0216540c3fb9036923301740e684752a8211ec06094f52426428c17789ec839b076c073810b039a0a2c18387cf23b61fe48d5890908b611649b4445788ea11ec22b891929ea3c5a48cc1a501ce00fc02e801b0052051c3fd87dd253e025a22bc0e708f611d401f810b00d6017449b891920de115c81b493781ce11d406980cf00d63b8c769828724661f3c3fc91ab080a242499c8f1508b63c142d494e50f363c6248cc75701ce11d4aa0803f0216069448c893700e6) (ReplayFast.packedGroup 6 0x1c8cacf4fe18e623f8288dc78d223624a2ad2c72304ba23ac307c8d322b2183c1b055a3832a4acaad0c0f109bd567e12e8d74a1f343e43a8533b807e0a2c99d5477878654ba87cd0f928ed165694188c10b2952e61ab94b91b9156760c381cea907520c35a86b11771566e09f854b0a3156663648bbe908b097442282d8ab2f0e643ae512b8ec644aa9f6d3ed06c50bee03682faa607097498154678b0a0654a334b3984aa2ce2acac43b08dd564e02d8264a1e31d3c878878aab2343bca434f4d8e423d329d5c53d2756452aac7c4d71905563629e958b8a62338aac4c587079a43caac3c3990eb556161b783b4ab070e643af5571aad215a2a69c1f129a54ff61e181952ae20d5c9fe55818ae215bc5f6557f818e16a2abec8e9124e1e226d8c7610ec636c2abdc4c909394ff61dd83b706464ff2abcc5751a4d55de02a81d2aaeb15c4689538f847a555295dc735271d453e2c387a097ef453c3a74b71a5762fdc5b85573839e074c07a80a4a7fb0aec9bbc021006e111a876c6f92655335639585f327f93306660857119a935d69c1886106c21c0437d93769ab3161c9cd4d479ac61ad45d44ce59ab6150c66e4cdb86661002012c08d004a5582669cd4719ca334c66d4d51aaba0ed26a3cd4721da35426a3cd471ab214ec66a4d5199de14cc6ba4cdb9aa214dc66d55718b0a13dc6e881950ad255be2648e3ea2d3161409f91692896074aab6c72111d155ae26484cb262555a626485a8aacf07c40e75565963a19c45f455638e423d0a5fbc6bb17ed55861db83b9011e5572aafc08d011e0ee24eac01b13a955761ae835f0071556e046808b03a555662fc824ca2c71c9c8b1555787ca10829c1c90f2705555618c82baaaa70c943cf55518ee21e7a8ccc1352332083aaa5c7ab07ca1e82aa4c72b06ba17e438f55479b5e1ad45e3550daa1a1acc35a8b9ca85b135c67e53f38bde1b249f9942caa8319e43af53a7827e4e9aa04c3df281154fe12a8360aa7309fca9ac6590caa54c62679134a06b449c1324845a06a2112a97c1952a4f0d5c1f983b6aa4b0d5c1f983b4aa4721e4203551f8b1616daa8ec25d22594c869f583df264154561668366aa1b34ec35d8bc0aa0f15cc2b88abaa6271e9c98955039b3e19ac67e54839b3e1ae45e04f999f321bd43809482a9ff47cca7cd0fb120a1c1471054f78df653faa7ad01b0ea1183e382860ea9e704aca77c54b2795538e3938815103645643b6870106c53dee2b98f7aa9bb14e42a18ce0a9af1ae405054d3a21e060a584c25d04b62c22a67c7470bfe1c7aa5fc25d04b62c42a5cc9190769521638c8715290952b61dd83b706460aea7ccc7211f3152763909376a937135c2db54898e661cd46c0548584fe19729bfc72126fd3fe61048ff8a8d71c6c1da545391a6183aa1fd3cb086201642245165812a06b27ccd16511d61bec7cc543d8e9e093c80d4d398e621ccc69c4d6f8a7635baa1ac25516b13ad69a48eb4a8670d5c1f783b4a837506c2b88573156d50ae2bc8a50a83734842bc8ae0926f1d1c49b4ae9a83634ac2bc8ae8a83715c42b98ac094f7506c5f8857914f5506e2b8857314ed50665f9857914f94656364868b232a50b2a06c72906ae1d0438f5409872a37229f7c72711d11f263e4874ca7c7453ca5753dd86ae0ef29ebc6b1283652e29e6c68b232a4e6a9ddc6b911d14ec6a5c88d7a912235a895d12b29714e9e10f81d4a71b21849c653a58d6e4caa9cdc6c90e6e1e229c6c6fb06c14e162918ea4a7031c9ca4e536fa8d614329b6c58b0f114da63a0839707154d7e2ba88faa6b7116c332853b26b542162799084a6b71d3c48588db0c594d4e100938a9fbb17bc3648fdca2ef0f348bb50d5a1aa35529a4d47f06cd4d0e3b0873122c94ce645995169faf162c7eb53378ac21c7a995c72528a54ade1e18195256d4c8648c8dc8a637080420353138e7a1e72981d4ff0c1d473639991cca5e3014c05452e1845a178270cc57f0786386296ac4f30a0d4b2621e94d68b8317043b64fef877e3fba95ec5350a7e35ba345c5ef0d921a2a95dc6b50d662db295bc5650e1e1e0a959c3bf06ae0f7c1db52b1a1ee0b62727ce4f122d4a7e29f929d82624232685d2951a162ac42b88ac49a1715cc2bc8d0aa52b15d42b7857715694a2602980a2a4b72b3c2bc8d14952f321c2bc8a96a4ab14e4561522d841248b2920c53f211948f633094bea45712fc2ee508da96e4232910c7310e6a2b7a908c6b30d6234c2905c0f90145481606990f9295d32a639a8ca8a40704c4a5b9132a3bb13fc0cc8564a3a312fc24e51cd8cc21d328dcc25b169d46be42f886111661db437f850aa30f1adc050517987e61d143d0517582623d6e7ad850aa2cb1c9c9bb515f86ae4ffa8aec58b2825455e21b84c709394546915892c9bf337e43d051478d6223a28a2c53515a544de895860aa267406c3a750ff827243fa88dc73126dd44261e28feea1fb4cdc2f04d718a8614ec6b850f38f4e3dc279dc7351e75438e18c82c0a19b14fc8668750a1c31ca43d68782a1b70cb420350d58a723522867c21301b5433648288ad273541ce3d494c091fb1d8c2f7873311fa41ca85fc131213542ae3a287a4a153459496b50a18eca1c9c908509d87a647cc8ae92d6a13744fc8bc91f2a133092c11e861e9f4b3e9449450958a6a))) (q (ReplayFast.packedGroup 6 0x49029bac7170e2a06549d483c326e922e627985272c5622e2b3ec57111d113d608584f50a5159ee0ca967987860eda9c9c585272559de350849caceb04540858506ace70d3c1d1567189e6149ab37c58522a959b643283a2acd715dc28656698eca0d3c3e256679c9218ac73256658a460b4ab31c5752a2d5986482962b915a545a9bec3c126f957269c382b328d54e1e3609386ab5f193caf2452b808614aa19ec30b06790f760f183dcaaaf1eacaab559b8afe56baaa1c5852b35374e3d88dd28b7b0f042de404581c6011277ac0f51de93b4e0708ed29ee31e9c7b855238afe5722a8ac6c32c5531be3b08c6ea6971d043d68399292948a618b9228a36f01848db523b83ba48ea20dc0f9083524260309542910f076cb0942d3910e11d48988909002a00149a542d1aa2a1d9c16882d32a45545647488eb10f24564a8a8406a7771c8c9dd53e18b6e4f848b3565f86820cfc06d56498f5215ecb24565d80b24c927b8c73d0f3a0cac7b8565b8e861b8c3cf56599ce60bdab2bc131227d452e2ba914aacab01642235653820647a2b28c2ab0771593e2a489ec844b08943a6564d863e5092b25c3ed07d6036a970c54925c159262ce85e2aaaf0efcaab53eda7da581ab23c2090ae616e2b22c67116cd52be6d686b31a81248e49194aeac870c0417f833f05813fc604e8ff0ac83015402c81caa3cb03148f2563f8d4e389432e563dac360d1a9d5c56f27554c360a8838e804b0f0c046808f0192032c9868024ac7703cc0524d079b16341c2998d6cac733be42b456378c3e17dc2235635900e1f42b19c64d0e3d58c61e3822726993306660856f0aea331209dd55d027557de3a38caf2bed58be2b88f3aac5b4e7c0f881f703a104ee2c28caf027600e2b15c5f904c2187a84cd0990581398e82682871cc5571e01c81912ac1278e4f195c6ac53162c1c84c7b827e08842a485e10396157428c4c7998f214d42a08c7aac4f0d3cb105625827e529a86ec54921b9096612c91ec98df1d943b18c6eac471d945ed56178d761ad462355df858a4b5aa49c787204141f614e92d6a0f3023404783baa01f1dd40ea500d87a6336a6add07929264032695d5df1ab615d46954ef98122585a777c1ff076d3b5676a907d1df20b2480e4ed59daa0b141668eee9dab3b54163900eac430f4c1d155c983265722b0fc319057958762d48566ac370c6418f86a6ac330c6415c55dd8bea187c02d95dca6c700cc9b15617886200e27c1c7211f0558560a4800d1199584e0858148ac230c8c160560f8d120a9284bc5f5212d216e1e6885b06c158367349091051641527cbc7271f2d582e1c58165072558261938282ac0f0f4c2015605893639daaffc57f2bfd580e85690c50f0e4322affc4ff032657fcb00d57b0ad157fe2bf95c30aca12740c9912eabfb063c2b2413b99e204ec1e195fb832204a40af81ce96cb18ac5b255f98e8e57de82e871eabeb00fc03a55f38d760b6aa80c2551fc5395e72b8e3b2a023ffaaf8c33305a90a6612a8298abdf09548f655ed871e048c38f55eb818a030c1fd55e988e6120473255e78a9e0612aeec5f50d56486430f505d86b24172a76c055246d23f639088fc9caf577472b5097a9da1a9a82ec35b007139c684b8e71051641724b5c01b12d557961948282a1e31cc487845df8e62177a742c0631d09578e37c8504abc315c426b85bea40f0f4c8b392070749577e2b785711a2d577614882851c91576e0c78213039d5756736909305164162678c585195e00e409d851899cb57546788ce4abb305bc0e555d78e3a0e2a7acc7271eb157566838d6d0a7a366a678c5410a7e33c2ae9d0ad21220ffc7f543a187a60e8272bd0412a02395a3f4c0650fd11e3e1e983a1240e1e3aae8cd0509ae350a08dc11b023a1c7a867c21d219d572e0f883faab7f56fc820828f1cad570e2bf8562ab830e641c554fda8f647caa76c6c10bea574430f826100b61aac21895c3099602441e4872b0afe57043c187b32b9615fc2fa872b0e7e1b6ca7e871f0072046ca76812503a615940f99364ab97570c36085f50d56574430f805b04c215fc21895c10996024437680d101aa00e40c985a90ac9571611b82a8ab8717d436086ab099602441e4872b0b061e0cae1826104c6574421895c50e8e1b6ca7e95caab8b10c426595c10b06024437680d10072064cae255d18d82186cae155cb8b060f2410b80392b96064cae7c09d03a1573639a8d1eab97160c06d818f0b3e00e4ae4c4ff0ac952263a691f32911571e3998d80ab8b15942e88137039d570e1e482ff05f2027493c55c18996024438a84ff00720344a7e86ecab7f0a3414b8e489c2f0f242fa86c105661a9c1f181950afe385c1dc832b0f3607fc98655bd97f2135c5f44fa59f4a54ca1f1c2b327d50f861f083e2ab771b042c19138ab730f2404e834105f956de27e849cab6b304429d8be89a03362429d8d04992b1cc49eb4ba3a0022d425c6cd010a7636125c5cb8b0a8214d45c64b8b974614ec5c54c7998f214ec64a4e3d9c7a0d82ad9c7312b631cd46c454ff84ba53faad7c1950ad156b61668826ab5719ac3368b3aab531ec411383c307be21c2ad3c7610ec6359aaa9cbc504ba30b21fac3f52aa60ed279ec7211e793cee3908f3aa9ef53dc30549358bfa24d28f7d1ef0a51569635c95a4ab3f) (q (ReplayFast.packedGroup 6 0x14d42835015945e516c1a1500b8116023c9174ffd819a0324048808d2c393ea6045808f0ee21dd417f4f3f851e0a5c79f4343819a00c489a83429e730b241638f389f3b0efc83c4f2d8d824be2329c7170e36194a767c57324591f1e97d86a889230d3c9f643438922032c05f8a3f1ffa3cb41a1834929010d0e4c18ffd017e032c1a18295052e017c048808b01020074047802f011a099481f901320323ea480b8ecf20160a0c1ba836f096610ac23d80df0c423dd480a845f03c20c3c3e34f2d8e82197c3ba95869e4751f47914ec59d8a3e740d18f2ca07f032c05f801d005e0d0c1328a349ffb197ca4f4a35851e0a5c14a8ffc89235d9cbb4975d147e4d2cbb080cd01965d04374802f01960a0c06680bf09d628d42488e7b1ca940f61ab90788923023c81e809120be022c3128623092140f681f86250c4640f281fd0870c4e40fa73dc6271cf55dae047808d06ae44f2763c1a31d8d5da606580bf0cbe0d24a4f8a3eaecf5d7432f897f147e5d0406680cb0dd6197c1cc914caecb16a4bb1c57b0ad15d8605f801d221d5d7e047808d07e64f72baec031003a1122badc1a1041d5d668e3845eaeaf033406485a8aeab023c0469750aea7023c04683c107715d461df83b8ae231d0c2fd9710ae9f0d2417b574d8cda096c80d91f29f871d8c359857911d1236678293d711b21bec7e156c9ad92158aba5c3c105c20c741dd81f701b55d263b5970f8cda5c3aba3c5730ade2b1aba2c3c12e8a0abc6a8574580720664ab04a8b8ae215e4545574385660d7c0cc913cae83023c04892e2ae7f0acc1e085bd2e7b0bfc07b80a286a70ecc38f412d86a604b41b1573b8ae623a2b9cc32b0d4d4ae626592b8ae6f057c1c6543591a2388671087050c19052e085814a94b72bc412d8a5aa61f01d498787d896df2c6c60b825716dd4b4602d92d108952c26584943517615cd63828360ae6749bcb4851f7a3ee47329e2c6b927895cc611385e0ae5f0c1c13b572d83be174ab95c5eb28c15ca60808300a2571ac489557278e8e0e4ab92c34f053e0e9ab91c6c10bf61a9ab90c25b29f95c7ea32904b1b755c762fd971b8dae1a9ab8cc72d07924cb2b8bc3e5083d4f1612e94f69efb4f147be57158e3e0dec32e5713855e44f2b88c6d70ca54b0e01092c281530144054570f84b653dab26c6d71b7541a6361861ea0971344b2650078dae4c4a777c4d109924d3a730c1f91ddd24de82e89369c87401c7308e42a00f401c1458287203d401e8038291209512468309069208a124476f570d80be03a41829282ae171df43bf81d0a1ff13dc1ab819921fd53fe39886b929fd5c26396857d0f055c1e98992fd1cb947be27987390f1a162c29891eeae0b069402180e1012e1aec70e51998216076c8cc563b809258ea91bc053246d5c0e1718344ae0322dc2935337a66e0eea927c6c105660ee41da871b0abe1aaa7d1c4d1249d3b26b808fa31d91450616680e32281047608c811d0ac9594e04783252ca55c060d28ec89d7306940cf8eb8adff0c4c13c55d78e2a575a70fc4bb1c3d5bf60ee80ef0fdd5bee37286e909a21e82b7cc32505815bdeb7b902b21260a1482c56f7adee0a4c1449040adef404c1468ffea1a7177408185e0a0d71c942bb88e89fb732947ed8d88a0bf434c82f862320d5434e313862521a53c967928e929e5f008c8874f259e4a06847974ec99d92067c75e4fa383463e8ab7ad6f72dea2da258fcb61163e09745884c2184aa095c61056f7adee2d7c3308b62adef199c3368d9cadeb36843318da6ade719bc6d056f185163b92b6cc0412db15bbe0208074addb0a0c1bb917cadd700f404b56e9818a13a2b72c5f50d7e5b92b73c11303115b96b0d927cadc70f1c0e856e1a88a0ae2b6fc47908f63da2b6ec2430c7a0a0ab6dd44522a55b661488072adaf147c2a256d5807a01d2b69c0c301ae13a2b68c549072a0612b67c4bf1c7d5b362458562ad8b1604b6256cb83365afe00f96be87470d341d156c983f2066ab63c05b0072110413656c58a92179ab61c087010a3aeab60c61704d920e674b8e9110723a52b5fc035089149ae0ed926b23695af62f986790c3d5aee9b5845f2d73004400b91c4ad6f0c7c92b85daa5ef11c497b56b58d6a1b422dbc4bd096216dab45c6bf2d155ace25e86d4ad6315ec2ce8564a9f3357c2a48d90a457166c9158562a9ef53e437b94f6a9f353e43a656af826215dc846426d80b609b2b56c5732825446e29c911aad571ccc3648788ad531c642b28569087e55ea476c6c711d95a9e10c96a587ce1072b51c49b0ac55a861ca821f08395a7e39085791f253d0e39085791e855a7602d8ef8acc314d4b3093a0944f0c1c513569b8d662d0a69ec6b71a79225e15a82ab27f9071e0f6819a838b071c0e244918d120c2c25b849f09220b1c0048007091e0a9442088968923127c163868901e212dc248809aa34f07c48d3524b80be492ab4cc64308d55a5e01f810d033e039c0c4963500e95a561b583772b2949ee07f806703fe49eab49c08f0642036ab48c4b308561172b47c10d03b20622b46c2bd0572092c3524f1f8b5e077c78f5355a6aa051a926c6a124995a2e2fa86a6927315f449c56898a964462b43d13f28d351a4741514f879a453ab42c0e900ed5a0e2b79516ad0317ec9c3567f832a1c741db52418ade) (ReplayFast.packedGroup 6 0x2bc2548ea31b8206141bc836d06e23a6c5958ea1095a11fc74e807b2b2a1f3c310978096573a3c751977f020a03fc74b8deb030a0ffc1ba839507323a4c1458b33165e14ec595577f82a601a47518dc1210e37ac0c2837506f20db4749977f1d3a5e0e21d9102af0346acb7f577f815e02ec2548479096612ec74f8ea90122036c192831f1d2a3a5c11b828b2efb09d4bbdd19b00f55de614397779d320dd47495403886a500a916c06b1b825b640398e91007608ec916577586ea3a2abb9c1db1d163cfcb0e576987023a4a913d22704215b761818305060e0c2c74a8e932dba3aa2a21c307095a019407884d109963a9474f808928863a3c0ef91cb238e5da4bb8c47127d95da6b4885230a363a2cb0ec1631d45510e04484ad00ca5ad4b0e91c7239607a4a214db5ad6a3a5c0788291008201dc3e791ab2ed23a4c1838db4aed35ad474b80f10522010403b87d911521f5c42987cf11065da4310976d1d5213442658ea51d3e5a44291851b1d165dbe0af8ea2aedb3a5c14880f10616513c19c82c51d295da625480f124a23a7c2658ea906770cec271576781f6505c6f596b505220104bae576188163a629c2d12327093c5625c8f151d495876b4894430a3e5872baec0eb00ed5bc607884e2ad6b11d42388deb2c3b05d4751544382b63a2a477c8751d2603c444888a111de471c46184bb00ca11d4271833b0c42513ca208e95064e510c74d81e72bfb3a2c3f2c3751d310cee23a84bb11fe4944231833b1d3e16343f28ea4abab0dbc74c55bf9eee0ec4ad0d1ad1d19561e03187ef238a226400b84928b9b021c2e6479980b637040eb81df03ba076c0ec8ea51d363a2c74684c30b8e01a4046811f0b521e642ae837d224e48b241ec2790f7a46ac001883caa173a3c0b9c1731d3151f6b678e9ea8b70a141458e911bd621d49518ea090eb18ac25d80f125f637ac74c817902e63a8c7478f3f08e222948e3845f08c610ac19d851b1d3e21d475254138c5612ec8e3882f08be005c01553ed9d464ca60bc8e98a5f703c418a828b24f711d470f42bd81da077c15e4f15896612b474f8ea1012249ea3fbc55f1d3d1b4625d84b1096e3a7475084139d3e10dc88142bd8c4a0a341838413010e02140078e951d1a3c5413b83b106460b0c41a82bd11e61a1c3684413860e018c8e291f10826463c118823711863a441618e950da21fdc9fa91530d0e0eb4a56483b9d1e07640ef883aa4c7131c0368625051a0c1ca088e95130e20d447986d10d0e455a41dc83b1d4945ee8758b689e67000c00793289e2f022425592629c9f449474f491fa33e3a2a43ac1d91077157c74647e58abe3a340f181e107ab3a6c1c08e8a8677004421481691d4e0c2c07884ad00ca1fbc8f887e5115223cc42084e306761b44310862b1d263ccc74893fb067b513c74a433b8ae210ac6df8dc30d66393a0b4c30b01e212b4032847325f60f5419e8297051a37ac74c8e9302e60dbc7478e9b03ba0cec9fc8429002210ac3f781691d3e23cc2d88f171d4a1a1cabd433ba5f60f5419e82971bd63a640b98e8f051a3a4c1b78e9b03ba03c4185833b058612b4032888b238e230c8e58f17010e1a1c48c8e9487ab0f5414b828d1bd63a64749817306de3a3c1ff8e9a87ab4bec3118473061603c425680651b7e370c19c883b08be222c8e388e11186229433986771e2e1b4cb5a95a109c615c49dd8915124e21d49e491cb07aa16448bd483b861603c497d83390c4611cc2568065002220ec231888b238e238446188a5239619dc36996b52b42138c1ea85910ae2247a41dc011061603c497d83390c4611cc25680651b7e20ec45288ef2396568427186d32d6a15c42c6873907aa1f3241dc0170012004418580f125f60ce4161862308e612b40328dbf1b86476c41788df00ee09dc33986771bd63a4c30286b9009e20ec74882c51d2a24643438f1711e622443f788a12b42138c2b882050b1a14e4a0952fb8c4611cc18580f1095a21444268855238e224445493f908c63c5c36984e3085210ac2c586871d3e55ec75252f99d32491e0b081651bd611e4751522d886a00e2843c1611d3141e61d483c922a518e617794ec8c6718e4319505f879202740ea503f8a324e4c9ed4f758d721adc5d04f279d923c9a757c0e704193aae75582c9058a3aba755ceab058e3dd280cc57f2bf93ff62678ffca02b1cac9424ffdab5e193c01b846e9e8f076c28f814c9e7f12b42da847109c53cae011846e9db7042c8db4e47a48e23fa47cc0df11f1391602c81429c8703ac23f930e9c77513ca2682fe890f15cc2434e39829e24246fdc01508b937ce6f9902b20b20a1c7364df39be60a3c1448e3a9be73ffc14a8e489be337ec71c8df3051a37c271cc28f052e3b6a6fdcefb2de237ea71bd5bf2ba9384e795950b1c693816144828f1c89380e7fe80da948738145218e1305163d1a6fbc1250335290e79f828d1c0528d67218df7146a290c7218df7146a38e26fbce4305260a541448e4694870a3471b4a398d760b62510c7412b0d283e1cc8388940f37dc0c4444b889609b601b826c93e715dc2bc8d0e868751c41a190152e8226bc4fe89e7147215d435989f328ea290c80c8a0e93e7279c51c86b30ec651c44fe857514423cec50749f193e214d429f8a0693e327c429c89f2a03314d49a1501789e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5c3fc885310aa3a6c3f48a1b25e921560eb81f710aa503c0a44f919bd6039c0eb86d11f22000c0028041236e3a44185831125ce3a5c9538e949f2301c407381d71f2201cc00691d89f23017c03881d701ce47ac8c68e8d062e07dc74d4f4782e63a3c038817f06de0e5474d97af1d2e0ffc598407180e2030c99e414d9e8e3a82038c1d701aa37ac0389441289e3a44bde8e9505225de4754808706223a5c7458e992f7e0dbc98c8f911d423a3cbce80eb03da503c8db4071a2163a9c6f5805f03ae188431e86431d523a7425d80711d1607ec0fa81fd03de3a6c7468ea51d1e0c5c3c3808501ce4962038d10b1d4e18f475486431d3a12ec6f580711d4a07fc0f9814caf7f37ac74c82911d2e105c205814d9f223a3a038ce9d0a463aa431081d7029a200c446969508ca01c40088015236e0c5cbda510b9bd6030c06a82971d323a5c1ba836f1d161fa48858e8e88c30354141863d2b5e3a74bdf8ea702a63a2c23085231d4a07fc0f98e8f26521fa2230c0d502a63a2c75382830c42075c0a68803226222343ea93291bd611ec03c800908c15efe06a82830c7a3a9cad78e9d0c42075c751847702a63a2c28f814d100644c444687d508c2118c00484ad00f23a848c08deaaf7b3a4414a829125eb3a9c97a8e96af3323044445229a4523a5ab4ac52308c53e463f48ea71bd6039c74d80d71b824b9c74882911d2e3a6497a8ea91f223a743219694a5eb035c06180d50c7a4c241a486e9289e0f1497a4f9183ae0c5c25d8f910a463a940fc8e8d281e568604291b69f2324247c88087280f004474a84650c42513a973c7e91d4e20e611d94068fd337ac06780c91b824b9c75488390fd20a547488e99047651341bb836b0c8e1c7c27f94028fd337ac07381d701ae1fa4748804123d601cc74687cf03f21fe4752814d0a46483e9628e9c8fd34b9c7548deb01ce3a6cbde8e9d08f61fa403d8ea50f9e07e43fc95a090734b9c7548deb01ce3a6c0eb80d701aa3a5c18483ff052e21cc8e087851066214c9a8920f073a0b0c71286ed0dd63a543278687073e3a7441c8e8d0fd207e475252e79bd6039c74d81d725ce5e6474681f91d4a1e1cbdf88731d2d5f06b6c8e90af7f37ac07397991d1a07e47528e9b019e03246e097bf052a3a4474c823b0fd251341bb836b1d3a192438f812728055efe74d8ea501ce075c8e08833245121ce07383ff052e21cc1ed57bd81aa193ca2047e981ce075c06180d508f6148c25c87e906120c3c74b8e952f770b741a35799a5ce37acbcc8e9d09764e12bccd2e71bd64e1425b8e9f086e035c89a5385822602140eb87c0a5cf37ac0568311062e0c2c74a8e9b1d2e07ec0fb8e8b1d1a4a9c7488041052a47aa953c3f1283d498e036834301b650441818327063a3a547498e97046e4a9c13b883511e64b9c34492631d3d164618a828f0952133426084c70da63a947508e9f090203ac78b859109c521561218e9504763a4401780292f32193c42a93851d395e661218e9504763a4401b802f00523f9474e85230a3e3a9475184d122461e6c0ff979925322ccc08357b984863a5411d8e91006e00bc01483111d525ee48918ea50a463a743278fe4af730c4475483051d2e2154bcc57b786865eccbdad5d51d355ece18483171d2e3aa408284c524bd5ec628f91b51d46076c0bb8e8e9e8f03bc7a38f3f1152200abd7c0fd06364a369468e98af5b5134bbc8e90af5704049435105801a46d2797cf2f22094a9e1a186270c4a3a749538ea8af530ffc10857a5873e062abb9c1e700c24b2c8e5814f105e004c13d52cb801a003c965518983b65e9242ac0870c9e3a74032863d1d4e037406380c3018a02fc8c48deb01fe03ecbc78ea11d1e3a5c2568305058a0a4c8c7833910aa22a4bb951898c9e3a7431e8ea701ba010423d829500ee1f3c3eb918910a63a5cbd3c305058a0ce28c4c1051d42462425684b11d3a193c754518982023a3c0828ea101ba1fe44418621010e5e8474e88ff002a462405b830f1d360e048da8e8aa313017c8c488cd2f4b3a2c0ee97a387023a6abd0c0c725895e660828ea12f3a037407e8deb2f323a4c06297a11d3a5e7ebcf8282af43040474780fd1bd6076c043805f020a3a8406e847505a6148cb778ea50f9e476c4668b2f06223a6c96d8ea8af3f00dc063846eaf3b12ac256979b9d3e113c74e5799861a2612bcbc1e903be3a2c747815b1b6a37aabcac1ff0f361a84bb257938aba3704a27874706f6192438f4017802a005c0a491a104ed5e46444888b2262465c0a4801304ed25ce4b98888ac2b229445087fd2c295e3e03380fd01b55e367478b2b00be01bc06e818506ea0e541b88e931d360c4c0ee88cd130a021c748978b9d2a5e2616e8344af0f11d423c8ea10b8e3a8abc0cea52f02146c8cd8ea2af0b0e74bc1c19d03355e0675292f911062cac06e845d0022002474c807506ea0dc48ed8e931e423a6abbfc1dd06122332597c087061e472a595cb2b23362cbc934c15d1d31466e0b28e989657058c5954279a33609e278ac307061a3a5c9348e94966713143cd85c70b512cae6e0815b16663a845958e9b06fa0e14bc18e9d09763c541958ea8966712b42558e4f1d392cbe2548dc11bd606141ba837906da0dc47498e9b165e2cac1478ea11d4e12b42588e9d1d5218ecaca4b2f9bd6) (ReplayFast.packedGroup 6 0x37ac41f85cd050e4d8c74846499d52047c74681e3079a1f947498063010a048c09080b3021200cc6e0871f0bf60aec74a839f107e1924941483f806a203e25884bb1d42440c74e4651821220fc324c7ff03150aee16094e9057502d632486510e3d02ce4078ea9016637041ad896f09fe02d24b7c0b3060600cc14148c5a69e1b04b8183df0571203e18b8e9b2baa02ca404c4752ee237aa1d4cf191d1502d6323963281670c0c01a801f004e00b40388e93062a0c4c183830d1d523a6c74b8e9501665e3c6f580b52aba0ec41d4880912de3a4437586e900820a1c3cb84ff0c4202b46e0871f0c8a18cc74e8ea726ba532c74f48099d260c3474a83131d3602d41d880b3062a3aa44048ea509fe5e52404ce93061a3a5418a8ea90d423a7c34383131d3602d41d88e8d073a02ec08480351e12203c44c8493085654c474e40b59d260c1c74b8071005a0c0c059978f1bd60c4c74d80271dc63a3c06d8f151d420c3474a83151d5202ec056803500663704160915306824e7c1ad879b25ce1b5c75281231fca3a2cb328e9c8167009c7498f151d420c3474a83071d2e0c4c74d83151d5202b41818109006601c46e084d11d4a231405991a707f60b041ad8e8f07fa102c34f85b12bda0e149358e8a81670c5475484cb1d3e133c74e842b09a23a94013830d1d2a0c1c74b83131d3602ec05a80b3021200d400f802d073a55741d883a91d1a3c24404880f1132124c343896f1d2208cc3dd8041267e37aa462c3151d52132c74f84cf1d3a10ac2688ea5004e3c54750830d1d2a0c1c74b83131d3602ec05b80b501660c0c08480330f0a1b7415d82c105ba0e741d88e911d1a08cc7848809101e1eec46280410b2e37ac2d8950a9e2b0c547548071098a3c52973c7970d3e1c7a963c1eb06e23a6a953c1e903be3a2c92cd2691d1d48ce01b846c87ab07a40f583d48b23189418a828f04ee20d445488f30b2139f63638231006e008431085ff0e8e09fc32a8e931cfa0c5413d8deb23561f3c8818ea103ae48cc748861b258548a61ac9485299d485603080632ed23a2a439c31f01b60d24268946487b71e1474781db01ba02fc74b832900e201bc0838e9906de3a6cbd983ff10e60f6c753886f0c7a476c8f4d4412f8144360ed8109000a503cbc192149ffb079c8ed806103ae2cbc74a87cf1106003400a88cd06260c247498e972f5e37aca2786210c9e23fc74e433d83ce01840eb910b221a1f3c8ed88830ff246d40068015220a3aa47fe8e9d095a23fc5978621067944360eb8dc1086a01d423a84811d3a3a9c321846ca217079c03081d7000600240028041236a3a4440187fd289a223431088ff1d3a193c754910589620c5c8e550db80c63a5404387cf119a3a647c8ce9b03ce3a2c0ee8f4782ba3a3a723c28b2d0937ee2678071063e5e3c00e8e7c8b2b1474031808903be12bc2da81d7060e16526dfc30701da08cc13b919725be3a9425794d90112393a015d1811d424fb40eb8e931d3a08cc0158835115205cc79f8e8e99bf0c7c8f448f7850a4a8c74845d581ce01d2176c1731bd604146e08e9311ee0a1c74c8e91221a509c17882ed01b2175427648f78d8e3a4c3108e99221a509c18c82c32e463a5447b868928f92c9641a91ab111a1f3c22f800900f12c8e59181eb03be3a6c7479761260d2c8e23a81d7097601941888087250623343f791310f9e22345918b250c563a4ca268e91008201dcbd68e8b0a4631f66fd8404964b021c18884bb00ca075c3f7888d119a1f3c23a8e46964701940eb87ef111a23343e784750c42391a581c3112c1d0aa631082a91d260c6c1a48347078a38ec361867d072e3a62154c621095a075c03280710c563aa4268831f0dd2176c96d86870f0a3a6c3f4926501b63a54046823705523a323f4c31300d23a2c0f3950907fa0f6c43792230ffa441494145e5810e0b148c7428992121172122c07106060c2cbc78e9683f70a241468e9122223a5a0f6c63b08d501c603887e91d39075e07580ef0489053603a800908bd01c60388e93029a3a2c0fd8e9b06265b4c75081ef1d1e03bc0f68deb08ea12b40eb8b030c5617947544b038f6e0a1c1478e911d324b1c75345e5829a3a2c0388e9303f607f406b80d50c42189c3768ea721e61a0a0f6c14d1d16058c0ebd6d31d42053474581ef1d1e07f475285b11d461794238851b19bd0536b698ea1095a01c474981d703da3a3c077814d0a463a940ff81f91d363a34a0783132b410536b698ea103da3a3c25680ef05a637ac0a693ec83db5b4c75084ad00e23a4c0b981ed03e607c46f58e8d1d4a3a6c075852318f90536b698ea1095a01c4749851f029a3a3c0b981ed03e237ac7468e9b01d631f20a6d6d30299286e8438dea900312e44008e9c90ab05e47514801897a12d47548e9f086e24ba3f4c0d725891186a2282c0877b1f3c03d42cb81da03a4122ce8f02e637aa067c0e92db101c63f280cf1d1637ac3f48070819f4ca47a340719d1e07c474d81f31d4a07b47468071019e118475491ad097a0c5c4009385106603a491440cf9d1e07c474d81ed1d1a01c406b80d5019e03246df8dc3048a08ec1218e911d2a0ef41cf821b219e08645928a47164615cc0d8881b10321db443e82cb1606436c17b47e99bd601c40738f911d52118411d82431d223a5402080730f9e)) (q (ReplayFast.packedGroup 6 0x19460908ea50c8a0a8c746438382423a9409286451d1a01fc74580b30212009c01680711d424d642618e8f01b6076c07f8deb0abe3a7c04487c0854702243fb4125804e00b403880dd03ae036c2618ea08243048474982a3064e01fc74581e90b2e3a7429186451d1a049c09280b302123704328814f010e022474a8e9f07623ddc35183830e3d1946019865085470484749803305460b2c74b831b0ca31944310828285473a6c15185971d3a042403f8e8b080a1ff40908e9303d2148c3228e8d024a0184059814f165e3a54190880d1d520e343a2878714290a8e2cb8e9d021201fc7458405100622343fe81211d2607a4291806101660a8c0a78b2f280d0a8e3228e8d024e37041658e9706365bb4310865082431f4c74b85971d3a0a8c754862b024201fc74581e90a4602cc08486512596053a090c5971d3a01fc745810906323a540908404901f5dcc74d8e99081647fa151c7d31d2e01fc74581e90b2e3a7429180b302120c7c151814f101b19147468033010e022474a880d1d3d1f4e03f8e8b03d2165c74e85230166042416587d31bd605cc747883f1d52053c019808701123a5474f880f0d425be241fc2cb00fe3a2c0f485971d3a148c059882d8c56516c3de480f8c8a3a342cb8e9d00fe3a2c084839d07623a6c202929b26a11f4e165807f1d1607a42cb8e9d0a46191474680b300660a2c3de862b1d521f4c04380891d2a3a7c192880d8d42066416047d380fe3a2c05981e90b2e48e474e47bda6d65ae42324795a5b63a9236ac007231919462cb8e9d00fe3a2c0848027005a01c406e81d701b63a8426184bf1d4a3c6474f4645830e01fc1ad84ff025118fe08480b3236d18ce07f92df1d4212bc752459987623a522cbc597099a3a9403f8e8b095207a42608ea103ae042405984c71d3e02248db4597806a44d2176d6991d4d081e03b800704e9062e1478f330f7904868d08a1680ff00d403f8ea902421b54103807f1d520c7c74b83291d26062c1958e9b059602cc74c81611bd6491c0ae807b0fa63a3a0c5c28b14350486103807f1d520ca474983251d2a08dc18f8e9706563a6c08f8e8d024604840598dc10c4218cc753828d0f2a203413b407f8b2e081c08f8e8d010a048c09080b31b8201fc74b831906363a54749818b105a16643108987210e37ac1478ea705da18fc74e42ed9d26018c25d87e703ae039c75082ed1d1d16660c5820700fe3a5c18d8e9300c6047c7468597010a02cc32887e7210e3a646f580e71e8d062e08f8e8d040e01fc74b831d1d360c6474a839f0b2e0424403818a80ff5ddc10380c5003e1664145945b1bd601fc74e45998596191475284bd0b31191632284bb0c934b7c74e4645859616662cb8063023e3a3404280b32396081c06c8035226a3a7497c94128b2f081c06c80c5023e3a340918121016600d4013802d015602e40f281d903c63a947478e9b224605cc77183271d5237ac74b8e930516165c74e8e1f25f65e1c2768ea08b2f01c46e092631d4e18fc2374207840e0f7674d83711d310aee147807a840f1f947498063023e3a3404281210166042401983cd03c6081c15185990ffe0aec25484cf09a2132c3f78e9d1d4a3a7c44c8f0908560e7c2cb8492857716643ff82070546047c74681e3079a1f94749808502460484059802d006601c46e083dd0c4219143198e9d1d4e1bbc3ca8e950576192434386a11d4a3a7c25c95868f2b078c08497a48ddf01c4146828f1d2e5e3c6f5464985761a8436b976487bb16643ff82070546047c74681e3079a1f9474981230242042401a80330c920f7474f879505765e9474a43dd806a081c7f28e9d0546047c74680850166078c3f28e9300c6048409186490fde22642cc9223079a00cc215880f05761bbc74a878507b9203e34384928f2b018c34386a12b8a3a52324c6491d4a12e436acfe51d3919266e08fe51d3a1b542598e9e8b33081c151811f1d1a078c3f28e9300c602140918121016637049418599095a12ac74e8e9f0c8a113a2ccc0350242048c103811f1d1a078c04280b30fca3a4c03182a3250600b401380710952036c3248ea510620f340198dc11d4249f407f8e971bd60a2c2cc8e9d09663a7c36a8621130e3a5435082ba8dab1ba4376869d0f2a1c7a2cccdc10b3119266e084b91d3a16663228fe48547009c016807101ba075c06d84c51d41081e08f8e8d03c60f343f28e93024202cc0848027005a00cc0388ea9054603740eb80db1d42130426184bf1d3a3a9474f862b0f0e166428d8ea3040e23c444a96b3190a165e34382bb1d29081e0eb8ea109863a9405787ff118206242cb820702be3a3a2ccd43b2f321662151cea90c92047c74680850166078c3f28e9300c619448f888c3006a1b5475282a30c5611b474e42a38f0e02ccb59868705451b56328803525d23a7474c87e51d2618ac031811f1d1a021405981e32396476c8e38161248e05346f54651897612dcbcd46499d521f947498063023e00d431086490e261d0c151880f0d0e18847548e8d03c60f3404280b3006a007c013803323e24a0c46187ff10461b543c38ea50ca2132477786ad0efe1b04ab082b88ca3078c0848027005a01c406d85a90b5608ac0c58e8f07a60842151c11f1d1a078c1e687e51d260484059803305763a5411b839f0ca20a8c74c82c302c2) (q (ReplayFast.packedGroup 6 0x81e183806503ae12a406388751d52132c2688e9f1d4a022440482d323e223348cb87cf040e46fc6f542d383be07a47478e8b02e60b4c6f59691111a1f6403d45e5860e0cb42658e9f09a23a94404808903ae12a4a218deb008236d492581df1d1d0e7e1968ea909a23a9403281d7095208ec1218e911d2a0c14bcb85e4873b01c4322925e870f462474b82cb004e01c4aea8e9b07fe0e741c38e9906ea0ddc1b58e8b245a44348ec439d9d363a540468e8d27ba0e7c4b34387a3120b2c013839d06ae4d44437883323b6470491683871d15191608285cb9d420f6e74c833d86ea0dbc1bb836b1d160cf474d427985160b2c8ed807a83db3a2c0f3891e8037191407f8deb0b963a5c75384c51d32006c1ed8e9305160c1c16587bd0c4207b475187570d0a186c748823304ee46ac3e796d883db3a9c310864501fe37ac2e58e97098a3a6400d83db1d260a2c18382cb03da09e403d47bd9d4e3a641cc868287b7031431e86ed06ea0f6c7454645898a3a9c03886450b963a5c1838ea70fa63a6400d8e8f059613143fb8ea30eae13b434185c70c4218ec7528e9d1002077c3de852302ca3a2a3fbcea70b963a5c3e9933d1bd6006c74782cb098a07b403d87d510460b2c262807109da25b44b585ab01b60cac74d81dd2f511f4e262807104723a4c14588f71bd5006e262807102e6040c6f5801b051619167498239865218f4a63401b8ca23a8c08182cb098a006c11c8e950f9e47849678e9306521912328c103098a492211cc1731bd6131403d81ed88f207b474e401b82e637ac08184c500e2023c1929653250e01b400d8e8b1d3a08e4751851f00f649bcb488e9f0d425b3a322c07100d618f4b4994410dd23a54748868727f518fe217892e8b97131408284e88b2f3a6c1fe922489d7039c92c42d38a365dba00bc34305963a5c0eb8ea100e201bc1ec89111d3a039c7478e8b002e147c75181771d31005e745834305963a5c0eb8ea100e201bc1ec89111d3a11ec05780ab015a0b4c752927d098601ac74986ef0c4e005cbc8845e85a73a2c1a182cb1d2e075c750807100de0f644888e9d08f602bc055897305a65a5403586271d250f666f582cb1d2e02bc18f831b06323aa47498e950c4a0a3c4c383d91d3a11ec59243d983ae11a475042d380e203740eb8ea106860b2c74b8cdf1d52244406d8e9d097e04942158e9e85470c9c1698e9505463a741c1c64324660a0a169c3270ff212dc363848b04860b4c74b944f07022314adf8e8a85a7090c04783270112009c19682cb05a651041c092151d1623340f08e8d285e0ec49fa907905820bc6360830085a70c9c0358883011218843218e9d00ca10ac466845f07023a2c49081db1d4a3a3cb5a93591d410a8e4408c84824b11ec9fc412183be50e203fc10519bd00b67478deb00fe00b474b80af017601ac74980d1018212a46e089851d220d1c1ec82f10b8613aa03fc0b300e201fc18f927c8167009c017801d006202441a18e9f1d4e12cc74e863b29c100b6035802c80ff3a3c6f58e9700fe02bc05c84a900e2036c4808e9301663a6c1ff83db024216ac2e3926b04221bb400288210c9e18f48ed8e9d2dbe1752090c4a900e216a2059c4a900e21e6c2d48145147501fe194802d92023a4a013c5971d3a19147468027097212cc3fb8ea4804f1914746807f1d1602cc0848027005a01c40908ea50546172c1698ea9101a134406d81251d42505c9458e8f0fc23a5a092c1250c7e3a3a092c5971d3a0e0c74996b5005a009c1698ea902423a948258e970ca205cc6f58a270c4201fc74580b300c20a8c2e58125101a4b040f392db1d3519461698ea907063a4c0908ea5004e00b431f8e8f02e6412c6f5828b1d2d18fe2e582d31d5220340908ea5024a0a8c03f8e8b016604240ed814e85a7048475285cb024a0a8c3228e8d0b2e3a7403f8e8b01660424013802d00e218fc74b928b1d42194474781db05a637acbc784c91d3e02240a746518b960484752863f1d2e0a8c03f8e8b07063a4c09280b30b2e3a74315880e8c7f165c74e83831d2618ac0908ea50b960494151807f1d1602cc013802d28b61ef40ed8e8f02e64d646f592fb1d41172e15181211d4a1914746807f1d1602cc084855f1d3e02242e5863f1d520cac74d81e7029d18fe2e586451d1a0484752855f1d3e0a8c1c18e930b2e3a7403f8e8b016618acbb992671d361a241918e948b970a8c0908ea500fe3a2c08480ab05963a5c18f831902923aa474a87fb11261942151c3831d26048475285971d3a0a8c16581251d2e0c7c18c8ea91d2a18ac50b954f0ca10a8e2cb8e9d00fe3a2c28f8ea307063a4c0908ea50c8a3a340848027005a0a8c0ed81e71d1e3a6c0b987d31bd6157c7548e9f0c5610ac2e593591d4223fc44491312f623a622e5c5cb018a036494c83eb03263daa151c1211d4a191474682a300fe18fc745483fa326285a1c1c1211d4a0e0c1908e9506523aa404380b306363a5c165807f1d1601841938e9b03ce1fbc44c86518c8a3a342cb8e9d0abe321474f438387060484752812500fe3a2c05981090ca237ac0b98e8f03b620fc754880d236d20fe3228e8d024e165c74e8035003e009c01680331b820a0cafc86370f833a9cbd781691d2d194603f8e8b02423a9409280b3021219443e081e72f691f4e268879b2531) (ReplayFast.packedGroup 6 0x165c8ff44638686009c6e081d708c63a4411d8747280502d62548027099a131c2338ea51d3e02d401d827f225d02d604480111bd60c6c1a1807112223a8424081d700be3704bae87d70fb2476c47088a90ce63b3427186051d1e16b42228ea30a1e02d40af8e8b03d244141bd8e9a87530d0c0088deb07523a4c1ce944d1d22084423191851d3913ae8be828288c700446f5847b008212a49ae80771d3e1f3c26488831d4a5a54afe43a9840e3aa41a180111bd601c418a833901b60f642358e9d09760aea19cc315068600446f5807101b212a410882bb1d3a244426684c71d423a9474f84811e2e16440f281eb046e3a3474d8e950762507c1198e90857711ec3db4211802237ac2758016840f0d0c0088deb00e201fc18f8ea101b6075c24084cf09963a7474f9251111a1f64108828926ba0104748944d040e3a4a144c0111bd60a3c14a8e93289a3a42108c071068601fc75080111bd6132c74f84cf1d3a494444687d909a23a9424081d7040e3a4c3268075002237ac0138dc1000a0104748823b28060dfc1d4420780220aec6f541fb881a3a3a008c2110c4200440fd86451d2d07ee3e08011042218842e68e9d03f63aa41448ea70686019c03884ad08e61fbc19480db0996081c74f88a508565d62008c21103f63aa41448ea70686019c0138dc101fa3a5c2ca8e930c9a00441498e911d3208ec0b9c36b280500462ca8e9305123a9c07e8e9701fe3a842e68e9d08e612b40b98e8f00223a2c2f296f1114e214c76597a28023165474982891d4e03f474b80ff1d42173474e8473095a0374108862100ca05cc7478067004e076c19c96f1114a229c45091c710a6117c2318ecb002210ac74d88cd1d3e013cbdc8ef8867308440fd8ea901fe3a8407e8e9701ba031c31085cd1d3a0a2475381731d1e01c46e185ab0b623a9419c830909bf49fc74d433983b611cc25680650672220c466801108bd0ce60ed8473095a213445088dd0672137c33b86bb2c5e242423145958b9a3a741448ea701fe3a8423984ad01fa3a5c06e80c7018a0844310834302e63a3c37783070fee1652108c5cd1d3a0a24753834302e63a3c3198e930c4e084406280c701ba03f407f86ef1d2e3a842ca8307095a11cc3fbc5e52a7a5aea108c5cd1d3a0a2475386331d26189c0fd8ea9068605cc747806700e21fbc1088e968fdf3a4c2e681fb1d520a24753834300ce01c414687ef01b613140158ea08fdf0a24753828d0b9a3a7431381fb1d5205cc747832506563a5474d87f7130d19162e68e9d03f63aa41448ea7068605cc747806700e2084603f831f0c8a0d2475080db1d3e0ff40eb84ad08e613442158ea508be077c2d8888910460842319c1fb1d5205cc7478329289e5794a2091891d2a0084748910f010e173474e806505123a9c06e80fd01fe3a5c7508305058a0a4c256918e8b9b17340fd92ad1d5117361448ea703f63aa46fd8e970686019c01386210c9e3a4c183828d0b9a21444178277046208cc748804d24e517362e68e9503f63aa46fd8e9705123a9c3278e93051a0c1c31087ef01fe3a8416581731d1e421c19c8e8b058618cc6df8e908c67013490c45cd83f63aa46fd8e9705123a9c3278e93051a0c1c31087ef059605cc74790871d16076c31985cc8fdf07ec7548dfb1d2e133c1448ea7068605cc747806700e2036c1818329064a0cac7498e951d360a3411b87ef0c4209dc3fbc82f10a23b2a3f7c1731d1e07ec754832b1d3607741928e95010e37ec74b82891d4e0ca4749828d00c60c0c16587ef1d423b2c42688cd09563a7c21b8fe483f70a2475381fb0c463a743128e930c421fdc062979e8fef0a2475381fb0c42188c74e86251d26443c9fb8f2a8fdf03fc79741fb83f61f068c08ea08f7b3a5c748841386325eea15ec30b239509161a382c3160507ee9f682bd146607ec74e82891d4e11cc0eb84bb00ca0d0c0b98e8f1e7e229445491c708be118c215851b1d3e3a9441d84c9048a1fba15ec1fb1d3a1b1c144865705121f020fdc1fb018e4cf20fdc2891d4e0d0c0338027057a07ec74b828d05263a4c748804d047649ca0fdc2bd05123a9c1a1807101fa497c0fd8e92857b0a24753834300e20af474984131d2e03f492f4413857a3a4c3de82891d4e0d0c12281731d1e5ed425e87871d961b4c448884c857b0a247538343048a05cc74792df1d4a077c15e8e9b08263a5c16587f71d95104e96f8ea5057a3a6c3c381731d1e077c25e82891d4e0d0c122806700e203f49328e95130e173441a81d711e63a84b59868908250af625e82891d4e0d0c0b98e8f00e20af474b831d2f1d1fde03182891d4e0d0c033802710a22134417936704ee539474f82311d2210dc02680388b2b0c1c25684730c4e5bc445291c7105e4bb2144c5951d520a2431f8e9c85134cfc74b96dd210e3a2c8c08ea102e63a3c0eb93ed095a076c238851f0512004471c4595a67e3a5cb6e91811d42075c0b98e8f210e3a2c0ed80610962165474e93291d463cfc28f9614851311c414445958f7a3a643e98e931c9e4cfc74b91811d42421c74581731d1e165442a47d38c864fdc23547bda5be3a92322c4cb063e5e3a2f2c1731d1e16d4b0e42d383363a32144c1db0a3e0a22103c1731d1e12b42688ea52ee216c4b78402b9d3a3a4c1038e910bca3aa497d802b1bd5)))) (q (q (ReplayFast.packedGroup 6 0x387c25d882d08f2148c7518ea500ef171c88a402b802e00247498307002237ac14582cb00be00ac754862b097628cc034c6d5238900ae0148ea1002e00247498307002237ac14582cb0036189c23d91c31d3e286474a977b130d00a6228801700123a4c18380111bd60a2c165807125f600ac23a84ad1d521edc31080291d2a023c19280db00d23a2c05a893100ed02d60f38e9b03d21e5203bc05f246100a60048e93046e00446f58475002e0024749830705160b2cbbe4009802e0b2c0088deb00120ca41908ea91d2a00a475080bd1d3a11d40b48077016a3a9a05ec00901b25a6400b80291d4200446f58ea7052e120459d407780820a4403b87d710a65e9a05ac8391d2100a6998800980d6005c16580111bd6017c0388dc100123a848dd8e9f011202d474e8029096610ac14b82911d4e006c7488e991d5251041b7837506d60ddc18586210c6e3a6c745871f03ce472c8e3845f124211e47528ea32f0e1d5ca9540b580123a8403580710982036c01883431d4e190c991402980123a84035807100523a9426180db098600446f584ed2f0e25b2014c0091d42005c0088deb005211ec23c801b1d463aa405a81df03d23a3c0af8e8a816b0c2c2598089059600446f5805f2396471c05a89212bf902d618582cb002237ac02f93670f9e18848f44029896602240048ea100d6005c16580111bd600a4753801b1d520c2c05a91c92496188402094411d2102d60088deb03d63a6c15183bc8053005c0088deb00e20d0c06d84c51d52188c18592a72385002600480111bd63a9c2408017052e2cea004c017002237ac6e083831d3a12b401486210c7a190431b8ea9061602d400482911d223a64477836f06ea1b4c74d836b1d161e1c38f81e71d4a196c2ad8e9e80130b2c0088deb024a00ec004804111fe3a44445861b0476214c93a8268816b12b40088deb08ea0b2c3e787d9110622a419d402987063a7400b832d002237ac03894411d22010414881250fae214cbb68283073e531a00bce97002e3a9c01480b51d26190c8c240b5817a3a8474b802900da01c410380b5096212ac7548e9f063e024406d40b58422053474a830d010e00446f580bd1d42075c74b80b500be20fa108ce991d2e4bfc7c84207829a3a5411b830d002237ac74c80bd1d42075c74b802900be036425484cd098e133c7528e9f1d52081c96381e91d15081e04391f1108209120a6c0111bd6053414387bc829b02f475081d71d2e00a403680b500e23a641039265029a12a426684c7099e3a447528e9f1d5208cc04494e5062a465c11c91c4840f3a6405e8ea103ae3a5c014806d016a005c75380111bd6017c0388e95010e0c344c3882f232e084410380db095213348f88ea504734b1ca6c8e8a840f3a54048897b040e3a7a108ce95010e075c0088deb00be0c7c18e8ea91d363e4488242078c6a18ec3568ea90d1225f20a6c4131d2d02f605e8e96805300a405ec21109d100a61088e9d016a01c475080291d3e08e474a808f24ca497c749814d00d23a2c0088deb017a196c1898206817b076c0f380bc84733a7405a80111bd63a840148e9f24a2222c8cb8239142e3a4a11cce9d016a00446f58ea100523a7c92888851126084400b8ea700e208e46428ea880533a7475084ad002237ac0eb821100be01c4048925f1d2600a40a68e95069249e474c831d1d523a6c7c88b2f105e24920a6c0712a124992014c21100e2024492f8e931d3a12b40eb80b5002237ac02f814d1d520c7c06d802904be3a54350924d05821e141f287e91d35097e25680111bd6075c02f8e9908163a6c7c881fb965e20bc50b414d895a00446f5847503ae02d402f831503f60a1c7488e99082e102c7478e9b03ba104c74a90db165e471c0a6421181b24a32103d7611d3507ee0088deb03ae49ea0b9c01107b637aa092c4752eb902f60fd8e9a816b02f493c8ea9016a3a4c3158e9d0c42461205ec0b51d26188405e9309068e3aa406c862b01a311ac74e40bd802e02d4749833f024a3a8416186211d4e00446f586830cfe181405e8e9d0c5611d41548ea901a23a4416e976121e6176c37284cb25c50346143823300825d7412f88290fad02f600b8621016a3a4c0928ea100e2113c06884cd017a133c75440bd9d4a3a7c255808903ae0ff40088deb00be0c54bb08e9b0f0e07ac05e40d180da034406d41258c4201c400d8ea90c563a74260891101a300c423740b58c42005c753831b289a513c05a8ea126320d1c1e282ff0d8619fa05ac621002e3a9ca278e9500e202d475491851d3a00446f58b2305523a9205ac31b298e0334035930910e60d241e28e3b0d821b9200bc0111bd60d0c00b8621051202d4749839d289a08447488041230a3a74311847b1d5201dc26584d10f9e3a7c75288832d223a642919774816b005c1a180710c4a189c7548e9d063e0bea00bce99016a005c068921a802f00446f5806b1d260a3c03480171d360c4c0f640b5868600446f580271b8202d414782951d263a4474c823b06ee05ca05ac2071d520d0c32f801100e20ea405a8e930cae0ce493280db1d2a0f6418e8087130e3a6c41792df0da23c8475240b58752081c75483430cbe01c492f84a9016a3a7432984631d4212fc26197b71d3e3a940088deb085604944449223011211ec18d83d52392039c00b8e8f0702) (q (ReplayFast.packedGroup 6 0x1ec41e393ae80d717ec2fa867a80d301ac03440b7869e1ac412e9725053e378c0d1836481671aec04a8579256102c61ab804187860102038c0ed231d01b629a966280834ea4acd8e612ad100b60ff85a880571b0415986aa80530f0c396932c804f1c6c389838a80370caca14401181da0af2007c3c708450036006907f0592407a006c2cd058e4042004c773201d001e37286ed09961aaa002c0f705c25082001c005000e3a4cbda8009020a3a840038e93001a003c74580111bd6000c05d80b701ba0c5c8858ea900e61f3c7fe91d2802f50bc9fa857f20bd001e74c800f1d1600446f580070012037400b8e910082000c1898e9b060e3a5c205830d1d2a0034013834505be47ac74694e7285d005e00183131d360c1c74b840b061a5e2a006c003002237ac0068e93060e0c4c18682871d2e3a6c74a8e911d32102cbc4400d8006002405f80111bd601c4aea8e9b06125ecc2e58e96800f002408080059d2e000c1848e9b060e0012001c003000e3a7405c800f1d16002406e80c7018a02fc0088deb001a3a4c00b84b109563aa474f8437233e1bbc9668ea6802f003c7458009002237ac7509417020a3a3c4808e96801b001c74e80b9001e3a2c00480dd002237ac0068e91002e3a84a0b81051d1e3a5c14880b323820e1ca0788530486006cad78ea88037002400b8ea1020a3a5ca0b8e8f000e3a7425e8ecb1d4a5e4c74d4017800e3a7425784b11d4a3aa432792e4801b002406280071d3a08ec141864f0da23aa2003c00f1d16002400884ad097612e475094171d5200b47524003801a000c002d5d51d25000e00280071d2208cc9558002800f001400480dd002e3a5c01483fd00064abc3eb4003800a002406e80111bd601cc00d8003000d00a600b8e97000a00340078e8b001203140088deb00e200a400381e103d2076c7468ea51d1e505c00d87cf235600ac74e92fb1d521e6c1fd91910b3100ae0048005018e030405f802700b610bc01c8231005609da00dc009001e3a2c0ed8e8f282e07a475280dd002237ac03d96b50c91001e00b8e97000a003c745800901ba031c0088deb00be23348e5918d1d0a1f3c417800700f609dc22d801a8053003c745800901ba00446f580b1233d005e002800f1d16002406e80111bd6040474781db233d00160078e8b0012037406380c5017e00446f5805f05161bbc1438e971d4e3a4408281011d423a3c0ed8017119a1f3c0148005236d00a600480dd018e00446f5807508ea483a006c00f1d163a6c0f3800901ba03040088deb004e00a4749806d010e02240068e951d3e090cb4e8e9101a23a8408280bc81a3009c0438e950486022474f800901825a74748800d001e3a2c0f380dd002237ac0b980bd9d2e02ce8da919d2db101b60078e8b03ce002406e80111bd6017c46691cb103a1ff4036800f1d16079c00480dd002237ac02f802700e23a84a0b81051d1e3a5c8d683ff24763a34bc28eae80db003c74581e7002237ac02f800901ba23343e780c7018202fc0138dc109a605cc74b81071d320dac1bb80691d220104148976724963a7424082ec80d308eca014029801e3a2c74d81e70012037406380111bd6017caa68985051e0a2c7488ea71d2e04147508017119a472c8db87cf105e0014009807504f611d400dc62101a1005e043894f1d29003ebbb80291d2e005c74e802700e22cac00480dd018e00446f5805f04e20a2c18380690c56006c7548ea1020e11d4115821d02ba01ec13c87cf23565e0413a85a9001e1e6c3a291cb1d3637240f182d280d300a474b8307002237ac14580171d3a2cac00480dd25f21eda014c3dd0012005c74e8b2b01ba00446f587e51d260c4c4c28e91005218843138ea70077186c33f4029801203740088deb0626261474881011d1e07740828ea108ea017c0c58ea7129e07ec74a4017a3362cac00480dd018e00446f58dc1002e3a84a0b81051d1e061474b837506e20de41b68e931d365654145830703ba188441e40179d462cac00480dd018e00446f58dc108fe00a475480171d2e04047478185067a0dc41bc836d1d263a6caca831303ba188431d818b1d4d00a601480171d2d00a60088deb1d4611fc013800901ba031c06080bf1b8204040c2837906da5e34aca843b0f9e39f401c803b00e9005e00884d300120cb49348106801300a474e8009002e13349538ea48057188423540178052483a004c0291d3a10bc0148e9d226a00a474e84c71d3e022423686210056005c0048e93060e00446f5828b0596017c034402b80523a740158ea9096e393a015c02b1d4a005c0048e93060e0b2c0088deb05162cac0f68e9b00523a7403680b3224500ae00b80091d260c1c16580111bd60a2c59581ed1d3600a474e806d00e212bc25e84b51d423aa474f832b237500a601480b9165600aa05ac4bf09d100a60048e9300523a8400d80111bd6005c1458307016a0b2c3db84791d46261474887991d1e057c74581e9254a3a9205ac0091d2600a4750801b002e0c1c0088deb05160b2c41e401b8c56189c00d8ea8805700a4750801700123a4c18380111bd60a2c16580711d163a640158621016a3aa400d84c508f60aec25c8ea5005a173c05e84df05165bfc41891ab22621f3ca6880051c8d02f628f81771d4502d60088deb002e00247498e8b00523a84183828b0596) (ReplayFast.packedGroup 6 0x13b2642c5f5190a1662339c7a91422178433985dc9dd700ac26593869daf014c13547a38ae250aa373c0c3018a167437387a29d9b595c6ae4c758ec21d9463a4ecb9b1e35ec2c58da29d5f1adc7ac4ead99062aac1048cec9d571d1438f4ea9918258d47464ea78d82180c15886a69d4b0f04159922e944f289c55e85731a4d3a8e26596769c13023c7044ea18a3a536a74fc1f7075e37da74ec6010c0624da74dd47b0e953a661f283bf07693a5e12b825b16ed2a96663857915492afe92d85770aea2afa74ac60109361ab2749d1250cb93a4679c80029d1f15ec2cd85669d1b00fc07380729d17016c9424e85810e0c148e544ed820a13b2320c6411b6539f604380831dd53986159968a9c9f3dec2b993ac9a63393c69886bb1775393e35c86b7173d391e35c86b7173938f612791ec9c730f2457e4e2b8e8a38a62ce8a1085a70b4c32e4e278e4644aa711c5410ea1387e1848045237a46ca6e7c7211b9d381636b934e8fd303ec8df466b8cd61adc3f44dfb8e66199c3a64deb87a635d26f1cd630d66344a6e1d02721220a1482a4dc181da165a6dfc3c9155536d62fa871e9aeb100c8fd91f299bf1acc5fc4bd198da1acc6244bcd97a215045e64cd798921adc6334c858db64d3a63dc0bd064e1fda599c05b0c3648d2597d1491c892cae06f92d8964b0f4c3b089150f9a218c37d9620964731042b98a8494771d94ab14a278ae215e45724a238412581a26fc71b09bd24067d98fa11f5a3db44808e228caf195c9d04a1b9436314a4f1c9e31851286e549813117b1285e098896c93c72a440988c5086270c4c187903a930f365c7b78afc91ef23dc3264985a996158a4bec19f2c0d25ee1e98fe092e717d43bf861f279e3c2a4b7caef183e357494e8da092db0824248496b8e2e1c4438e84608cab1c6c38b871d288a3ddcb7c865492cf5b242b4494f8e6a338a49bc139028200e2499c151126d20be0ec882e8b9b17ec2e64673820619ca319c7370c651e66299879883af0d6c0eb493183b25a5a497c1ff1665249639c936c92430f04927491f8cda5c82488c0872e19242611696d091ef15ec915401f8066007a479c3c71fe123c62bb9390835b15cc0d648ef851650da246c4b30919238608286368cb31ec432c467b8f6219ea46ec1052615234e3cd8fa284830904b6048c581be5b52461c4cb249923060cf968e914f0e54b5340258062009241dc74910750cee3d4833a914315f49cc4275838609d244cc0832d85225607c936085d308f417448918e4a4aea384c7250e11222e1e195c6910b0d6caf64875878a590a439c7271ae921be390938290ab1c948d748518d624ec2426c73526b521162bb9202803f007caff48418b0631ea41fc6b91bc520f635c8844804b0074012483b8e62278a41cc57f2bb520d61ac94ce906715dc94f48318afe4ada07ac0f526c11fc607a87f0905f0384bad482d86365092414c2c72dd5203e02a880d88621122404c0e31e95103e0fb941088131024207878290030c9435093788fef1c5451147ed83d61fb23f7c5710a7e3df23f4c72111d64dfc46986f729651f9646887210ae252cc35b86fd11d1121e10484868f83152cacb43218f560c823ded1f507551ede9bf874b0dfa53123ccc56f26710aa61e382a88f2b513c1da479384fe09323c3c8d10bd2182205cc7b10b060f1c9f380b88e9f04fc0c246ef8a924e4a370c58322b51b56095959c8da715d499546d18e423e4a33dc5832e6119de39595188ce7131400d46598b024b8232bd1fb2c0d194e1fb94de8c9f2dc4a4e464da1a613a42ee4649826259aa322c71d06ae0d640cd96388c83369c3648dac8c6f13142764635850a4502319c5ef0d9218ba305c1df03ba248a2f2c7730ee21aac35487190f26158a16dc0950af243dc16d45cd8dae4d3c35686c11c49172e1e1857f032a55ca2d0c7230e4a335a2ccc6ab0d4a0c943764597810e478a17dc2fb1d563ab22cac3c3032a52b22c8d34927c9137e1c6838f064e13aa267c6190cfd13062c38938896f160487044678e7a3ac2231c72527450c8619087a088a31c848fc441f87ca0c84aa5441384b60f621eec7ab077e5c5a1edc5311fad0f6639388fb0eda235443097350c150f562f486f7290e1a9a1ded47b27410ea629c83aa873f14c4b31439d87a61e321c3c72b0e5a11121c1c57129350de60ca83fa86db076c107433d869e38f219dc7430b421b843ce43398cc21ccc8eb43218f56108420f904b0f3d0c3639d94490c610bee0498eab1ee60b347bf42ed81260b1c6ad42d3887644d2165c0f5014d0af6af1874e85771ec4a6142a9872a5162151c7430f4102be44287d108ba02bc03a429583a201440e7428980ae014c0e9427b91d61bf430442798d82442213bc051241509d607a826980a2028a12fc43b08d9091632e86590d8e197c49942438b3e40620b4c25b02d20d9a11cc53f26fd08de11b82391c560a1c7e9423985220a1471442379f9a389c1458fca84231b0415983c105fd081e2bd92a083f71c9c88041ed83da41dc81c82871d1107b67028e55052a40220ebd2b327d60f7c08f944f0725062e37e90fa82e70f240e74169a8fe18320a6c5810bcd049637a9562820f02442649422801b003477d8ed7058a3bc2068c7710efe107a060c3bf084102f638a871d071902eeaf286a68173))) (q (ReplayFast.packedGroup 6 0x485a1d7c761075e341259cd3b90ac52ab629a8ce691ef02546e643af91ee14bc33083af19da562c66c4aa787863d4247bc3af19b223dca3b8f6e91ef1da438086ff15562fa4098946c901b1a0c30f46f18d064f3a34ec9d51e325a8c01c46618af61ea42f2c59d0ce61c5447b43dd8af6167438c87130ac61a747c043b387864efa1d7c4f70afa0ebc9e5852f28e21cb41ee8f6f0ed21bc46408b8f155a179440683b3167211242188b910b9622842b48661154e161c0c38c7f1992591c9ec91649723320467a4b39972219845c943b393aa1d0c2fd86d70e3e0d741af955d1df23a541d98568901b3dbc396857d075e1bc46408aad0bca4f2c2a58b39172d179636082b3272a20342f24b39875e4f2c2a58beb19020ebc9e5854b19ee1c043b386fd26052ab664086f1075e4f2c2a58f6f00b601541088b39199e2fac67b8b9704ba371404a8aad078606548b44b39875e01547b786f100b6084464093cb0a5e1da43b38be717222f9459c887297cf1bc41d793cb0a5e33843308be70bf633a2330c7670dfa48f433094c499d33dbc27b872d0e863e42670c3af00aa3dbc378805b04224f2c29787690ece567c5ca4b8f99021bc41d784f72c9e4f2c2a5852f1ede1da43b38cef19d2338402d805517c60844acf8b8e99c31bc427b94710e5a3dbc3a2835721fe3e6438f4c8193aa1bc427b94710e5a3dbc2fa844108863e4a3c7c23128151bc61d784f72c9e4f2c2a5852f07ba3dbc3b48763190233fc6708ceb0752243437888cb0f1e4dd46658aa9041250b42df478f9b6a3dba378c76319e61da43b386f1120a241c468878f04f536d64ea84f70afa51c4396844108865524aae80390e3e1d660cc96a8875f3dbc7c78f8513aa1cf43d3854b0afa13dc3ac814128e21cb474e8db50e3e15a4aae83af08823a6472e4db593aa13dca38872d086255746da943e9f431cf42be85470ce53e664ea91d49f1f3e3c2be84f70b3a1ea42a488f69f2755747554f8f93aa51c40958f8f1d3a3dbc27b872d0e8a3e461ab871e9f1f1da43b18767185233fc6758ce10a723e62339c9d50b3a51d43398f818b3a500274cc6d70cfd0f767c08f6f0b4a3e141ca89d507ca5d5420f83dd2aae1c5ca1282b51d313e163b18cfc9f033dbc3d591789eff1b5ca60441187d210427bec59d0f5217827b9c6c10f053dbe3b28c3a9edb45bc2df4e1993aa38649d482af1e313c8e0808f8088c713cc2314f218f62522a78ad0b320aa18ac8644e2d9c5a39ac2d88e669e131b043534e138e5a16049504df19c2606946f84e1187863842768c4ad08b93b1636197188397073c74081ca9d6f065479047bd8a721ef2055c0ab00e91fbe35b87ee9ca3077c10745dd8b0217726dfc2911ca1330e11195ce994f0adc1dd4c9b80b255da63cc3572769317ea049344883f0efc1f2955f083d315635286ab064a5b824b5c32312d52f3661d84d718912dbea278dc890ab21541b187010e0e411a3e0c7410f812c562fc823b0c3d2c26025910e8fd32c245b747898f123c8a3c7d5031b591e2676281a5033e3ada375c6eb1e0203c477946eb81c60394847447d88fa1426ad58cf50ce22d7a23ecd032de62da2214c2c51da10af602797a1221d019e026910f018e4b14888804d221e031c78a80c5288218f411d874701861fa4739826504d61874033934b073228848a691210ee61dd4375816f20be0bf415994f10b520a6e99a856680cf019c026823b202a443c05f80c528823c54323911104d618f43c487470c3a09942148e73049e09c4037847d264a0d341ab829b19b22fa46818131069a36fc1b082fd10be21844b588b3121e5c449d082bd0aea334214dc29b19b2142428684f30aea330a14dc8b1116a20dc430836517d62c54ab2829a88fb11f4033804d0476405488780bf018a510478a864704d61e243a3836b26491e2622095f688fb08ec739804d221e03fc06294411e2a099431e8067202a02fc3a386471ed61fa423e878905863fa47c393571e011e263f487891fda11cc7f3409b813613823c4c04d04ca0b0c739878908e63e349ab8f028f133e149ab8efc88fb013488780c528823c5431e84290f1e11f40b787891ead11f6026910f018a510478a863d085211f4863478f809a443c07f8f5502de42f23c4c4731ea511f623990b288534444026910f01fe3c5406294410c8e18f4363823b0e8e037405f87e91ce6405412780670a5e0994135861d1ed63c6479595f922be0d341b5837b06b61104218912102fe10747228cd30256570c2c183c92c92161c2b482fd030e0a743c4842908fa1e3c29d85411a9d1e3e5e6878f1b152f362998f0918aa0f4c6b6447d98f2329c2998c9a88531d1c795836b085211f485b47899a0a2f34493953318be1e225e6c85910ca0d941d38bcd17d510a625684710a5e1d1c3108f191e5657e41b584290882448422f8cd3238e16ac45284e29ed70dfc7954f4b84ca0b0c9ab4f15809a443c11d80c52882501478a4ec3810602247614f478ab61c7a62fc6fb0e72329c3c7c78f18bd3cfe5e3833319793ce61e083b49e670ccc5e2409ba3fa026a797c087010602247764f2b8e3e3c6627f8f189e4308842c181729e3313f401c4b538a6a14fc5a94f1795f21acc55e4f15847625fc1354f0b90421ff40a34f099f1e147c8654efb809a09aa276d31901b2) (q (ReplayFast.packedGroup 6 0x47f62ba8a4aa3f31abcab28b3523f147ee8fd8b35966a15045a851fb8a12197c85286af2aca47e65a18b6b16a215d49a151f78cce2efa1decb1d16d60ef4593486fa93a3d3443751f1818a4d8267dc28306360be25a9cda50d6a2efa332c6651676199c67d46658ce219945b14b4996a62d228e4c44123e146462f987470686197c22191c89983464466051f586d60dfc0c051918ce246445a851f18be6110c8b74c27926e593a2f1c4150bc5086e10d817a8177513c05d486f90de1bec399886106c2309a8f5c283004d1e563ba8794a28b054c1f8838898af1d9462b43e7872a0f9c0a98388958b451456251e9841257828f1c50f0e3d476694482fc962b1c6c58a51d588863f8258ac713071e2c541c651d38b16591a8e5c5f9126d2c5658a9608a3931104a9a827f22dd168e3a283f90b461e828e2d3a1121e21fc482886507a60ef4aef9208a38715e47a651c18256442a8b5c5751571453eb23914f22d546f62188936a217442c70851bb8d6e59f28dac57b0f0546ce2bc8d0c98cb1d9463244eb878e4e9a05ec0bd09d546be49c84c9234135562ba8d54814b08541e3857f031e0a5405296e2a20f5a34354404b82fe060c0259106829b1524116814ca35b4cf40bd4ceba9ba33aa8d3d6cb1271468627b857d233f259c08c8568a33b1c642b1519b923250228cbc78112cd464e1e394e6a32315bc2ba8b3ea31f030cabf518980aa07528bec72d09ee1c7a60ecbfd0ae230728b7c72d195e3fc25a5d62b124d1de62b187790e3d2c66940838a8c93192458c4b49969214e45a5516987de0fc406d515b885e54c28a8c36f070206022fec5ff0bf93b5e2d481f90ad117f638c85fd126e146259bc2f91dae0bf259acb370a6a2cd28a0c0590a3144ae24588a0a24707fc06d474f84421d3a889d1510f154436a3195b2a2174d4ca885109a8ca13446dd4411872a104200dc22b00350b6e35d82da8ce715ec33940c187be03027e7c5771f9d44161ad930c999f0fa466751038ae215bc68650f187a643c2632c76318c943f62c585390bbd43ee2c587bca1f33e4438f50f79aba43e487b8d8ea1f35d1c2bb8ae0a1ef1d2429f896ea1b70f04ae443d5879a0f52554cccb0af22aa2869ccfd0bda40068008b3a99bb0c2c0384aad955a337280cc49b0d493e862c381871271003e3d88227001d3a4e14e83d49ceb1ec4a4640b9844e51cc05c867a8db31b6436d80da99cf3a4c9a742bfa88a0afa5cbc72328c12a8e396966e816f15cc228406d80da2a8c2338aa3203202dc555857319da212e2ce9464816f2a8c5f490191556340c4ec8cf5172e1c8c1d7876d10c2212c48a88630e8a0fa46dd8395083e333c61d83c5172a02dc67e86d723ee33ea667c745072a0c82662d6fb0f3d2a8e80c806d198a2a8c55585731f4233b2551caa3198a39d432f83af19ea2fa459d8ccf082533165f48d0319ea331423e93c5172a0f04673970f16753316036908719893ab66578518998b340c67a8aa320323ab45558ced19c615cc6624f6b869e3d12756cead00d933161d78cc49d5b16043d484f727965ac42ce90fc9547320c0368cf521a6333c2a390190e4614bc1d78aa31d5a3dac67650d399ea01b41d78aa30a92340c6718ced0ae633166678f3a834f37bc0d394cc954740645554aa1954215e42b98cc495432a8c2b88aa0a19f03148894cc78e861b5c3d24b97972e333c663418d831a3eca865d341084140660369019210f1e9c3e0507f813e112283ccf91071d406623e901900da41de09f93caa033406467a852f1a06333c1d7956319da15c4666505da1f230a2825c6d70fd5411e94882f8a03301b43d481ca85a71c6438e82d2a02b404410b80db01f24d32420c1f72acd072e2c288410dde04fc2a482210bce178402a855d03953daeb5695891d9d029e07b80a693ab27547b54e0993aa3822795c9d51e553c664ea8f18883f275420f4e9d93aa3a72416c9d5105924de4ea893692672754499464593aa1912207c9d5081d02e64ea80b886432754190410793aa041a808c9d5299124d64ea8934a01f2754a01407f93aa01fa00dc9d5003540264ea974a9ffb2754ba24ff193aa57e27f0c9d52739380e4ea8e029faf2754b8f4fd393aa5c1a7e6c9d52dc93f2e4ea96c69aa327546a84fb393aa597a7d6c9d52c953e8e4ea904a911727544454f9393aa433a09dc9d502753be64ea8ef887c327541f04cf193aa33c27c8c9d520b93e3e4ea955c9f0b2754a584f6f93aa4992771c9d528493a664ea94109d2b27547714dc593aa4d9210bc9d5042d36d64ea935899ff27548914cf793aa4bf206dc9d501b500e64ea8038995f27546574ce187823382677c413167533a67cc938699cf235c670c2b32a49333e35b8ccc99931ea42ce917891af1ac467e45a18b3a5ac4adb8566873f4e5c7c0406d80da16841d78cd9199a2e5c2ba85e519da23ac457839f19c517963d3854d0af61792036c06d19b11fbe99586f9293901b62d083af199a340c5cb857511d622bc0368ce281a715d43f786f70df2235c0694c8185825be4191879e98ff17ecb1f4beb81aa030c1a388a697cf0f142134be58e861b5caa88e04972f1adc67a4b91856651ac015469b89ee1cb41e1819528ce2e4434d83b897270f0cb3f959a972327542bd83c3032a566c553849b0ba20a54ab04b8fac36) (ReplayFast.packedGroup 6 0x188c82d4e559cf639343118e54a5f33be497152f7a09e11d48295049800e1a9a31dd1250c7639da80ec1012c79401619282b89c831a9c35480911f3136fe6df95131c820a2c80e4dbfa09236fc8024e7b8c4a39ea225c61b08954bd67ff8edd059240ea976c5570e3d4ba6a8b8baa85bb0b749c752e786fa05ea970c03f007a000a96dc10526654b6623a90e4a447488c73690c108ea42da956d2e5255a4c4a967c57b0b414b3633c94a0a06f135c6a04e35863e1ba2719ce35206e38ca646c57f0ced31de63b8fdd19194b2e532857917314b1e2f786c92736146c3164e8f832a0f0c2c1959b1d1e3c64960c2170529310e621857915194af62d187450af633242ce8f810536132c24e85a1006a066a95dc7451f0149f609f927ca56f13dc93d92b1886215a2957d3ff126a3fc2955c7350a724dfa4bed62712fa44fa953c6b70da143a609593c71e8913be2a195e109de43a2950ca6d02622e9a13dc74d120a241c468827a9efb15ec7be529f8e06142a8d1c57f032a5aa226cc4d92345325e7398e489917087482f4239a6fe08e46438571192d08e639088e9047215d4645529d9abe14d46be4b798d662de294dcf250a76333294ccd4f0a763362948c0ed23494a363a48682a51715d46a152899ce64cfc1805285920a1c845408fc317f14a063419514a4ff1d0c74f871ea0e7167483951478ec61c848a341cb8eea072a93ec2210b060f240ea809f297a1bba93dc4f72c0224e293ac58b070549ce1998baaa4df1a0c863526b85fe438c18052698ec6558a933ca7b11d149962ba87eea4c7027406d48fd89e623f25bdd61716f548f62a4923ca02351d4808525f8e4e3f0a92dc7272cd11d3e2a4874e9c33523c70c40d38a7e034a661c3c5198520a606f882883171bd40c5525181de494274fc7171d3d1b863d886e0829b1ec40a643b38afe0eca5c8c3c11721007e01a801e99f301b467c45a38f52168a761c0851d8525ae1d6896aa19b15bc86642d18e4e0b4231ac3070c6909ee391827aa31b017c8c6464586b6191211cc56f04714026045900883171d9c0c542ed865a0bb292cc0ed2efd40fe27b903ea4ab1b04b9f5251895a4bda894c765225146be35f95dca12f1b0484b51658ae645927fed7531ff93f36ba08fcc9aa3557c6a84ac5958a14fc92a51a1a342127406b93db235d3a7e38e8e9f2d6137a66f49562a49f1c7c6a9c4350a231444b2a4c93953e15e4649480981062022556caad0a7615046a9524d98de558a925c7632b4e14d46c24ae3aa0e2b8c2bc8d249b9b1d943b18cdf1b9a2a4404a8c46a4931eccb8440a581860292923c7710eea0be291ec13f0f621b8491dd181121140462ce833b0f5241cc3719010a47328dc9e48a2c86970bbc1a551f7a3ee2c3a333cd7f0cce2d5a339c7430ce545aea8b8ada976f14fc6ca86b31a4d27ce5db89f322d529e691c8a790aea29da91cc5770af22fb2565d239159615d455d52398aee15e46885233845a061280bc131202d294e5298579168147f652b866715e946ce2bc8aeea3232d6c29c8b56a20714e46084f9f9aba14d46bd4f259a361acc6c14ec7a322344c2bc8acc9d733c9475c8ec71f3d43566278575188534b669691b29aab4af486a4d21a206355469051b3a3662b1a5dbc9f315912e865d08571176d2ffeac08bff0aea2fc259fcd330aea357a54bca9715a215d45604a978aee15e468b4a4b952e15dc2ba8a948f471e8c59f8573149534b62bb8575156d1fb625e87ec845708ac06d4ae3aa0e2b8a526ca4d0aee47f2575caeb0af234b2918c3c92bf548ae1e486c3245526162bd8984a3b3476417c522d8aee04c49b7522b8602027cb1b49858e262612912cccd0af22aaa895c587225533468d093ca955f2abc2bc8cd09d3f167474f8a10a44757a4733847b2161485e630857118851e2e398878aa3c71d943b18c6c8fdf42b43f751918aee15d455e50ad8dfe14127f2c57b12cd33ee395861723c514260f385092322199266fc7650ec62dea4c2c7190b3a26147c04be5879219da37ccfe525d21e7232dc0f704d10ef6a278cfa83cf199428483bd0df2079c32d85f319be1d145f24e2994360d9a5f2c65f0be654545f24cdf8e8a197c8c18265047654d25f2c72b0686486c1bd8f2a93ab2d443338d608cb7016c37c41e783ce1992091c1230719195666f8c28861f3e4c0ea41e7877a1d147148343077a1be402d865f0a121d1490d827f0be61cac4ea80670c3a18843a490eb0a9e4f3c992844709ca2f941ab865506d610bc85e8f891cd242b484090bb2166079c187865aa42b0f1466746f98cca142432f85f320d236ac1de87450e560d0cab2921507ee0fe437c833b01b608ac90d837b242e013c992521b8be653ec2179534a42f0dbc1c0837b2cba05ea90ac5090cbe4294ab287710be641a46d583bd0e8a1e842ce86f9a1d61be2907c745198a1e7c1948392998336943598d368df3483c660950d293a1be4995887316a209545d4520f8ec659141d7520b97b230bc8788be0a2ab160c8aa520386ae16528aac7b122a947ee1ab93f2a3f31b0c89c4c27984e55d46ab4c278ade55e21dec6650a1246441de4b35995e309a338c68b0b0e5b321dec3bd0ce233646718d052cc215d466643bd8cca47e48fd85090cbe016c39593b9088e457c59a824f0779293659e85791499)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x501412290eb0301086613e904883030914ba08dab0d7e1cac3a4937722920e5476a83c525121a0c0c0821911e615fc20a854f030a060c09e81532759086635f88f3078a5d0418093d11cee1b6410a96a4830336ac3a48ed50d061d1c35f83c525120e5412285f52e8240741a08b2f0e92153c3a486832c3606140c082192f561b6424c86a4a03b2cbc1e286bf0e560c0407a8055083a4b9c9924ed5872a45249bb85f51b561afc39587491daa1a0c9ce961b203a0d1c07b92ed23265864a6a86aaa73b1d24122854f1daa36ac1ca87490d0645249bb872b0d7e36ac2fa92ed2d424e748a9813d25f13b561ca914926ee09142fa8dab0d7e1cac3a48b2f251a1d1c76a92ed27f2586c1a384092c32030cb45971b0c7a575c6f3838aa7f3153c9cec72b0d7e36ac2fa92ed0e8e5d04453939d04521b64352960518fe126489a539d883a06148a9804f25f14bb63a3835707be4acc6e4871f0c7a15843524ed5a51a52945978395048a17d435f87491daa407499f95e69dab1afc2fa87731b564fe48a49377084a454cb4592f90c7a013c2a78dbf1da919261ab92ed256509166d59403048a14bc35f872b22aa1ec41ca939d0c924cfca03cb2f24654e761ca82450a5e1afc39591550bea5d049ce8b2f1816013c9194245848a50166d594038e9217d4221974108823e4434194018e8e45f29cec7b127f20aea122c245078a5002324c3c5060203d421345e38af60aea122c84b0d7e1cac8aa9401077e14243248781072a52943d885f52e8236ac3a48b2f0d064ddc6058747009e4e7463f86db0c7a0ae472b86ab203a4b6c2f185870abe09147938afea8031afc3958e4686430fa43a28320a7f30f7c060937ba03a1092594ce570c9329343a88b29120a22b43244b218da22c825b8d3fd17ae2dc460d967d17f137be36183c70b0a1cac9fc4a078ae21b42023cdef23da4dec96b8047021a078c50353f9ae323ea4220844324620abc17c84091aa14fdea168d94a4633e3c2c28cf1195e00e428a9230a7eb2d6c2b88b4297ff2f5c5ff8450a7db15c462453e798a64d64a8b8c5ca4cb4f645fc9265180921d69fe8cdf2a1a1c845d9946f173917e636185f91fc2027c43a53e58d6636ba9eccb730d762fe29e7c1311ebb52dc7ae874a8dff1bfcab153298262373a974c6d720e549565139562a2074b6c0a64df7a04e39a4148909096531b44ab18765165134fe39088e91f061d8c69f4de79bee4c32550d10315413796a8b92e89b7b0ebc6de8de508ea379a04dc0e50135302e8a49377088e3c649944be39ce64cfc17b4b07a4aa01541084aa1981614ec5f14a4f875e2a84ab146498ed62c1ca8b8649149d2c1e58386bb16794ba69748d1a9bbf1bd46ef53c79d8e1b429dfc505274e3e0c6b553bb9ac2353c22d8cd8a15b42b447452e9a74e1aec974528da51a36aa9d8d44f04fa411a9d7c09d013e4eb636c8e40a3e321d48f882c0a74b1e0c0ea82210f6543c68788c98a043513cac248ed91da5a2a524c5791491391e3d891b49617391c5854b7b8e621d848f98451120a2c2c9dd86b716092de65bd961716f1398e2bd856496172c2c35d8b409647398c8104a8b95162c8a8bdd3a516f91b7e36f8b68a0171d94629424d9fc209347954ed5a2f63b545874f479fc23caa663c0bf01960d2480545cd8bf617347a38cc6a753023c04580bf01965d3a588c74501aa0fe46624a1dae821b72508c3f71421035eb5489670336035c24e42cb859628742f34a5994b22d1404a8b109e6717ec6734a6194c6299c8a58a608dbf3ccc65d40198856006424646dd8dbe1b7406d434b80a60d2a9d3cd130d762ea29d2c6bb18914e5e9cb8b5ea747511464043eb8f560facb2d539f9a6e1adc6ce527f89ee261493f539d8c761a129cdc6b71a254e6638c86a4a72f1adc5a15391975a025468e4a43961e1aec5a1417782ee05e45214ae795ce2b3c2988adca71f1c64406538781ae066a9b6d36d17894e1636b86c11c814e0e95d86d7257948469088dac805b00b4ae95379986a31841048a8c84ef0ac4686427584ea09dc2f347eb8fd609bc3cf536d8d7635029b5c6dd0d494d9e6c786b71a4d3cde7488f36a033342cab14f7589960a6a699cf751a653906720808f1f32406401c5365a12a4a629aec7350e6635e299ad4712669284e37b8a12a6b713442cc50f19ad640c48788c52a6b331242ba8c528b6f16dc2c785de80e312f403853538d6e1db29a8d43f19a134f69088d3c9a6734cc35d8bbca6931c8cb955341889e4b9445053359f3245f2999c57527494cc654b95628d2b180c34a47b78dea1eda34acf990d2a023c720532d832a15fc991c4fd093615a2818cd6b2062358a8eed1dd1b411a7e06280c70dd91a563728f990d3e1a540659322a6571d84abe4ba5974a1adc35c8b98a3bb1adc6a04d0dae7a0be25d2cba50d76343289bc57b23b928963d6875c94271c8c89b4035806a15f424d896693ff349c29f8d1293e327c44ff8a250a62284a994c49b1fc94c8e3008e41225e1bb2986d5710ac94c2e3b28c68a613391c5dc86bb1a5d4b6686f92d91d114c1e513937ea607179c2f092ff820a37c626184e89bdb0254af947898f1237b2521cdf114854bf63588b5e9d732d6c26b8b428f131e241438eb8a5ef4bdc72452fb8b0244e273dce7b0c4a189c85c4e7ba09e) (ReplayFast.packedGroup 6 0x295c7e78b4e882b105494692bc8847114439a8733181e2b5c9948d4a882b4a34284950d082a20ec3a689051d8e105e39088e90da2492a20ad28d2a1a14241a0cec7024b04949bf8f830ec630acad393cf15f509f63958f2a849b1a942ad87a4848b03648bf41d7920e21649fe872127ea21d45b895ef27da318a0c0c71909bd035e6f185351e49029e6f18655124604c478b40a5814e104405391091b76029429781810e92035c66981d71c6a09141a09361082909168848dbb1c6a09f420641d7814e0fa43d582450d860f140eb8300848b1d240c080a501ae334c29784230819035e053946507d21eac39580d70d860f1489d85c510e1035e05280a707d209141269364814f029429781810e92029c20b83c70bba035c6698def08861104324808b05c233c401985f88bbb1b8497f867a882f029c05281810e92035c36183c506824d8420b8cd3082a192471d868307be178a20bc0a50a5e029c06b8341267a0e547e89406881b33449e584312341035e206818101ae029c921925d1b99103606b80a7049b16043d880a50a5e515496d925d0bba179c416840d082e0e24aeb815513d9035e9b280a4814f029429780a701ae09346f78585114e04fc10f903f02e50936052852f072a04fc10f84eb2c76061206bc0a703021d2406b86c3078a0be41808645011e17cc221844126c21e4c7bb8b2881af060405280a7114e09343a48423072a035c2f9874709ee15f46f3917c81af1d2429780d70efa203206bc6830882187c58a871902a215f406b480da07e4ada211c39506ae203427b8cd4849b0e5473a41d781ea108a053c0a50e92029c8c98cd2814f1d240528cd3014a14bc3d88395203a08b43c085e7009605447229181246502960528411014d029605381810e92075c12680a48bf317e401c9069057e1a0a324c6c3067e0bfc20a86832131093622084431bde1cac00f947109ee17e47f893ac814b029c32481d7049a060405244eb8b0a13aa052d25d014a373622090a48c9309347e881d78e9209340eb80a7030219241a0933d084a14246e68395043e579a6e6cc6f184e04acab189239bc63d7432a4649ab46029a2f1d069072a009a212c6c30e5645520ebc0a70302543428481d727fa309c92641d7849a029c96d95a91ba6161c3d8850905520f3449181d707d74a2c6b542c1984e558a053c24d014e0fac1a093610582105636183c505fe023c76a42c187d61b0c1e280a70be609341a0936105fe4cf419f874703021cac3a48b2f26ee0b042f183952bce192420a43eb814e17cc126818104fa587c15f94552392093405384251b9a0fac2f987470e9251541a38fd701fa1cac1ca95e7221b046c7224dcd884a060495e4425814e060413e950d0a1231bc92a84251fa20932212c181014e09f4637950d0a1210920ebc18118de5434284910d26fd029e12681810e92029c6e686c3078a0d0419f868326c2110c834951505fe1c4c160808f03ae3f826e6c24d030237340c0824d014e3f44284950d144e49bc9f59555123200dc1f3925d214b16a424e88a09fa3196497f814c814f09340c08749014e1b0c1e2833f27721a0c17f8e3b20d2426438d871307be4acc62f83929b9b1eac1f487451b760c7cb7d438baec655bc2b240a783025434126838b014e14243a486831b9a10967639562871709340c093eb26ee5552126c1810e5609342f9874707160f1c21286c305f20c04a40809f1fa240663a39377088e10cc217915f1eee5be432e4425849a0e2c212813f29323b5622184410e8e17cc76a4425871610441268181071617cc3958395043e0f1c3a3841d084e1dcc212944b00aa47942238433085e5c52212d14926ee0f1c3a394e72dc604f49279655011a3be478c837b085e158c469865c871709343a385f303021cac1c586c3078a0be4180948100aa10947e8c4411dab3e448be4b298e8e031c8f28fd08f270abc8b74425a6ee111c8f8843322bd0e2e126838b0f260fa46dd8395084a107406890a50c7a0e24aeb815f02aa14623c9c24d0a12060413e8c6f0f26543492a4793849a0e2c0c0827d27a219621c5c181049a09f41ca838b07d236eca32842501a2429431e91492ade575c4b3438b849a060413e950d0a1231bc80c8b2f0302093413e8395045a09141c5804f1da90e2e0bd83810a122ca215fc3590f2509f63a3835707be4fac959891918be5c9a126c1810e9209f41c583c7049a1b0c17c8def072a1a0c7bb90692a2a5844013424d872a06041c5874904fa4ff4395868325ce1dc430f8b150e321c6c38982bf08861cac09f96a102a252641c0824ca5cf0e2c93bc3c7072a49da1c5c1810e920e2c322c6c3078a0be49ce86c3078a4b9c180438b872a09f40c088a7260e1eac1f487451b76331421283290716110c322530783020e5413e8e7510761d240c0950d072a14244068c6f260d39d673a8659077e4f46ab7854919a14ee634180552c6d4b9e9738713275b1a0c834526f98de20ec9bf427d872a1d2413e854f0a1249ba406c3bf07be52e4068871310194e76341951523e12c5658a861ea5cf4fac15781d7077e40f41ab872b00aa3d1a13ec27d23270f1c80e427d84fa1dfc80ec3951ce909f60c091490e561d24723857b077e1a0c13e4ed5a2924ddc2238ef908663f9213ed6370c3e4ee401180d6848b08b41ca841c8303)) (q (ReplayFast.packedGroup 6 0x29c126838b0ea2241442c834105821da437f82211a561cc411c42b9814e1afc9bb9149049a1d1c2f985090bce31fc36d82b90d564be4b20856119aa0d349ac864507d51bfe2f3935917122cc4af78be087171afc6d5863b0e8e1b5ca3b8c7e86834d943e5838a85831d4448288ad0dfe4efa126d365014e0934a8685090e920b0420b8751120a4e0c456854f0fde558c3b18dd7169e30a412a8ba6858354341a0424d814e1afc6d587470be6142431d82c10dae31fc1ab83f3049a3352160d3650ea22414456838b05820d5c242cec709090b063a88905115a33542788ec7277d075e1e487490f663232053c0a703ae4a342ca80a705821b0c94681d7014a1cac3a49377105a0f243618683277248ac87182fe905b0f243a2835707e6549421a9325112e595404f8cc506023c8c00442c185824a3405381d70b2b1d14a38844308823e4400f8fe122f90b0694685952a1a1d24284868319a61d242a78c271bd1075e3a480a5014e165416087b31d8a1d242ca80a50a120b04053883b0e9a2414390928d105a31bca8681d711d120b641693fc85831d242ca80a50a12029c94687b30582229e1e48c8c858354349fe8c6f21d60b0243ad46308a116560538595251a088443a479d8f521e749a394b490eb4aec715964907ee4d1a2cac0a72c4a1652416c025088611049409230826f4ec41de412987860d5c0c8813702a243d40944595814e160c3a4859507920884361880d0d0658da2cac0a50a1220ec3a6890b11b64a34a8693650b2a31bc87895630aea346c6a18d3b199a3f7469b480d827a46222cad28d014e0d5c9bb85948f27166c24c88a0808f4d641f580470aea2fe484e8c90808f1d44482886510b2011c60245e7a65a5954a8844858e42035c7c18c5711d111866b595171b110e2e3b58de5274d029e230852f251a029c1c5840c88c320342848461251a0e2c2f38ae323c6558a1c5c38b0e8a029cbaf835721fe47548be4461a51a1e4c406928d1982543428487511216223c357838b0e8a029c052872b0e92110c220882d090a279c7c888750eea34347bb88a70a1e582c1fb8460914f1dcc3a2938f0cf521d6487887f121a232c78b8c91229e349a242c6b31e4a4fdc2428cfc905b0fcc7fe480da51a4af41c5467b8e561c7c8e5851887174a341c587930a1220ec33d880d0ec61144912853b1a3519ee41d874d1216236c4828721105a1d8c7e184510cf63402416cb8d0da22aa42bc853b15b11e4e3c9929a901b346429d8cca8f271acc792853b19f9179e3b1925487170e2c052928d0a121d4448280a70e561e4c2f38a271a7d179e6a1950d0d5e34e43a487b30ea2243c43f890d1196240c877890b11b6241443288590bce15f49ca479387164a342848751121a232c41d8793101a2ba479e8dae901b289c7a647938d664f947928cfd24ea36521c5c38b1a860e2c053928d0a121d4448288e5120643bc3c98d3b1a6e5aac895868a8f270e2c9468cc11a7617bc3648f25109a33321c5d28d0a121d444828721071636bc7e18afe8717029c41d80a5251a14243a88905121e21fc48588db10ca21641c58f4d0af219ee57c922515b63f7457a438b8d5e543432a86b3196e2be44be8c6d09ee0f042c0844308820e2c68683b11ff917e66b88cea8bcf1e4c2f385f90cf620341ce897d15692036620926112491e4e6478abb1a4a288c623474b8afa1bc22fcc5f9156625f45f745e78d6631dc2f346f183324ada370cc4917f225f455e46498256529a2e2c74507820fcc5b7952488471d843b18d8481af1c8406b89050e961bd487640d7915a42b2053c50901ae029c94684171bc6108c3b18d62882f4af468544158eca1d8c62840a781ae105428484170de2192437086f1014e171439a92bd17fe558c9e787650ec62a42324c74507820fcca9282ab198a1ea487586f1014e19243c9876311211e4e61493cf15f1192693486488de34af494a46e18a6a1b8421187650ec6316a370d2bd176d171651d85c48bbb19243598bef279e2aca20bc0d7082a1b0c28487490bea2c1c20b856d252a168c2ce86f10535105e09285350f2624143a687331afd04963a8890510b222b4a8b85dc81af1424390883b0e9a2414485890311b643bc09280d7101a378c3708417159627cc9638a96901b035c41d8509014a1d34487887f120a219442c8415160e35ac64c8acd180a25f462940d7824a20ec284874d120a105429a880d160e035c20b85750aee2aca406c83b0e9a24143c9c8590bbb304462e965715b5049641d85090e9a24144568865082a1e4c2ee8d0b09be029c09244df9a1602942848b070a0a545c38384df0b8a19146bb8adf106630523c9c5090f26569c0538ec708451e4e052883b0a121d3448288ad10ca105458387199ad632649f38acd180a195cb13819f2135177628485dd014e0d022eec83b0a1202943a68905115a105458385dd1d8e545a2eec83b0e9a241426f8d891d8e22b443285dd0a0a17142bd818709e24ecc4bd44df9496137a370cac31a123f0c6a6467b97e2474c53b464998524f3c56c464587420f4c14e88ec8bf330fc3598c5a8bcf328c3598c888bc713cc92d45dd8a0a545c38396210b8b2a249e78bd289bf2f7c9e78a98814f1dac0534415a51a142420a8d0b2a1a108c37a87010ec61d3461489051e8a2164950953f16aa) (q (ReplayFast.packedGroup 6 0xff46ae819d23e6243446587311b1e28b45158ecb0a7e3d9c7d285b917ee16dc18b81dd09b105f636085bd042223cc045809f031a0f84775871b1f3206449da400f845602e4023927d23e62414468876105a6003c24b817d09d6121426f44eb96a2247c12d953b18a1125e023817d14060e2e69786d10aea35720bec0b9045656ec02387490715003e05c822b28e6089c2c187b102fa54440ca970b027a330c1798e19001e166c1f044858aea125a115c2d3008e121427585dd0456179e35b85a1272d17768f9890d1196506c3688d2f26ce1736765821b19e913ae24280b9008e13ac2e6822b8da208ac3d145cd87c6280a2e4cd0b0d6e27fc55e93cf1a2513ae3988761008e506c2288047160e280a26fcb43123e096ca9d8c46892f1adc9f744858f620b4c05c83c5008e08b424b84850cb2161c7b383cd10e11216275848509be168648f8c4889d747cc48288591a5a1b4466b8ecd15dd137e9cb8460892f1ec41168408890b1adc230d70f149a1b42169c2d3185d10261ca80c086eb1cb41ba433f9fb21142169c0470e924fa4169833f06f73254614433f97f202e426f82d308c2011c242837b067e1b1c60d90fd18210cfe39685850d82102420c833f1d4e13ac17086a72e4647aa0c6c2b317225d4486d84cb03190dee36097191f521adc47983c505f20c0415682b1013e32bc1bd86c711863e942c395c286f7281c657872d0e922c6c2e486210bf645bc3a3934f0b421c7c24b836b06f6036c10a841c8b93513c33e83952ded168660c87471e65137e05c82d308c2011c8f9890511a2137c7828c2889bf1d241c595ba88c311845fc8a7b254d121660d80d318091186230872d06ea30a494291f288c329e49538bf887170e543428de086eb1b0497d42d3808e307a05cc04701720b4c1ba8d330a124f14b878b128317062c509845086eb30bc169c0b9008e0b4c984850929fe2c3c8f9890511a20b7e12d861085a702e458e8b730a1247cc160c90511a25242140c6b7174a5d340988a628173011c6d18509008e1d8439891f3120a21641ba8bb905a64c2460f845101720a04af784848173011c05c850923e6241442c82df05810b4e5dc87470a1247cc48288590e621d84169930908a2294ca0c953f2bde0d34621917d27d617ec8cd42d385a60b021bac50923e6241442c87310ec2011c5dc837507164c2405c828108c257bc2288485ab46485a230cbf3140e305a1c5c04717720dd428487310ec21d24340930908a2294ca0c8aeb154a09549a0903308b635ea1bac50923e6241442c804705820b4c16fd3090da2568c86a95ef17e615d460042d3a3e6241442c87310ec234b42288ba50d762fcc55b825520c50b065a08b4d0aea2dea05cc54901710ae6ba48a7885032d645a0857116f508ae368970f14f5086e2a18382820329742bc8b6c817304fc05c81011211081e18587c282fb065441880a50b0e1c447b383cd2cf1049657893cf18450406b1d816d2c61029e04680910acd02961e38f50808f029c2f9872b0582029c2f98047014a1b0c284872b0e9205f4080820704360f2420b92bd0e92334c0928de30571081e36185f326ee452439592e91c0a10c477c9655009e1b5c3a3854f19ce1d1c8fa91510b9904060be80a70be6011c36180a50a121cac080821b07924d94103421ba6ee1d1c93580552032111c68682f9085e02741a4927905021972103c751120a22b4103876b1bc6545c2ee42078ea212144824101a6ca029405385090ea22414432885902fa011c36185f326ee45249d4821b2c360d24063810101ee081c1a6822b079215fc84b880d061e074414e869d1c8204ac0c385870d8e3e941b18f948457142405280a7008e17cc361817d0436586c1a48101040e1c7407b80c3267e1d4448288ad22921cac722822b03363f94731858705a60b7cb4586c71f4a2a5c23042d38e8e46d417f85c90d4247d467342078e8e1cac66a932509e2081c1e4857f1019081e3a882071209086e02380a50e92086c3d988a70457011c05285090ea22414456886502fa137c38c421b82fa029c02386c30be64ddc8a480a527520b4c38e821b04860f249d7830084371d1c38e9149181639147f28055009e126417b82ad0d42339c1b5837f043608ac0bd42d3814a029c2848751120a05f402386c30e8e1cac66a932509e2015418083c9040f12143a88905115a21943b585050e3105f605385f3008e1b0c3a380a50a121cac3a48357078233549928435249e4a24278805504220bfc18082ab26323c8c1a480c702fa081c6698751120a22b43a49477082e44d42a785051b7a06166f1956282fb031c8f284f10e8e0d5c992838b0a5e06140be837505a50e2e02a83b30ea224144568ec70a0a378cad3956286831caca3884f7106a4722023c0a70be6011c39582c188861104126d47109ee3fc211cceb91675035e2ba854101ad011e9b280a704725434052824d0a12011ca3b82b9184e0cec2b68751120a22b44328e2b0b420f340c393592ce6499214fc3c32a49011e9bb950d0582480c613819d0b561d44487887f120a22b4432935924ca011c1f58e15053e195c1e99209238a25ec30580ed12360c2c4cc84bd23490a7e65b829f17110ae606b84152ac508e69b280a7049a0e2c28483411b5618ec1608751120a219411c82b90442309a11cc509014a) (ReplayFast.packedGroup 6 0x24144328859001e1b848f9890510b2240c3988bdd1866426c129d1ed0256181c92d84f12c9d069e0d38d0b0a1209ec0d38509008e172427541a7834e094c14092bd152d0a0612981a700e2142414082b9257a2b0215cc2b92e1e18440988b3c85731ac46888fcf1a310a065f68c290ec61ac415c4253834e01c428482530ed6118453c4253a3e6241445688590da21ac46148d1122ea2aea0d3c0710a12003c1298a7914964f1431d86c105be0a0454b833f0aee30f47158661079a14bc0d3433f8ed64aec36b80a115710b7e1ab833e850347cc487887f120a219442c82810aee25f461e4281a3e6240c87787310ed21c845428ab1069e426c37f85030f89094e0388509008e094c1408357067e4c2420b82df278a18440988b9885bf0b7c58b44178d3629da19fc21126fa16f40be857b1dd6166c24c919c85031424140827a857322445f742818a122af42758d131892350ca3181311ed5094e34380710a12003c02387310da247cc35c890f10fe094c1ab82b9067e1034585828116d910369be91770b790cfe6438bdd02625d3459642b9801e2a54531937d0b7a0f3419687c884a714248f9890f10fe241443288590da21ae4038800f04a61b846438bdd217e30ca129d1f3121e21fc4828859152a2a1453b92092c0e427448f91ed01da213a038c07104a61adc35385710af2125c53d970f14a10a8639a8c1080e301c412986a71992342a129c07106ae1adc28486a70af2094c15093c501420ae405085090db6142457d8af323e61d1c482878722f90ae61ab8b0714d60a963a385fb22f90a862bc86b70a122a0c8f9890511a2028430486590bd25002129c2b9149901c628482a500e2094c35392bd15c61034297953684a701c415284170d4d01c619f82a50d6e1424007807105421a9c9e294f70af2094c32b85930db748849eb45938a122bec4ad8731213a0f4c6f58ad91ece246c3e481df0b260c446e0465786aa2a2a150c00f054a142415085791926325454e42a198de1adc28486d119521142038c6b70a12195cb8786a7278a15e42ba8acb152e2a1c4a4894d0e6242741e98deb05423d9c48d87c903be01c232bc6b714961b4461c8a9f193a32e4782947f2cad0cfe152850918520cfc32b92bd14f5195e2848e26867f1adc37386f7067e29ec1aac54908190a9635b83552e1e0a943538a4d0f46125e3a28718854b0d5428486b70db653dc129849705861a1c35385790aea195c15247118bf63fc232bc6b72e1e195c2bc86c10a12011c9a8852f0ea2241448188d121de182452d86ffa13a0f4c74946578af2291a152ca97150e25244a68731213a0f4c6f587c9060a0a947b3891b01da473c25e81df0fcd0d5624b82c30db61a1c28480470cae0d5435386ff05710d5635b86e70dee0cfc2b68579127e24f454184f723e60f4c6f58905121e3d9c48d886510fe161c25e81df2412159419a8331030e1f9cb1093c1239e0d54152433f8eca1b4419f4657892e1b6c28480470cae1bdc35386ff94f6168c2ce91a68caf0b0c35b85090dce195c2bc893f127a2a0c8f983d31bd6243c7b3891b10fe12f40ef8cdd2411195e35b85091641125e35b85090cae5c3c37f87450e22125c53d8719930a3a7c8be44978d6e5c3c24b47118d6e0ae413d46ff8d6e5c3c37f8a831d2e15e40c546578d6e14240238b1d278a53dc38887190e5a028432b85710af229a493f882a8e3314249e286b70c7609ea388c5090d6e4f1438887650e3215e45224719a78a1b448c584508e23297cb4f8b7e8dff1adcb4f8a808def1adc53c827a8dcf29ccb4f8bda8db7003c36d86b70a125c3c53a8bcb0af21d94228873517bd1b6e00785091492195a353c6b70cdb142413d46578d6e09ea16fc66d16da195c16f469d853a0e8213dc72104f61bdc37a94608cd7150c35b87b70cd51a6e9e28a6289d713ac60f467da3e6241446890e927950406368810129ae19665fa857914fd195e35c86b716d9191609886108c774b2c2ba857714c518466e786f50e023d12305c69b1ba117fe3028d3c806b13dc01a45e78afa4ada2eec57d24f50ce635f8338857f17fc15f430faab60c3a2e6c3170fd9029e053869c8b431ea4373433981b23212058d477016105f607b9008801f003c3d583e90a120aa40be42d38dd25bec26584d10e2a570a0bec00f008e0b4c19c939702fa1e8c2db85a108a21cd45ab4339801e36ec16980470b9a16dc19c970f001e0b4c1e289af199d0ce650184eb19ae1b5c12d834f06724e7a2e6c00f05a60f140238a2f199d16de1e2976b199d16863b28b2689d71adc5fc44d9856624846fc42d3808e0b4c0be930909b25c3c26fd3c5161d136653d8b1d2612125e5b982df84ae062a169c00f008e05f41158b5f008e4c24a0d8c1f18ce44a412a8bb884570efc81e8cce82fb212c00740b9951a313c62c8535279d003e28480b9001e0b4c0be970f16d50636b878b4682fb1adc6a140b9801e011c6d1400f81720b4c023817d0bce003c50385a11685003e16980b902fa003c631891f16b505f60238d2f02fa003c8f9890d1196011c2e6417d801e011c6c740b9845602e410f813f2a2102e602380b9045605f400782d3031a280c8f9890511a2125c16f8b42892f280c8f989050e621d8424284970bda2e8a24bd1f3120a1d842428d62831b011c69780471a42)))) (q (q (ReplayFast.packedGroup 6 0x1dd43b8834524023dbc17f495b8cf241a24a4d4f720b924f6284873108a1248e9da871b00550ce697183392839170e392935e8b831c9c2e042f580a63a0491b82f50b8508665568d0681c7038c74240bba89e086405d467588f619d225cc7f91106148c25c8c7c8df32ea41998c98887710ec37c492196ae247e9398ca49213036492b48f7a5924742479c31d1cb923b63a08a2491c34b1485948c391c23f4a448c6bf0f9121eea28836690e3413c25c90569057142448d475b8cf21d6a230cb5f06662ee2206c57711710afe15782be87f71b0c1e4861b026e4a24230831d069210341fd821d231e203470c44618d861cac1e4830105f2027c191846107f60d5c157882b2649105e17f8f2306010f86341951507c2110401c813902a2087c20b91ac90571104221882a909f5824af28e5c876b513cb0483b490573e444154831888224da1f0c6832a2a0f1436182631b56187c1de80550e260f84935482d99c633b48f78d04905700e40a891052c120e32404c443195d1c663a2872b0c261c62091c1230e3d1fbe2208b348fdb15dc80b4439a5ca113c23684390ac51f2e35f91548f9317d4824427f84fe3c623e2c5370d76135c32b47998f3224ac1ce4321878e0c823dec4f70e5a016c81a47b7827e32bc22085191f2233ea33dc4f7228211047c8867a8f4708ec05d4787809a058c83c4769a2e21ebc3b484208dcf2bc43738c228ed3057c50747198886143c37bc44121f11b9e0988d5e8dc30f04a9346db868a11f4342901e8daf1c8c8dd46d5925a1e32353c3c506411a962c587390ec245749b887cc8bfb152c3e087730bfa1ca427b93cb272620d4a0691bd233d095e12b91b1161d095e12b825d163902f63a08729017a0e22001c0031d220b347a4469b8ee21dfc213467d8b0a326a336cd970ae23502058c4f7016103061ab83df2e6e0302330cce317d234144b08aaa8caf1d84b14464596962492304c35726f90fd61ab8ce107820fd41f98cc48c0f135c9d543e58e8a0f922d2c57d0b4917262a591708b7b365c81b8d028b4b13dc98645938b4a036a2c6cc1b17b230443b292aa8b131ae4a8e4503a05e30a226cc571124a350a24bc2b106f51186061815329a50a060c98280882f161409f8c8a881b45140a983892b96060a1f2c3f31b910f861ef8dc887ab21644328252879f06441dd43a9a6b61a921bdc57f2a46029a19fc0371fed0b7eadc83e08573162c60842819d4e3902129d13f0daa59ca0d3c267001d0636772862b1e19062e7af8d951066358a092c3e509b1040612d8a5481730acc1ea40a189d6062a038c04700e234bc035c18d00e2003c02380a12836142465982df0e6a11443a68763121a232c0358d8d15da14e48f48cf280d7011c00780710142506c284818d1966307c16f87350e9a24344658aef0502184409593cb0a5e01ac8f48a4e80d70634023800f00e20284a0d8cb30a12069c16f873508a21d9405c8aef05021d143a48c6106ae04048be8bb1294a01ac47b40b9808e01c400780a1031a506c659850905be1cd422886d1024a2bc43b08071008e506c0c681ad1b222c1c1048539177a1ef479a8fa122c9028602380712366011c03885090b560634368825305721cd42288765067e18447e7812b01421d142848071008e332438c80b881431b4405094f927950cfe6118cc917a90ae62848c0d0c2204ac09894a71a91094e28486d115aa2bc439a84510eca3324546418d808e094c0c68a0284a7011c0388253001e1dac2848cb305722bbc16f87350e9a24344659367041214e4af08cf885bf01c40238d7a857347cc48190ef05720b7c1aa937918c243ec62c42df97aa0f4c1bd42b995c22b541ce8a8c84a7011c12982b9008e280a15cc2df2611094e023807104a6319c2848071008e0ae424b8c231afa0d3c39a833e84a71cc4284874d04a601c402382b907520f3c1aa84ea879f011c0388c668753240c877890510ca29f454696271f4254b21bdcc0d2236305a1aac905121e2164432887f12f90ae602380710ed60a063a48f9f12dd04966af929d024902e605c8bd484a7003c0238071196506b63b0930a82030d5c20640a18da2357c3228c2280e3028408080712e1e1e8c336407180e22fe20d3c72110f221ec6ef88e88203011c5018101031b011c15c410180e202840808509031a5c3c3d1827a831b2f3c53d8bf10eca3cec5f7410180e202840808abd00e2003c648876b00e2069c284804719ae4d9c4f08d1b04121cd41d485390f7a3fe44828e9b299a161c2c685891026096c1e789391012061c0d64101808e13aa050c1a700e2011c080818d04a6280c140849713d60282129c101034e01c414084970a1231341a795cd067d06360d3849700e2069c0808253031a0a0219fc6491e890a0624b8bfc84a7011c15c804709d61424140874d120a240c42c8cd704a644fa140d4631a8504060d380710a12011c0808a0306aa0a049e2833f2ed602862a483570b021cb428484f7294e43fc8a0812b255e028446c8d34867f1424368974916090a06284837a8203142439881a705020cfc58381010a9219f2080c50909ee51c41ab85810e5a152487f9141255e040219fc50900e2069c007833f23e6243c43f890510ca2164370433f97ba30cc324909a8503011c14082b9960e4c22140c071034e14248f9890f10fe) (q (ReplayFast.packedGroup 6 0x12ec082904106161b1c07f8e4900be03e476e803d0106040c7ea80dd04821f9c3ee8795231a09b602d88ef0c36112413682c31da63d0428a82b48f2b020c724803d1cae4632120c1031faa03e476e8105208203fc0628ddb03be07740ec81db20ae41347d78f790b8e157c8c785530aba0e14975815907e64d14a73905f0efe5b84120910705da528c72b8b0c8efb065463c47798a123d9a1eac20107a91dde3a095c08edf09841318f46892f1b041e483012552027c24b46718ada1dac33896aa83db07b45098a348033019404480188dff3e6c616466183ba2332154c7b1055118d6b0d91d88ab31dcc3b883c9013a5ca482f45578e4a2152227c8b3253d0fee39587ca87c71c9ca2e40b5816a139496184452d7e53549ea43db81ce469215ac61b088908a626191228007000c79b4223810e4c120cbc02727f9034611180da804f009c9f582b707c6564c00740a787b62c7a013d3eb056a0d5c7ce83e307be0e545f580d1004e029c20e82290932036a053d3eb056a0f8c1a3810506ae3e7492e8beb2f1e03441ef83bf056e065c1da839525663c84013855f089e28640608389023e0fec053805b0b7a18d2068c39507be0342013c3df077e4fac15b8357032e0ed41ca80272bae3e7466783fb07530ea42b143db87b63084a5f8b74832f17ec3a393eb056a0d5c7ce92b3032e156424c856101b61c7c3b785568ab34fac15a83e307be0e542ac80d18ee203442ab83468ab30e543a383570bf645f42ac870f07c64bb48d784448ab34acc0cb874706ae17ec7ce871f0eee1dbc9a786d90aaf08a420443fba5660d5c2a985570ab20fec3a385fb0ef10fee1f183bf0ee60f7c3be93eb056e0d5c1da83950812009c9bd43db96c230845dd43afa71223c21bcc1ff1d310b163d69494840b1cfcaa040b9858a05146818be9040a30ec05c824f23da2184487894f0e9902e60a280b91a0a0ebc0364205817234141029477155502e60a28d0301720de464181451a0647cc482885907b62fa412791ed18760814ad18aaa87b705141d7c0471a050de61028aab06f20f341e983ae86f308141bc85ab028a340c8f9890f10fe275c4e9891b1ece35d4200830b097a077c9484379828a340c8f9890f10fe0de459d814507fa1e143d982051556235c1028aab19b640341e683af9c2230ea1bcc1450172340a102cbe9033a051468189d9199a01c41028379075e1adc35d8cf5172a098413187ee875f0de4162819d244a051468183af0da221d46824379858a0514681819d00e2093c9128721075e0de41cec76d271a11421bcc1451a060674038824f058a08143968ccd13b21adc35d86b319ea2e5467e826104c617d440483790e8a1bda1bccccd0d6633f435d8b950d5e05146818d0529fa30ec1f183c124910b160a285091a0508160a28d030a1205146818cd90aee0812105d0a9227d08169b293ce828b1d040a28cf5075e0e649a58ced19c608143af865f17d2333435b857119dd08160a28cf5075e14bc2a58cd909e64ccc66640c18e821ebc1cb80c122e105161cc8741269633b410283cd19c6051464187af055245c42e48be91556030466c81312d0e30ea0a2d34b19da1bfc6828ce30b161ce410283cd0e820e641e98c3b06ae37241c68145041614bc2a58cd909e615bc455420b8eba55043ca42058dfe34149a58ced19c61e3449388ad040a320c8b885c90a5e5a0c66c42058dfe34149a58ced19c61e3449588cb125a21fc2c58741073208143ae8b3b0a5e336cb238b95114e2aaa102c3fd0dfe34149a58ced19c61e3449588cb125222ec49388ad0b161ce416289d70ee61dd41ce8cd90a620f6c41693df0ade59c4b3a93e12c8e08041058205025612b48db8aab10820c0c1bc81ce873b1dcc1fe86ff1a0a4d2c6768ce30f1a24b443f82c50e820e644ec854b0ebe550459d840319b608245ca83fb15550b169a58ced0e820e6437f8d0513b20e7464182c518760d5c1c6814519c647bc66c87c10a961dcc33d439da69633b437f87af055217243308cd8858b4d2c67686ff1a0a292442b88772c0e4824511820115562fa41a7836119c60e7449388650afe4b5c12982c507922e52524d34b19da1bfc68290ef073a338a3adc73f0eb5291e70b8b068dff1bfc5f44a13921238d237fc6ff18762914641934b1425291639e8397083d284e67686ff18760d5c1f9873d0f4e1f041cc8cd928ee44641c68aab02be056479846ff97d21e9c0368399223214bc671968919b24d2c6768b3b2d0e04c455586ff2bde235e4538b948dff15bc99c885e86430e5c19044858f4e3b1205ccbe911ae333467a806d1a0a284c5ca86c10a121cc43a6890321de24145228485187602e4304448599ea0ebc036848519b21b0468286ff0dae320c1ba8cec948b1adc80048d780da34143988cf517d2235c8694a3b8aee45d2515c24f001d2896127947894271424a7f4a0f8e8e1cac8e4835726490b5e9f882d6940f11d44f0446188c232ca345c6b30d1527fe07d933c93e721fc430886d12f927b61318ffc93d7098c130803893c34b8403a4297958a2b9a146c9e1052e39e41468e4c852f0a5c145906693c3427c72d828f208901ee073807a933339c44cc8297051e410a4ccce59051a392a31ad0251cce414c85890c3050e2d92119c2330c6a0a14b97496f85fe0c0418c897692c3) (ReplayFast.packedGroup 6 0x41601e904f00f6414c037905508f2044a05ac07b20a600f4827806f20aa4604724847900de01ec82991811c92014444a8edd007a413c02c9055118a1f3c3ea87f9104622fc05a85010286045c08c8f791f5e147ca6d40b580de415402585ab2dae15147bc851b02aa415c2af80b480f700f4827810500f6595205acfaf105e3f5203dc06f20aa11c425680450862414409088a500f6012c2d580eb016a117426e412180de41542388051238e476cb4882031c9223140a28edc820b140482781211c9201bc82a8471016a041476e4121a09e01bc82a84710406338a01ec06f20aa10bc01e8e4902ae3de428e846920a621d4671403d807a11a4829403d816a3b7401e842f00de415402585ab0242127c8288091098e455c7218045095e12c482b905b0b3e1b64237412180de415423f88c50fb222a43ea88230fa21f7406f804b0b56137425784b10956415c82d90510abe02441978faf208220bc1368fd4819f011488740b5808a0144134406f80a214545974051816a3b740e18fd503763ebc0ec81c900a20674025806f08d2033c089d1811c91033e82785ab1bb6039c10788211046476c0898fff2dde033c23c904120aa39fc22b4113a9da376c31c82e705ea410481d8871122101be05a8edd03863f540dd8faf03b2067402585ab20a603bc1078825115201bc82784ad02264bdc2714113a0a601bc82784ad016a3b740e18fd5009616ac0ce80ef02de4154238812080df0114037807ba67a3922037c0b51dba070c7ea81bb1f5e076402585ab033a414c077820f1042476c0e48583008a01bc089807b2dde3ffc90990e106964c5471b4113885e414c23f81b2816b012c0ce85ab02ce392405a8fd50226414c07192f708fe10bc0d9d0550a2a5952071c0df118a038c3ea905710463942089c1131f5e06f405a8fd502ce392406f804b033a16ac0228ddb0366415428a85c708ae415c0ef8469088a083c82786050c32187441084e920b214246f988df098a39ec33a41b3811a037c0ce85ab008a11a48278479118a1f443ea87dd1046083c78f81dd20ae4134261840f19ee060e81d88292081044e05a8fd502ce3924049804b0b0616ac0228187105e0744410877523b61ff44628183022637c42f04113809614542e3965520ae05642178f79209e044c2024183a96a4b7c97b40b582ce067402581b31f5e02d40f081830b9e176482b90551d421fec40396e6830749148298e4901be1f6c3e79415118a414489292f6824304840ed836d0a3e052440e4167808a05bc0ab8167030520b61108fd48fc7231406f931088bb127c76e414991061fe422e801502910516022826881c703bc46287d10faa1f744119415105e038a008c04500220c2482d8cff2099012e022805910ee413c45590550096415c28d882c809722ac3f1905519a621dc827804b20a611c40a2404ba232130c325929703fa012a455c16f0fc6153c43b84e525ee0512416cce308f220b243bc7e300b210bc2234183a67a060a28ec51d25ba415a43ac04508fe2c2472447e38fc6413c42ad2df224a22823f1c51520aa139482985ad88e202e2082c8c50faa1f6441188a90b5a146c28f90571ef205547ea85b5105e041492845ad918a1f5445f87cf0ff220042a290510b6a16b47ea905702aa157c3f18f7890a712bc420c5ad1c8520b68878e48900311e434247e3a9b63eba3ebc4790a3e1a16b9988c48a5711a48274305863e132c94342e9890202e215ac15f1ef109b625884af20b63e8c82b424183ba076c826837d1ef1080e28f812182ae3de2082c49f01c73ebc2af9050808b011405c40b582aa3de2022c0b520a6031c022905508e24b148274045af4202d482980dd25ee413c07e80f301f60194256847320823b747ea90590106038c3ee804520b60c2c3f381db0207058c7bc40e3809e040c24f90510862038c22385151e81040e70e816f1e81011602780f31dba03ec7ea80fd20820114828843102de058c7a08f7926aa038e224852b0c363ffa022c0b520a612b4032842b01e63b7405a9053093e020c07d8fd501fa410406e80e31ffe01143ed87e311024964454848f209a1a1c46990570b62447a071c61b0d0a152c96840b581ba376c08280f9020603fc8208edd1faa3924041803d00be080c82d80e3019e01d45958fff0482120c477960d0242413c136861b05d21f74342903b016a0c1482884b30fcd0486101905b020a410407f8e4901f23b740718b2b0c7e23ba071c20320b603fc72481031faa03e476e81052082134c06e87cf0fa2476c3ee80b90482120c82a81211e821f5c2348e4900be020c827887108f6145492c80e320b2413481d82b51ffe4a4c0ce81a1229250bc7d747d79c92120c82a85c709c91f2e4a5903a8907120c23c90590c7e413a120c1df0482415c82a879588f212ee96f904e866f157c7d7432f91f2011416182c71ffe200481d41218faa208c3e887dd0f9e017c6ec8ddd034a14ac7698e1d2e0a083c10688291ffe0b0c2b8832f207620041c8812120a109060ef81dd20ae24bc8264203820a410418580ff1c92017c07c8edd007a020c0818fd501ba376c234904f0976090482a84790baa1f3c3e887d724b223343ee8853209a077c0ec81db20ae3ebc7bc87951ffe4a4c16682031cae0cda3cac11f017e0df41c2900f0aba449a120c469209e))) (q (ReplayFast.packedGroup 6 0x1143f388cd0fba207404b8edd0092443a04bc1dd007a3d040d280cf1da6041410682c320820ff446e4073802641340ee801520a2022401e8f41062e025c76e804301c2033c03981130207017c08140738022415482b80730f2a3922039c0971dba033c01e8f4101c2004c826831703ba415c00a905101124b7c82780650fce1f7495180731da5040e40585d4812f004c82683170022415482b804525be413c03280971be2414a04bc1dd002a4144044804501de16d48d2819d26c1004e08181130206004482a801308f214aa009c0e7007a3d0401f905703fe011408184c31d3240ec2ea87d10fba004c76e81a5012e20a41619041063a4cba009c7d10fe61f3c8f091db01ce00f47a0803f00be07fc02284c31d3240ec1e6801520a2022ca76889519fe08a467b82c3033a416ca51830320822c0c11182a727f6004c0ec92be8207004482a803d1e82414c2da81031c9200fc7214103819e040a087d05508e212ea008d05725be004408780cf02064bda087d0570213011403b41039ce63b72008d057008a01dc01e8f410312392401f80e700ea1f3c3fc814720ae033c76e80550116338c96f904f002a4144259842b007a3d040c48e49007e039c03a87cf1106117c39d91db00ca14bc04480451bb637646ee81fd0022076412081dd1f5e413408f8cff070a416c21a8629007208c43da810f0222494c27a40118116005482884b300ca022402288cd0606004406d904109a2416c11180e5a86240ea067c03d1e82069400540a3807a3d0408582b4802b040c01e8f41002a3b74892904f0286414c00580e5034a068c7ea8faf02ea392497b89e10f9e057c7bc84b90305005602a80450146512c2188103088e203c762801520a612fc2eb84e6802b0114a258055014610c4223880f1d8a140401e8f41019e392401f819d02064494827809108ea03ac03a87cf0fa2220c3f981350212005401c88ff2a2a18843aa87190e9e0f843d940cf80aa033a081c03d02063b7409080490365048609090570916059a090c55b0992067c0818edd012200f40228ddb2896015421885512ade4d841e4851902e63dcc226810703e6174476086dd0b51045e0ad8e488207048482b833702ae3f5401e8f41034a04340ec8103022d055e82a809103123924892904f08f223140ab819f8312122c0b381828243122c0b3803d0241059e82a9051007a3d04724803f0286214c82940e3ae6601d2039c2c31ffe0b34820809325ea0c6402283468017059c02d81c31c92002c82080731c6e209c16181c880e7002c82081c31c92059c02d803d1e8201cc0868faf02163de430d80e3123a0b0c16387ca81c7392402d808d20a6376c97b847f085e2ccc82a846d0a1e24ca005c1c3033e0b0c00592f7085e497489a400b8386067c1618e4902ce016c01e8f4100e604347d7808d02163de4005810920a6039402180450fc6231424f91db20a23be42af823d20ae40ec25780e31faa0c1498e905b209a07ac11141c3808a46fc0b3c18902ce070c0cfce49007a3d04039810b1ef204347d790530126247497b847f085e4154236913502be1d1c92e890918be02661e494e680e7414c01e8f41008601cc82a80990862067c0c48e49118a24743e887f3026a140497981c283930b1c90c903a83870b0c049804502ce508497a41b38862382a0cfc471224a413a04cc073007a3d04021905320aa414424f80991c920626022933c813311fc3f14073a0a6039401e8f4100860264724818920a2127ca0a87e30fbe4bdc24087f5085e416409a850100e611b42a786790889062604c8e4920a6039401e8093224a413c97b8a070f9e1fe4402819f1faa062482b84050569062601e80e5012644948278a07012206220cfd053007a3d0407190570abe23047d740998a5e414c072803d1e82377402781751faa058c7bc819f209e06cc82884310132010c70791988133414c07285b120ae157c7d780990377135c05c4099807a3d04021926d013106ce25681db00c203940218083093e10ac04c8db90ba61f7c3ed85b30fea1ff43dd88810266221c1a8848f0a4214942f88708833f05d47ea81631ef2076c829803d1e824b7c82b91250b62414424f85d2828f051c7bc41898abe055e0ab8fae8307157c82b41679c923ffc8208e572b59038e01e8f41034a16c40714157807a3d040d1810d0f9e1f4440287dd031200f47a081a3008a07940f19057209a13247c28e95030505560ce81a5028b225476e4143897e01142744117807a3d040cf9055022e3924090c431009e382a08bc03d1e823c7c82b92df209e11e4498410581da49c2081c81f016b201c0c4409b9ef2042c202407b8a36148c081905480e7011499e842f0b56414c01e8f411c9200fc0759135095201cc82c8481261d01ce829842f224a41440379135099a415c044953120b612a48c286211c9203ac01e8f41007e017c2d58b330b9a447c82688a51146476c3ee80731cae026c03d8edc813700f47a0809b1c3a0b0c98e8fd480f710bc02a844680df127c223805180aa3b72025c03d1e8207f40f981f91ef23f547d7819f06d900f6037905500a2012c2d58045007a413c032807b20a6225476e8083016a4144259810502ce392446280df10021f3c3ea851b0a3e208c82b8f790986173c0fe8fd5105e3ebc04693db01b645a418186612099) (q (ReplayFast.packedGroup 6 0x4e2ce8a1080231dfc3b890cb0d35002e83790e50c56435a002d0710c4e4362000c03d1e820624724803f000210bc234913520a612a42669057000a210482a4005800210bc89a9531230a00147ea80a302be0004266905703123924234905301d6416c254801520a202247bc81e90016410418591b68017416c00084cd20ae062472480eb0c42017c0028fd5002a4144044800b0b9a4132005c0d9262d00060028fd50002056c0028fd50002413c724800b08f2057c82a400b807a3d0401f801300220674005801520a2413c2158065000a3f540448ddb0d0a5a440578edd111a1fcc0da87d91f5e01e4afa810d01d21ee4099904104a2106c7ff80531cfd004e00980051faa00040ad92f6802700147ea90530002004c075811680270054828800b209e5a4444687d9000a3f54000803d1e8257d408b40118016000482780051faa0054828803d1e820044829815b1c924bdc01f80eb01c5004600580051faa000400a9051209e056c724815f20aa20040a2400b800a3f5400081ef209e005401e80450016004482a851b20ae0124117801320a6130c32593cb223227c47d6815107ca333caeb91968027413c0089055000200147ea800b02b6392423c803d1e8200fc07580750f9e2204009904f002a414424f848c8093413c00890550a36415c00580051faa000400a9051096616ac2e7905308e2045c0028fd5002a414401e8f41007e03ac03a87d91152137424f801381ea3b72008c0051faa057c000400b800a3f54000815f002239240ce80051faa413c82a84790a36415c0098221043e002caeb80488017002c0284013800a3f5410f80051faa00040f78011209e415428d90570026392423c803d1e8200fc0ce801520a210ac032808902a20124aeb800b1dba022c0da8faf021a012c82980eb086601d43c780388097192c1fb8db4801700147ea800103de0054828904f085612cc022800b118a130c32587cf1f0a1e6c44094a30925012682790550a36415c0ce804500923b7488a800a809300147ea904f20aa146c82b8015036a3bd42b44013800a20b2008c0051faa056c000d04f000a3f547bc80110002147c0ba90548003000400a9051209e004c3fd88930919004e7bc803d02963d02008cf79209e0054828803d1e82392401f801300920044b484049802600f47a08e49007e00047bc810b002a4144827842b096601940028fd501124bdc23c90550ca2416c024905703d210143df87fb100608c4449888d091e119434394a30d9a053c07480df20823b741709554809300149528fd4802739240008f79209e00147ea85230a3e415c82a8013254a4bda009c03d1e8200fc00a9051209e12cc084905301d648fc03a40119112223489887d90156584a000cf790002414c82780051faa01140088edd222e415c0f480051faa004c724817520aa147c01e8f41002a41442598065008a584c3fe933f208213a479484c520b5004e00a905100261f5c82a4013800a4c9c7ea40119ef20004829801520a2413c25980051faa00f47a08ddb112a06d47d781e1002241048c08e49007e03a4009932720a9004e23c851f00ea05243e74011912a015473f841a800300f47a0810b002a4144827842b00ca00147ea8089008a127c76e805501ea512c3f8819d1f5e078400880eb01e23924820817505c20bbc82a903b1ffe147c00082350f7d00460f0803d1e82042c00880b50ff500460f084d3007a3d0482780051faa584c28f905502ea392497b803f23bd001601e8f41008a00440ef800520a6033c07785b11dba4d840ce820f10421ff4024904f0026026a024c011000a414c0248587002a414421788a100dd012600280cf1dba012402f8c968093004400290530b6203bc00a9051096a077c04487c300963de4039801322b6416c185807b2081004e0029053209e012497b84710025012600a90510856476c8e3800520a603bc01e8f411da20124afa8e4880e7001400890530b6203bc00a9051114a447a025c303000a004482985b101de077c0228073208201ec82d804b0ffa2084913404b807a3d04085804b002101ee00280cf1dba015418880e480e700f47a0810b0022001482985b101de005482884b503be0224103905b09c222943fe804b880a456c827404980f60042009c16320a9001600881df007a3d0400980051ef2012c44387fd226220843ea8073060602b410683fd230239240248e8c8097148c2954005a302012c7d78201000a01ce00a90512302392402f8013002212d40ef808907b616ac2724005823e07d4046803d008a0c0c06d84c520b60c2c18b83112082413481d9319285e0f1c00294e680973924073803d1e82017c009801520a2004425a81df01123aa446087ff100a4a0c40e8303041a0ff4024c33126324102009c03d02aa3d02008c01520a2415c00884b3097500460089057002601240879052809301cc82d801120aa004c2418112802701cc82d8013209a0774008905520ae00548288089007a3d0402280491c9200fc07385d502061f443ea830906261f7441190411c12025c0258edd0b6a0b84a769052809301cc82d8013209a004482b8201007a0114070811100920c4c0828e088223415c03284ba81c3415c0088201007a03bc07080ed20a63b74820808b00fe04160fe817e809301cc82d8013209a077400a90510112) (ReplayFast.packedGroup 6 0x50e36093ae827705c40bb41358e563d1a099c70d03010486396824c823b0dac81041178bf61a52089c05b0895043e0878a5700062dac9a58b6916ae03e44828859163a3f3c5a894a702560d9c088c24f00e1043e9a58b69017258945a8800316d603e448288ad16ae452c5a1410d964e01cc5b34109872a431a071c39b01c50416390839c820747b4127804681f314248f940f5872e1a9a078c34d0e3d03be3d3873d07e9039e1f4936881cb0f0c5538b93032a0ecc70683b881c71ebca2c40e18e56546a06ec55d06a502be0398a4680ff3cfc5b5401b9ed2429c83a8e871e3643447fd81a5267500567aa87571ec5004e6d983d31975000e00193830025000e00d801320e61b8c2ce87a905460cec3a1947520220054001871d0486036c1b4837d01fe05ea001c0030026404400d90730dc616743d48f7f05460cec3a19475259e23dc0fb877b2029000e00d80130e8651d419d80150b3a179483986e30f520a8c425857b0ace07dc06d905f007a004c339859d1142179480890730dc651d43d482a30af6159c0fb8f7f00361d0c19d80152a22036c82f826f202a1dfc07f80f901ba212c03f819d079a14bc2d580af0cbe18f407081650006093c0718751121e21fc01494631d362c9c5be8cdb186d038ea3a80130676006c3d4859d054615ec2b38743002a54440c385e5079a30b447a8c708007011c5e2800305f62da411b8f0b06d9038630d80471cae2da200dc0130b3a19cca3a857b023a038445085631c8a05c40ac813d003503862ce87a900263dfc339816b2d9e592200dc27f0fed004e2f2801b2c925b4c3a2801b2c9251d4073801301b603e4072859d0f5203c40778e9f257601fc2bd80e3294e45e414d8a1909361a5c070922f05ee1dec38f84ff13d61112070c59d0f5245e442583cb01c246d2078c01b2c92039c38983dd01c903be71592bb0b3a51d4071801b2a2259242bd94a701ce212c3d487970656039406d901520be1a0c4b9803c81d7063478e40e9a7222b72073c59d0af612fc262839e81c715ec2ce80e300363df408e85491c89039600986e91f01038e00d9649109616743d4857b01c61c54385873d26ea158cb5884bf037a3fd407280e70b4213a2073c01b2c9215ec2ce87150ac612fc3d487972dd20b4a072c84b0f5215ec35f8f730079038e00d857b0b3a004c7c080e30ac65ac40de879d09361a5c709965481c71c743878d52803738ac95d859d0f5245e42d194750af608847ba801a81c31cac01e40dfac364a3a067c3c123f502d609885568167016c30f40afad9e2ce2056d493205102ae5478a7f29fa2bda053c57901471aec47540a1a2d24f7204dc577279d025e65f8d9b04122c0203dc7390b1613cc29887610e4a45742318657122e4cac3e681dd01de22f425883171db614a203cc5090e9901d639591f880e717d4015826104c65d0c032c49b007100a66088029180a14d41d58905115a598c5fc402997f2019460d8571005201c4127850900e6028460f40738172019460d8bf90a12150c01480730ea22434465821b15022c74277820917c21b0c396857d22760ae461740738a1200a40388a8117f2019460d857127b22dcc978809515422fa427284d71b96558a014c50917f2019460d857100524f642c6802900ca2fe460d857127b21b44a3b8c2e805301d40398c1f008e01943968749135e09843618263101201e41ab802902761ecc2fb8eaa80f32fe40328c1b0ae201e432a858c80f326bc0398c1f008e098413183c90e9201d42c280650e5a3dcc3d987450f6d01d603a8411185d01d60328c1b17f247cc48688cb182214e42c58383017101ce6088065183614e41d5890517f21f945f4406f8a124f5a032d5b517f226bc032804700b614240378c2f0ec201cc1e6834100ea24e42c38fa50d8e140cb02968b047a00e403c8be107a62f64730860b27b2025a03cc37526c501d6039806f185e4e8448190ef120a23943b0850900ca011c5fc8721184a01d436386e50bbe161c03c826127b201ec6e880979e862a0203dc72117f20194023806f185e4e8448288e5120643bc0398c2500ea1b1c372807900661e4c37680d50d7e482c0cd87b1154501e603780650d7e160427b85f50752126c61785df0b0e1d84023805b049e2fe44d7803906f644dc540920b0af221bc1ba93d880eb01d473b88a11ab230a203ac76100b6093c4d7848b0abe1a2c614849b2d160a7411e803906f644dc5408bd901660f4c5b9837517c101ce0378c2f274224144328065008e016c4d7882b0ef21b1c2c388a11272061c039850309365a2c14e823d007244dc1d28bd880e70d04032406f8a1213dc4c296b11c561d146648751030e0f348be8bd9120a0d34b364065983e13dc284806517c21d44482886500de30bc4c296b11c561d146648187079a45f41d18bd880df14245fc92050bd21c142f58c250e8e45f41ab8bd912f63e84b1040658a12307c2758bf90e5a212c6178f4d0af22a040078267049e56ec4a4405f88b64372028d6671cdd012612796bc808b1b049b5403f87a620aa01ec267007a11845dc8b5f183e095436d403d807e00f412b80450091012e29d8baa80932dcc0249435120901263a687351755011601e803f008a012416082a10e99012601e803f2789011626f8b1c807f142401ec6df04ce029c36d4015842e))))) (q (q (q (ReplayFast.packedGroup 6 0x4e624e896680df01bc2848139033e108c0d88047049e3c943688105182906c60d88d830d6235ea0d8c06f0a121b446c28e271af9067e00190eb036204ac03785090bf22a8430886b1033e011c127836710c2243c3a687350367338c2a18d72836314bc9e541a589f613e44f58046833f02e42a1819e83470d9c0a3406f834601bc84a9625253104e629d80b881534f14014406f80de02e429d8ad90af23462037c0a902721cc403741398346000c29785090e9208649e5812b11b23f6403740a98346000c2b6852f0a124d94a3893cb00b2069409c81b1008e11043f7861b155e27ac11d853b175e02a456f8d1f012a1104a3883410cf6271437280eb1b0106c605c853b1af906962979365279604ac27b80f9120a240c42c88e521de19c40d88341034906c60d880b90a7635e20d8c047049e0d9c32c41a5a83201c4127901b01f1068e0d185430a72338a0d1cc270ada14bc2849471279604ac2fc8c1b11b2067c023867b049e1cbc43d419f9ade02e20c6d13f18c506262c2916d0402075404994aa83070c7c47941819c02399a0bfd1ed18c505de29b865682e317d478487c90d3e18d20b4c3c91ee5059eab5849c82af1bec03c41558262053e12d836702d2113c42f41418e4e07ec894876d065a093c436907d05f1049612d80e4821f1adc2b88412821b234412d8e208163395c072404981c600d45ab80b1161e2c740248a57021e2d6c2b9872708ce2dac05c87c51685039601a80e301822c9c034812b163a043c5ad85c902ad038e0588b1d0092295c0878b5b0ae601a40958b690a12290c30840b196ae00d41e289830162333c5b540b1821e2d6c02480b1040200d41e28b1d00d204ac0718b690f5e0e6c21083cd27be17245a840e38e7201c429c943c816300d458e804914ae043c5ad857300d204ac058913f06ce0d8c593824f0e02030401385b716d22d9c5b5893d008e4bf2058c0690256043c5ad885f116602c40aa8b50816302c44308035078a2c740248a57021e2d6c2b9872700e22da43d780e3272e1db43b087650ec62dac593812516cd038e01a87af078a1b0cb8440b180d204ac0248a57021e2d6c2b9885f103206ac0c381b1119600d41e28b430162038c25084c10b75038e1278861163a012452b810f16b615cc39389830eda44a43b1810c816301a402b824f021e2d6c0248a570ae62c749cb826b225208fc59340358162038c01a80b1148602bc9cb403580922c74598810f16b6295c10480690256260c593849116d61d140728157028204e401a8f912669039605880e3ad362d9a058c10f16b62c740248a570ae601a409580b121422c9a058cb31021e2d6c0248a5700d204ac58e857329c63dec0c3820903621c9c0588b670ec63b3c16883cd29d62c3a058cb1d0092295c034812b021e2d6c59882090ae6538c0d880931ef6061c0588b0f07820acc9da821107720d34127885a8163012452b80951685012602480e328ee2c9a024cb6b00924e5c3b0810f27ea2d0c034812b163a1c9c8b189170e0e22cc0a780b080932dac3b0810f01c62c9c9fa8069163a1c9c0248a4327fa17d4474890501f22da4a0684330a2101260718b271c2e2d9cb4d86c316d61d8408783c327ea01a40958b1d0e4e458c49e88fb122a23ac1a68b6911c643bc8ac93f306ce01245b140e3821e4fd4034812b163a1d941a780e3166244fc8b18857272e290cb4d886316ce03945b5869d212d03960728b69021e4fd4034812b163a0d3c3b28b5b22c6290c9cb848502ad038e58e834f021e4fd45a1819d00d204ac5ad83c7027e2d449208b6901c60e6c1e68b570a624f7c7418b6b116222d48a6888f113a218432f836501723ae464f848916c619e45af939704ba209c253415796a25a1c5ab40e5963a01a4095810f16b64904058c13f16a100263b88417001101a6087815700d202c4072406982ae03940878b5b1306295c2b9816716d24f2c87f852f16ae02e439a806916d6162c75c8bf680d30d5c396874507e6582c034807082cf53bc072415781ca055ca778b6882af2c9c0ab810f27ea2c7428487652ac61d449cb8905144a011a0abc10f232103960878c27163a03945b48b5102ae2cc45ad883314ae2d242848751121e21fc8858b690a121d444828859163a2c9c1f191ed049e011c9cb4157963a03945b4810f16b62d444198a57169214243a8890510b2568c5938a2b23d905567418b5681cb2d4458e810f16b62d5c0728b3102aa295c0988e83116a21840609657164d05565a88b570172043c5ad815502ce2daa0aac0e51662260c19040e596a22d5c279810f16b602e429e8c27163a055452b80e50402544459387650f322dac3d38b430da64e5c4538a4281cb043c5ad8b1d16a2309c05c8b5702aa295c29e872902e22dac3d3815702ee0f3487980e50b0e2c9ca90950f23d905de0878b5b1d723db20abcb510172043c5ad8b1d184e2d5c0aa8a5702e22dac29e81572c5621e20b8c10f16b62d5c0b3c6071685055e58e810f16b6100c1e684070e52309c5a887270f4e43cc0728587164e54843b288cb122e1abc1678f5107922c3a0aac2090262055474188b510fe206c4308407080641b470f836682ab14f42b988c723d102beba080ae82a351c42fe414f8aea142a099c7130265052e0139320829317cc4ad4147805230b20a2d471184d) (q (ReplayFast.packedGroup 6 0x1e9c39483c103e507de0d78167147a1ca407989631282000c3d383c112aa06fc613884703e74e54a93855322f106feb84820d108d06be10d8167147a06bc0df81f714524f5409581f283ef000c60d94f303f106fe0d78085010607dc0018c1b037e355a0fbc167010a020c50081f710d6206447889b083ef059c11941af82ce06bc51e8085010e4dcc40888631c2a0e941e681f7134e26c4111d3731036233c8798587135214c4b2341f782ce28f484389b0835f28f4079819f010a020c0fb89430ae6268470a886b103223c40d794f31385059e0cf8167139506fe1d78e1482cf06fc0b38761010a021c10d857326e6204440d88632782279411189bf015e28b2111c72326a5086e079895c838b15ec87041bf947a4d2c50f4167946e059c0cf81bf038a0214043899f278226820e2c1bf02ce38544df41bf82ce0224043886911c64f243498a33135a26fc5168a3d010a021c36196bd049e3f8a0b3c167146e0f040df89e5147a07040798089010e257450f85790af63d3c33b8a2c83831eb450f41bf81e608343b0820312ba02240439373102e206c47181be82cf067c4e540f3947a067c9a580f302ce4ff4394874107320d5c1e18081010a0224041857f2cf606541f883ef1f763af41dd84991b8a0adc35182951e5506d60428087036a26720dfc6910de61db20dac9b12a022622079c0f3010a021c0da8a41139626fc9038739141906d60798a1f1482162c50640f382ce1cf43d381c52ad606d40df90f326263dc40e083f901e5070635087ea81e7020406d8085010e22647da8dc501e603dc1b8836f120106fe0da81c502ce021404381bf07323ed20dfc7a70e7a1ca43f586a11cba156cb6d41b5838a1e9c39e81670e5206d43f586a1262639742ae96da836b07140da956b0f4e1ca40df81c10f0638fc34b855f262507163d381670e52088c0e281bf03821e0c423821b184d071611f81670f4e1cf439480850112021c7db87eb2db60c8c0e29107108e13dc61341c5811202140438fb702ce08fc8a9823d1f56092c1248e251f621e9c39e87eb04461ca43cd869920963f1c0e28b8f1f4e3ee41428fbb04823f142d78978848328cc3d3873d0e520214044843b0eae3f043138fc8847f059c11187a70e7a1ca40428089010e397411f8fb71f7e38943f590050d32397c7d8823d038a2e3c7d58fa71f720a141ff8968847f43cc0b382230f4e1ca40df81c10aba1e0c4239543184d088e3d3873d0e52022404180871dda3b0c3f5822321e639742ae86991cbe3152111c7a70e7a020c04480871dda1fac761872922a65b6c124855d1e22401c77f843b06e23c1c1a28eb30a463bdc48f8974836b020c04383991dd1059e0da83c90102021404180870afe059c0ca83b30efa3b0c0e88ebb055e0aac00f8f93027a1254897421b89ee550a0f9c1f91361059e1e4872902ce309c0f987a7108e3d420f9c57f036a0f240428083010e272c1118ebb2c5a3afc52083d3137d059e2bf81b50792059c111857f03a224e40f985a482cf13dc3948083010e1cf43d38f7327462264797855f02ce1e8496483691dd106d61e48729036a086c3d3857f1ea23dcc42385e7184d08d6042808713b626e475789a6846738544d8421b943e29044e58085010e086c0da857f013e02043be801f03c213f495841b5836a1e9c111c223143d08be08b802a8447021404381951396290410dc9bf27820f4c506886d0da906d60da81c107921ca45f2878305d6203c2728089010e3f7c84488470b66287a10cc25512e1067e0cf8a3d042f15348b841ff8d820acc16f41f9a76e38520cfc0850106067c51e87290f5e45c40fc8c1b0a9628144e88c271aae211c052895513ba23c48b0914a83f307e43d78729042e07fc7f780a50432258c4a389510c0e251210cc57f0afa253210bc3bf22e214bc3d78573108e5c2410b8727043228044ed839b13de273c35287c50d661adc4c989f7015e27d210cc57322e214bc0428083026223c440a88af0a19085e4d889a7134a26a430389a283f31ebc39481f9143e26fc4d68e15069e219c8ac821713f615f413c899b2a7e260210bc56f010a020c4d688471c2a0294435895d103223c2107ca330106021c10782171db23b7c50c86231dcd083e519820f0106021c7788a1901d5085e04186250c4e3c3c3508e7c841f022404192d31dc108362b98571128d07e60fc8085010e287c4ae89bf146e15cc4d68f5904071acc4f241f98f5e1ca41e38f5103fe287a0cfca1f147a26b40fc820312ba15cc0cf42078c7a57920cfc95d0e7a02140418eb1148a067c70a834f10ce21ac8ac881911e254fc4b8419f8e7a3ac40428083137204c44789161033d080e39487ab078e3d444238467184d07e60fc81ff908e15c44f241f98e521eac052895d08ce15cc042808303fe06bc0fc881483ff04c44fd41f9915e45648b8852f01020d8c383850701ea264a0cfc73d0736107c4da89b9033e26ea0fbc9cd0006271a0fac749007907be24b82ad013a169c2c940a98a1202a20f5c62b046506360c68c1a811f023c04880cb019a1f1a0f4d7410d8627ac13b803883c7487418041e180723e3cb8941dfa7460fcc3cf41ddaac61c040ee417f82fe306a0eec361005107660278eac8393031490f41c384aa096c5dc41bd84b6198c2c841b18a6602e20cfc53325a9) (ReplayFast.packedGroup 6 0x48620d9ca6d01362e9a024c079120a216401482190092052c16181b3008e093c1b3812b04820f0c0ca85cb0afe0a22120c079120a2164023824f06c21c0448385090e423b1c0518abd0136344a11fc1a51011052e10c85f30e8e0d5c8be823300521d1c10c814b009201e4487887f120a22b442c8509008e093c11f83670256090443993a70136442c5304241a21618ea11fcb83170a2e1c8a58b80846b5434082414b872a052a119c7470be607e410c976b0e560d5c79581a584c20afa025cde301363c5a024c21906ae17cc395874700de01240258b8b07820acc99b802a80970124037974104321cac2f9874706ae1c7c0d2804b0171012610c806f004e1d1c0148079121620dc28482c326ca011c02480b90a76248414c82710c36486a111c3610e0e141210cc02900f2241442c82190437011c12791ed189108660148079120a2164023824f23da06cc4568c5318ba452c05c420f920a2164106d1ed1c5106ce01485f30e8e01e44828859008e093c1b0834d22f901e603c85090ea2083439a94630365083628491f32b6201e2101c0a31a8507e61318046820b041437a870123ad07de395910c83e7150c6ab405d80ba1efa03dc05d00f5078e02e96fc83bf01748d441c180ba1f820dfc05d236d06d630d9024833f2f346314157901220c428c41398eb61dc4b5e40fb8e0e433207ccd5b05da0b2480940f3886e10fc32e40f188320d1203ed33d018e4b1485b933d01fe430403e85ad218d01f699e807d01f63fb407e8e731e06058c0b78f8d1eae4d5c8498f0305860b3484192192055038e0f18efa81bb394c73c862b1d110226842818c810f460c9b18138810b51a41b340838e82560a040c72525dd01ce2c786cf1f49017606e805d120a01e439a80f9142a037402e890500f2253c06e805d120a01e4a3180dd00ba241428487510a8601e439a8a0480bb01cc02e80f301ba020c67080f9010201e2041c05d10ca037403c8735135238544dd407380ba03740398085036a1424041408580e602144c98219134d021606e850900ba020e71180b880e701cc041899b135a0974516408380e6210c0418087010a0b6435c8a2c80e7210c06e8047049e01ca042c05d10b203744c5815706c1020639a8a1480e7067c0418087133657c4024405d935a219470a89bf00ba0374039884301e6020c0438081008e01c42c283c3145a20fc4c89187146617ec0ca932d19360482040c0dd10b2210c127805b06ce0d84095834d010a0204071898f132a14ec04485cb25e1022606e85090c3611040798089010607047898f1b1e0644944bf820f06ee33ea042c0dd10b20d8438288d1037d02064cb81f313bd0176079885900e6037405783c10d82240c87780810efa5c24038824f00b60d84382834d0df64ed49be8199079a4cd467487910d8e1e2c2848a3100ba27a2039c07313b601cc04280f0837f14243064085810a219440980f30106269470a88f1136e1df44a340f181e206fc4c8824f01c7210c0cf80dd0e92020c04382d50666038a0dac843033e020c043899305aa0ccc4b840f1945a210c0cf8083010e264441f94a912c901ce487887f01ba06d40fb807301e2011c51640f1810a219442c88431026067c041824f03e6262c70a88f106ce26348e0893a80e7219403980f301ba011c038877d03bd01ce0fc886501e6067c0408085010e26ac39585f504c609840398f19133e4f044d883a70e8a03c20fcc1f7010a219440980f30106385447881f903be1df44ac41f981e6020403989be83ef219442180f301ba02044fa8047049e07cc4c989a71c2a01cc4dc41f38106021c51c41b5913607cc07980dd0a1207dc4d38a01036a4f14613823519c2264a0fbc0dd0a12226c0f986b7121e21fc43280f3033e02140418087278226e43688579129a1df48858993025620f44d341b580062802079c1b501ba142451b80f3279106d651b80dd0a1206d4079c8e7120e03ca0dac0dd0a1202240438a2d13ca011c359824f0d221c14037907b135906be1578808833f03740d7850901f2067c3a889b1139606d4013806e833f037428481af1396067cb26874d0e6628ca0dac20303ee1cac06e81af01f214244e5874913821d440fc81b50a5e04ac1e286c32796391c672420381ba06bc07c89cb041a009c10d82031361086e0d789cb01ba59348e68a328407021404382031311083606e81af033d080e4e0825b1fc507de06e81af0a1207dc39a8a0883ef1d3406e41c18112020c0438f131d463bc20d7c9cb120a219447281af038107ce04480830d6e4f0a0efc9ab1c2a26f20e0c0dd0e9248e401389bf1c2a051a0d7c1af120a239442c8027135a28dc0df824f0112021c1b0870504061a420dfc04701b906be4df890510ca385401480dc82e30acc0b8419f8a1203ce037875081bb067c4e580f301ba266a079c0f3135a059e12a80e481e726b4079833301c903ce10d8a3d010a020c04382d5109220649b988f103821f044fd40dd82ce03744d880dd035e28f4079819f00061e9c49f899f1342306c1e09373041206fc40c89a710fa4e2c11140dd82ce29040d78a3d0e52000c39e87a703e6318c1e095272a4a0fcc1ab8ce122f2157406e82ab03be1ddc3238cc483e728f43d387c103ee06bc0cf81f3136626e49b98131102a22bc74189ba83e707dc2b98847147a))) (q (ReplayFast.packedGroup 6 0x1e44828c27228d0066001801900360104613806d0ec6088c0808c2880db000c00c801b0c0a010403c818b120900d60018019003618140208079120a309c0c58763044646e4614401b808214240a5801b006a02a401440358e92051c0208079121e21fc00180e10e8a326400d8d570412100c2038309065a0f3448588db120a2164481850900da04b46b180351ac227f44fc85ef066a1be439980a118a647b412c83d124b60944142862f0c621b2c21681de81431cac1ab83c10b8a1b8408e8393163206640ae876f046d006e00c8029159a000c00c804100f2241442c850900da309c390806f038a4234095801b03de06cc474401b81c21d14001801900820d14037872b0a1201b41f983572ebe09cc8bc879f04de331490780c5219e0ca419280a107ca157408f816502c2552438f8219026a1854029801a84e70104baf835707e61d1439587752a4e549448c8b192c160e4c08f8219047a403a10cc0e100820d140378dbf01c9071600c87450e5601e4481890500da07141ab975f0dc206643b78070838b216410c824f04e617a45498af5038a2b6a10cd1ed152502a6037809a808302a400c8079120a2164001806d184e4a34127802923da01041b38219143633849d3421980f2241442c806d251a093c014801906ce04c41b087070006309c3a488ad052e14120f9c6bf0bea1d249468683043101b6024800300da07cc00c8c270a1201e448288d1115a052c13d85050e060444306427b800614246138d570cd6344a125c8e904471d9c3b180411851062e61387490e4223a4358818b028d07be3b287010ec62f5c4f183628297000c2848019029505e603796ae815301e448288590006038400c90f7015200a40bc803519c2096c6ff8a1b2a89052e6aa824a81f70d7465340d39836318c9b383e2803351dc00c406982fe01e448288590a1203ec1b04019829601e4482885900060064127817f0a7e22b46138223005100660a5800301c2006403c890f10fe309c02380d300d209fc357930926ce13ac35b9241196628bc0f7812b065a4c6c13d427f8eca09fa034c0d30eca011c03c890510b21c84474936709d647b40348d2e84f70f242bf883920be07540b986dd013e0a02034c0470e4223a427592410256096c03440d3808e318c624850901a6319a0a5c0031aae402c0a541ef87924aa40f782f0829701e448288590e92051c62991ed049e011c68986d71ab9006603c89050006309c0708721029609ec14c8019082a09a214cc27b008e093c03c890510b214240018c2728ee05fc13c853f03b909ee001947704f507ce2a081f284ff01e44828c272ad909ee03c89050a12309c3908a0304f609f663288e882971c840018c2700f224149fe814b04fa520c474427d99be02a4632414ba7fa478c00193fd0e421d246138079120a051c4748d4716f209f40a58bc100f2240c5a985ef038a2eaa13ec079120a21643a493fd028e2de4af780e4820b01e448288590a12011c127810482f32ea45d58fcf14dd0416084810480fb05e403e42798caa47b45e842778c3602c207cd49f0c7a36ea005cd5b01f210a477940059b4e16f42728683000a002a139c749275909be3d084d10f3d09b6038824f10b21c8447484eb049b47b4633424b95de00a404d8d5c844b01f491140e1844a0f1420880e100e2517c667422581c2069a084d3d923da45ea070c0e100061d242a78108836706cc54886b514bd06ce1a781b32a7e1ad452a41b380de06cc5338a6511fa29aa084c109008d07363a480490d05042630d800301c21d2466985090211021e2be84f723064d8c04393870bb90386023857d01c2016c27b872b0e8a40d206ece5501b9071639d85e282fb21643b291ed24cd001600286250c4641820a4c1790f0d04be361928880831424082401986ae02bc1e0976b0d8623940a4817d053a0abc15580190dc253ac1e6812f039a01040e28d62839b15fc64d8f18838b3a3c6f1903109161a3a097d5a7039a04bc0e28de320623e5c12688e910562a5a097cc99184e355c11286b311d21bcc09742259a1e345c55887370d92082488941cdab4e30a4565826c825f2394474868d0e4e300c3648c0880330064023819502fa0ec41578149015e09341e083570e820e641da8dc8803306540cc817d055e0a740a48357015e5dac395824f04c61dbc7f08f190e5e1d043a2824b1f2e569c03c850900de242c48188db21de00646b38c291596378c9a1401991ca21640e68bed167a343c68b8ab1226617bc31982730d921a4c096812f003218b20e6c8e50d663f0cab18ad10ce22b220bec357015e0f04bb586c30e56326479c913d079a06540cc817d04c61dbc5058fe10e5e0dcc1c2824b0a1201bc11281cd04020cb417e895302f505f679c83c10d860be417f890902f909b639382699bc623a2126cd151aca3e5c7e18ace84970524472824b0e2a1d043a28d151aca369c7cb8d6d2b4e1acc34588e90916566c55f424b87820d5cbb586c30e561c7c27f8f1909fa1dbc15781e1032a34320a4c3572ed61b0c39587470be606941198149180e19e40598f2a829308cc2f9874707820d5c361872b0e4e092c1318149148e378c68a8d65249e01543b18fc305fe0c044748acf055647fc9a68c2684970d5c0d285f30e8e5dac13e424988f202e2120c64f1d362de4ab142198166) (q (ReplayFast.packedGroup 6 0x11b407f86e500de099411d921901720d14284801f25e2543436885790a92439c78d90a721160b1c5cd40dd845a001428491f3120a2164036874901ba03c43688b790206051a078c0ab000a01b402380871d8d03763d8840881af1b0c067c3c5054d001600280cf00da00a428491f3120a21640818bd0819f01b401480ab000a14248f9890510b21cc43b08451019e15e410d40cf82062a4a002c06d015614248f9890321de24144728761021a08cc00280d720d62be40678af481af01b40868005005202ac3b581792cc22b6a055c06d0a1204340ce8047049e02ac05c802929fa03c4002823301ba14248f9890321de241447280d71a76033c69b40f180da011c1278509005253f48f9890510b209e462480d7003e314a06ec50923e6241442c874917a2068c0958eb681570674014850900da011c12794fd23e6241c3b08721003e0a24624935901462df200fd47100da011c02d80dd04c21fbc036804701ba093ca38857d01fe14243a480b9009210e400f84e50dca1a0c22089eb03861d2c8df80ab25b21b2457c401fa8e2007c22089ea81bb01b4023805b049e15f428491f3120a2164398876101fe039411a82890f7a460c132823b0572187430d80b9138a13943a3817f044a1b9403781c301e209048df828d0ae2069406e825e8387031c0e142b9ac4a08d60368047049e1424037823500521924a7a423580da011c037824f0a120ae4513823485731cc43b08a7b0c9d01b615c810d1b3e01b4086850923e624143908aef1f8634ba15dc355189d01b603695a300da0ae4284810d0052319c51594fc857303fc0868da280db1d2401e80ff021a368c15d8a03079201e4482886510b21424086857f183e34bc03686d103ba15d4077427d821a0e2a0eec10d18cd03fe07f81dd021a000c6c740ff8006006413e82c900e2093c0ee8079120a216407f817e84fb006416480710e8a1ef20eec019057201bc13e8047049e03fc0ee82c98b2a00620eec079120a216413c85ab0a121c840be8a8b03b903febaf80fe84fb0ae4164801900f22414280810d0e4203bc501827c859304342b88d2e8577043465942b981c21d2401e82b78e8a0064151c7bd008d0a262bf819507860a2495a40df8d820be406f82fe8517400c007404589320112111c223056d09ae09582a284bf31148f68bf4847f0ef4000410d821a00a20f6c72111d21b44b1141a588f611d4851828b20dd0616212923d0889058629791e9017105460f7826a826b1c9c48a40ef859200146ae80b9034a363c5018d2f09ca135c07781511b4214240b040ef817235ec1ab8d9d030a116c3a080ef04be1b9409a90d8834b06940c285470f5a52ea0d2c7470b025dac1ab8a031a5e000c8be81a51b46468c297854715de470c6d041a589ee45f48a086f1126905860b08d7a830b36746978a031af636842848079120a240c47290ef02c233240678da282c31d8c6c78571255500161648005017206140d28d610bde4d2c6b48019206205820d2d76b04660aec6b441858592001436187632ed60d5c0c281ed19aa17cc0d2867901663c620f6c0ef0dca40c43a0835707324eec12f90b8830b309c6b4850921d606120b0c84d1a9d0016002816107be11044f6416184c608fc167976b0fde5dac11f82cf10120d5c2be81610e8250343ac82b881ff185c07f41618d865dac1e0970902c203fc3d94005800a0f7c22084431ff90016361976b047e0b3c40483c106ae03941da8005060207b47398683146907b6a068e730c2628d2002c4412ed608fc167880912120014077849d0f821dcc3d68ed7114100163618441047e24242378e3505a20aac4bb8357059e0f041da80e50d86011c341800503da384c32042d1878250cc82342cf8d860f041ab82ce85930f041ab8d9f1ac61b0c11f82c9059f0984157955927d604da164c23f0d860f0416484b71b4a360c05c845b06ae1d0412f8d3b09ca4fdc1cc90b085935dac6d6804704c643fc160c441007108febb58357047e3352086c079120a142408680e4857f2dcc0988ba885771b0c2f986792a2a02cc50740f1870e03c20b4c38702d10ae61c3876e82470e1c09142b7870e1c4215ac3871ee502961c380a4854f0e1c72342a3870e4e92150c387249d0a6e1c392c884bf0e1c12f4299870e3d4214bc38722a90a3e1c382ba85030e1c914427f870e3fc213dc387266d09ce1c3888484df0e1c992411b870e046a12cc3871069094e1c39394846f0e1c89c4223870e4ffa10cc387227507be1c3912683cb0e1c3c141c5870e1c7a0e1c49d231e22820d9c03700621fba0d7d2b90751064685b828f1cc9062e33f949e815302a4108417184aa0ccc39382d7220103b68f9890f10fe240c877890510ca589c84e8deb2a5a482401f81e5062203b425e85968203152408041658e8a107a0b0c57d015e5aa40cc91d481ff0e1c1e083570e8a54940d7871e80ef03fc03b415d81fe18da0abc147038603920a5c475017104d66cf86c91b4504b6156961b245d04760b781751ce63c9a041c54b010504062c08156816b0f040b840ad815a40b2054c09d013e18241ab9169276a3bac0c88f98814356f460d406d9bd608041e98252808307e439580190e8a011c1308caf0ded00d62bb80b48037132494b4019808201e44828859115a00d400c801b147630a200dc0030036) (ReplayFast.packedGroup 6 0x9840fc97410fde318c5458543033e3174a8f8c7280df001402486c1001e017c00c80b500e2093c014807323fa01ba039c019001e20ec00280490d82017c05a8071049e00a4106807310c2211448785350cce1d32039c00500921b04007805f003202d4038824f0052275400c9489120a51e4629406f841e522202fc079120a2164002805f0092338401480711c7a077202fc05f00d70434007874901721a048c2806b1af6043422d8d9c80d714241ca90b680bf00a4086850900be01ac0538af11abe4a7404d406b80f224144568029021a01bc0358a8d0fda3162035c07900de241442c8029021a44fcb2b86e701a62a6a02fc079121a232c48288590a120434007935d0052012416180050d0e1d2405581ad016e03746588a9b139230d465091ed049e01ac02f80b9122632aca4b80730ae6162c87e911b0d7a4ef49f1831703c5037603c810d0052034c1aa8c6680bf003c3a480b90d02461429d805e81a701e448288590a1200a402482c3000a1a1c072810d12ae2a348f6825101d902de014810d18d204448f640ab821a368c053c005009218241e683c1056601e4487887f021a1b0441586c71d4e2cdc19684011965028e739911101c5021e36080b4809300a40248079120a216400280e5021a1d2401e8bb9004e57bc633404981ca021c12a804900f2241442c91ed18922a4c2bc81048093021c072825500f2241442c8367056e0d8438089070a121c840248ec704061b4405193a702622af2024c00f000a4a3497880a70e92021c072825500f2241442c836702561afc2fa87a3068a0d843808705120e1424390804901721a0c0f9968b21061b1c9e5813b109a2bd2053c0270009021e0078005010e0384038824f23ee2f1ca7e802716f9021e04380e5171229bc5d98b9d041213bc05c408780e2093c00780e5177e29bc6fd890510b20d9c09594a7057d01265d58d1b014e2b6a01fcbbf066632d2007c04900da003c01f80051e5a1b041ad8359069a1c7403c890510b215ec11b802906c2093c03881690486050c1e4836106c6093c095800880df04346af8c9918020aec563400f809201b401f835700f2241442c8049021a01bc007824f049a00a2037c03f06ae01240868079120a01bc04381ad04da0f2400286c10e921ecc14c4087807e0d5c0378079120a012408680050d820d6c1ac834d00325c74702829d010e319c3b2826d10ca0e9c0c3867d1df101be01f835b06b20d5c1a68079120a219402480050bf604343a48c272836485c145900300de1b041e4971901be1ecc14e9385074e061c33e406f809201b201fc049007e01b63a481a7007900fe037803f009204340368f9e80df1424024810d0ed601b400c827d167d00fe00285fb0e8e00ac01f806d854a001201fc10d009201b400285fb0e8e07142788079120a006403781ad0d8201e448288650a1217ec086857b046e558c0558f090d8e319c01f8cb2815715ec11b810d053a13ac633834f074232ca043c2e5079201c2036c0050bf61d1c03c8905009204341528c271aaa01b4015808701a500ae1e0802b056609ea043c0050bf61d1c0e284f100f224144568049021a01bc2c585051a9101be00c8049021a22b42828d5e80db001402480790bf61d1c0e286c1054a0064613810d1aaa13fc03685610aaa4ed448280d3021a4ed40d686c1121a232c48190ef120a16e41008da32a661b1c7538e4104da0f2414a406d920643bc086934f0d8e54cc6d1404b80f2241442c8047049e0424284810503d9007e8c18046800b01b4024808700da03fc2848005033a011c12780dd003e01bc014883b1d3631ca002c087009601b400293eb25660664038947100b608f4160400580f2241442c800500da03fc284872118de01c4055806f1076093c0bf80291d365cec54580b681d745ac566408780da012404380dd80964faca2783df00da03941ca838900de011c16e841d02be056cb06408781ba01bc04340dd80f224140028c2701fe31bc3908268810f03fc0028079120a021c0148509013631bc61380b78e423c5c4744087809603fc002806d184e568c6378079120a21643908047049e09e4474404b8e9203fc002806d0f66021c02581d70d86011c1278079120a1c840be824b0ada094c54540ab808e093c13c404b80da1d240a38079120a216408180ff00da00140438bd10e92051c3d9810d01de02ac45386b31a4e1404284853f009502ae6ca8833114e2be2043d50d0e92051c0368509010e00143688047184e05149b18079120a21643988fcb0476186c22186172306093c3b080ff06ce007c3de8121033a15e405b81a9294a271437280eb1a45021e00280ff00da01fcaa38079120a1c84023824f0496011c1278ba1183a03746a1400580da03fc0438047049e00146a180b900f224144568859021a30bc6c491ed229603bc6394087800a03fc0368047049e1d246a180ab010e01fc0a380dd80f224144218ded121e21fc42c91ed06ce04ac65e8aff221631ca055c0ff00da00146a18079120a2164023824f17862ddc92f91ed14e20a245bf40878e92051c03c890510b201b4023824f000a03fc07291ed2a7e1c040378087051231ca043c00501fe551c03680470a124cc402d808724324faa002c0ab00e201b40e6805b000a02ac28480dd2a1a4f1a06ec06d0156001406e91830092)))) (q (q (ReplayFast.packedGroup 6 0x15c48b1812b03760622068c0a90c0a1a1c28080ef0156069407080790e4e1d8c343806b13e6007c3b640cd81221afc01240cb8afe04dc00f80e101960a74159806b0afa15ec3a281470ee602ac06683cd0f42161c020965710be232c03e8cd32c8d03360ad820a81931d1406440cb803e04dc0968781019617d406f40cb825a04dc1318745003e4b8c2fa80f10aaa126c064cf910389024600d803d004e006c3628024811705c40724025832a51dc2bf808b017e032406580cd004a0a5c701408b878615fc0f2808b0122027407d932301a21c7427f83b7077600e419192c081a30f0c2bf932301f615942e88295025200e204ec01b27f902461e1857f28ee006c2cd85651c361c742458499098e132c1db80a9003e52b41e6828102a2465403c408b878615fc0f2947700364ff4048808b0932386c2b484d1273102461e1889707760ee438d9738811715fc00d93fd26460f0c07d808b052a222c7c780390776548c8c7837881171ecc10a80d080c3006400dc3c32a5e006a014c08b24c5006e0ca801b0b060f0ca2b801b030a00942c183c3013e0274048859b00c2167c01440618036160c0c28025013e024404e80608123548c2b284fd03c1018600d859b06f203ca00dc195256615fc0ca83c30f66094c03083b9076e0bac38e81d10ad2006c2b2406180c20014048813b0afe065403c83c3079a03cc15782eb075a07440e981f102d2386c2b485a909fa13fc09e41698152122c8ca81510e8e0a6cabd849d2a4604f609e912e81e7065498040918afe06541e182b3124605a41dc8091093207fc3d94061837a568c0128e170152007c1e181950afe086c33b85870f66167c2cd85d1052a074404e80db055601841dd83b903c21c7438b88d3064e15a424580f302a24f3403c421b8afe06541e18e1b2a461594048843d19360782107d12900d506f61e4952e81af035c07bc005025a03940a88011037a051a008c20f0022085c0ad4011825658c415483c7044e160c3d88011081649da008c42703ca03dc1798010841f04ac91d814c83f307e4221847c83f307e423e85f3088213941a1865f166a1d1ca9c42038afa158a100c00504b6051a0fcc1f903ea05420fcc65f010507d60e180e483e7052c86040d381a6037403987610b1102e622a80b883df116405c41ed88a602e20f3c4730171078e26d80b883bb135405c41d788f602e20e6c4770171070e33480b8837319bc05c41b388fe02e20d7c45b017106b629b80b882fb14c40d64023804606ca030c3c302f90176030805c80f715bc03d412386b6048a0d6c56f0c8906a61ca8768834f15c405341a5816a15e405541a39fce1d5c7f9419d83de400a0bfc6431cad05f61af83ce82ef05dc05c4005800a3682009c005002505e6002866c81d300140744097800a025a0adc0050dfd05460028da68293001452c4145800a554a0a1c0051f3504fe00285bc827700142ff4137800a4db2096c00523b904860028c74822f001436f4111800a261a086c0051a6104260028e38820b00143204103800a36c207fc005242103c60028a3e81db00146c340e3800a304a070c005197503760028b9e81a700145fd40b7800a347205ac0051a8102ce0028d288157001457e40a9800a36b2053c00516b9026e0028bb4810f00145e4407d800a365a03cc0051b6501ce0028d4480e300146c5406f800a366a036c005189501ae0028c7080d30014618404b800a2d12024c0051759011e0028ace808300146b44029aca2036a00fc005295d00660028bc4801f019c0a4400986ae0712002c0290082011c127800f00d2001433294fc800b012c00f800f228601ac00280190d820124b8c80090e921ecc007801f09ca1a0c0cf8395218101ae00c8041008e098400281f92e821fba025c06903ce012c00f8041008e093ca7e8c5280d30104023824f0012007c63991ed10c2243c03c404b80f2241442c804100920064023824f0792001436080090e92012c2c183fb0052425c173826b06cd012e3a48147008201e44828859003e011c1278068808301ac024857f021a007c02480190792002400787492dea368c6338147196652241e98deb07aa241200cc06d003e0014004800f251a093c00c85090096002400f9359005253f41f540198032110c036401980da01242c28009003e003c00286bf0bea011c19c921909ee1264b4581af0d8e1a7c2ed96a10092001435f8749001217d4023801f001e01e44828859049e02ec48190ef01ca012cb128683237e05fc4cc84d91fb500263a480e1003200243a282a30079002602483c9000a1b0400c80e1198e5c64020806f1d3a1804301900320fe0022037c04907920014360801900e21614037813d013e04b4022830e80e3012483b801880df0014024801901c20f246638041001e1d2434187450a121b04b8c80e500fa04fc03784f702a101be1e486c101be04dc51a82e1001101062fa8040803f0014024801f01c2003c3a48ce1007a07cc14f405f8372079200fc0490786003c002801f207a017c36082b3015250cc6db904900b6045a02fc01f000a009c0fa401f80920f0c00780050e921afc2fa8e17003e07cc34187c92d1602cc1958d508093003c002804900be01bc670808680df001402f85f52e820124020802900e2093c0378079120a21648f6890d1196001402480b900be) (q (ReplayFast.packedGroup 6 0x14072825b1d69022e009923d008101ee00d810680db318c2b8806c80e713dc2be88a11dde3b5a038c137034a0182032c1a50ec205dc07494aa80c301e4076817700f9014e0d3804a808304fc0098041072a139427b825900a6400c812820101c9014e02080130be6110422184f704fe0234bab8938809301cc05b8177016501160d790b08083010406b81510d0607d48c280528083000c02081510d0607d40228dab0dca041481c918502a207d434180e521be06bc0718255009101160a881f50d06460c236806101ca011400880131ec242dc8f3816d22060a32030c15103ea1a0c029c4e5027e435c022c1af01d9010600180790ec203dcb7a8147000a01f4072810f0169006e06a9172802703940228013008202d42ba87250036000c03c87610eda2184029818500fa01ec0764053828e010400980ab2cae014c0354045828e010405a85750e4a006c00180790ec21db4430801300320954af7836700d6065c0ad4013828e004c0a18041034a006c2ab403d805600f2009c013006b000c03c4013828e03843b080410e4a006c01a806b016a15d448b90a11166004c03240358ec201841e18357016a15d404540258ec201c200dc137004a010407681470036011403c8739004a00ac03580e107a6007c09685f5016a051c01a820b227e0a7442b95911e1100d6009815a80370114015806b01c201e403e8a170035009600f812d0d5e033c057806b004a093c0a3834f06c2217c45980410ed600d2012c01f025a02bc0358147069e1abc067807d00821dacac6922d26de02ac095821f078a0e5494495e680370424022801f0f6602ac2bf82b48007009420880ed012a010400d81470006050cb434095804a10440d2857d012a00943d583c50cee001415a80a90bda006c3b2804508fa2e5a04ac01900361d940d28045028e1c9c04a88eb22b257bc0a44095828e1c9c00d81a500061d9402288eb22b2025406e95ef009502560d28dfd113a16ac09f84a6804b000c2d5801b0eca01140a381790e4e23ac457802500cb010401ac0ed19a6545a012c0030b56051c00d8179008a1d941a7916302561c9c9e5852f004a161c09f8390804b009400185ab028e006c0bc80450eca13dc393891510c624e410181871c7e59cc26583cd2155009600185ab016a03840a3801b02f201143b2834f22c61c9c48b88cb02564f2c0329381049e03c401286c1079205041e68745006901960b080aa806b15f415a80df0ab2161c49c87a5031e1b72001c00300f9006e00d806b016a08ac04e8035068a00640a380e501561c9c12a82db012a4bc46ea40358456045a00dc06500d6014c00d81a5028e011401a80030dc2061ca7180ab022206aa01ac035015204ac00d8147034a1c9c3b18045122e232c05a8003015601f40708161279500d600d80a902b61b840c3801b028e1c9c02281a50ec6000c3b68861122e22cc7ad803480cb33840354045825a007c09b8045015e01aa022c137028e1abc02282190afe15f405580db00810116022800300fa051c06680ee808b032c09b801f025a051c078812b008a0194055813101dd01961e48064808b007c09b812d0bea01140a380f10192027c0a140c9819204b204fc21d04263e4c50e8ec080cb05cc82f81d50326063c50e809f1cee3a9c03240ef825a0104064c4f70886007c09685f501e2032206dc131000601f4066d68701d90276066809c81a338cc71885ad1c5d020e1cc934b01b6020c85b84e500ad020e51087710106034206dca210ee20e64041808f00ae036c0688e6481b728843b8839901060ba485880d1885e11b497996bd0889023e9a584e480af015c0eb81e71ccd015e0f98e6c80a703042db8047878200ac023901d0056033c17193ea808f00ac0a387270036069403c802700fa007c076813f02ed00d60238c991c9e355a015c0d106ae4ed40158211006a046402b8052806b03440158ea505660f04a1982110c120d5c9da86c1006a023c1b989090f8e15840ce408f81a200ac75282b3078250cc4bb808f23fe05ea047c0d1005608441ab93b5023e016c029402b80aa03440158357276a0acc1e094330d82023c0298127023e088c099904880a70d5c9da82b3078250cc360808f1f3208bc8248561044500ae0688357276a1b04047819906ae0acc30483730d8200ac7cc805305a1034601a80ff02060014391801b034a23ac0a381250c1d00d60a380d10082036c00d80350155036e057801e81a3006c05780d08127055c89640818366399201cc19f21420282009c011025608842c180f1000604a4066806b002602040ea81cf0126063c0c98137025a417c04f9097055a0ac406d8ef90072166c27e85628103038407783c90396051c00c8137008215d4040912903f621b4aef41298022000c054801f01260f240e583c3028e3e5c00c804100d60d3c2ba8013288d024e00880e1025608842c181d5039e024c0ca806b030e000c03c82210b0603bc40681290dde010439285750b862c9444e85872d9a1292094c7150e3a13dc13740fb835e22e2079c727003202d42bc813701de170416d8011022d03be3b0800300f1025604a8345022e03ca012c137016a1c9c00c817901de00f40728345022e1afc12a912900d6009405594a5012a03ce6e382da81df05e409b801901ca0954013820e8193110406440df8e4e) (ReplayFast.packedGroup 6 0x6d430d82cd03d60004a278be3112201fcacc8bc0806b000c3a98613023500562a58002802306bc6c4400d80060e6c072800300d60034032804722e214bc01a80c1293e197c03680610022078c0ee8015009644fc1b18c5318d631cc37d80408097000c006806522e214bc01a885d10ae217c46d90ef116e22cc7418d61277635ac629873b0b1624943c68527061a14b418a83d7022a06fa00ac00300d601b401a8217184e45c4297807110be22cc6a7806f0a0d00460018069293e1d040358011001a012c8b8852f006a00540ac813303ed01c6001806b008e030489f8c5c80df000c02391710a5e1c1c91640618006030401a8217184e45c42978d5700c20632036c003018200d410b8c27009645c4297806d1aae0224569406d800603040258adb006a012c0238a932d0e2b32035c00d009601ac57a806b000600d410b8c27009645c4297806d00de2b9456687390b1603ea035c0470262000c10b80351aae004403886c3078a01ac006804b008e01b40378d61277627f42c580c100e60834127812f00ea4ddc1de4075849e0f9c0008e57050e3ecc73284cd1cd501ce001858b22e214bc42e885711b643bc45b830d0f1a09c41e681a880e301c40018035042e0034025804722e214bc0608073026201b40378ae515ea083439c84f3035e162cb80885680e7000c01a8217184e012c0238a1b274e44a2038c047006a095415f804b14dd01ae006804b008e00d40e190651ac10046035800d8006012c0238035259a528432f80e5001a085c6138d5715ca05546c7400d80060044a50865f259a01c401a85ab184e0394023800d029e35ea006c003008e5a1c04280c1001901c600180350b56309c07294a10cbe4b3403280471ad635743b080728023000ca50865f259a00d40088c270096011c072806f0ec201c46ae807384b64e6c1ec407180061d84036803501ca0044613804722e214bc09884f315de096c2c48a6f02fa03ac42886c7116a2be44309681041901be032804b008e00d46b5813115fd01b601a804715b604c46a7406b8316000a034c003042e1392032c00300ca00d48a6804700d22ea403592ad277601bc072406b800600d4034804702ca314c3b280651752453432f934b184e4b342c48d5c80d3000c0238069229a197c01a934b184e05948b8852f026252dc03587050e0e0d341a785071b76039c45886c704e203e446d862f18d501ae001804700d245c4297922c80cb019403681bb00d501b64f3921480d701ac0018035008e01a409889fd01e901ae001806b078a01a40b2914d009645c429787af00da2f9c21083ed002a3fa49ed8fbd0342196c780406d800601ac8b8816b1ea901ae047800280d3000c8a6865f006a012c023806900d62bbc96692ad15ea03940d7806d14de01be12a8113204501b6001804b12be03d2035c003006a2b344af934b184e011c8b8852f2a2e22c446a952901ea29ba034c04b15b50196001804b00ca4d2c57240658006011c9a5803502ca318c6ab8c2722e214bc098965700c3217c459850709e635ca029c58b1b25012e01a844500064b34001949f099e000c3d780a4809339ccaec40479822000c1cd8047259a085c2728c1b2b7a461485881af1849011e01a84448083162c0d7840c807b381c0a58f52806b1724001402b83762eca013c8c300050096001873f0cf2486a011d345038e05ea00fc001032238dc2768056803306b4490401380061dcc3e0400d81ca096c6334005a696000e00c80132c4a004c0028003001a17d4221801901e2160436180230a9204040198261056207a4355877509324f2c32682750b3e0bdc7e6961b1dc65b12006c00d01c2007c0d280690031007e00180350f0a0034015806b006a007c0a387270ec2245443188e9124e004c1e99627030e009200cc01300324f2c00680350f0a1ecc00181470056001436180130256145c0f2810901c201f44b6806a803314bc09f800d006a1e143d980030056001436180130a263b140f281a50212038403e806b04120f4c7b64003804e000c0a380190156059c0794003827e051c00180270e4e01c2013c01309ee051c3778137000604fc0bc872700c1009602380ec800b001401281b9004e029c00280250372012c00286b7037615c4002802700061c8c0304025801a009c0018005007a00ac048810d034a034c012912d0082012403a8c1a80930014086872303760192012c00d034a04340138003000a1d8437e802500de025c0209453035a06ec46485be807b00f4086800302420014049802702f100f601380030242051c01e80050ed601b40298201067900f60138003000a1c8c009812d027e245c024889f007a389c25181510152122c3608072807b1adc9a440278006003401e8147006a01e4035802707a604b4002801301da05147c5860f030e24a402340798026051c93e8003024204b40028723034a1db443f8861015601e4013812d0006048409a886312fa01aa03ad5a5013501a6b128012808f1ce426091668083000c043800504ba01a2013c0e1001b000c03a802700ea011c02080130b021ec42a4822d2606004c0208075029a160427b85492d9e15a414781f9247a1ec4165822d2a0a0ec4362861d0c32003400c407580ea048402080110032051c04580e5034a095409b85c080eb004c02085810022051c1ba80750152))) (q (ReplayFast.packedGroup 6 0xc400e9471088d00060088000801f00cc03482732c12048a004c00f000d00060048001000e020c02b800e801300040038009001f00542224009814e019c012400380d23ddc1c7896b0711000627291850002036400c800f0012026c003801526ee007c11c4001800e00840ac8019001e00f40af8153002a01a42d4800106ae09bc02a80a1000606eca888d5702622b92000c02102a616a400c800f00120002001c0830032000c009814b1cd638b4b968df4802742d477e85b12e5900060a98007002a01a49bb80130142067c11c800106fe0e04a2795e5050609bc056831b00aa095417b802a8003000472b8085010e02b4591828707a6014402e4023a68a3b2402240218032001c0078083002a04cc0108035088a186401b914902f600bc94b871d004615ac71f8565017615fc045802c8047001c041803f004606dc02f4037800e00540509377184e01a4297812b02360a8402c8ef9069a00e42cc936f1bc500d606c80a5011900be034838f071a0c9c0444021800e00540348357071e0e349bb9608801f001c0348163001e0d5c1c7838d2c12001c00a9376801f001c0b1800f011a031499e400f80fa4cf2004c00700d2016c0078163221e019c09980210712002403e400f801e186c041402d80d2001c0af80b6801f001c19f806928be003c33f8082804331eca2087f6803f0a0c72b401b80ee057403a40139b321394ae88018801b001c88e846d001a00d4722401180da001e03480430122001c04d80930026006400892c5005d004e04d801a800f001c0168e7309ca00642d6933d13fe0af405f80c7004202cc77e85b51a4e127c00f90af0026076471f849b126d00b601684e50102006200fc0ab003e353a016c00701ca00b42728018805b01bc04b802f02fe0cfc02d8448800f001c04b802d006e00648c080e52c1a3a2c6fb403780ca010c3ba877100de025c07280370172583432190b2806f4244739804b204e0c0412b809e805b001c03280430136024c00c8011003703f48888e730145004605c88e0800f01fc00390c5231e006c03080bd21920394020908121220044199802d217600dc3448bc100d2010c923944101810106a2780c0806f39dc01b944f2c1a370c0268f64805b01fc8c784c900f600b201bc6a90d5a1dc438980428023001c86280110032010403c8062802301fc8c7801b2eae192c11481fd0119001e03f80071afe014c6d44007806e431c00880e500fe001c34f808501834cf4b06400780fe513c103832900d2091c0038771008500462c3807f219246148598f150022580c36496090702091c0348f890086148c3b880bb1b05004603f8010806f197c01b40bd80364f4a040c0b9230a020485940b98b5a052c73440b7871e0e241ab8088805700ac5ce40b581520182059cfeb0b5a3f9a055c1b1035a355a022cae503762af201bc069008900be0d985ad1cc900869bb8021006e00bc7c8806900664b0c7f082a12795000e32f80ab0366052c0014029818e030c0628029263d02be72b8238803f56346b9400d801a007a001c1a3000502ae06880028107020c00140a98306000a053c139000502960068244814700344b0409f801a118204ec00d251d026e0068908812f08140014095909e000a049c00d09d902464768002811f1d6c001408d817a000a045c00d219d022600695ca810f00349064085801a5ada03fd119000501f600695ea80f30034ac74075a626000a039c00d23fd01c68a6800280df4484001406d8a9a000a035c7a7000501a63a0800280cb1cfc0014063801a3242030c00d069101760068cb480af19e40014047801a0d12022c75f0005010e3ae800280830034656403f8eaa000a01dc3990005006600c8041216100660018019007e152c01d80c7237e2ccc0414041800600fc01d80c7237e093c00c854b00ae06d4968403b807600fc023802508d642c4020861b00ad010600c803b008e009423590b10002018c0b1816f1ce605d40208f871eaa3c043758fe9211e042c02181db060e017402281ed0172070202ec01902c63e1c0ba8fe902de3d547398f01007e01341188f4a808b077c0f7805c8077000c01f80190a9600ec0018067010619e4968403b8006019c01d8082807f039401f908f008206040228000808300341a282c31ce601047804045800600640238139007e423c2a5831b00c100fe001800d00ca03940238139204a0a4c142829100d643040008e67007e1f4c022406581ca40946088255175601ac847806500d101ae00180e5008e04e4812832d050a0a440008e67289e5962034c00d0006011c00c902501ca304412a8bab0d8615346b981391afe32942a5852f211e121c4848e3515b611ac86183c9216218ac9bb823e80cb00340018047068a1b0c07281390032152c2fa961b267e06040008061a6ee0a0a023c0030032152c22240418032058c0b781751f0e3d549ab8fe88033000c00680410e7e08143ae87710eea011c739804b12de000c0068041040a011c39f875d0ee21dd40259025058a42f41a287e90032423a025c0a304cd011e85e8e67049242c442a80030082448485e8e67049242c432180010c7e430c1028621166648d4812818100aa539478091ab0f9e2caa020d185217a42c41248e671ce6000c85e81cd0492399c88c8f01267a0034860933f211e031434f867f2186) (q (ReplayFast.packedGroup 3 0xc035808f0c26003c1c4817b079a04ac02c820b053a4be2005c001000a139400c800700e20044004871926ee000c035808f0c26003c99e816302de05d4027838925f2005c024811d0089000e0008011000a000c013801900e2002403580130ca601cc04e8047267e02d40478b1107ca184c00780070e32186430d806926ee08e46408029008a066c0068788800700041f280710012186c0028007002a006c0b18e730032000c0058be300550056000807104ee0022009c00100e2002430d806b011e004c00a80c7267a02c200ac00100d6002404780710026186c00286e9018a072499e80af0031004e04d8e348023) (ReplayFast.packedGroup 2 0x760004038806b000e0044004808f0e32000c9bb80948007000400280710012139400c823907ca01ac04791850c36001c0058e570152011c04e80730006056401e80990045000e00080710012001427280190472186c0058e57015201cc1f2819f0142001c008871926ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39176 : (runProg 6 (evenMask 217) (s39176,get4 s39176 0) p39176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h76 h84 h90 h91 h98 h100 h102 h107 h109 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s39176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3428,Z7494,(R u1 Z3 1)⟩,⟨Z758,Z4587,Z758,Z758⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5376 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z6733,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z194,Z3620,(R Z7648 u28 28),Z194⟩,⟨(R u91 Z961 91),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1837,(R Z5594 u100 100),Z1837,Z1837⟩,⟨(R (R Z2716 u84 84) u100 100),Z6875,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z368 71),Z3854,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1128,Z5056,Z1128,Z1128⟩,⟨Z2136,(R Z5704 u100 100),Z2136,Z2136⟩,⟨(R u57 Z2944 57),(R Z6996 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u91 Z1384 91),(R Z5235 u100 100),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u126 Z2386 126),(R Z5810 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3209 126),Z7241,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3471,(R Z7522 u28 28),(R u65 Z22 65)⟩,⟨(R u76 Z797 76),(R (R Z4664 u56 56) u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1655,(R Z5406 u90 90),Z1655,Z1655⟩,⟨Z2613,Z6764,Z2613,Z2613⟩⟩,⟨⟨Z294,Z3689,Z7723,Z294⟩,⟨Z1038,(R (R Z4991 u100 100) u102 102),Z1038,Z1038⟩,⟨Z1940,(R Z5619 u107 107),Z1940,Z1940⟩,⟨Z2761,Z6896,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z427 65),Z3879,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),(R (R Z5087 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2204,(R Z5732 u102 102),Z2204,Z2204⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7048,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z654,(R Z4263 u90 90),Z654,Z654⟩,⟨(R Z1469 u30 30),(R Z5267 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2435,(R (R Z5860 u56 56) u120 120),Z2435,Z2435⟩,⟨(R Z3260 u125 125),Z7295,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3524,(R Z7578 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R (R Z4727 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1746 98),(R Z5535 u102 102),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2648,Z6802,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z319 71),Z3754,(R Z7761 u28 28),(R u71 Z319 71)⟩,⟨Z1075,(R Z5011 u102 102),Z1075,Z1075⟩,⟨(R u71 Z2010 71),(R (R Z5653 u100 100) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2807 126),Z6925,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4067,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1222,(R (R Z5142 u84 84) u102 102),Z1222,Z1222⟩,⟨Z2256,(R (R (R Z5750 u56 56) u102 102) u120 120),Z2256,Z2256⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7097 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z687,Z4419,Z687,Z687⟩,⟨(R u126 Z1535 126),(R (R Z5307 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2481,Z6030,Z2481,Z2481⟩,⟨Z3324,Z7377,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3570,Z7613,(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,(R Z4925 u100 100),Z897,Z897⟩,⟨Z1789,Z5566,Z1789,Z1789⟩,⟨Z2668,Z6837,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z336 7),Z3799,Z7843,(R u7 Z336 7)⟩,⟨Z1105,Z5036,Z1105,Z1105⟩,⟨(R Z2054 u56 56),(R (R Z5676 u100 100) u107 107),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2868,Z6965,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z580 76),Z4114,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5181 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u109 Z2339 109),(R (R Z5780 u56 56) u120 120),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7156,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4541 u56 56) u102 102) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1581,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1581,Z1581⟩,⟨Z2503,(R Z6562 u28 28),Z2503,Z2503⟩,⟨Z3378,(R Z7434 u28 28),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3445,Z7500,(R u1 Z7 1)⟩,⟨Z774,(R Z4599 u107 107),Z774,Z774⟩,⟨Z1634,(R Z5381 u90 90),Z1634,Z1634⟩,⟨(R Z2581 u34 34),Z6739,(R Z2581 u34 34),(R Z2581 u34 34)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3647,Z7673,(R u7 (R u1 Z207 1) 7)⟩,⟨Z974,(R Z4970 u107 107),Z974,Z974⟩,⟨(R Z1844 u34 34),(R (R Z5599 u102 102) u107 107),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2735,Z6883,Z2735,Z2735⟩⟩,⟨⟨Z387,Z3861,Z387,Z387⟩,⟨(R u7 Z1137 7),(R Z5066 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2160 u34 34),(R (R Z5708 u102 102) u107 107),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u57 Z2948 57),Z7017,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4187 u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u91 Z1388 91),(R (R Z5244 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2406,(R (R (R Z5815 u56 56) u107 107) u120 120),Z2406,Z2406⟩,⟨(R Z3232 u64 64),(R Z7253 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3495,(R Z7528 u28 28),(R u65 Z26 65)⟩,⟨(R u76 Z801 76),Z4671,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1659,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1659,Z1659⟩,⟨Z2625,Z6780,Z2625,Z2625⟩⟩,⟨⟨(R Z298 u102 102),Z3696,(R Z7734 u28 28),(R Z298 u102 102)⟩,⟨Z1049,(R Z4998 u100 100),Z1049,Z1049⟩,⟨Z1977,(R Z5624 u107 107),Z1977,Z1977⟩,⟨(R Z2769 u125 125),Z6900,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z436,Z3883,Z436,Z436⟩,⟨(R u71 Z1174 71),(R Z5114 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,(R Z5736 u102 102),Z2212,Z2212⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7061,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z670,(R (R Z4279 u90 90) u107 107),Z670,Z670⟩,⟨Z1475,(R (R Z5274 u56 56) u120 120),Z1475,Z1475⟩,⟨(R Z2452 u107 107),(R (R Z5867 u56 56) u120 120),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨(R u126 Z3293 126),Z7309,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3533,Z7584,(R u65 Z62 65)⟩,⟨(R u65 Z854 65),(R Z4908 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R u98 Z1761 98) u100 100) u102 102),(R (R (R Z5539 u56 56) u102 102) u120 120),(R (R (R u98 Z1761 98) u100 100) u102 102),(R (R (R u98 Z1761 98) u100 100) u102 102)⟩,⟨Z2655,(R Z6808 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z324 71),Z3760,(R Z7765 u28 28),(R u71 Z324 71)⟩,⟨Z1082,Z5016,Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R (R Z5658 u100 100) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2836,(R Z6936 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R Z515 u12 12),Z4081,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5148 u84 84) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u76 Z2281 76),(R Z5755 u107 107),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3071,Z7107,Z3071,Z3071⟩⟩,⟨⟨Z695,Z4445,Z695,Z695⟩,⟨(R u126 Z1546 126),Z5312,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2486,Z6074,Z2486,Z2486⟩,⟨Z3333,Z7386,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3594,Z7617,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z913 u84 84),Z4930,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5576,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2676,(R Z6844 u28 28),Z2676,Z2676⟩⟩,⟨⟨(R u7 Z340 7),Z3806,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1109,Z5041,Z1109,Z1109⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z5687 u100 100),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R Z2874 u120 120),(R Z6972 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4139 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u91 Z1368 91),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z5786 u56 56) u120 120),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u62 Z3182 62),Z7168,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4551 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u91 Z1586 91),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2507,Z6695,Z2507,Z2507⟩,⟨Z3385,(R Z7448 u28 28),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3451,Z7510,(R u1 Z14 1)⟩,⟨(R Z783 u12 12),(R Z4614 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1642,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1642,Z1642⟩,⟨(R Z2586 u34 34),Z6745,(R Z2586 u34 34),(R Z2586 u34 34)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3661,(R Z7693 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z982,Z4975,Z982,Z982⟩,⟨(R Z1895 u45 45),(R (R (R Z5605 u56 56) u102 102) u120 120),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2744,Z6887,Z2744,Z2744⟩⟩,⟨⟨(R u1 Z396 1),Z3866,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1145 7),(R Z5071 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u98 Z2171 98),(R Z5713 u102 102),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u121 Z2953 121),Z7024,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z631,(R Z4211 u102 102),Z631,Z631⟩,⟨(R u91 Z1392 91),(R Z5252 u100 100),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2411,Z5842,Z2411,Z2411⟩,⟨Z3242,Z7273,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,Z7548,(R u65 Z30 65)⟩,⟨Z811,Z4691,Z811,Z811⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5417 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2637,Z6788,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z308 7),Z3712,(R Z7749 u28 28),(R u7 Z308 7)⟩,⟨Z1056,(R Z5002 u102 102),Z1056,Z1056⟩,⟨(R u7 Z1987 7),Z5638,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2777 62),Z6910,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z459,(R Z3903 u84 84),Z459,Z459⟩,⟨Z1187,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1187,Z1187⟩,⟨Z2243,(R Z5741 u102 102),Z2243,Z2243⟩,⟨(R u57 Z3019 57),(R Z7072 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4311 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1487,Z5292,Z1487,Z1487⟩,⟨Z2463,Z5871,Z2463,Z2463⟩,⟨(R u126 Z3306 126),Z7326,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,(R Z7591 u28 28),(R u65 Z66 65)⟩,⟨Z866,(R Z4914 u84 84),Z866,Z866⟩,⟨Z1765,Z5547,Z1765,Z1765⟩,⟨Z2659,Z6814,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z328 71),Z3776,Z7792,(R u71 Z328 71)⟩,⟨Z1092,Z5020,Z1092,Z1092⟩,⟨(R u71 Z2023 71),(R (R Z5662 u100 100) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2848 u56 56),(R Z6949 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z4087 u107 107),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u57 Z1244 57),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u109 Z2323 109),(R Z5759 u107 107),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7126,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z702,(R Z4487 u100 100),Z702,Z702⟩,⟨Z1556,(R Z5330 u90 90),Z1556,Z1556⟩,⟨Z2490,Z6206,Z2490,Z2490⟩,⟨Z3352,Z7406,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z160,Z3610,Z7626,Z160⟩,⟨Z917,Z4936,Z917,Z917⟩,⟨Z1823,(R (R Z5584 u56 56) u120 120),Z1823,Z1823⟩,⟨Z2686,Z6854,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z344 7),Z3822,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1115,Z5046,Z1115,Z1115⟩,⟨Z2083,(R Z5692 u100 100),Z2083,Z2083⟩,⟨(R u57 Z2934 57),Z6980,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4151 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u91 Z1373 91),(R Z5204 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u62 Z2362 62),(R Z5798 u107 107),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3201 126),Z7197,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4556 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u91 Z1591 91),(R (R Z5366 u90 90) u102 102),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2525 57),Z6718,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3412,Z7469,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,Z7516,(R u1 Z18 1)⟩,⟨(R u76 Z790 76),Z4654,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1650,(R Z5398 u90 90),Z1650,Z1650⟩,⟨(R u98 Z2598 98),Z6757,(R u98 Z2598 98),(R u98 Z2598 98)⟩⟩,⟨⟨Z269,Z3670,Z7713,Z269⟩,⟨(R Z992 u28 28),(R Z4982 u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u109 Z1911 109),(R (R Z5614 u56 56) u120 120),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2749,(R Z6891 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z418 65),Z3875,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2185,(R (R Z5721 u102 102) u107 107),Z2185,Z2185⟩,⟨(R u121 Z2961 121),Z7030,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4241 u56 56) u120 120),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5258 u102 102),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R Z2427 u45 45),(R (R Z5851 u56 56) u120 120),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3256,Z7283,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,Z7566,(R u65 Z34 65)⟩,⟨(R u1 Z827 1),(R (R Z4712 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1700 65),Z5520,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2644,Z6795,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z315 7),Z3718,(R Z7753 u28 28),(R u7 Z315 7)⟩,⟨Z1070,(R Z5007 u102 102),Z1070,Z1070⟩,⟨(R u7 Z1995 7),Z5649,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2790 62),Z6919,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z3963 u56 56) u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1205 u56 56),(R (R Z5132 u84 84) u100 100),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2248,(R Z5746 u102 102),Z2248,Z2248⟩,⟨(R u57 Z3030 57),Z7084,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z682,Z4383,Z682,Z682⟩,⟨(R Z1497 u125 125),(R (R Z5300 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2477 u64 64),Z5959,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3319,Z7347,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3564,(R Z7595 u28 28),(R u98 (R u65 Z70 65) 98)⟩,⟨Z878,(R Z4919 u84 84),Z878,Z878⟩,⟨Z1770,(R Z5553 u107 107),Z1770,Z1770⟩,⟨Z2663,Z6830,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z332 71),Z3783,Z7826,(R u71 Z332 71)⟩,⟨(R Z1101 u30 30),(R Z5025 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2045,(R (R (R Z5669 u56 56) u100 100) u120 120),Z2045,Z2045⟩,⟨Z2863,Z6959,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z576 76),Z4099,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5172 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u109 Z2330 109),Z5772,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3118,Z7138,Z3118,Z3118⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1574 u27 27),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2498,(R Z6409 u28 28),Z2498,Z2498⟩,⟨Z3359,Z7418,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3615,(R Z7633 u28 28),(R Z165 u12 12)⟩,⟨(R Z942 u27 27),(R Z4942 u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1827,(R Z5588 u100 100),Z1827,Z1827⟩,⟨Z2694,Z6867,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z364 71),Z3830,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1124,(R (R Z5051 u56 56) u120 120),Z1124,Z1124⟩,⟨(R u121 Z2117 121),(R Z5697 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2940 57),Z6988,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4163 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u91 Z1377 91),(R Z5224 u102 102),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u62 Z2368 62),(R Z5802 u107 107),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3205 126),(R Z7217 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4577 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u91 Z1598 91),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2542 121),Z6726,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3422,Z7481,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3430,Z7496,(R u1 Z4 1)⟩,⟨Z761,(R Z4594 u107 107),Z761,Z761⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5377 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z6735,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3642,(R Z7650 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z966 u84 84),(R Z4951 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1838,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1838,Z1838⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6876,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z369 71),Z3858,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,(R Z5059 u84 84),Z1129,Z1129⟩,⟨Z2143,(R (R (R Z5705 u56 56) u100 100) u120 120),Z2143,Z2143⟩,⟨(R u57 Z2945 57),(R Z6999 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u91 Z1385 91),(R Z5236 u102 102),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u126 Z2390 126),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7243,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3472,(R Z7524 u28 28),(R u65 Z23 65)⟩,⟨Z798,Z4666,Z798,Z798⟩,⟨Z1656,(R Z5407 u90 90),Z1656,Z1656⟩,⟨Z2619,Z6767,Z2619,Z2619⟩⟩,⟨⟨(R Z295 u102 102),Z3690,Z7725,(R Z295 u102 102)⟩,⟨Z1044,(R Z4995 u100 100),Z1044,Z1044⟩,⟨(R Z1945 u34 34),(R Z5621 u107 107),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2764,Z6897,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z428 65),Z3880,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R Z5102 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,(R Z5733 u102 102),Z2207,Z2207⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7054,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z657,(R (R Z4267 u90 90) u100 100),Z657,Z657⟩,⟨(R Z1470 u30 30),(R Z5268 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2437,(R (R Z5861 u56 56) u120 120),Z2437,Z2437⟩,⟨(R Z3261 u125 125),(R Z7297 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3528,Z7579,(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R (R Z4728 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1758 98),(R Z5536 u102 102),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2649,Z6804,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z320 71),Z3756,(R Z7762 u28 28),(R u71 Z320 71)⟩,⟨Z1076,(R Z5012 u107 107),Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R (R (R Z5654 u100 100) u102 102) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2816 126),Z6926,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4071,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1229 u84 84),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2259,(R (R (R Z5751 u56 56) u102 102) u120 120),Z2259,Z2259⟩,⟨(R u121 Z3055 121),Z7100,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z689,Z4431,Z689,Z689⟩,⟨(R u126 Z1536 126),Z5309,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2482,Z6031,Z2482,Z2482⟩,⟨Z3326,Z7378,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3589,Z7614,(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,(R Z4926 u102 102),Z909,Z909⟩,⟨Z1790,(R (R Z5569 u56 56) u120 120),Z1790,Z1790⟩,⟨Z2670,(R Z6839 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z337 7),Z3801,Z7844,(R u7 Z337 7)⟩,⟨Z1106,Z5038,Z1106,Z1106⟩,⟨(R Z2055 u56 56),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2869,Z6966,Z2869,Z2869⟩⟩,⟨⟨(R u76 Z581 76),Z4119,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R u109 Z2342 109) u125 125),(R (R Z5783 u56 56) u120 120),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7163,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4542 u56 56) u102 102) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1582,(R (R Z5356 u90 90) u100 100),Z1582,Z1582⟩,⟨Z2504,Z6574,Z2504,Z2504⟩,⟨Z3380,Z7437,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3446,Z7501,(R u1 Z9 1)⟩,⟨Z778,(R (R (R Z4610 u56 56) u107 107) u120 120),Z778,Z778⟩,⟨Z1637,(R (R Z5383 u90 90) u107 107),Z1637,Z1637⟩,⟨Z2582,Z6741,Z2582,Z2582⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3649,Z7683,(R u71 (R u65 Z221 65) 71)⟩,⟨Z976,Z4972,Z976,Z976⟩,⟨Z1871,(R Z5601 u102 102),Z1871,Z1871⟩,⟨Z2740,Z6884,Z2740,Z2740⟩⟩,⟨⟨(R u1 Z389 1),Z3862,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R Z5067 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2161 u34 34),(R Z5710 u102 102),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u121 Z2949 121),Z7018,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4191 u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u91 Z1389 91),(R Z5248 u100 100),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2407,(R Z5816 u107 107),Z2407,Z2407⟩,⟨(R Z3233 u64 64),(R Z7254 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3498,(R Z7529 u28 28),(R u65 Z27 65)⟩,⟨(R u76 Z802 76),(R (R Z4681 u56 56) u120 120),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u1 Z1672 1),(R Z5414 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z6782,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z304 7),Z3707,(R Z7736 u28 28),(R u7 Z304 7)⟩,⟨Z1051,(R (R (R Z4999 u56 56) u100 100) u120 120),Z1051,Z1051⟩,⟨(R u7 Z1981 7),Z5632,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2770 u125 125),Z6903,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z440,Z3885,Z440,Z440⟩,⟨(R u71 Z1175 71),(R (R Z5115 u84 84) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2213,(R Z5737 u102 102),Z2213,Z2213⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7063,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4291 u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1481,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1481,Z1481⟩,⟨Z2454,Z5868,Z2454,Z2454⟩,⟨(R u126 Z3294 126),Z7314,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3534,Z7586,(R u65 Z63 65)⟩,⟨(R u65 Z856 65),(R (R Z4910 u84 84) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u98 Z1762 98) u100 100),(R Z5540 u102 102),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨Z2656,Z6809,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z325 71),Z3762,Z7777,(R u71 Z325 71)⟩,⟨Z1083,Z5017,Z1083,Z1083⟩,⟨(R u71 Z2019 71),(R (R Z5659 u100 100) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2837,Z6939,Z2837,Z2837⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z4082,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5150 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u76 Z2284 76),(R Z5756 u107 107),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3092 u64 64),Z7111,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z699,(R (R Z4459 u56 56) u120 120),Z699,Z699⟩,⟨(R Z1547 u90 90),(R Z5327 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2487,Z6083,Z2487,Z2487⟩,⟨Z3337,Z7398,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3595,Z7622,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),Z4932,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1814 u100 100),(R (R Z5578 u56 56) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2680,(R Z6845 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z341 7),Z3817,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1112,Z5042,Z1112,Z1112⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5689 u100 100),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R Z2875 u120 120),Z6975,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4142 u84 84) u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u91 Z1369 91),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z5787 u56 56) u120 120),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R u62 Z3191 62),Z7170,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4552 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1588,(R (R Z5361 u90 90) u100 100),Z1588,Z1588⟩,⟨(R u57 Z2509 57),Z6713,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3386,(R Z7449 u28 28),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3452,(R Z7512 u28 28),(R u1 Z15 1)⟩,⟨(R u76 Z785 76),(R Z4616 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1643,(R (R Z5388 u90 90) u107 107),Z1643,Z1643⟩,⟨(R u98 Z2589 98),Z6746,(R u98 Z2589 98),(R u98 Z2589 98)⟩⟩,⟨⟨Z247,Z3663,(R Z7695 u28 28),Z247⟩,⟨Z983,(R (R Z4976 u56 56) u120 120),Z983,Z983⟩,⟨(R Z1897 u45 45),(R Z5607 u102 102),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2745,Z6888,Z2745,Z2745⟩⟩,⟨⟨(R u1 Z398 1),Z3868,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),(R Z5072 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u98 Z2173 98),(R (R (R Z5714 u56 56) u102 102) u120 120),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u121 Z2955 121),Z7025,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u109 Z632 109),Z4215,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u91 Z1393 91),(R Z5253 u100 100),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2418,(R (R Z5844 u56 56) u120 120),Z2418,Z2418⟩,⟨Z3245,Z7274,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,Z7550,(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R (R Z4699 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5510 u102 102),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2640,Z6789,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z309 7),Z3713,(R Z7750 u28 28),(R u7 Z309 7)⟩,⟨Z1058,(R (R Z5003 u102 102) u107 107),Z1058,Z1058⟩,⟨(R u7 Z1990 7),(R (R Z5640 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2780 62),Z6911,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z461 u12 12),Z3923,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1193,(R Z5125 u84 84),Z1193,Z1193⟩,⟨Z2244,(R Z5742 u102 102),Z2244,Z2244⟩,⟨(R u57 Z3020 57),Z7075,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z679,Z4371,Z679,Z679⟩,⟨Z1490,(R (R Z5295 u56 56) u120 120),Z1490,Z1490⟩,⟨Z2469,(R (R Z5872 u56 56) u120 120),Z2469,Z2469⟩,⟨(R Z3315 u120 120),Z7332,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3550,(R Z7592 u28 28),(R u65 Z67 65)⟩,⟨Z873,(R Z4915 u84 84),Z873,Z873⟩,⟨Z1766,(R (R Z5548 u56 56) u120 120),Z1766,Z1766⟩,⟨Z2660,Z6816,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z329 71),Z3778,Z7822,(R u71 Z329 71)⟩,⟨Z1095,(R Z5022 u107 107),Z1095,Z1095⟩,⟨Z2030,(R (R Z5663 u100 100) u107 107),Z2030,Z2030⟩,⟨(R Z2850 u56 56),Z6954,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z4094,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u57 Z1245 57),(R (R Z5158 u84 84) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u109 Z2325 109),(R Z5760 u107 107),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3105,(R Z7130 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z703,(R (R (R Z4501 u56 56) u100 100) u120 120),Z703,Z703⟩,⟨Z1557,(R (R Z5331 u90 90) u107 107),Z1557,Z1557⟩,⟨Z2491,Z6322,Z2491,Z2491⟩,⟨Z3353,Z7412,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3611,Z7627,(R Z162 u12 12)⟩,⟨Z921,(R Z4938 u90 90),Z921,Z921⟩,⟨Z1824,(R (R Z5585 u56 56) u120 120),Z1824,Z1824⟩,⟨(R Z2689 u56 56),Z6864,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z361 71),Z3823,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1118,Z5047,Z1118,Z1118⟩,⟨(R u57 Z2086 57),(R Z5694 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2935 57),(R Z6982 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4154 u84 84) u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u91 Z1374 91),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u62 Z2364 62),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3202 126),Z7203,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4564,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u91 Z1592 91),(R (R Z5367 u90 90) u102 102),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2535 121),Z6720,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3413,Z7470,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,Z7517,(R u65 Z19 65)⟩,⟨(R u76 Z791 76),Z4658,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1652,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1652,Z1652⟩,⟨(R u98 Z2602 98),Z6759,(R u98 Z2602 98),(R u98 Z2602 98)⟩⟩,⟨⟨Z270,Z3672,Z7714,Z270⟩,⟨(R Z994 u28 28),Z4985,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u109 Z1914 109),Z5615,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2755,Z6892,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z421 65),Z3876,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),Z2194,Z2194⟩,⟨(R u121 Z2962 121),Z7032,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z646,(R (R Z4243 u56 56) u120 120),Z646,Z646⟩,⟨(R u76 Z1439 76),(R Z5263 u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u109 Z2429 109),Z5852,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3257,Z7285,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z35,Z3519,(R Z7568 u28 28),Z35⟩,⟨(R u65 Z840 65),(R (R Z4722 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R (R (R Z5529 u56 56) u100 100) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,(R Z6796 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z316 7),Z3719,(R Z7755 u28 28),(R u7 Z316 7)⟩,⟨Z1072,(R Z5008 u102 102),Z1072,Z1072⟩,⟨(R u7 Z1996 7),(R (R Z5650 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2792 62),Z6920,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z473,Z4055,Z473,Z473⟩,⟨(R Z1206 u56 56),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2250,(R (R (R Z5747 u56 56) u102 102) u120 120),Z2250,Z2250⟩,⟨(R u57 Z3032 57),Z7088,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z683,(R Z4387 u107 107),Z683,Z683⟩,⟨(R Z1498 u125 125),Z5301,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2478 u64 64),(R Z5990 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3321,(R Z7356 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3566,(R Z7596 u28 28),(R u98 (R u65 Z71 65) 98)⟩,⟨Z879,(R Z4920 u84 84),Z879,Z879⟩,⟨Z1773,(R Z5555 u107 107),Z1773,Z1773⟩,⟨Z2664,Z6832,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z333 71),Z3789,Z7827,(R u71 Z333 71)⟩,⟨(R Z1102 u30 30),(R (R (R Z5026 u56 56) u107 107) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2048,(R Z5670 u100 100),Z2048,Z2048⟩,⟨Z2864,Z6960,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z577 76),Z4105,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u109 Z2332 109),Z5773,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3119,Z7153,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z710 7),(R Z4515 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1578 u27 27),(R Z5339 u90 90),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2500,(R Z6410 u28 28),Z2500,Z2500⟩,⟨Z3372,Z7421,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3616,Z7636,(R Z166 u12 12)⟩,⟨(R Z943 u27 27),(R Z4945 u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1828,(R (R Z5589 u100 100) u107 107),Z1828,Z1828⟩,⟨(R (R Z2713 u100 100) u120 120),Z6868,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z365 71),Z3833,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1125,Z5053,Z1125,Z1125⟩,⟨(R u121 Z2119 121),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2941 57),Z6990,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4172 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u91 Z1378 91),Z5231,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨(R u126 Z3206 126),Z7220,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4579 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1603,(R (R Z5371 u90 90) u102 102),Z1603,Z1603⟩,⟨(R u121 Z2544 121),Z6729,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3424,Z7484,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,Z7497,(R u1 Z5 1)⟩,⟨Z768,(R Z4595 u107 107),Z768,Z768⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2560,Z6737,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3644,Z7668,(R u7 (R u1 Z205 1) 7)⟩,⟨Z971,(R Z4968 u102 102),Z971,Z971⟩,⟨(R Z1839 u34 34),(R Z5596 u100 100),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6878,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z370 71),Z3859,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),(R (R Z5062 u84 84) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u34 34),(R (R (R Z5706 u56 56) u100 100) u120 120),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u57 Z2946 57),Z7004,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4182 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u91 Z1386 91),Z5237,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u126 Z2393 126),(R Z5813 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3211,(R Z7250 u28 28),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3475,(R Z7526 u28 28),(R u65 Z24 65)⟩,⟨Z799,Z4668,Z799,Z799⟩,⟨Z1657,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1657,Z1657⟩,⟨Z2620,Z6774,Z2620,Z2620⟩⟩,⟨⟨(R Z296 u102 102),Z3691,Z7727,(R Z296 u102 102)⟩,⟨Z1046,(R Z4996 u100 100),Z1046,Z1046⟩,⟨(R Z1949 u34 34),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R Z2766 u125 125),Z6898,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z3881,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R Z5108 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2209,(R Z5734 u102 102),Z2209,Z2209⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7055,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z663,(R (R Z4271 u90 90) u102 102),Z663,Z663⟩,⟨(R Z1471 u30 30),Z5271,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u109 Z2441 109),(R (R Z5863 u56 56) u120 120),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨(R Z3263 u125 125),Z7300,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3530,Z7581,(R u1 Z41 1)⟩,⟨(R u65 Z851 65),(R Z4904 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R u98 Z1759 98) u100 100) u102 102),(R Z5537 u102 102),(R (R (R u98 Z1759 98) u100 100) u102 102),(R (R (R u98 Z1759 98) u100 100) u102 102)⟩,⟨Z2651,Z6805,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z321 71),Z3757,(R Z7763 u28 28),(R u71 Z321 71)⟩,⟨Z1077,Z5014,Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R (R Z5656 u100 100) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2821 u102 102) u120 120),Z6932,(R (R Z2821 u102 102) u120 120),(R (R Z2821 u102 102) u120 120)⟩⟩,⟨⟨Z493,(R Z4075 u100 100),Z493,Z493⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5146 u84 84) u102 102),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2264 u12 12),(R Z5752 u102 102),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7102,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z692,Z4442,Z692,Z692⟩,⟨(R u126 Z1541 126),(R (R Z5310 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2484,Z6047,Z2484,Z2484⟩,⟨Z3327,Z7384,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3591,Z7615,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z4927,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1791,Z5573,Z1791,Z1791⟩,⟨Z2674,(R Z6841 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z338 7),Z3803,Z7848,(R u7 Z338 7)⟩,⟨Z1107,(R (R Z5039 u56 56) u120 120),Z1107,Z1107⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R Z5678 u100 100) u107 107),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R Z2872 u120 120),Z6969,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4127 u84 84) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1312 u28 28),(R Z5185 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R u109 Z2344 109) u125 125),Z5784,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7164,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4543 u56 56) u102 102) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1583,(R (R Z5357 u90 90) u100 100),Z1583,Z1583⟩,⟨Z2505,Z6639,Z2505,Z2505⟩,⟨Z3382,Z7442,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3447,(R Z7502 u28 28),(R u1 Z12 1)⟩,⟨(R Z779 u12 12),(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1640,(R (R Z5384 u90 90) u107 107),Z1640,Z1640⟩,⟨(R Z2584 u34 34),Z6743,(R Z2584 u34 34),(R Z2584 u34 34)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3651,(R Z7690 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z977,Z4973,Z977,Z977⟩,⟨(R Z1893 u45 45),(R Z5603 u102 102),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2741,Z6885,Z2741,Z2741⟩⟩,⟨⟨(R u1 Z392 1),Z3863,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R Z5069 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2162 u34 34),(R Z5711 u102 102),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u121 Z2951 121),Z7020,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z628,Z4199,Z628,Z628⟩,⟨(R u91 Z1390 91),(R (R Z5249 u100 100) u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2408,Z5839,Z2408,Z2408⟩,⟨(R Z3234 u64 64),(R Z7255 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,(R Z7530 u28 28),(R u65 Z28 65)⟩,⟨(R u76 Z803 76),(R (R Z4683 u56 56) u120 120),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1674 1),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2634,(R Z6783 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z305 7),Z3708,(R Z7737 u28 28),(R u7 Z305 7)⟩,⟨Z1053,(R Z5000 u100 100),Z1053,Z1053⟩,⟨(R u7 Z1984 7),(R (R Z5635 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2771 u125 125),Z6905,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z446,Z3886,Z446,Z446⟩,⟨Z1182,(R (R Z5116 u84 84) u102 102),Z1182,Z1182⟩,⟨Z2214,(R Z5738 u102 102),Z2214,Z2214⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7068,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1484,(R Z5283 u107 107),Z1484,Z1484⟩,⟨Z2459,(R (R Z5869 u56 56) u120 120),Z2459,Z2459⟩,⟨(R u126 Z3302 126),Z7320,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,(R Z7588 u28 28),(R u65 Z64 65)⟩,⟨Z859,(R Z4911 u84 84),Z859,Z859⟩,⟨(R (R u98 Z1763 98) u102 102),(R Z5541 u102 102),(R (R u98 Z1763 98) u102 102),(R (R u98 Z1763 98) u102 102)⟩,⟨Z2657,Z6811,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z326 71),Z3763,Z7780,(R u71 Z326 71)⟩,⟨Z1088,(R (R Z5018 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u71 Z2021 71),(R (R (R (R Z5660 u56 56) u100 100) u102 102) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2838,Z6941,Z2838,Z2838⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4083,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1235,(R Z5151 u84 84),Z1235,Z1235⟩,⟨(R u76 Z2287 76),(R Z5757 u107 107),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7113,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z700,Z4467,Z700,Z700⟩,⟨Z1553,(R (R Z5328 u90 90) u100 100),Z1553,Z1553⟩,⟨Z2488,Z6095,Z2488,Z2488⟩,⟨Z3341,Z7400,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3596,Z7623,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z915 u90 90),Z4933,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5581 u56 56) u120 120),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2681,(R Z6846 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z342 7),Z3818,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1113,Z5043,Z1113,Z1113⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R (R Z5690 u56 56) u100 100) u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z2876 u120 120),Z6976,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4144 u84 84) u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u91 Z1370 91),(R (R Z5197 u90 90) u102 102),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2348,Z5788,Z2348,Z2348⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7176,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4554 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1589,(R (R Z5363 u90 90) u102 102),Z1589,Z1589⟩,⟨(R u57 Z2512 57),Z6715,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3388,(R Z7451 u28 28),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3454,Z7513,(R u1 Z16 1)⟩,⟨Z787,(R Z4619 u107 107),Z787,Z787⟩,⟨Z1646,(R (R Z5389 u90 90) u107 107),Z1646,Z1646⟩,⟨Z2590,Z6749,Z2590,Z2590⟩⟩,⟨⟨Z267,Z3666,Z7698,Z267⟩,⟨Z986,(R Z4980 u102 102),Z986,Z986⟩,⟨(R u109 Z1908 109),(R Z5608 u107 107),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2746,Z6889,Z2746,Z2746⟩⟩,⟨⟨(R u1 Z402 1),Z3873,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1148 7),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u98 Z2177 98),(R Z5715 u102 102),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u121 Z2956 121),Z7028,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4219 u107 107),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R Z2423 u45 45),(R (R Z5847 u56 56) u120 120),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3254,Z7275,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,Z7557,(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R (R Z4700 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5515,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2642,Z6791,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z312 7),Z3715,(R Z7751 u28 28),(R u7 Z312 7)⟩,⟨Z1064,(R Z5005 u102 102),Z1064,Z1064⟩,⟨(R u7 Z1992 7),(R (R Z5644 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2781 62),Z6912,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z462 u12 12),(R Z3939 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1199,(R (R Z5128 u84 84) u100 100),Z1199,Z1199⟩,⟨Z2245,(R Z5743 u102 102),Z2245,Z2245⟩,⟨(R u57 Z3021 57),Z7077,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z680,(R Z4375 u100 100),Z680,Z680⟩,⟨(R Z1495 u125 125),Z5296,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2472,Z5957,Z2472,Z2472⟩,⟨Z3317,(R Z7333 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3551,(R Z7593 u28 28),(R u98 (R u65 Z68 65) 98)⟩,⟨Z875,(R Z4917 u84 84),Z875,Z875⟩,⟨Z1767,Z5549,Z1767,Z1767⟩,⟨Z2661,Z6817,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z330 71),Z3780,Z7823,(R u71 Z330 71)⟩,⟨(R Z1097 u30 30),(R Z5023 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2035,(R Z5665 u100 100),Z2035,Z2035⟩,⟨Z2851,Z6955,Z2851,Z2851⟩⟩,⟨⟨(R u76 Z573 76),Z4095,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1253 57),(R (R Z5161 u84 84) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u109 Z2326 109),Z5768,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3114,(R Z7132 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z704,(R (R (R Z4502 u56 56) u100 100) u120 120),Z704,Z704⟩,⟨Z1563,(R Z5334 u90 90),Z1563,Z1563⟩,⟨Z2495,Z6359,Z2495,Z2495⟩,⟨Z3355,(R Z7413 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3613,Z7628,(R Z163 u12 12)⟩,⟨(R Z938 u27 27),(R Z4939 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1825,Z5586,Z1825,Z1825⟩,⟨Z2690,Z6865,Z2690,Z2690⟩⟩,⟨⟨(R u71 Z362 71),Z3824,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1121,(R (R Z5048 u56 56) u120 120),Z1121,Z1121⟩,⟨(R u57 Z2099 57),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2938 57),Z6985,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4155 u84 84) u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u91 Z1375 91),(R Z5206 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u62 Z2365 62),(R Z5800 u107 107),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3203 126),Z7204,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4567,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1594,(R (R Z5368 u90 90) u102 102),Z1594,Z1594⟩,⟨(R u121 Z2538 121),(R Z6721 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3415,Z7472,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3469,Z7518,(R u65 Z20 65)⟩,⟨(R u76 Z795 76),(R (R Z4662 u56 56) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1653,(R Z5402 u90 90),Z1653,Z1653⟩,⟨(R u98 Z2605 98),Z6760,(R u98 Z2605 98),(R u98 Z2605 98)⟩⟩,⟨⟨Z287,Z3675,Z7715,Z287⟩,⟨Z1023,Z4987,Z1023,Z1023⟩,⟨(R Z1920 u102 102),Z5616,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2757,Z6894,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z422 65),Z3877,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2196,(R (R Z5723 u102 102) u107 107),Z2196,Z2196⟩,⟨(R u121 Z2963 121),Z7036,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z652,Z4251,Z652,Z652⟩,⟨Z1447,(R (R (R Z5265 u56 56) u102 102) u120 120),Z1447,Z1447⟩,⟨(R u109 Z2430 109),(R (R Z5854 u56 56) u120 120),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨(R Z3258 u125 125),Z7293,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3521,Z7571,(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R (R Z4723 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R Z5532 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,Z6799,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z317 7),Z3722,(R Z7759 u28 28),(R u7 Z317 7)⟩,⟨Z1073,(R (R (R Z5009 u56 56) u102 102) u120 120),Z1073,Z1073⟩,⟨(R u7 Z1997 7),(R (R Z5651 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2795 u56 56),(R Z6922 u28 28),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4057 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1207 u56 56),(R (R Z5138 u84 84) u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2253,(R Z5748 u102 102),Z2253,Z2253⟩,⟨(R u121 Z3045 121),Z7090,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z684,Z4399,Z684,Z684⟩,⟨(R Z1499 u125 125),Z5302,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2479 u64 64),Z6015,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3322,(R Z7357 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3568,Z7603,Z88⟩,⟨Z882,(R Z4921 u90 90),Z882,Z882⟩,⟨Z1787,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1787,Z1787⟩,⟨Z2665,Z6834,Z2665,Z2665⟩⟩,⟨⟨Z334,Z3793,Z7828,Z334⟩,⟨Z1103,(R Z5027 u107 107),Z1103,Z1103⟩,⟨Z2052,(R Z5671 u100 100),Z2052,Z2052⟩,⟨Z2865,(R Z6961 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4111 u56 56) u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1279 121),(R Z5176 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 Z2334 109),(R (R Z5776 u56 56) u120 120),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3120,Z7154,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z713 7),(R Z4527 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1579 u27 27),(R (R Z5341 u90 90) u102 102),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2501,(R Z6411 u28 28),Z2501,Z2501⟩,⟨Z3373,Z7427,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3618,Z7639,(R u76 Z178 76)⟩,⟨(R u91 Z954 91),(R Z4946 u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1835,(R Z5591 u100 100),Z1835,Z1835⟩,⟨(R (R Z2714 u84 84) u120 120),Z6869,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z366 71),Z3835,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1126,(R (R Z5054 u56 56) u120 120),Z1126,Z1126⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R (R Z5702 u56 56) u100 100) u120 120),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2942 57),(R Z6994 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4176 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u91 Z1379 91),(R (R Z5232 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z5806 u107 107),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨(R u126 Z3207 126),Z7222,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4580 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,(R (R Z5372 u90 90) u102 102),Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z6731,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3425,Z7490,Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3443,Z7499,(R u1 Z6 1)⟩,⟨Z773,(R Z4596 u107 107),Z773,Z773⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5380 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2567,(R Z6738 u28 28),Z2567,Z2567⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3645,Z7672,(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,Z4969,Z973,Z973⟩,⟨Z1843,(R Z5598 u102 102),Z1843,Z1843⟩,⟨Z2719,Z6879,Z2719,Z2719⟩⟩,⟨⟨Z386,Z3860,Z386,Z386⟩,⟨(R u7 Z1135 7),(R Z5063 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2159,(R Z5707 u100 100),Z2159,Z2159⟩,⟨(R u57 Z2947 57),Z7016,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,(R Z4186 u84 84),Z599,Z599⟩,⟨(R u91 Z1387 91),(R Z5238 u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2401,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2401,Z2401⟩,⟨Z3231,(R Z7252 u28 28),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3489,(R Z7527 u28 28),(R u65 Z25 65)⟩,⟨Z800,Z4670,Z800,Z800⟩,⟨Z1658,(R Z5411 u90 90),Z1658,Z1658⟩,⟨Z2623,Z6779,Z2623,Z2623⟩⟩,⟨⟨(R Z297 u102 102),Z3694,Z7728,(R Z297 u102 102)⟩,⟨Z1047,(R Z4997 u100 100),Z1047,Z1047⟩,⟨(R Z1950 u34 34),(R Z5623 u107 107),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2767 u125 125),Z6899,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z3882,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2210,(R (R (R Z5735 u56 56) u102 102) u120 120),Z2210,Z2210⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7058 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z665,(R Z4275 u90 90),Z665,Z665⟩,⟨(R Z1472 u30 30),Z5273,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u109 Z2443 109),(R (R Z5866 u56 56) u120 120),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨(R u126 Z3291 126),Z7301,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3531,Z7583,(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R Z4907 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R u98 Z1760 98) u100 100) u102 102),(R Z5538 u102 102),(R (R (R u98 Z1760 98) u100 100) u102 102),(R (R (R u98 Z1760 98) u100 100) u102 102)⟩,⟨Z2652,Z6807,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z322 71),Z3759,(R Z7764 u28 28),(R u71 Z322 71)⟩,⟨Z1079,Z5015,Z1079,Z1079⟩,⟨(R u71 Z2016 71),(R (R Z5657 u100 100) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2825,Z6933,Z2825,Z2825⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4079 u102 102),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5147 u84 84) u102 102),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2280,(R Z5754 u107 107),Z2280,Z2280⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7105,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z693,Z4443,Z693,Z693⟩,⟨(R u126 Z1542 126),(R (R Z5311 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2485,Z6059,Z2485,Z2485⟩,⟨Z3328,Z7385,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3593,Z7616,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4928 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1803,(R (R Z5574 u56 56) u120 120),Z1803,Z1803⟩,⟨Z2675,(R Z6843 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z339 7),Z3805,Z7851,(R u7 Z339 7)⟩,⟨Z1108,Z5040,Z1108,Z1108⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5679 u100 100) u107 107),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2873 u120 120),Z6970,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4136 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5187 u56 56) u84 84) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5785,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R u62 Z3181 62),Z7165,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4544 u56 56) u102 102) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u91 Z1585 91),(R (R Z5358 u90 90) u100 100),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2506,Z6675,Z2506,Z2506⟩,⟨Z3384,(R Z7446 u28 28),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3449,Z7508,(R u1 Z13 1)⟩,⟨(R Z780 u12 12),(R (R (R Z4612 u56 56) u107 107) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1641,(R (R Z5385 u90 90) u107 107),Z1641,Z1641⟩,⟨(R Z2585 u34 34),Z6744,(R Z2585 u34 34),(R Z2585 u34 34)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3656,(R Z7692 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z980,Z4974,Z980,Z980⟩,⟨Z1894,(R Z5604 u102 102),Z1894,Z1894⟩,⟨Z2743,Z6886,Z2743,Z2743⟩⟩,⟨⟨(R u1 Z395 1),Z3864,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u98 Z2164 98),(R Z5712 u102 102),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u121 Z2952 121),Z7021,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4207 u100 100),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u91 Z1391 91),(R Z5251 u100 100),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2409,(R (R Z5840 u56 56) u120 120),Z2409,Z2409⟩,⟨(R Z3235 u64 64),Z7260,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,Z7547,(R u65 Z29 65)⟩,⟨Z808,(R (R Z4684 u56 56) u120 120),Z808,Z808⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2635,Z6786,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z306 7),Z3710,(R Z7748 u28 28),(R u7 Z306 7)⟩,⟨Z1054,(R Z5001 u100 100),Z1054,Z1054⟩,⟨(R u7 Z1986 7),Z5636,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2772,Z6906,Z2772,Z2772⟩⟩,⟨⟨Z457,Z3899,Z457,Z457⟩,⟨Z1184,(R (R Z5118 u84 84) u107 107),Z1184,Z1184⟩,⟨Z2242,(R (R (R Z5740 u56 56) u102 102) u120 120),Z2242,Z2242⟩,⟨Z3018,Z7069,Z3018,Z3018⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1485,(R Z5284 u107 107),Z1485,Z1485⟩,⟨Z2461,(R (R Z5870 u56 56) u120 120),Z2461,Z2461⟩,⟨(R u126 Z3303 126),(R Z7322 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3546,(R Z7590 u28 28),(R u98 (R u65 Z65 65) 98)⟩,⟨Z864,(R (R Z4912 u84 84) u107 107),Z864,Z864⟩,⟨(R (R (R u98 Z1764 98) u100 100) u102 102),Z5545,(R (R (R u98 Z1764 98) u100 100) u102 102),(R (R (R u98 Z1764 98) u100 100) u102 102)⟩,⟨Z2658,Z6813,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z327 71),Z3764,Z7787,(R u71 Z327 71)⟩,⟨Z1089,Z5019,Z1089,Z1089⟩,⟨(R u71 Z2022 71),(R (R Z5661 u100 100) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2842,Z6948,Z2842,Z2842⟩⟩,⟨⟨(R Z519 u27 27),(R Z4086 u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u57 Z1242 57),(R Z5153 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R (R Z5758 u56 56) u107 107) u120 120),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7121,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z701,(R Z4475 u100 100),Z701,Z701⟩,⟨Z1555,(R (R Z5329 u90 90) u102 102),Z1555,Z1555⟩,⟨Z2489,Z6142,Z2489,Z2489⟩,⟨Z3351,Z7404,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3609,Z7625,Z141⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4934 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),Z5583,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2682,(R Z6847 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z343 7),Z3821,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,(R (R Z5044 u56 56) u120 120),Z1114,Z1114⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z5691 u100 100),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨Z2877,Z6978,Z2877,Z2877⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4146 u84 84) u102 102),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u91 Z1372 91),(R Z5201 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 Z2360 62),(R Z5796 u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3200 126),Z7195,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4555 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u91 Z1590 91),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2518 57),Z6716,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3390,Z7454,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3455,Z7515,(R u1 Z17 1)⟩,⟨Z788,Z4650,Z788,Z788⟩,⟨Z1649,(R Z5397 u90 90),Z1649,Z1649⟩,⟨(R u98 Z2596 98),(R Z6754 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩⟩,⟨⟨Z268,Z3668,Z7703,Z268⟩,⟨Z989,Z4981,Z989,Z989⟩,⟨Z1909,Z5610,Z1909,Z1909⟩,⟨Z2748,Z6890,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z415 65),Z3874,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u98 Z2180 98),(R Z5716 u102 102),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u121 Z2957 121),Z7029,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u109 Z641 109),Z4231,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u91 Z1427 91),(R Z5256 u100 100),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2425 u45 45),(R (R Z5850 u56 56) u120 120),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3255,Z7276,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3512,Z7559,(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R (R Z4711 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R (R Z5518 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2643,Z6793,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z314 7),Z3716,(R Z7752 u28 28),(R u7 Z314 7)⟩,⟨Z1067,(R Z5006 u102 102),Z1067,Z1067⟩,⟨(R u7 Z1993 7),(R (R Z5647 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2789 62),Z6918,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u76 Z467 76),Z3947,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1203,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1203,Z1203⟩,⟨Z2247,(R (R (R Z5744 u56 56) u102 102) u120 120),Z2247,Z2247⟩,⟨(R u57 Z3029 57),Z7083,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z681,(R Z4379 u102 102),Z681,Z681⟩,⟨(R Z1496 u125 125),Z5297,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2475 u64 64),Z5958,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3318,Z7337,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,(R Z7594 u28 28),(R u65 Z69 65)⟩,⟨Z877,(R (R (R Z4918 u56 56) u84 84) u120 120),Z877,Z877⟩,⟨Z1768,Z5550,Z1768,Z1768⟩,⟨Z2662,(R Z6829 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z331 71),Z3782,Z7825,(R u71 Z331 71)⟩,⟨(R Z1098 u30 30),(R Z5024 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2041,(R Z5666 u100 100),Z2041,Z2041⟩,⟨Z2862,Z6957,Z2862,Z2862⟩⟩,⟨⟨(R u76 Z574 76),Z4097,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u109 Z2328 109),(R (R Z5771 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3117,(R Z7135 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z705,(R (R (R Z4503 u56 56) u100 100) u120 120),Z705,Z705⟩,⟨Z1569,(R Z5336 u90 90),Z1569,Z1569⟩,⟨Z2497,Z6387,Z2497,Z2497⟩,⟨Z3357,Z7416,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z164,Z3614,Z7632,Z164⟩,⟨Z940,(R (R Z4941 u90 90) u102 102),Z940,Z940⟩,⟨Z1826,(R (R Z5587 u100 100) u102 102),Z1826,Z1826⟩,⟨(R Z2691 u56 56),Z6866,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z363 71),Z3825,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1123,Z5050,Z1123,Z1123⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5696 u100 100),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2939 57),Z6986,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4162 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u91 Z1376 91),(R Z5207 u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u62 Z2367 62),(R Z5801 u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3204 126),Z7210,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4575,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u91 Z1597 91),(R (R Z5369 u90 90) u102 102),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2541 121),Z6724,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3418,Z7479,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,Z7520,(R u65 Z21 65)⟩,⟨(R u76 Z796 76),(R (R Z4663 u56 56) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1654,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1654,Z1654⟩,⟨Z2608,Z6761,Z2608,Z2608⟩⟩,⟨⟨Z290,Z3677,Z7716,Z290⟩,⟨Z1032,Z4990,Z1032,Z1032⟩,⟨Z1928,(R Z5618 u107 107),Z1928,Z1928⟩,⟨Z2758,Z6895,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z424 65),Z3878,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2198,(R (R Z5724 u102 102) u107 107),Z2198,Z2198⟩,⟨(R (R u121 Z2964 121) u125 125),Z7046,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z653,(R Z4259 u90 90),Z653,Z653⟩,⟨Z1461,(R Z5266 u102 102),Z1461,Z1461⟩,⟨(R u109 Z2431 109),(R (R Z5857 u56 56) u120 120),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨(R Z3259 u125 125),Z7294,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3522,Z7577,(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R (R Z4724 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),(R (R Z5533 u102 102) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,Z6801,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z318 71),Z3729,(R Z7760 u28 28),(R u71 Z318 71)⟩,⟨Z1074,(R Z5010 u102 102),Z1074,Z1074⟩,⟨(R u71 Z2007 71),Z5652,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2803 126),Z6923,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4059 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1210,(R (R Z5141 u84 84) u102 102),Z1210,Z1210⟩,⟨Z2254,(R Z5749 u102 102),Z2254,Z2254⟩,⟨(R u121 Z3046 121),Z7096,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z686,(R (R Z4411 u56 56) u120 120),Z686,Z686⟩,⟨(R u126 Z1530 126),(R (R Z5304 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2480 u64 64),Z6029,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3323,Z7364,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3569,Z7612,(R u7 (R u1 Z89 1) 7)⟩,⟨Z887,Z4923,Z887,Z887⟩,⟨Z1788,(R Z5557 u107 107),Z1788,Z1788⟩,⟨Z2666,Z6835,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z335 7),Z3795,Z7832,(R u7 Z335 7)⟩,⟨Z1104,(R Z5028 u107 107),Z1104,Z1104⟩,⟨(R Z2053 u56 56),(R (R Z5673 u100 100) u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2866,Z6964,Z2866,Z2866⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4112 u56 56) u120 120),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1280 121),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u109 Z2336 109),Z5778,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3121,Z7155,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z714 7),(R Z4531 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u91 Z1580 91),(R (R Z5343 u90 90) u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2502,Z6422,Z2502,Z2502⟩,⟨Z3375,Z7428,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3619,Z7641,(R (R Z190 u84 84) u100 100)⟩,⟨(R u91 Z958 91),(R Z4947 u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1836,(R Z5593 u100 100),Z1836,Z1836⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6874,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z367 71),Z3840,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1127,(R (R Z5055 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5703 u100 100),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2943 57),(R Z6995 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u91 Z1381 91),Z5234,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨(R u126 Z3208 126),Z7227,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4584,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,(R Z5375 u90 90),Z1614,Z1614⟩,⟨(R u121 Z2548 121),Z6732,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3427,(R Z7491 u28 28),Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39176 ok39176)
