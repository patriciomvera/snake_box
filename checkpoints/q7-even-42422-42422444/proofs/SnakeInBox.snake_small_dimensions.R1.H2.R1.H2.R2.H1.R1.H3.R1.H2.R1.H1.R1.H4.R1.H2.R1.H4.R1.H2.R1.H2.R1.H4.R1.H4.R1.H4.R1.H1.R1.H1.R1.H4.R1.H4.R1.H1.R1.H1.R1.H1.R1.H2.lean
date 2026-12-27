import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s37476 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178813) (lf 972870989006585892) (lf 90117)) (node (lf 3422871587) (lf 1144034160575987723) (lf 3422871587) (lf 3422871587)) (node (lf 117111747289221) (lf 7822239241346715402292) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 1103492970386636836) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3342697) (lf 118760812396592) (lf 42334217805837)) (node (lf 26941055131685) (lf 9371864807339775852568) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 9150503894947532996662) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574767) (lf 5460866824533992112136) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1220629) (lf 94567060045852) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319140) (lf 918834384642424860) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14698569923) (lf 9150593984532266614870) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 936849886958714892) (lf 8523800631) (lf 8523800631))) (node (node (lf 119309428007061) (lf 1026919680147488820) (lf 119309428007061) (lf 119309428007061)) (node (lf 1432179319744348190) (lf 1144046255204073500) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1558295504352788506) (lf 1103489669972656136) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178761) (lf 720658410059857942) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335431) (lf 3342663) (lf 101166210220070) (lf 1335431)) (node (lf 11611185315) (lf 1117019160485757030) (lf 11611185315) (lf 11611185315)) (node (lf 127008023044291) (lf 8855355988668131672116) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029942616103) (lf 1103496269324222506) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385055) (lf 3424627) (lf 936857586492899398) (lf 385055)) (node (lf 129753983303844) (lf 8855419023669752184856) (lf 129753983303844) (lf 129753983303844)) (node (lf 7449862223) (lf 9371972910223507357750) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762097385646) (lf 7305658325498614562824) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117110136316053) (lf 123154362794012) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015777091751) (lf 1035940071326973980) (lf 105015777091751) (lf 105015777091751)) (node (lf 9002984002601856041108) (lf 8486529214475047567450) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206716307161192) (lf 5903633724897170210836) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14698111123) (lf 918834384642424843) (lf 14698111123) (lf 14698111123)) (node (lf 12819308705) (lf 8412535047308448284716) (lf 12819308705) (lf 12819308705)) (node (lf 53332690034775) (lf 1103496267310956556) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293455) (lf 909828289865531414) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 909818391173873702) (lf 9463472261)) (node (lf 1368103) (lf 1035911484024258584) (lf 1368103) (lf 1368103)) (node (lf 118760544960648) (lf 963869283418030132) (lf 118760544960648) (lf 118760544960648)) (node (lf 1108016365720846502) (lf 134704134553680) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1140957193) (lf 3383707) (lf 7453376422963449479230) (lf 1140957193)) (node (lf 16040452267) (lf 9371981900930087698456) (lf 16040452267) (lf 16040452267)) (node (lf 12396716473473078771728) (lf 9371909871923351961676) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1153054011731837136) (lf 7010429357724455305228) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 118207768879251) (lf 139646432673799) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639157) (lf 1026938369496236060) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 1080987063388291168) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089087) (lf 7305658332095684329492) (lf 2089087) (lf 2089087))) (node (node (lf 6375612447) (lf 963882476215304203) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 8486457131592242069548) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 134700107366420) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293467) (lf 972891878788300822) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1368199) (lf 3440993) (lf 7453376411968333201450) (lf 1368199)) (node (lf 11208532105) (lf 7822230218754297856024) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921869) (lf 9371954894725486215220) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630361895557480490) (lf 134704671539270) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 936836693155217544) (lf 918817891967762443) (lf 8781587036667273412678) (lf 936836693155217544)) (node (lf 1482931) (lf 94565113888796) (lf 1482931) (lf 1482931)) (node (lf 1728595) (lf 9150611997831264501844) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 7305631306099873546252) (lf 2023603) (lf 2023603))) (node (node (lf 1261025489527685140) (lf 1116987273641295883) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16711622809) (lf 1080987063388209180) (lf 16711622809) (lf 16711622809)) (node (lf 136903762043033) (lf 9150666050922397696102) (lf 136903762043033) (lf 136903762043033)) (node (lf 2105593) (lf 7453376399873705295892) (lf 2105593) (lf 2105593))) (node (node (lf 53328528777233) (lf 1144030862041055243) (lf 53328528777233) (lf 53328528777233)) (node (lf 11953868503918561476612) (lf 9150593961442522431532) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1153045214162190496) (lf 134700509937690) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3309867) (lf 972891879056736282) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3309887) (lf 891813892295540772) (lf 155659)) (node (lf 12013838499) (lf 1117015860944044043) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 8486322028001467220020) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 1103512761596231716) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81000834017453136398098442) (lf 3457387) (lf 130856380121136) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 8855392002071987912728) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 8412679167994082541622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332299202606) (lf 666607517949919240) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46731190542357) (lf 100064618266652) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296204436) (lf 1008906378532012060) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 46734814781461) (lf 9371972927815693402198) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114800375) (lf 7305793435686459179020) (lf 17114800375) (lf 17114800375))) (node (node (lf 119309428007049) (lf 98963160465415) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564831) (lf 7822230229749414133804) (lf 1564831) (lf 1564831)) (node (lf 120960977617098) (lf 134704671031304) (lf 120960977617098) (lf 120960977617098)) (node (lf 3293449) (lf 828753600967917590) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3375437) (lf 891813892429758502) (lf 1597603)) (node (lf 125905692565667) (lf 136347495776267) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564253893) (lf 8043735278220454035508) (lf 14564253893) (lf 14564253893)) (node (lf 56631493189671) (lf 16443179056) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187975) (lf 3252619) (lf 936859785516154954) (lf 1187975)) (node (lf 3288719403) (lf 8486511163792654336024) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 1080963973644107830) (lf 13893198023) (lf 13893198023)) (node (lf 62129856913457) (lf 101164197330952) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954862087250813074) (lf 125351036682251) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135802102669463) (lf 1144026463994478620) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641470535) (lf 9371972930014716657754) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153058410315284696) (lf 7674521155976508391444) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 2214830107) (lf 981884783385329718) (lf 2214830107) (lf 2214830107)) (node (lf 12752191648) (lf 9150404810258172526636) (lf 12752191648) (lf 12752191648)) (node (lf 69825498701911) (lf 1103464382010146836) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 101165136936982) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 118758396723238) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 1143997876691763224) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 8265123228703135580212) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 134706147819630) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731785) (lf 3506559) (lf 118760007254078) (lf 2214731785)) (node (lf 1369121227842879504) (lf 9150666008041444212760) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16174948559) (lf 8855464088253328293964) (lf 16174948559) (lf 16174948559)) (node (lf 974931) (lf 7674512144379207122956) (lf 974931) (lf 974931))) (node (node (lf 118209782145171) (lf 810742494416699403) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639129) (lf 1117010363385823260) (lf 12416639129) (lf 12416639129)) (node (lf 1108004270019068054) (lf 9372026976508780085344) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1720444884563509310) (lf 972870987932844052) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 4228112407) (lf 112157300195339) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 9371900847131911159852) (lf 14161600707) (lf 14161600707)) (node (lf 193520556703776) (lf 1103473178237517846) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178785) (lf 118757322981398) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9739988966106397196292) (lf 3539297) (lf 972888581595545642) (lf 9739988966106397196292)) (node (lf 12349391012) (lf 8486313005409049673752) (lf 12349391012) (lf 12349391012)) (node (lf 1495239061920104460) (lf 9150611980239078457396) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175177901) (lf 1103496271471706186) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812127763) (lf 963853892201398296) (lf 1071965570348073030) (lf 1812127763)) (node (lf 12282388643) (lf 819754091852234780) (lf 12282388643) (lf 12282388643)) (node (lf 5704933395) (lf 9150621005030519259220) (lf 5704933395) (lf 5704933395)) (node (lf 1108019663920054450) (lf 828753600296828940) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 88520954929301) (lf 918833289090400308) (lf 88520954929301) (lf 88520954929301)) (node (lf 12013887643) (lf 125351439925276) (lf 12013887643) (lf 12013887643)) (node (lf 16711885013) (lf 1144046255204073578) (lf 16711885013) (lf 16711885013)) (node (lf 3162371) (lf 972888580119150612) (lf 3162371) (lf 3162371))) (node (node (lf 10625756950164884652048) (lf 1035945571099918422) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14295802051) (lf 9150611975841031946284) (lf 14295802051) (lf 14295802051)) (node (lf 7181475939) (lf 134700912214048) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 972870988738150432) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548883) (lf 3195205) (lf 7674737337554715590692) (lf 548883)) (node (lf 15235113123) (lf 1035953265466703883) (lf 15235113123) (lf 15235113123)) (node (lf 12027736550504384708614) (lf 9371765743541136310324) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1099008066820260036) (lf 1103496269055787046) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 94567664820356) (lf 3285391) (lf 936853188446388286) (lf 94567664820356)) (node (lf 3288702989) (lf 8265105198911463276568) (lf 3288702989) (lf 3288702989)) (node (lf 5436465223) (lf 9150548930943806783542) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735759) (lf 7674521149379438624776) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801122309) (lf 112155286536203) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307581975) (lf 1080963973643681820) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531270608053633044) (lf 1144031961552863318) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114783975) (lf 972886380558991372) (lf 17114783975) (lf 17114783975))) (node (node (lf 7969822190145161576584) (lf 1080962875676033076) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325175) (lf 8412526040109193527340) (lf 17114325175) (lf 17114325175)) (node (lf 120410617757850) (lf 1103464381473275916) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244301) (lf 747680007824130070) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 101166210596902) (lf 1409359877)) (node (lf 15369347237) (lf 774702701744455704) (lf 15369347237) (lf 15369347237)) (node (lf 14564253833) (lf 954862084163272756) (lf 14564253833) (lf 14564253833)) (node (lf 131407143526599) (lf 134704133701680) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302663) (lf 3449251) (lf 114361558089808) (lf 1302663)) (node (lf 3154468903) (lf 8486529178191163850776) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434573) (lf 9372026953419035902006) (lf 62127843434573) (lf 62127843434573)) (node (lf 1657386792662138928) (lf 5534689831825006821388) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1237015) (lf 9060565020) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 1026937269984591900) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856248672326) (lf 1144034160576118874) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153058410180837560) (lf 6125039689778361270292) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 18143888187405) (lf 1035927976698888203) (lf 18143888187405) (lf 18143888187405)) (node (lf 17181376672) (lf 8265060173910305767468) (lf 17181376672) (lf 17181376672)) (node (lf 69825364451415) (lf 134700106907668) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326231) (lf 7674737329858134196246) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3440987) (lf 891806189405732906) (lf 13221798021)) (node (lf 11745419427) (lf 7895981166252251250712) (lf 11745419427) (lf 11745419427)) (node (lf 120410416439491) (lf 8855419039062914973748) (lf 120410416439491) (lf 120410416439491)) (node (lf 66528037642341) (lf 134702925856830) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5436088337) (lf 136348502523915) (lf 1071975471724216388) (lf 5436088337)) (node (lf 1369155862660497424) (lf 819749693805658140) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 132506252353741) (lf 1117004865827848268) (lf 132506252353741) (lf 132506252353741)) (node (lf 679987) (lf 8781316788803793485836) (lf 679987) (lf 679987))) (node (node (lf 7896026202252887867526) (lf 918828887084204043) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515701) (lf 1035947767908483100) (lf 1515701) (lf 1515701)) (node (lf 123709622509781) (lf 9371981942711529554020) (lf 123709622509781) (lf 123709622509781)) (node (lf 140754603131070) (lf 81370840170516) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 10805829783) (lf 963886877550231636) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 8855401020266358947884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345441489) (lf 1103486372377247766) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162407) (lf 972865490777276442) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122437) (lf 3457381) (lf 1071975469979385898) (lf 1122437)) (node (lf 12349374600) (lf 9371756720948718764056) (lf 12349374600) (lf 12349374600)) (node (lf 121510062301387) (lf 9150620987438333214772) (lf 121510062301387) (lf 121510062301387)) (node (lf 1080994217999302828) (lf 134704133898320) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12013707411) (lf 1035911486239457304) (lf 8781587038866296668234) (lf 12013707411)) (node (lf 1482805) (lf 981883680853491740) (lf 1482805) (lf 1482805)) (node (lf 6107586579) (lf 9372026969911710318676) (lf 6107586579) (lf 6107586579)) (node (lf 2007221) (lf 7305676342096147333132) (lf 2007221) (lf 2007221))) (node (node (lf 101715631349911) (lf 963869285364187188) (lf 101715631349911) (lf 101715631349911)) (node (lf 11946770586) (lf 126450951569436) (lf 11946770586) (lf 11946770586)) (node (lf 15101272217) (lf 1103463281693196296) (lf 15101272217) (lf 15101272217)) (node (lf 3252619) (lf 8781587009179482718228) (lf 3252619) (lf 3252619))) (node (node (lf 10805780625) (lf 1144031962157006934) (lf 10805780625) (lf 10805780625)) (node (lf 125908377182403) (lf 9150620983040286703660) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181459523) (lf 134704671227936) (lf 7181459523) (lf 7181459523)) (node (lf 3375413) (lf 7674737335355692335136) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 118758262505508) (lf 1204357)) (node (lf 55528894341157) (lf 1144039658134208523) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503777987) (lf 8265060178308352278580) (lf 15503777987) (lf 15503777987)) (node (lf 1099008066820014244) (lf 1103512761730449446) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 112161729912964) (lf 3457393) (lf 936856486981271620) (lf 112161729912964)) (node (lf 130303739125925) (lf 8855401009271242670104) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989323) (lf 9150593966940080570422) (lf 6375989323) (lf 6375989323)) (node (lf 1144046262788341966) (lf 7674566185375712411656) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 117108257235091) (lf 117653515763723) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512780695877238806) (lf 963882476215304220) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311307415701) (lf 8412724223781565628506) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 909804097522712588) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590831888008332066826) (lf 1116991671687872523) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292319) (lf 9150395803058917769260) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 134699570036748) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 891795194289455126) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 7674737338654227218470) (lf 2483134469)) (node (lf 125906229502117) (lf 963853888912588824) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564335753) (lf 8043744285419708792884) (lf 14564335753) (lf 14564335753)) (node (lf 135805726941351) (lf 134706147213360) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695903) (lf 3187075) (lf 130856380727406) (lf 1695903)) (node (lf 7449468967) (lf 9371972893730832941080) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418129) (lf 8412679180088710447180) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363537) (lf 6124985642184786214924) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 47832447049751) (lf 131948911755275) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 1117009263874179100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 1026943867457142880) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007277) (lf 972865490374623252) (lf 2007277) (lf 2007277))) (node (node (lf 1302559) (lf 1116992772206690358) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 8855355984270085161004) (lf 5033746499) (lf 5033746499)) (node (lf 105784551419033653416149022) (lf 1103490770289606676) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162395) (lf 8781541974282720559126) (lf 3162395) (lf 3162395)))) (node (node (node (lf 319495) (lf 3318163) (lf 936849888971980842) (lf 319495)) (node (lf 15503581351) (lf 8855211858086892765208) (lf 15503581351) (lf 15503581351)) (node (lf 119860459299010) (lf 8486511179185817124916) (lf 119860459299010) (lf 119860459299010)) (node (lf 58830516477995) (lf 134703328510020) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14026940557) (lf 774702701744422923) (lf 909835983359918150) (lf 14026940557)) (node (lf 3557187619) (lf 981879282806915100) (lf 3557187619) (lf 3557187619)) (node (lf 15101206673) (lf 9150548947436481200212) (lf 15101206673) (lf 15101206673)) (node (lf 2007251) (lf 693631311650439180) (lf 2007251) (lf 2007251))) (node (node (lf 18143619768341) (lf 1026915279751708683) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622837) (lf 1144034160575987740) (lf 16711622837) (lf 16711622837)) (node (lf 15101272279) (lf 9150666049822886068324) (lf 15101272279) (lf 15101272279)) (node (lf 17249067233) (lf 101165002719252) (lf 17249067233) (lf 17249067233))) (node (node (lf 12819095703) (lf 1035944469373550603) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 8412724198492798189612) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214430691536) (lf 134700241502230) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3309863) (lf 972885281986871322) (lf 3309863) (lf 3309863)))) (node (node (node (lf 221195) (lf 3457383) (lf 12348882992) (lf 221195)) (node (lf 11745468587) (lf 8486421091800106762264) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849485) (lf 1144013269855191092) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856929871) (lf 134706148081774) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161207443) (lf 1080947480969019403) (lf 1071967769371410506) (lf 14161207443)) (node (lf 1387137825643986964) (lf 98963160465436) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916691) (lf 8855419057754612645974) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 76972793659404) (lf 8121147479) (lf 8121147479))) (node (node (lf 119309428007063) (lf 1008905279020367879) (lf 119309428007063) (lf 119309428007063)) (node (lf 173726327210012) (lf 131948912394268) (lf 173726327210012) (lf 173726327210012)) (node (lf 52232909840411) (lf 1103473177297993736) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 828747003898052630) (lf 3482023) (lf 3482023))) (node (node (lf 1335331) (lf 1035947767908483083) (lf 1335331) (lf 1335331)) (node (lf 15369674949) (lf 1144008871808679980) (lf 15369674949) (lf 15369674949)) (node (lf 15369789603) (lf 134701180649508) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 118757994070048) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3162431) (lf 765702103586127908) (lf 155653)) (node (lf 6644097059) (lf 1026943867054456843) (lf 6644097059) (lf 6644097059)) (node (lf 125907840311429) (lf 7896026217641687826484) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 1103496268921569316) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 80999653353768227677749252) (lf 3359083) (lf 118761215098928) (lf 80999653353768227677749252)) (node (lf 3288703019) (lf 8412670144302153367576) (lf 3288703019) (lf 3288703019)) (node (lf 8707854109071898132676) (lf 9371864823832450269238) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324327) (lf 828743704423596040) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46731190509587) (lf 94560953008139) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098979476296319124) (lf 954863182198259740) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14698569875) (lf 1026938369899003990) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 118759604977676) (lf 7986798679) (lf 7986798679))) (node (node (lf 101715631349897) (lf 1026919677798285323) (lf 101715631349897) (lf 101715631349897)) (node (lf 1432213954964602910) (lf 1144050653250650140) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 121510733439179) (lf 1103490769484300296) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211529) (lf 7305649325995941199894) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3162443) (lf 891803990382477350) (lf 1597575)) (node (lf 12148056227) (lf 1117019159478976523) (lf 12148056227) (lf 12148056227)) (node (lf 127008023109831) (lf 9150503893848021368884) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273252903) (lf 134704671309866) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647199) (lf 3473779) (lf 108863999950918) (lf 647199)) (node (lf 129753983303820) (lf 9150566928849641881624) (lf 129753983303820) (lf 129753983303820)) (node (lf 14027448523) (lf 1035927976967716918) (lf 14027448523) (lf 14027448523)) (node (lf 1144045712428351662) (lf 747672311242735624) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 117110136283269) (lf 123151744991243) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091735) (lf 112157300195356) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 1026940568922259546) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161192) (lf 6124994653782087483412) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 119857371898002) (lf 954863185621057590) (lf 119857371898002) (lf 119857371898002)) (node (lf 17248542905) (lf 8486322023603420708908) (lf 17248542905) (lf 17248542905)) (node (lf 69825498701915) (lf 134704671064076) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 936849887629803542) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 8781559997477323096102) (lf 10000343173)) (node (lf 56628540137507) (lf 83569997479960) (lf 56628540137507) (lf 56628540137507)) (node (lf 118761216065672) (lf 8855401024664405458996) (lf 118761216065672) (lf 118761216065672)) (node (lf 1071983720075411622) (lf 16443441336) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 2214731789) (lf 3408255) (lf 7674737351848366751806) (lf 2214731789)) (node (lf 12819226791) (lf 1080947480969691160) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 9371927886321861476428) (lf 14027448525) (lf 14027448525)) (node (lf 140753663541456) (lf 7231790286609372577804) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 118208171548823) (lf 139647037456412) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 1035945568885194780) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 1117015860944126048) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826438225983) (lf 747678908312502292) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2080595991) (lf 1026932874287022156) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 954857686116761644) (lf 14161584323) (lf 14161584323)) (node (lf 193520556818512) (lf 1103512760522489876) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391773) (lf 936831192845123606) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1630343) (lf 3473761) (lf 7674737340853250474026) (lf 1630343)) (node (lf 12416508041) (lf 7896017195049270280216) (lf 12416508041) (lf 12416508041)) (node (lf 42336231399437) (lf 8486529193584326639668) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164155175485482) (lf 134703462727750) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1204243) (lf 954846692946640920) (lf 118760544124998) (lf 1204243)) (node (lf 12148170915) (lf 1080958476085461020) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 9371972926716181774420) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 972865489837752332) (lf 1859795) (lf 1859795))) (node (node (lf 1261021641035644936) (lf 1144008871808172043) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12819259563) (lf 1117015860944044060) (lf 12819259563) (lf 12819259563)) (node (lf 15101272277) (lf 9372026979807314968678) (lf 15101272277) (lf 15101272277)) (node (lf 17248952545) (lf 7674737328758622568468) (lf 17248952545) (lf 17248952545))) (node (node (lf 53328528744465) (lf 981902375571374166) (lf 53328528744465) (lf 53328528744465)) (node (lf 11953940561512599404548) (lf 8486529189186280128556) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9445746396616225063072) (lf 134700510019610) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3375405) (lf 828753601639006240) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 936849888569327652) (lf 286731)) (node (lf 15235063971) (lf 1144037459715145824) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 819754095341912116) (lf 56630687883331) (lf 56630687883331)) (node (lf 1603338648727093284) (lf 134702523793446) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 95117487743109) (lf 3506539) (lf 130849266532400) (lf 95117487743109)) (node (lf 3020251149) (lf 9150539907251877609496) (lf 3020251149) (lf 3020251149)) (node (lf 8707854109071898083468) (lf 8486466144289054965814) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735783) (lf 666607518621007880) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 29138736029701) (lf 100059182235659) (lf 29138736029701) (lf 29138736029701)) (node (lf 1499191) (lf 1026920777309929500) (lf 1499191) (lf 1499191)) (node (lf 186922681647172) (lf 1035945569153761366) (lf 186922681647172) (lf 186922681647172)) (node (lf 16712130791) (lf 972885281047347212) (lf 16712130791) (lf 16712130791))) (node (node (lf 6789122479188201341064) (lf 98965107064884) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2089151) (lf 7896017206044386557996) (lf 2089151) (lf 2089151)) (node (lf 120960977617050) (lf 134699301978120) (lf 120960977617050) (lf 120960977617050)) (node (lf 3326217) (lf 7305658333195195957270) (lf 3326217) (lf 3326217)))) (node (node (node (lf 873787397950718084) (lf 3391821) (lf 909828290939273254) (lf 873787397950718084)) (node (lf 125906229436579) (lf 1117024657037197319) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277897) (lf 8265096207105371308084) (lf 13356277897) (lf 13356277897)) (node (lf 61029808136231) (lf 134703328297008) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302673) (lf 3375481) (lf 118760813297738) (lf 1302673)) (node (lf 3288719399) (lf 1008889886529028120) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 1116992771199942710) (lf 16040714443) (lf 16040714443)) (node (lf 62129856716849) (lf 101164197412872) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230218758660702340) (lf 126452897726492) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642841255) (lf 963886874261880860) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641470487) (lf 8855473103149164445786) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153058410315284664) (lf 972859992816402452) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15944730714125) (lf 1008906378532012043) (lf 15944730714125) (lf 15944730714125)) (node (lf 17181425848) (lf 9371765739143089799212) (lf 17181425848) (lf 17181425848)) (node (lf 53332690001951) (lf 1103469879568367636) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227927) (lf 855766399552307222) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 91266445197350) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 6641602569237720039448) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99739700883462732043010058) (lf 8412697181293080428596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454243941) (lf 1103489673596534846) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473609) (lf 9059926027) (lf 1071975471321563198) (lf 3288473609)) (node (lf 1369155862660497452) (lf 9372026936926361485336) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 15101206733) (lf 9150611993433217990732) (lf 15101206733) (lf 15101206733)) (node (lf 974899) (lf 972858892767887372) (lf 974899) (lf 974899))) (node (node (lf 118209782210711) (lf 819749699241558060) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622839) (lf 1144031961552699420) (lf 16711622839) (lf 16711622839)) (node (lf 9076770979996205891734) (lf 9372063005305799114848) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310388927) (lf 101165002260500) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375596055) (lf 1080976068271767563) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 8412679162496524402732) (lf 15235342531) (lf 15235342531)) (node (lf 123709890961617) (lf 1103475377260806166) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244321) (lf 1071975468637208598) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1188959098322862084) (lf 3375461) (lf 909820590197129258) (lf 1188959098322862084)) (node (lf 11141415048) (lf 810731502924365848) (lf 11141415048) (lf 11141415048)) (node (lf 1495237412451287052) (lf 9371972909123995729972) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906676941) (lf 134704671572042) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570224147) (lf 963853888912556043) (lf 972891882277961802) (lf 5570224147)) (node (lf 12282388627) (lf 918833285130780700) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 1080980466318524500) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 7305658327697637818380) (lf 2040053) (lf 2040053))) (node (node (lf 84122774184073) (lf 918833285130780683) (lf 84122774184073) (lf 84122774184073)) (node (lf 12752142506) (lf 1080989262411497500) (lf 12752142506) (lf 12752142506)) (node (lf 14564368537) (lf 1144050653250650218) (lf 14564368537) (lf 14564368537)) (node (lf 3187075) (lf 909808494898135060) (lf 3187075) (lf 3187075))) (node (node (lf 10625756950164884619280) (lf 1035945568885194763) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15369543875) (lf 9371972904725949218860) (lf 15369543875) (lf 15369543875)) (node (lf 6778806307) (lf 1103486373048336416) (lf 6778806307) (lf 6778806307)) (node (lf 3244337) (lf 891800691847594016) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548899) (lf 3227973) (lf 972886382169604132) (lf 548899)) (node (lf 8338730055520019054755) (lf 125353386131556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504854511622) (lf 7822338320538517733428) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1099008066820260004) (lf 134704671277094) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 112159850864772) (lf 3375473) (lf 118760007991358) (lf 112159850864772)) (node (lf 3020201997) (lf 8412679151501408124952) (lf 3020201997) (lf 3020201997)) (node (lf 6376005711) (lf 9371909859828724056118) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735727) (lf 972859992011096072) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83417800140907063963435012) (lf 116557292929052) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437260579116744491030) (lf 1116992771199516700) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 186922681532436) (lf 9150666042126304673878) (lf 186922681532436) (lf 186922681532436)) (node (lf 17114783959) (lf 8781541968785162420236) (lf 17114783959) (lf 17114783959))) (node (node (lf 7969822190145161560200) (lf 1080962874132037643) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325167) (lf 8486313016404165951532) (lf 17114325167) (lf 17114325167)) (node (lf 15101305051) (lf 1103472078054785036) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 7305676347593705472022) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 101166210678822) (lf 2483101701)) (node (lf 12148056197) (lf 810731499300290584) (lf 12148056197) (lf 12148056197)) (node (lf 14564335813) (lf 8855392017465150701620) (lf 14564335813) (lf 14564335813)) (node (lf 131407143526567) (lf 16443441200) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433735) (lf 3473785) (lf 1071971072872398928) (lf 1433735)) (node (lf 4228243499) (lf 1026904285038542872) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192783) (lf 9372062982216054931510) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792661942320) (lf 5682263784414951669772) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 30238247673875) (lf 7113768971) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802505322647) (lf 1035944469373550620) (lf 135802505322647) (lf 135802505322647)) (node (lf 12618104422856248672278) (lf 9372026973210245202010) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105589) (lf 720657307461222420) (lf 2105589) (lf 2105589))) (node (node (lf 2214830101) (lf 100064618692662) (lf 2214830101) (lf 2214830101)) (node (lf 1597507) (lf 8412634126500250615852) (lf 1597507) (lf 1597507)) (node (lf 52232909938719) (lf 134702523645972) (lf 52232909938719) (lf 52232909938719)) (node (lf 3424537) (lf 972886381230080022) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3473755) (lf 118758664699946) (lf 1105927)) (node (lf 12282290339) (lf 8412490000317058220056) (lf 12282290339) (lf 12282290339)) (node (lf 981897982156300482) (lf 9150566944242804670516) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1621357445551800420) (lf 134702925938750) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5436219409) (lf 83564762955783) (lf 7674755370644922777670) (lf 5436219409)) (node (lf 1369155862660481040) (lf 918828887084204060) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 123709085556881) (lf 9372062994310682837068) (lf 123709085556881) (lf 123709085556881)) (node (lf 1666396739890462770) (lf 7305586270103599759372) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7896026205551489900678) (lf 954857684640038923) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416622745) (lf 119853881704476) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 1080989262411546724) (lf 14564384981) (lf 14564384981)) (node (lf 140754603065534) (lf 855785094202769428) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 12819112095) (lf 963886874261880843) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 9150548925446248644652) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 1103490770423824406) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211559) (lf 828753601236353050) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187977) (lf 3506533) (lf 108863999754288) (lf 1187977)) (node (lf 1400875) (lf 819738702179123224) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 9371981916323250487348) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 1103512764549021776) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 1035911484024225803) (lf 118760812560458) (lf 14161191059)) (node (lf 3557187621) (lf 1008905279020367900) (lf 3557187621) (lf 3557187621)) (node (lf 14430150867) (lf 9372062998708729348180) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 972870987395973132) (lf 2023543) (lf 2023543))) (node (node (lf 119307817394327) (lf 963869282075574283) (lf 119307817394327) (lf 119307817394327)) (node (lf 434221) (lf 1080990361923141660) (lf 434221) (lf 434221)) (node (lf 16711884953) (lf 1103464381204840456) (lf 16711884953) (lf 16711884953)) (node (lf 3260675) (lf 118757188681748) (lf 3260675) (lf 3260675))) (node (node (lf 15100813465) (lf 1008926169741606923) (lf 15100813465) (lf 15100813465)) (node (lf 14295867589) (lf 9371981911925203976236) (lf 14295867589) (lf 14295867589)) (node (lf 7181459491) (lf 134700912590880) (lf 7181459491) (lf 7181459491)) (node (lf 3391797) (lf 8781541979780278698016) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1071975469576732708) (lf 1335429)) (node (lf 55528894275589) (lf 126450951569419) (lf 55528894275589) (lf 55528894275589)) (node (lf 14430101703) (lf 8412634130898297126964) (lf 14430101703) (lf 14430101703)) (node (lf 1892455) (lf 134701583302698) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 3482023) (lf 107764488323140) (lf 253969)) (node (lf 130303739125901) (lf 9371909843336049639448) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731147) (lf 8486529194683838267446) (lf 7449731147) (lf 7449731147)) (node (lf 1144046262788341934) (lf 972865489569316872) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117110136283283) (lf 119852807454727) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544503480342) (lf 981896874993221660) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 121510330671253) (lf 8855446081551400173658) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 972891878117212172) (lf 16577650871) (lf 16577650871))) (node (node (lf 10404368998033136959498) (lf 1144013269854748679) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17114325175) (lf 9371756731943835041836) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 134702523580428) (lf 15101305037) (lf 15101305037)) (node (lf 3211535) (lf 936831191234248726) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 972886382303821862) (lf 4630618117)) (node (lf 125905692565637) (lf 981868287690506264) (lf 125905692565637) (lf 125905692565637)) (node (lf 118761216065732) (lf 8265105214304626065460) (lf 118761216065732) (lf 118761216065732)) (node (lf 131407143297191) (lf 134703329247300) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695919) (lf 3219847) (lf 12348883038) (lf 1695919)) (node (lf 7449600047) (lf 1035911484293300248) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192721) (lf 963882477557563468) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837136) (lf 6272559594774731063308) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 84022336846697872777953286) (lf 136347495137287) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 1144030862041055260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 8855464099248444571744) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007261) (lf 720657310548230164) (lf 2007261) (lf 2007261))) (node (node (lf 2214846491) (lf 1144014369970962486) (lf 2214846491) (lf 2214846491)) (node (lf 5570617411) (lf 9150503889449974857772) (lf 5570617411) (lf 5570617411)) (node (lf 105785658228184424664121374) (lf 1103496267847827476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195163) (lf 7674755344256643710998) (lf 3195163) (lf 3195163)))) (node (node (node (lf 581639) (lf 3342687) (lf 118759605223466) (lf 581639)) (node (lf 15503646887) (lf 9371720692151699734552) (lf 15503646887) (lf 15503646887)) (node (lf 119860593516738) (lf 1008905279691817012) (lf 119860593516738) (lf 119860593516738)) (node (lf 1630363545429098570) (lf 134703328591940) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10805715081) (lf 810731504870522904) (lf 8781560015069509140550) (lf 10805715081)) (node (lf 3691405347) (lf 1008900880973791260) (lf 3691405347) (lf 3691405347)) (node (lf 16174948497) (lf 9150566961834990714964) (lf 16174948497) (lf 16174948497)) (node (lf 2007219) (lf 7674539165976971395084) (lf 2007219) (lf 2007219))) (node (node (lf 13745439023113) (lf 1035922479140667403) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515673) (lf 1026943867054456860) (lf 1515673) (lf 1515673)) (node (lf 123709622509721) (lf 9372026978707803340900) (lf 123709622509721) (lf 123709622509721)) (node (lf 2105599) (lf 1071957876316946452) (lf 2105599) (lf 2105599))) (node (node (lf 1318945) (lf 1080980466318344203) (lf 1318945) (lf 1318945)) (node (lf 46734412128261) (lf 8486511174787770613804) (lf 46734412128261) (lf 46734412128261)) (node (lf 1013430876934635680) (lf 134700241584150) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326247) (lf 7453376403172240179226) (lf 3326247) (lf 3326247)))) (node (node (node (lf 352267) (lf 3178857) (lf 909835981346619440) (lf 352267)) (node (lf 11611234467) (lf 918817893981454360) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 9150666023434607001652) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929839) (lf 16442523742) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013756563) (lf 1116976279532273688) (lf 1071975472529522768) (lf 12013756563)) (node (lf 101716973740181) (lf 1080962874132037660) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698602707) (lf 9150566962934502342742) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 882806691430170636) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715631349909) (lf 1008905281637974068) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564735) (lf 136347495776284) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275530) (lf 134699301601288) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3514795) (lf 828750302432985110) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 1080983766396960858) (lf 2617548835) (lf 2617548835)) (node (lf 14295801989) (lf 9150666019036560490540) (lf 14295801989) (lf 14295801989)) (node (lf 15504007363) (lf 134702523777060) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 1071975469308297248) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3244351) (lf 118758262046756) (lf 286725)) (node (lf 11208532131) (lf 1035951066443415563) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 8264961099116549947444) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727339076) (lf 134704671260708) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 81000833945388945089052676) (lf 3391851) (lf 114356189265968) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 8486457120597125791768) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 954863183674900534) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324303) (lf 7674512142180183867400) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46732801122323) (lf 98965106622492) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002839869819446395028) (lf 963870381587218460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8043744303020015894674) (lf 8855464093750886432854) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798647) (lf 101164465848332) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307817394313) (lf 1035926879402246196) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564855) (lf 6715425585324827770924) (lf 1564855) (lf 1564855)) (node (lf 121510733373595) (lf 1103492968507588616) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227913) (lf 7674584207470803320854) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3195211) (lf 855785095410728998) (lf 1335443)) (node (lf 15369281699) (lf 1144040757645852683) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489704943750) (lf 9371864822732938641460) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029808365639) (lf 134701583761450) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 647215) (lf 3506547) (lf 108864000032838) (lf 647215)) (node (lf 129753983254668) (lf 9371927857734559154200) (lf 129753983254668) (lf 129753983254668)) (node (lf 14027448519) (lf 8855473083357955145782) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 891813890416492552) (lf 1974385) (lf 1974385))) (node (node (lf 810731505810817156) (lf 125351036682247) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107859607) (lf 1080976068271767580) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834291348) (lf 8855464095949909688410) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 25233924214) (lf 828744804740546580) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143888236565) (lf 954863182198259723) (lf 18143888236565) (lf 18143888236565)) (node (lf 17248542881) (lf 819749697295401004) (lf 17248542881) (lf 17248542881)) (node (lf 53332690034719) (lf 134699570413580) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195157) (lf 118759605059606) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 972891879862042662) (lf 11074084997)) (node (lf 56628540203047) (lf 1080947480969052184) (lf 56628540203047) (lf 56628540203047)) (node (lf 118761216049288) (lf 9150548929844295155764) (lf 118761216049288) (lf 118761216049288)) (node (lf 1108012517094375590) (lf 16443179102) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288473613) (lf 3441023) (lf 972888582937722942) (lf 3288473613)) (node (lf 16040452263) (lf 1116976278525526040) (lf 16040452263) (lf 16040452263)) (node (lf 132505178595533) (lf 9150593979034708475980) (lf 132505178595533) (lf 132505178595533)) (node (lf 140753663525072) (lf 7305577262904345001996) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 118209782161559) (lf 139646432673803) (lf 118209782161559) (lf 118209782161559)) (node (lf 136901614297269) (lf 117654858416156) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108004270019068102) (lf 1144037459111002208) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1720444884563640414) (lf 747678908983590932) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 4228112411) (lf 1026932871938015243) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 8855392013067104190508) (lf 15235326147) (lf 15235326147)) (node (lf 193520556818464) (lf 1103469879702585366) (lf 193520556818464) (lf 193520556818464)) (node (lf 3440925) (lf 8781587010278994346006) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3490145) (lf 972886382572257322) (lf 1122313)) (node (lf 12416491657) (lf 8264952076524132401176) (lf 12416491657) (lf 12416491657)) (node (lf 44535388872717) (lf 1026919678201331764) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 134703462809670) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 954846689523597323) (lf 1071975471858434118) (lf 1543675923)) (node (lf 12148170899) (lf 1116987273641295900) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 1035944469642133588) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 972867688861040652) (lf 1859763) (lf 1859763))) (node (node (lf 1261025489527685128) (lf 819754097288069172) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12819259547) (lf 1144037459110920220) (lf 12819259547) (lf 12819259547)) (node (lf 136904298930389) (lf 9372063008604333998182) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105585) (lf 8781541973183208931348) (lf 2105585) (lf 2105585))) (node (node (lf 10625473221738958618640) (lf 1008923970718318603) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11953940565911115702276) (lf 1026915280154820652) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1859683) (lf 1103472079396962336) (lf 1859683) (lf 1859683)) (node (lf 3506477) (lf 7305658338692754096160) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 101166076461092) (lf 548875)) (node (lf 11476983971) (lf 1144037459110920203) (lf 11476983971) (lf 11476983971)) (node (lf 12027664488512300269574) (lf 8855256909476329340980) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 130307497681061) (lf 1103486373450989606) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 112711552868493) (lf 3539307) (lf 891817192172601406) (lf 112711552868493)) (node (lf 3288703013) (lf 9371900836136794882072) (lf 3288703013) (lf 3288703013)) (node (lf 1695823) (lf 963870382929657910) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 828744803935240200) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46732801155093) (lf 112155286536199) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307680295) (lf 1035927976698888220) (lf 34638307680295) (lf 34638307680295)) (node (lf 186922681647124) (lf 9371981935014948159574) (lf 186922681647124) (lf 186922681647124)) (node (lf 16712130775) (lf 7453376395475658784780) (lf 16712130775) (lf 16712130775))) (node (node (lf 7969714099905612644488) (lf 98963160465419) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819292335) (lf 8043591158634331406380) (lf 12819292335) (lf 12819292335)) (node (lf 120960977551514) (lf 134699302060040) (lf 120960977551514) (lf 120960977551514)) (node (lf 3178765) (lf 7674593214670058078230) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3457357) (lf 936849888703545382) (lf 1089541)) (node (lf 12148121765) (lf 1144046255204073483) (lf 12148121765) (lf 12148121765)) (node (lf 14564335815) (lf 8412670159695316156468) (lf 14564335815) (lf 14564335815)) (node (lf 108203214782563847118798918) (lf 134703462531120) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433745) (lf 3408249) (lf 111063023288394) (lf 1433745)) (node (lf 4228259887) (lf 8855446045267516456984) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 1144014369366818870) (lf 16040714439) (lf 16040714439)) (node (lf 62129454063665) (lf 118756383375368) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954862087049461892) (lf 126450682527755) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642841239) (lf 981901273039798300) (lf 105015642841239) (lf 105015642841239)) (node (lf 47834326425623) (lf 1080983764853407834) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812229816) (lf 675621314274443284) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1946378261) (lf 1026920779659116598) (lf 1946378261) (lf 1946378261)) (node (lf 140750240546976) (lf 7822338316140471222316) (lf 140750240546976) (lf 140750240546976)) (node (lf 69825498701903) (lf 1103472078591655956) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277079) (lf 7674728322658879438870) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 1071947978162028582) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 7527046284777389129752) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410416455883) (lf 8486484157588052852788) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755045) (lf 1103490773108179006) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957257) (lf 98965106622475) (lf 7674755369545411149892) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 9372062965723380514840) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174948557) (lf 9371972922318135263308) (lf 16174948557) (lf 16174948557)) (node (lf 811091) (lf 666609716973174796) (lf 811091) (lf 811091))) (node (node (lf 6715326495144419672198) (lf 819749693805658123) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 1008926169741606940) (lf 12416639129) (lf 12416639129)) (node (lf 1108004270018969750) (lf 8855473108646722584676) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 140754603131118) (lf 882786895388868628) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 6375858207) (lf 1117004865827602443) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 8486466138791496826924) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961569) (lf 134700241125398) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277089) (lf 82470352175126) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1188963496369373188) (lf 3391845) (lf 972891880130478122) (lf 1188963496369373188)) (node (lf 101166211170440) (lf 8855247886883911794712) (lf 101166211170440) (lf 101166211170440)) (node (lf 1495239061920055308) (lf 1035926877456089140) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906676909) (lf 134703731245130) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 1008889885857349643) (lf 936859779476357194) (lf 10134659219)) (node (lf 1466531) (lf 954862082686615580) (lf 1466531) (lf 1466531)) (node (lf 5839151171) (lf 1117009263874359380) (lf 5839151171) (lf 5839151171)) (node (lf 2007269) (lf 972868788372684812) (lf 2007269) (lf 2007269))) (node (node (lf 101715094462613) (lf 954862086109429812) (lf 101715094462613) (lf 101715094462613)) (node (lf 12752142490) (lf 1117018059967332380) (lf 12752142490) (lf 12752142490)) (node (lf 136903762026649) (lf 9372063014101892137072) (lf 136903762026649) (lf 136903762026649)) (node (lf 3195139) (lf 972891878654083092) (lf 3195139) (lf 3195139))) (node (node (lf 10805829785) (lf 1080981567373705302) (lf 10805829785) (lf 10805829785)) (node (lf 117111747289283) (lf 1035922479409578028) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 1103489671583268896) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 101165807943712) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 972888581192892452) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1080989262411497479) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 7896125296833490157620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099004218327990436) (lf 134701315244070) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 918828891648401540) (lf 3408241) (lf 104465953521726) (lf 918828891648401540)) (node (lf 11068262641749675245580) (lf 8486466127796380549144) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449747535) (lf 9150566945342316298294) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452495) (lf 675614717204676616) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 83418980732527781374738436) (lf 116553869918219) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544503578662) (lf 1144014369366392860) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311307530389) (lf 9372026971011221946454) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783927) (lf 972888579582279692) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 1116991671687872519) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 810742498040643628) (lf 17114325151) (lf 17114325151)) (node (lf 14832853205) (lf 1103473177566429196) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 7674611229068567592982) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 1071957877524906022) (lf 4630585349)) (node (lf 15369412773) (lf 918817891967795224) (lf 15369412773) (lf 15369412773)) (node (lf 14027366537) (lf 9150539922645040398388) (lf 14027366537) (lf 14027366537)) (node (lf 127008828350631) (lf 16442441776) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695879) (lf 3506553) (lf 14497022046) (lf 1695879)) (node (lf 7449468971) (lf 8855464059666025971736) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192781) (lf 8855392030659290234956) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792259289136) (lf 5903624713299868942348) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 30238650343447) (lf 131948911755271) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 116555346771996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419007622332438) (lf 9372063002007264231514) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2105581) (lf 828750302298767380) (lf 2105581) (lf 2105581))) (node (node (lf 1946329101) (lf 1080963975187660854) (lf 1946329101) (lf 1946329101)) (node (lf 4765294659) (lf 8486421102795223040044) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451407) (lf 1103486372243030036) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490073) (lf 891795195900248086) (lf 3490073) (lf 3490073)))) (node (node (node (lf 73735) (lf 3490139) (lf 93465468076074) (lf 73735)) (node (lf 15503515811) (lf 8486276976612030644248) (lf 15503515811) (lf 15503515811)) (node (lf 113263389532354) (lf 9371927873127721943092) (lf 113263389532354) (lf 113263389532354)) (node (lf 1621361844068098150) (lf 1103490773510832196) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 9731940489) (lf 83571943637016) (lf 972888583474593862) (lf 9731940489)) (node (lf 1466419) (lf 954857684640038940) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 8412679184486756958292) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023669) (lf 7674521151578461880332) (lf 2023669) (lf 2023669))) (node (node (lf 7896026205551422750854) (lf 963864884028997643) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711622837) (lf 1080983764853276700) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043093) (lf 1117018059967381604) (lf 136903762043093) (lf 136903762043093)) (node (lf 17249067257) (lf 118759605043220) (lf 17249067257) (lf 17249067257))) (node (node (lf 10671579287) (lf 1008922871206674443) (lf 10671579287) (lf 10671579287)) (node (lf 55530505150531) (lf 8486484153190006341676) (lf 55530505150531) (lf 55530505150531)) (node (lf 141302345441441) (lf 1103496267982045206) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227943) (lf 972870988335497242) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253513) (lf 3359079) (lf 14497022000) (lf 1253513)) (node (lf 10994466657705893576714) (lf 7896125281440327368728) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724082829) (lf 1080962874132480052) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856929895) (lf 16443441246) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403111059) (lf 1080947480969019399) (lf 118760812642378) (lf 10403111059)) (node (lf 3557187605) (lf 1026919677798285340) (lf 3557187605) (lf 3557187605)) (node (lf 14698586323) (lf 8412697199984778100822) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 765688909446594572) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715094462601) (lf 981883683873701940) (lf 101715094462601) (lf 101715094462601)) (node (lf 434205) (lf 1117019159478976540) (lf 434205) (lf 434205)) (node (lf 9150593986187843240088) (lf 1103469878763061256) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3318163) (lf 118757188763668) (lf 3318163) (lf 3318163))) (node (node (lf 15100813457) (lf 1026940570868416602) (lf 15100813457) (lf 15100813457)) (node (lf 15369609413) (lf 1080958476085968940) (lf 15369609413) (lf 15369609413)) (node (lf 15504023779) (lf 134700912672800) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 972888580924456992) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 828755801064947750) (lf 1597573)) (node (lf 10773132750418740527108) (lf 1080990363466727526) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503843527) (lf 8486421107193269551156) (lf 15503843527) (lf 15503843527)) (node (lf 57731273482279) (lf 134702523826218) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 385041) (lf 3359091) (lf 107764488405060) (lf 385041)) (node (lf 130303739076749) (lf 8265123213309972791320) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 8855464076158700388406) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317645164718) (lf 720650713478463496) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516071190661) (lf 119852807454731) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 1008918473160097820) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 9150593986731289870426) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9372063017957162926262) (lf 118756651892748) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10671579283) (lf 1144013270459334708) (lf 10671579283) (lf 10671579283)) (node (lf 17114325167) (lf 7527091331768779194412) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 1103486371706159116) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 118757322522646) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 891803991993270310) (lf 4630683653)) (node (lf 125906229436549) (lf 1008889885857382424) (lf 125906229436549) (lf 125906229436549)) (node (lf 972891882010476680) (lf 8412679166894570913844) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 135805189808295) (lf 134703463465030) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 927837191354318982) (lf 3416479) (lf 130854232637534) (lf 927837191354318982)) (node (lf 11745452199) (lf 8855473066865280729112) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502292496) (lf 8855401037858544992332) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140753663541484) (lf 666609713886167052) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 84023517438318590189256710) (lf 136348502523932) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651826838) (lf 981902372551442460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 9150612004428334268512) (lf 119311441649815) (lf 119311441649815)) (node (lf 1941725) (lf 738671709728833556) (lf 1941725) (lf 1941725))) (node (node (lf 2214846487) (lf 1144014369366392843) (lf 2214846487) (lf 2214846487)) (node (lf 6644359235) (lf 9371864818334892130348) (lf 6644359235) (lf 6644359235)) (node (lf 105785658223678075989245982) (lf 134704671129620) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244315) (lf 972888580253368342) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1122439) (lf 3375457) (lf 101166479114282) (lf 1122439)) (node (lf 8486322024707295297670) (lf 6715425574329711493144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 8855446060660679245876) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098538) (lf 1103492972668338246) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14026940553) (lf 819738704125280280) (lf 972891882009526342) (lf 14026940553)) (node (lf 3691405331) (lf 1026915279751708700) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353681) (lf 8486529211176512684116) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023651) (lf 972862191302819852) (lf 2023651) (lf 2023651))) (node (node (lf 18143619768329) (lf 94565113888779) (lf 18143619768329) (lf 18143619768329)) (node (lf 2039993) (lf 1035951066443415580) (lf 2039993) (lf 2039993)) (node (lf 16711885015) (lf 9372063007504822370404) (lf 16711885015) (lf 16711885015)) (node (lf 17249018097) (lf 7453367392674450538516) (lf 17249018097) (lf 17249018097))) (node (node (lf 53328528793629) (lf 1117009264881107028) (lf 53328528793629) (lf 53328528793629)) (node (lf 55530505150469) (lf 1008900881645305900) (lf 55530505150469) (lf 55530505150469)) (node (lf 1153045214430691488) (lf 1103490770692259866) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3195179) (lf 7674737332057157451802) (lf 3195179) (lf 3195179)))) (node (node (node (lf 614411) (lf 3228009) (lf 118760543928368) (lf 614411)) (node (lf 95669055742114) (lf 8855355973274968883224) (lf 95669055742114) (lf 95669055742114)) (node (lf 121510062301325) (lf 9372026952319524274228) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826572574823) (lf 134706147213406) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161240211) (lf 1143997877296545816) (lf 130856380121182) (lf 14161240211)) (node (lf 99517816152213) (lf 1116991671687872540) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134467) (lf 8412724221582542372950) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 891813890684928012) (lf 8523800679) (lf 8523800679))) (node (node (lf 119307817394325) (lf 1008905279020367883) (lf 119307817394325) (lf 119307817394325)) (node (lf 69823216672815) (lf 139646433312796) (lf 69823216672815) (lf 69823216672815)) (node (lf 1558297154224275482) (lf 134702523547656) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 7674566193072293806102) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 1117012563415990362) (lf 2885984291) (lf 2885984291)) (node (lf 15369543813) (lf 9372026947921477763116) (lf 15369543813) (lf 15369543813)) (node (lf 15504007331) (lf 1103489671851704356) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 828753601907441700) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3277119) (lf 90166933192740) (lf 548869)) (node (lf 11476967587) (lf 1080987063388209163) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 8412535051706494795828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603338648727339044) (lf 134701181108260) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 81000834017446539126980612) (lf 3441003) (lf 14496366640) (lf 81000834017446539126980612)) (node (lf 3020251173) (lf 954846691000483864) (lf 3020251173) (lf 3020251173)) (node (lf 8707800064226900869260) (lf 9150539923744552026166) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324271) (lf 972858892499451912) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29139004497941) (lf 98959536390155) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098977826827436180) (lf 981884780365135900) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1744981) (lf 9150611998930776129622) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 972881982512414732) (lf 7986667575) (lf 7986667575))) (node (node (lf 119309428072601) (lf 1035926877187244043) (lf 119309428072601) (lf 119309428072601)) (node (lf 1564847) (lf 7527082324569524437036) (lf 1564847) (lf 1564847)) (node (lf 120410684874907) (lf 1103496267042521096) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 972867689532129302) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3244363) (lf 882806693175001126) (lf 1597587)) (node (lf 99517413499043) (lf 131948912394251) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027382981) (lf 7896161325630509187124) (lf 14027382981) (lf 14027382981)) (node (lf 61029808365607) (lf 1103512761998884906) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 81605370723245044590002182) (lf 3539315) (lf 1071965575314260038) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 8412724187497681911832) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 9371981917422762115126) (lf 16040730831) (lf 16040730831)) (node (lf 62129856913489) (lf 118759604944904) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954846693886673028) (lf 125353386082332) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802102669479) (lf 1117004865827602460) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 9150612001129799385178) (lf 1761367) (lf 1761367)) (node (lf 25233924200) (lf 7010438369321756573716) (lf 25233924200) (lf 25233924200))) (node (node (lf 18143888236557) (lf 963870384875814966) (lf 18143888236557) (lf 18143888236557)) (node (lf 17248493729) (lf 8855256905078282829868) (lf 17248493729) (lf 17248493729)) (node (lf 53332690001999) (lf 1103512759985618956) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227925) (lf 101165136855062) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 118758396641318) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 1116976278524887064) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 9371909858729212428340) (lf 1663051) (lf 1663051)) (node (lf 1108016365720617126) (lf 16443179112) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5435957261) (lf 3473791) (lf 972891881472655422) (lf 5435957261)) (node (lf 16040583343) (lf 1143997876692402200) (lf 16040583343) (lf 16040583343)) (node (lf 15101206735) (lf 9371954907919625748556) (lf 15101206735) (lf 15101206735)) (node (lf 974947) (lf 7453151215494289850380) (lf 974947) (lf 974947))) (node (node (lf 118208171532435) (lf 810742494416699399) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515703) (lf 1080981565829988380) (lf 1515703) (lf 1515703)) (node (lf 972895731106496662) (lf 9150666047623862812768) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1720444884563640382) (lf 7305676346494193844244) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6375596059) (lf 1035940071326973963) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 9150539918246993887276) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457250336) (lf 1103472078725873686) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522845) (lf 118757322899478) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 8781541985277836836906) (lf 9739988966106397196292)) (node (lf 101166211170440) (lf 8412526029114077249560) (lf 101166211170440) (lf 101166211170440)) (node (lf 1495239061920104516) (lf 8855464075059188760628) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175177933) (lf 1103512763877933126) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812111379) (lf 963853888912556039) (lf 108858631241798) (lf 1812111379)) (node (lf 1499315) (lf 1144008871808172060) (lf 1499315) (lf 1499315)) (node (lf 5704933443) (lf 8855473099850629562452) (lf 5704933443) (lf 5704933443)) (node (lf 1728691) (lf 738667311682322444) (lf 1728691) (lf 1728691))) (node (node (lf 1261025489527668744) (lf 918833285130780679) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12819194011) (lf 1035953265466703900) (lf 12819194011) (lf 12819194011)) (node (lf 123709622493337) (lf 1117024657037197418) (lf 123709622493337) (lf 123709622493337)) (node (lf 2105569) (lf 7674755343157132083220) (lf 2105569) (lf 2105569))) (node (node (lf 87046200935750735069642768) (lf 1026938371845161046) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13758931139) (lf 8855464070661142249516) (lf 13758931139) (lf 13758931139)) (node (lf 6913040483) (lf 1103473178908606496) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 7305676353091263610912) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 7453376408669798318116) (lf 286739)) (node (lf 12013887651) (lf 1035953267681312868) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 9150404814656219037748) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307497435301) (lf 1103490771497566246) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552835717) (lf 3162479) (lf 909831590682116158) (lf 112711552835717)) (node (lf 26941055082509) (lf 8043744270026546003992) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 8855401025763917086774) (lf 5436465227) (lf 5436465227)) (node (lf 132507192058031) (lf 7305586267904576503816) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801187861) (lf 112159246352412) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 100062672109596) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531270608053633044) (lf 1117010363385987158) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130743) (lf 7674737324360576057356) (lf 16712130743) (lf 16712130743))) (node (node (lf 7969822186296669536392) (lf 1080962874132037639) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819292319) (lf 8264952087519248678956) (lf 12819292319) (lf 12819292319)) (node (lf 990912328639266970) (lf 1103463281961631756) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195149) (lf 972868789043773462) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3490125) (lf 118759605190694) (lf 872488965)) (node (lf 11611185285) (lf 1144050653854679160) (lf 11611185285) (lf 11611185285)) (node (lf 14027382921) (lf 8486457135990288580660) (lf 14027382921) (lf 14027382921)) (node (lf 108203214782563847118798886) (lf 134703730999344) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695889) (lf 3424633) (lf 118761215950928) (lf 1695889)) (node (lf 7449485359) (lf 9371954879332323426328) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 9150666024534118629430) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138960) (lf 118756383457288) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 954862087250813060) (lf 7113768967) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015642742935) (lf 1008922871206674460) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641372183) (lf 1117012562409242714) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121531563521802424) (lf 972862191839690772) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1946378253) (lf 1035927978913873974) (lf 1946378253) (lf 1946378253)) (node (lf 17181425824) (lf 7896125292435443646508) (lf 17181425824) (lf 17181425824)) (node (lf 69825498701855) (lf 1103473178103300116) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293463) (lf 7453376400973216923670) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 1071947978162110502) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 7822194189957278826520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 981883681927544884) (lf 120410282221763) (lf 120410282221763)) (node (lf 66528037642343) (lf 134704671473726) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288604689) (lf 126452897726475) (lf 972888583340376132) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 810742494416699420) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027432081) (lf 1035940071595622476) (lf 14027432081) (lf 14027432081)) (node (lf 811059) (lf 666609717644263436) (lf 811059) (lf 811059))) (node (node (lf 7895918115861830975622) (lf 918828891043889196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622839) (lf 1026940568519524380) (lf 16711622839) (lf 16711622839)) (node (lf 1108003719927611542) (lf 9150621013826612281444) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153061708850118846) (lf 118757188304916) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10805829787) (lf 1144026463994478603) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 963864885371519020) (lf 15235375299) (lf 15235375299)) (node (lf 123709890896033) (lf 134702523662358) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195173) (lf 1071939182069088278) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188963496839159814) (lf 3424613) (lf 118758665158698) (lf 1188963496839159814)) (node (lf 12349390984) (lf 9150395792063801491480) (lf 12349390984) (lf 12349390984)) (node (lf 114912724082885) (lf 8855473082258443518004) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 134704671621200) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 1035911484024225799) (lf 936859780147445834) (lf 10403094675)) (node (lf 1466515) (lf 963869282075574300) (lf 1466515) (lf 1466515)) (node (lf 5839151123) (lf 9150666041026793046100) (lf 5839151123) (lf 5839151123)) (node (lf 2007253) (lf 747674510937079820) (lf 2007253) (lf 2007253))) (node (node (lf 88520954929289) (lf 954862082686615563) (lf 88520954929289) (lf 88520954929289)) (node (lf 12752076954) (lf 1144039658134208540) (lf 12752076954) (lf 12752076954)) (node (lf 16711950553) (lf 1103458883646619656) (lf 16711950553) (lf 16711950553)) (node (lf 3227907) (lf 936830093333495828) (lf 3227907) (lf 3227907))) (node (node (lf 15100813471) (lf 1117010364392734806) (lf 15100813471) (lf 15100813471)) (node (lf 125907840311491) (lf 8855473077860397006892) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913024067) (lf 1103490771094913056) (lf 6913024067) (lf 6913024067)) (node (lf 3326257) (lf 7453376406470775062560) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 972891879727824932) (lf 1106053)) (node (lf 55528894275619) (lf 1080989262411497483) (lf 55528894275619) (lf 55528894275619)) (node (lf 14430036163) (lf 8043699249423435006004) (lf 14430036163) (lf 14430036163)) (node (lf 9003074083391570215076) (lf 134701315325990) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112161729937549) (lf 3441009) (lf 909834889216999492) (lf 112161729937549)) (node (lf 95119232770189) (lf 963853890255241240) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 8855446061760190873654) (lf 5302214727) (lf 5302214727)) (node (lf 140203773452463) (lf 828750301493461000) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516071190675) (lf 117656804573212) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512784544503578646) (lf 954875276826345500) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510599237781) (lf 9372062999808240975958) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781975) (lf 909804096851623948) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404098780955983101962) (lf 1116991672695062580) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819292335) (lf 8855247897879028072492) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 1103475376589717516) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 972870988067061782) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3260753) (lf 7453376409769309945894) (lf 1409392645)) (node (lf 15369281669) (lf 954846689523630104) (lf 15369281669) (lf 15369281669)) (node (lf 14564237449) (lf 9371900851529957670964) (lf 14564237449) (lf 14564237449)) (node (lf 135805726941383) (lf 16442523696) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433759) (lf 3539321) (lf 14497022056) (lf 1433759)) (node (lf 4228243495) (lf 9150611964845915668504) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395921) (lf 9150539935839179931724) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107217) (lf 6051198665889813790732) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 47832447000599) (lf 131950455947292) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 1080980466318344220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 8486529217773582450784) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105565) (lf 7674566191972782178324) (lf 2105565) (lf 2105565))) (node (node (lf 10477894764999764770828) (lf 1080963973643681803) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033730115) (lf 918828889097732140) (lf 5033730115) (lf 5033730115)) (node (lf 69825364418639) (lf 1103489670777962516) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522841) (lf 891795196571336726) (lf 3522841) (lf 3522841)))) (node (node (node (lf 188423) (lf 3277151) (lf 891813892698193962) (lf 188423)) (node (lf 12282355879) (lf 774702705905336344) (lf 12282355879) (lf 12282355879)) (node (lf 119860593524939) (lf 8412724202890844700724) (lf 119860593524939) (lf 119860593524939)) (node (lf 61030076604459) (lf 134704671522884) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715085) (lf 83564762955787) (lf 909835982688829510) (lf 10805715085)) (node (lf 3691421747) (lf 963864884028997660) (lf 3691421747) (lf 3691421747)) (node (lf 16175079633) (lf 963886875604074580) (lf 16175079633) (lf 16175079633)) (node (lf 2007267) (lf 972859992279531532) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 981879282806915083) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 1117012562409111580) (lf 12416622745) (lf 12416622745)) (node (lf 119311441764505) (lf 1144039658134257764) (lf 119311441764505) (lf 119311441764505)) (node (lf 17249067249) (lf 101165002637332) (lf 17249067249) (lf 17249067249))) (node (node (lf 12819095707) (lf 1035944471588290644) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021443) (lf 8855419034664868462636) (lf 55531042021443) (lf 55531042021443)) (node (lf 141302345375905) (lf 134704671146006) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260711) (lf 101165405290522) (lf 3260711) (lf 3260711)))) (node (node (node (lf 106507) (lf 3424615) (lf 12348801072) (lf 106507)) (node (lf 90068884478223274941366282) (lf 8412634115505134338072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 1116991671688314932) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574827) (lf 16443441256) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013723795) (lf 1080947482513244184) (lf 1071975472126869578) (lf 12013723795)) (node (lf 3557072917) (lf 1035926877187244060) (lf 3557072917) (lf 3557072917)) (node (lf 14295916739) (lf 981902373625217110) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 118756651433996) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307280507017) (lf 981883680853491723) (lf 119307280507017) (lf 119307280507017)) (node (lf 368669) (lf 1144040757645852700) (lf 368669) (lf 368669)) (node (lf 1794139) (lf 1103472077786349576) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 1071975468502990868) (lf 3350935) (lf 3350935))) (node (node (lf 1008894837821472912) (lf 1035947770123173978) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13758931077) (lf 1116987273641803820) (lf 13758931077) (lf 13758931077)) (node (lf 15369789635) (lf 1103475378200330276) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 972891879459389472) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 7305676356389798494246) (lf 1204359)) (node (lf 10773348923200854310916) (lf 1080990361923141643) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503909063) (lf 918833287144243252) (lf 15503909063) (lf 15503909063)) (node (lf 61029942616135) (lf 1103490771766001706) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647185) (lf 3391859) (lf 909835988728627270) (lf 647185)) (node (lf 95119165653132) (lf 981868288764755992) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449731143) (lf 9150611981338590085174) (lf 7449731143) (lf 7449731143)) (node (lf 1144046262788145326) (lf 828753600028393480) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 117108257235077) (lf 123151744991239) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 1026932871938015260) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406036) (lf 9371954915616207143002) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2039929) (lf 1071975467966119948) (lf 2039929) (lf 2039929))) (node (node (lf 14698143899) (lf 1144013269854748683) (lf 14698143899) (lf 14698143899)) (node (lf 17114325151) (lf 7896026213243641315372) (lf 17114325151) (lf 17114325151)) (node (lf 1008927827197329612) (lf 1103490769752735756) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3260687) (lf 891813891356016662) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 7674755353052736733222) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 1026904284635299864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114362498449544) (lf 8486466143189543338036) (lf 114362498449544) (lf 114362498449544)) (node (lf 1108016365720846534) (lf 134703731900490) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1187857) (lf 3359103) (lf 130854232637544) (lf 1187857)) (node (lf 12819226795) (lf 9150620972045170425880) (lf 12819226795) (lf 12819226795)) (node (lf 12396716465226540220432) (lf 9150548943038434689100) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507124990160) (lf 828743704692031500) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 84023517546408279781031942) (lf 136347495137291) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 1008923970718318620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 9371972933313251541088) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753864851676) (lf 828753600833699860) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 4228128799) (lf 954875276826345483) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 8412670155297269645356) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 134700107284500) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 909809594409762838) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1237127) (lf 3408225) (lf 972885283060613162) (lf 1237127)) (node (lf 12416508069) (lf 7527082313574408159256) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921925) (lf 9150593965840568942644) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545428901930) (lf 1103496271203270726) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14027071633) (lf 918817891967762439) (lf 936857580453101638) (lf 14027071633)) (node (lf 12282405043) (lf 1035922479140667420) (lf 12282405043) (lf 12282405043)) (node (lf 8855446076609906966672) (lf 8855464092651374805076) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023635) (lf 8781343810401557757964) (lf 2023635) (lf 2023635))) (node (node (lf 18143619751945) (lf 1080958476085461003) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622809) (lf 123152416636956) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 1117019159479009382) (lf 14564384921) (lf 14564384921)) (node (lf 17249018081) (lf 7674728321559367811092) (lf 17249018081) (lf 17249018081))) (node (node (lf 53328528777241) (lf 1144030862645379156) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042021381) (lf 8855446056262632734764) (lf 55531042021381) (lf 55531042021381)) (node (lf 1153045214430625952) (lf 134704671178778) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3244331) (lf 8781541976481743814682) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1155085) (lf 3309929) (lf 1071965570347876400) (lf 1155085)) (node (lf 1417261) (lf 9150503878454858579992) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 9372062981116543303732) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574799) (lf 134706147213416) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7748434236364146507923) (lf 94560953008135) (lf 130849266532446) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 1144013269854748700) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 8855446079352376918102) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 909828289194442764) (lf 8523800663) (lf 8523800663))) (node (node (lf 101715094446217) (lf 1026919677798285319) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216672799) (lf 1117024657037197340) (lf 69823216672799) (lf 69823216672799)) (node (lf 1558297154224209946) (lf 1103486371437723656) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3383707) (lf 972865490508840982) (lf 3383707) (lf 3383707))) (node (node (lf 2886000675) (lf 1144034161180262490) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 9372062976718496792620) (lf 125908377247941) (lf 125908377247941)) (node (lf 1035953273856082082) (lf 1103490771363348516) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522871) (lf 7305676355290286866468) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p37476 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a4e072815902754a460138406a51f01840e8832502994a360e880bca517107c2a5528985821a8a943c6ad09811e7e3018d4c8493016412440a78f3e029a942c0d701214a0e2b885e2a503129405e51fba3f6021a93fc8170f0149f63dd8818a4f70d3419b527981b2025a93bc6ab05a11e6e05388250f35478e8f180a6a4eb0ac48df482591762092927c079056e1e6602a80a70f3222e43c0806b000a470240dc04b01251eae05387ab02791e7605387990f3a22e445487811036493c2065273838a01e493951cf8622473a939c0e90622481a938c4cf017949be0178086a4db032c24b8770a3df123c02a91eea4d701542075269819612743118770a4cf029c3cc88b9106212fa932c0df075d498e24e8770a4c3015400380688f471e8c053525180aa494292fc05502ba04f292ec5c1225d496e90588348ee301543b852598eea104a92bc1db075d49563cc80a68f0b1e1445492538fd60b42928c0a70f3222e43c0806aa3834704124524f800e01aa44fc8bd113e1b4a923c055248d493690587eaa4970574064924980aa01ba923c03300cd491602a91daa487015401a8068a3cf170426051cf80aa479c42c87d9048e003c00291cea3cf01543c487af23cd478e8f1824c900f224440351d5802a029c8ea876c8fc321643f048139152204a410c80b10411f0642c87c0a3f747ec05352418f36029a897c0a7098244bc3cc520da41a079291fc0550182020c034923da4161e4291dc0e9027548e627585a10af948de2d08d3e84eb01ec13a52358a3210fa919c83910161e5a918ca8714d630c40848af8950f2a1c083810d16692a1e543810f148548be20f854ea36313948d8477b8ef6210a916d1690b8948ae37a8722a453230c427c8bd109d22be45888ae8f431e8405352279096219c464483d917a20f2912c3470671488e1a383aaa4431bfc2d48748a43f1934893521d8762486e06b8898a43311ec04a48bf918222fc8d2521781be485625380bca3bf03548ef521381562262908c05f03b20c8c0a6520f91521f52906c7cb241722a43c2520982ba0792903c057014e1eac09f52058fba1fa416652038d520b423c7c8bb0f1d4806888886aa3ff181c8e4c6d3239221aa8f1d1e30fa947c602c91f0a3fb036404851fb8f3222e43c651df808202423e8cadf15ee08645b347778cee2fba3bac821014e1ddc3d1476b8fa21f643b587750f02207c8ef51f98f3a029a3b8c0a70f321e743b587710f02206c8efd1df00d547de053840f0f3a47d6454881aa3e71f6442c881ea3e307fc12451ef8772103a8f6c3b90a5e10528f5c347067547a607491e0a3cf019c001813a859f0b3c05347e991761fa28f2c4a3017947868f080a68f571eac8f1c8a90f3947863cf914502750b3e3d082cf0fdb1dd43f651df800e103a8eec68317251ea645c87a8a3b7019c8ddc0a723761e023dfc8910f7d472e8e587d0a3b3070c09d51d791721f423ddc8bb0f75205e45c8816a3ab22ec3cd51d3819e079405391bb0f914746076814c8f5b1eb444887d6a39f04ec03391cd8f52472e45c87808f4b22ec3d251c9918222728e3c0cf237947163ba87d8a387230c442c8bd110947063ec80a70eea1e828dfc1ff048d46f616480a70fce46ee45c87989133011c04847798ef22262889d1130e4146e62578482a36f08d48a951178dea445a8dac7570d161d3a3ffc6ef07e6167428e477d8efa1ffa8d9c6eb0ad21ca28d8c50d235f210c392877b8ef622d23bfc77f117d46b603a826ea35701cc21f51a983be17128d3c1450675469637a8748a34722b43f9c8bd0fe5467e378919ea343136c05e477f8efe22ac392519f85be0c0a8cec70f0dd61d841a5872ca3371bd43925199841600aa8cbc5c509c621848cac83f0a19464e38087488ff323043fc5191907a22f442f518f86ea2b728c6c0750885462e09b8316a3131c342ae876122fd228645086d2907f22c441f518781fa03ec374518581be0ec23dac77b0f69460e41d884d918221328c0c84d118222aa8bfc6eb0e5145f641d8845918221128bdc36d06de0bb413e5179804a009c2ff517784220b0413e51758e0e45ce09b8532a2e30af413e516f87c2005440788b90ed145b6390916b8b8645a645788b110c1459e37686110e7a14728b2c4e30a15458e104820706e145861b6837122bf081c8aec2bf04f9456e1c5836ca2b31cdc2cc81f703a60eaa8abc2fd01e204922a6c3c70a99455625483c708b5454e3788351060145460b4914f81da0492398c75f0e61453616687d111721f9a401c8b91005452e3ad873ea29302bc05c81f6a28f20748a2c8910f59450e1708300a28302d4015420b8412082c374513f80c61ca4385870d084914160798504a27b1d84398513b81b607440b781f682f705ec17f812ea273166c24551378ade1cc289ac66f0e7d44ce3758730a26312f440b912f917220c22a6c4a908a5151e2a686df0a8d175e2eb85cf0e7d44b637882350c3144ae2138546847b128c229422b847a08ac01551298892197a893c7230c0e4496456886d917a21b2891c6d9224319bc88fc59b0e7d44762248580a23718ec8825119898e136405e51178e4644563a391139156444646088bea21f1be4392510d81fa068a885c6fb0e49442627b84f90055441e2b58a6ca20b083415e825ca2071684880c4eb0af5) (ReplayFast.packedGroup 6 0x81c13e536794364d969ae8a10a6c701f403b9352a6c319cc1c5874ea6bf286c9aec07d00f64d2a7d0cfa126b70e2c3a853598cc24d5e3909355915e221a7d0cfa10e12288c379807d00ee24b439288ad105622149a68a1f06ee256c33789c726a712d42344fa18e2627ac3848a230e2a1bcc36a86e100f20e2c7d089f924724d469a788509f4326c44f5807d22b60dac39f8585033e06848828595125a05544ec84e31f421c94456883d0a1a042408788f306a6261a9a7c8af0e494d2603e807b0ce64d229a6c07d00f619945088a1b269717a433053498cbe286a9a3c7670e7d4d162728580a687016440f91f5238a47e40058248a683035c05e533f88ae116c1e09138a67b1e3c40c533b87724ce6207927f00d54cde1568380a66b00d4999c0cb00d54cc6156932f8f421f641c0532d806a103c995d27f00d14ca60208092a64f03d494c532589f61622991c66f091117862b885db8bc21cdc2ed532183aa05b40a650ed83920c4409d4fbf89f6164c2c44277850207f413b4faf9f7a3efc24e842d1f5d434e8768493093a434a876d0ed0922435a98fc02701e203cc212931d8c6218dc374531b8bfe1ba298cc31f06524c5e1e583c90dd14c56410840ca627166c2415311a3960922847d1fb04913e867d0908ea61f220c428857aa61b1a443a6530b8b42079a984d1cb048d47ce8f9824aa60f0b7c18053058926219a981c71326031d643a852ff805e119403492fda47a021297dc04d01da0bfc0b68124a51b017c94652f9818200bc03452f78cce1cfa97ac59d0e7d4bce1c480bca5e3049c09780f106014bbe2a984f30ffd4bb61da840ca5d703b40aa529d83b2017c94e52e98492004c20752e786660cb437451f3a3e6104a972d0f7094243ca971c46501094b863c0806aa5bf1eb41274015a28a005214ec29d0e7d4b7606c92db88fa024a96cc6ad25af1e1403552d58f0a49228a6c2ab0c421aa48a68248a5a714bc09f52d1858e1a82967c025047d4b3635682d0a5970efc21252c987461cfa963c20b047d4b160359275a39649d2961c03300d54b0631192bf876a103a95ec4a508494aee2f39126a573135c3625205899a1b1213bc2a9240a09da95bc27f23bd4ad601280f7060608fa959c84b113947663d491d8a433036490c52b1a4164922957c1bb034a057c0188066a55b037c0fb43c5a39a01a210ec21d06ea020a1e1c3c507861ba2955c1c710cd4aa603491cd23b14a9e3ac87130e994a4e06582a900660a040fe827723da1f7a947c8650b8549ce02682ff02490cf619e814ea4df0b24936d1ed0fd549ae0ae91d8a4d3093492fd1c50f1201aa92ac15724910cf638d8336866b0cd4370833ca47f09348fdd1f3081d47b6905806a80df015403751e780ee47ea8e0c0592381478e02c91e2a27f01f49365137855649a23b5c05b0ed5230606684bc917b124c8f348bb855a0b4245cc2b724e522c624c91ec915301dc91f48a78dd644fa452c1bd2525228e0de925e91431244935489b80ee49ba0bdc04d02f52246375913680d70154035406d80aa01b2034c05500d1091e02c8246810f01dc043427780f609da0ccc0790331066e03c819a8823016c208440f80b6103a041c0770105103602d840c882b016c20a441380b6104a125c0590495093e02c824e849b0164126413f80ae04fa09ec057027904ee02b813a889701f4225408580ee0212044c0770111223e25a84668e531bac394488982e24a3a441c8b1114121de4588876909322c442447fd91621ff23d9c8b10f6521be458886e905722f441547c3917a1f0a3b7c8a90edd21f6454887c8f4f22a43d34867917249523b4c8b90ed1208e45c888e901b22e441147f7901a1fda3e3c80d0f8d1ede40687b690cb219c432485590ce2152425c8671095210e4338842905f219c41748819136222243cc89b10f120b644d882c90e3226c438477391821dca43fc8c1110521d646088749017202c440485b9016216a41cc80b10712056405881490b3216443f48579122215a3e6c8910f991db645d876c902322ec40847cf91761f3a369c8a70da5227645286d29003228c3694773913a1b4a1bcc80106f100563b980148edf1dbc00a476d8eda00523b4c7690029019e064805500cd4a960e282b307014a8e02a81bb0196057c01881a500cd49d602c9274a3b303a402b91d8832f06ec0cb51b38e1646ca950c75d22fd1cc63758730a2af01348ab513d8dd644f2309c6ed0c250c163788304860f1bc4183511b80c2446a12ec06104b9147e377851e829b017c0a6415380be054a0aac05f02a9054602f8150829f017c0a746118dda184230cc6ed0c31185637686148c2f1bb430b45258dde1492290c6ef0a411476377851c8a471bbc29143038de20c0a184c6f106110c0637883008e571bac395472f8dd61cba396c6eb0e59450e3789142a20b0184882529f8eb21cfa94ec2c72429483602f81d102e20532033d20d00cd47460e8805f02d247420cbc07901ce06940cb529b8ece447a94cc05f03a205bc0a6523b8cde0a82394c55d0e1a1ca23f4c2ad019e0b223eec7e90fb946fe33784829013071402c8311247501be065806e884b018c21247d990b220223eac2b700b207141c087d5237d1f063e087d8a52f1cdc1d547d58faa22a44024fa1a0560c447d05295899a120a3dcc8b90f71)) (q (ReplayFast.packedGroup 6 0x1b94183543f8892196aa1ec4490af550ee272850ca3171c1c8c554398e0e04dc084853322fa1432a1bc4490cc150d63ad87508e5b0d7c396543390e21812a18c02f2677125c99d542f8df60c5c3bec7250efa22daa16c5a30af91cb6386872ca8571c342b0872e9dc706ac7715429a39a04ea107c20f04221ba2a13c6e904220dc2a12d1030b42213c42f85c4a84701ec15487a0a84301640fd8768a83f03a43d5541d88aa116c2cb812ea83701f424c8866a8330adc0e691f8a82f0d4c08ec11d06110f262a083c90849505637e8746a827074c05e48bf917e22aaa08c5e9224d503e272857ca81b1944305940ba24a1c8aa04c41700554fd602f93f4a80f17a43045405a20a09aaa01c46108be3b0aa00c6b127ff1de445953fda2164fee456883d0a194fe641f8886a6570ee424b932b08194fde914857ca7eb018c2a3431b81be035c764431386261b2c18d53f38e1a45fa9f8c65704ed4fbe2bc844aa7db013409553eb8c7609723c9c7bf0f2602129f4d25b097d4f9e2df84bca7cb0afc05e53e3819601a29f0c78700d14f7e07280e91d654f763b68782a7b700c403447ab80ae1eaa9ecc05100554f5e3ac874ca7ab17ec38c86e88fbb0aa416487dd04e94f4e24f861f081d4f4629e93cf83aa03d40aa53cd8cba4f2e1bd93c984e60daa9e3c8551192214c44086770cb61b1c3a253c5870a0b9c1b545b58b6a1a143a253c3a2221d129e0c1f30b3217729dfc5e70c0d4ef6271850ca77718bc43a886aa767138c9d951ff8bce47fa9dcc5a924424ede2e293b590ca23229d9d2210a1a20fc46253b18ec20ec2511c35d2279286e1a98987845a0c02496c12106a60c0a3e3c599268d15fe2cc851c86ab1d74395412f89f6162a094c12f003204a211cc07700f215fc511892d047222343e38375130e1d841aa82e1060604040db81db0761284633b874692b70fd43084239925a15fc511837706ea256c4c38a1b06aa0b849ae8301047228429d7c51d0dc618429d6c4f50ffd4eae27a851ca7531d8439f53a78c0a4e964378886a7471d7439f53a18cca1b129cfc0d901294e3e429882d08d54d7e2d185c491e7165427a851e8aff15fc45688f28aff15fc508888526bd4e3641e886d0c0a1b34285537989c620f4285536d89ea148a2bfc57f26da256c4968375130e08e41708306a6e71c6c2a753578eca1af29a6c3f9242713cc29050f38b5217127ecc35b03253e8611a83089e171d9c2ec45e38ec6135c2f14a25907e142a502c8810cc127e6279851e93b30ffc30b49c78e36051419c457f944a27e42bf8a050202271c4968375130e1bc43b3873f0b324e5c4ec4f078ca24d5a776c8af0e41289651289c7938e4dca512c57f140a164c9bc9346938f271c51286f500fa01ec50d8a1f110e22bc39086511f42284250fc6770cbd15fe080857f13b201f403d938d11e7271c8cd8a24919f21fc414486990be170a2bfc57f125a077c479457f8afe040403c807710d2233a4f5c5c922d21c92434c7c710d217224d8c3f922cd15fe9c789d9138e289437a857f0e4222b445a886513623f6449649b18f86040403c80770b82233e0db892c8aff4e3c4ec86ef138e2894467807700f643cc2bf89f9143e16a42e089eb1e16165427a858b0b12013c28c83c101de00ac9098ef31dc6083c108820d0dd23bb41b3871b1e0e26c48e883111dad484e1e0804f08ee024c05784549e17233c03c807d00ee01ec9a685531e15433e2fc802a943f12bc4e38a250dea287c3924fd9a35223ce1ba88f28aff271c51286f500f201f42d193510afd3c2e82f90cf1e163f6428e80470b0e4424886827b24254d3603c80770a2e16542ce8f0b1fb2011c04980ef0156068a879d38f13b212bc03e807707a64d34222843b008643cc28e87ff0b2a153478a80d5012543ce4e38a2500fa13d41e484f313f210942d184a921e54d369c789d9095e271c51286f50aa627ac2d4910f143f22b4455888522221d1433986a7143e4d349cec7650d754e6e2d1857ea73301d4222539780f201f49a2939589ca46568ca8850a71b4e3445653938eca0ec29c7c9c7144a1bd49c79391915a1c929c7c10100fa01ec9c6c83d110a1434366866114354dc63b2873e938f1d6c4e3536f90be218441e88af0a1a1b2439253678bf217dc0155365895e17229a4c4f50b11271e9b888531102271c9a4873f14361bb49b25349a6e2214c44093671f4319b49b749c7a6924dc4429882d1f42281403e80770e7a166c2cc892d138e276423583d307b228441bb837512b6261c3a682390dba185a9c5c07d00f6197a9bfc6d50e7d4d269b8885311024d229b8d3711259137626e85dea6f71a4c05e5371a6e21bc41ba8986a6e34dfc7d08a0526f64dc439f537f9f4228149bd807d00f64dfc4fc938b0b123efc36f89eb0ea21d34163867314361a7432f84a7110e1764457856f221e288a9c5c07d00f6286c9c486730956197c34e8887058e22bc3a886f30e121c94511538987161d4a9c3c23506014e1623486a70cbd23ce4798121130d4e0e3288720a703158c2ec537f9f4228149bd807900fa4d142c089d909c213ac4f587130aa215142ec937d884e14729bdc07900fa164c2cc89f9268a27629bcc6f1130e0dd44965377895e1b129bac2e106d54dce50f93718cd24dbe4ad936d86ee24b29b5c2c126d3) (q (ReplayFast.packedGroup 6 0x25bc2b1873d0e6a01e403e858109c213ac2bf953b12e617642ee84272256552ea3c91d0a737229c4be8977225225bc2b1873d0e6a132c2ec512980f201f49a288531102554403c807d268a214c440882d0fc6264c14a807700f611a435590efa2522632453c97700f201f4aa98853114e4d144b748a792ee01e403e955310a64e6c4cf910312e61c4c39a874d0b0213843f189930e7a552c3ff851d12d60fa42a284b5095a107c2a688a7084e08e44cc864f21dd554e3f18993105a22049b1955192d619ac4c1954fa6ba2632aa5c07d0ad2154c4cc89730df24d4488154b58aa61472a48c56329694e161ae945e852b0a544c987e38cd225241bb8906852b1cd403e807b131a1f8c11c93850fc608e414a898d0e6a221444a86b10ce619dc3f247e3852a263403e86752a9651c214ac98d0e6a01f403b807b2a9a260c336866b129225ac3f18295042a524411c94710c9e222c4cc882f06ba4d8c448897ca92319ac4b5873500fa01dc03d85f50c2a0f4c235882910fe4e1632f8a1f0ce61f96a48899e8fc701f403b807b0fc61f9443f882f27095536325865104722664a3fc70b28fd52d627a857e87230e44a5a554b910a225435855498abe151aaa3d3550e49551635a93ff0e4d550e170836ca5d7054c9758192aa830a043f4553f89560b0434e476ba6721daaa9ec3d9280d3f4627185349dc70dd41bb8b989dbb3b747718fd0aa77166428f55398e061be437f8d64aa6f17d431f48a9805e22a2a9ac1fb056e091a994c0d5265105ae02180ed02d6049aa99cad315ba0f6456a553189ea162aa97c5fd0055444e37a91130e8954b61db845f089545c61069170aa5703d49085445a88a068aa94c76329f54f8e01893e2aa4f0b7c092469b840a097234cc69901761a6a9ddc5e7277e19f49dd512f855a034c356912eaa4b4d1c0fb54958dee179ca4a8722a97718aca5d55238ebe1cfaa90c59d0a45547e36c86d50a9d547633586ed0b364a7aa8dc4e50a1517462e888b48eff1dfc3a254238366079a3f0c2750fc2508a76ec1b1034a3b72a8cc1db0b91174643285c88b9717442e5873eaa2f072ca8ac52f0279544e3c78082aa2306c40618084aa1f18443718522aa1b188c15580cf2686105400680132985542e9ff86aeaa130a3c043550791661c9aa82c1fb048d540e33e862caa031b842a754ff92e253f61ba8916a3e307fc8e042b1856247c2a7dc6690e7d24061ba890092f724841ba897a8403080c1008772a9f31c843b988aaa9ef1dec39054f58bea184aa79c6e30dba152a8e7c2b7239d53c64cb864786ea24f2321c6470dba190aa77c02f23b553b60068414a9d7415c1429072a9d31bd43a254e783f6530aa72d22d0e4d537e05a802329bd507e0e1941ea9c71b9c2a754e18b2a1cfaa6fc66708a94ce6009800526714cf60ed818aa65b0f8c40887829d07179c302413580be01747414133826a04cc8ea4feda67a02127bdc70f0696516a79ac10d0a253ab6031805d08853a5e1da932c9d2349341664e8d80ba3ab2741ce911d2e3a0c02f805d02b23a3274bc05f1d22017474b4e919d2205740af8f249d233cd40ad8f7a8f5b093c3d6813e9d0b3a440ac8e849d3b05747f64e8980be017474a8e891d3953761ae94da9d13056474454db80c2017413750ff9d523e9c0ad8f56a1cf43fc873862121d143fe311862b21fd4f0e9e1885ca9b3018c85154d78e92535694788c8a98f531c8ba54d382ba057c79454d18cce4bd2a67c38b075d5266a4b9498a99b19b430c54cb80c60184a64c5f50c89531e422885ca2fb138ca62917d22e9531608693bca4c31e1c40e926108194cde0df9336a9870aac8e0476b8ed60922a60c2e706d952fe0ea853d02ee053aa5ec1fb29770ae412451ed897a47b441a530d8eae4c32a5cc3c108a552de07381ab033152d638a874ea96715e40cd54b187420daaa57c4fd0d870f3c374416982d2053a35fc6bf0e6a1b0aa56c0f90a820552a55c1c9027d52a62cb844d2649526ea4d94a787164c0aa52c6f12269528e0fa84d30bbd52869a0933ea93f12ac1e78454a6fb1d642a885d909e64df42a2549b8df21beca4d549d9102214aa4dd435191d2a0ea4d8a83147e04345984a83820e043c541549b94ce2bd40848c2ca9332354471810f11b5525ea4b8905021a244aa4bc109020e25b2a4ac8ad10da18127dec1371dae3f042308fbca9271a2ca48c7110e99523e37b8720a91b13cca45c71b0dd14af622092bd088952262b487fea90f1b3c17c54858bd21812a1ac715072250d28d1c651290a21c430386c70d9e1c8c8d182f8a90b1fd445982f90d961c8aa41c1d327c94f1e2d193c70d9a1b2432d91c30e894f1e2d193c728e9520636685090c1151fe1ae945aa8fb17d4308547b905e21caa3cc71b0a8951de33b93a78bd24e9c32d54758b4615eaa39c5e910d621fc32d54718cea17b432d546f87d60ff4015529180324a42a36c04b0131225e4378896a8d71c2ca2d5469805e479aa33c22d06114c46988806aa8cb01d41385463908a14caa30c109277946d638891b4a8bf1d84384872aa8bb04dc7d3545b8ec21caaa2cc8ab221d515e0f983b0a8ab44443a35453913a210c28554518ce61d1aa27c6730e9d51362b1851ca8971cf415154498e2e4a2aa23c5990aa227e2a22c59303ed510e2f48606a883) (ReplayFast.packedGroup 6 0x184031833f0a9e4c8437686eb297e0dd44988927128624dc49e8917121217a450f86f509c60b5cab2c883110d558e33e9414aac3073c05e555f8b2e11342278273088e06841b3827b0e7e1b543a8955f2a9a00ac269808d1b21557e37686eb1302262c4cb899d0bd21bd4aa386609b2b4dfc3a84a2586ea2cba4a8c27b034228944a8844f12f63652aaec10d021e28f2512c95112a62892aadc623222555661a48334a8ef062c46d495392a651dc2379508aaaf4d54a475509846218629d2d3a50c0d254ea3b89530eca1134267950892a709ec1b383690342113c139844712a636529c1c6f5224d254e02f80611302262c2f486610eca1d843ad88871322265c4578953270555564568720aa0708c415254778b2e122c1fa827b0342165c245844d089e111c1fb802b07a61d943b0875b2a0655541ba8937124e24c44a1892b0c9651daaaac981131626144c88997133a1934a3b550380c601843b295030c85554e16086bcaaa301d40c654978ea61d44388953ea8d310b4321528f8e121d428f3c0ef025928964a885870b2e113c139827f03420da41b3827b0e7e1b543a88a251b2b00ac11782a49b23122c02882a49adf37d473d85c11ce1289637686d5088e117400b805f00c2018c096833f0a9e2894257846f1ade3644489c37512253646031806100ba014c6c88d95292e043caa84d959b7e36d46db8daf1b7235c40e6803b056e127406091e69b23018402f8d9d1b1e36446ca810f062224226b7c981133a262c4b885e90cc216a4947888a944b018c030805f00ba014c22e848b07a628946b79469292e0dd4aa8c06100be017445489091afe35e41888d72a8d336fc6dd8db51b5e35c424980c7039a0adca344d6f9b3a35bc6c78d9f1b4236946c88d95039a056c066849d01ca14bc15b87aa944b1bb44b68981131625c42f4866109c628944434951889a113c23b8475011e02344a8554f86ea2d7aaa6c279033e02f2a96c37b075d52fe489837512d9254614b861912a252fc3b2950984e6111c13c819f017a1d843ad950906ea249c49b8943127a54463288a1f26aa48aaa84c3751261540e160869ea97f0d9ca59c3af0756073c1ad81f692a306844a8549595f6287c57f54918dea1bec60849538dea1bec379833f18212546139844712a61d6c3b2895104f600aa4a8c981131626444ce8a1f0ec2221c4cb88af12a1254e1b38953039e07dc1d58279292202f2a49cdf10b8239d2a48c06300ba061c21e51ed819a47b295ac0ed25695076255941ca777192c9dd548d8c9a5252a44c6fd2a0549860669260a4ef034c93b541980b2506298fc4ad263d3f4637c8fd0a88b073ca225439807254229e3c677278d50ae0e394b2a7d71bbca4652e3818e4b8a9cdc4e328714df63ac85dca5731d8c95c53218cce481297fc0c725fd22f606888bca5bb033c45d48b180b622c296dc599289944a6247952c9f4300dca88416983a205a2776c71326f9286607a94be9407192c9df472d858a4faa2b0c5610e59275607a9320939f0d447d049cd81ae4b6a452c0571149226e060889a91231d7c44843918eb60e424e5c757292527261af942a938b011c96e49c1839e0eba4abc45708aa13d4234c3c10a450a5614a846912ad26fe00d801d134309f405d845492c718ac3b5496186ea24e24afc58b0dce0dc24aec0ad015e09f4014845492af0dd41b989390cd2240a4aac4b50b85254e1b383ae929b1b841b54469852a11a446cc37512651f96a6287e38ef6443a234c7e30e7a01e403e807706e60dd446c89030cda2534443888b115e20bc42a936308d611a41e984af12520f644a98a0d13aa1f9428e84e109ea16044f947e58fca254450449538e7a1cd44a285d90ade24fc4a8c6512455253603e807b26ba287c50c48d986e61cd446c866d071601f403d87530ea219cc37987110e12197c11c8961110e193c77648d986ea1f8c03e807700f623643308887111622bc417936308d212bc49489230e7a1cd42ec856f225224fa470c6e122b5236639a85ed04721c449ad47e58ade280c1ec856913a91f8e3f1866d0cd623623f1c7e3138a19bc1b989588fc71f8c3f288e10cce0dcc4af48e18fca23661b989508fcb19a433789ca8fc71cd41b987e50cde27249ae8887115e20fc46c89cd0ca21c8c91586fb0fc6488c4d048d98e52270451185690ae626fca6288e08fcb1cd44a8895d26ba221c44588af107e21543f289610ca21c8c91586f30df61bdc4b1894d04720e2c1a3825b114f0b9c19b47e58fca254c3948955298a23642b9836122651f9603c807d2912138427a858112ad1f8e1c589ce852b1f8c4c982950fca260c453896b0cde25244c6935d0bd2221caa6939a914f229c3f2898300fa01dc234882910fe553a894c6510e4d229e3f28983114e1f8c4c9807d00ee55444b584b512fa44a4416846b07a60f64a48896eaaa30a543f189930d5a19bc4a4898d26ba17a4443939b851a21bc303512991660a543f189930d5a12bc39e873522511f963f18993052a1cf439a807d00ee19ac4c6896b0fca221c44588af105e4d8c234897d095e1ab4894c5d90ade15644cc897321df1be439047e58fc6264c39a807d00f6197ca388a1f0ce61f9411c48a78fc6264c14a807d00ee01ec4bb939b12d6229c429882d08d21aac44090ee914f25dc453897d2252)))) (q (q (ReplayFast.packedGroup 6 0x1d6c3a653e58e2e15129a8c5ed0dee53e2783c5ed0dfa55926a0c84310e525461e783c10c211a1e10882070c2507764a8915504e6111c13c957127ca3c1c3769497292a077494d868706ea563459a46879852563c61841dd8dda07746a0954f26a24a6c1ba959d143e19dc37a8887110222bc46387452a6e4f1c34385b516b954de5a685a9272a2cf45a887172a6d56761ba957f0b6a2ddaabfc6f72a8e51c29a8c37516fa2d4c9a8929b16bd4d4637a93512b09553e3768d412afe4a6caa785b5143e221c457959d278e1a1c62c559da72a3132aa7cc5515fe553ca3885b518e555fe376929b2afd35066a0837516f6567494d8b629a8331dcada929b18bd077637695bf03ba0dd46a08b8116aa1a1c2da8b7283bb117463a8afb25360772adfd18118f5557e32795a32abe2312a47c4ff0055156e2ad8544a72b193ca474d41a72a4a6c6a055a98dc61b742a246878dfa1a0c3318687277322041bd93b88d0f13942f686fd0cc6221c445888310aa0b54ad493448b6b0fd4a3e41dd98fa3174628898f0dea168cac28855109e232442f94e90b6a17142e1868703ba56f60f09266ab7719f43279116ab6f0754ad2c0f5034555fead2957f07a651f2ad9c6d10a19553e272954e9e0f4f94ab8827912a245541398447292e2704a4a87671e0d544632886b09e0f09cc4e0859b22461cfc36d8f071a5a56c473e837516722ceca888b309cfb39f41ba95b309ca56dc50f86f52a8d56de2cd8b6f0bd2198426588870bb220fc2b88a490a1939f636a837516ae2e0c33b8e7d0b622d242ac8544ab634604ad88375166d56c6139837517022dac5aa86f50bd2139433088871116220c42a82d7268a2c440ca9591870a5302a4ac4ab0d3d46061ba8b7e9a5b562c2cd8d2d1ad20dd45a98b7d16d21394328922b115a20f42868a8703e6132c2ef4d6986ea2dea696cd691a5a56446b386f523613c1e8c08f07186e30cc61a951118593c1ead895b715fa2bd457f8f07292956deadb95bb2b7a287c33b86f51116220442a88c7268a56ac3a355bdab7231aaaddd5b9189556de6298c7f09ca553c50f55b198a22bec63384e50bd21984aa7c887111620fc42a95b6a30331e463b8c6518ea313c57c8c310dea19442728721115a20f442795b6938327048c0954f06ea5636ac68b2eaa9f553c1ba8b6516c62d6ca888b60aa9f553c1ba959d2b664f1cad88b6eab672d64a888b4e9e0f1bd4783559d96ae4f1c5c1554f86ea2e04ac38b6aa303562caa7939506ea2d4c5be8b7b23022da29cacd691a5a56449ca9584938356cc4e08c292b1f567461b49c19382315c6308c5f2a2231724e0c9c12b6a56ecadc958f15fd56ee62593c718d556e62f486510cc2221c44588af107e2154915872118aa1b24adbd345035a1432adacc53278e31fa4e0cc5118fa319c4e09584ab6731e463b8c6518ea313c62d8c3123031bd43289180a92f1d6ca4b55b18bd2194433088872b5f22bc39355ad915a1c9a9fcd3f90a19525e1c59496a7cb1d849f255ab86f656a60ca836cab430dd45b553e5a7ca02e405795a0ab4f06541bd888305aa0db2ad2cc5b18ea31e46188c4f18da168cac292292b471bf433e8744ab431bac39f859b04f609e47bd947f04ba0d74137913d0762567e0c281f6ab3b30cc9e38c2aab370dd459d559986ea2dbaac3c5e90cc20dd4445958716a9565e1ba8b44ab2b0dd45be53e58ec22544375873f08e24f92ac9c70b0c7d56465bc810f19d5563e57893c715f54f9622d83c1004645541ae83ab07620e249f280db087d56365968b3b278e2cdaac5c37516692926087810d149152be1e680270dd61c342a794af05ce0532ac4c6770d0631ba8c0c72109ca4602ac3c8552b0b1394a3a558380560bbcac0c4ff0dd1131625584c50d7d460e2729183268955fe6278c5b18f21394a3a9183a306142aabec4ff02924dcaabdd38d115934be6978d42aaf3116c1e09578aa0309e405e948303a254041b65579899a122a697c5a31a5d46068c09474aae71d8c6ca873f290655caabbc0d324cd4e8e37593a2aaeb04248d8557192a213526cac7630bbd28163ab8d94938317a4502885289ab09e43b2957108b6008c01383c1138255d426a84710d8913569b8848b0db61354979836caaeb55c40468479017a4dc41c495738db60db24e0c3671382068aab8c4c509564e728d7d1af0a254bae9758190a7531bac9d4556fa2d21c9a4a8c95102695596ab28662aadb22fc39246638bda1a0c3314617840e185aab5c843116a48aaab4c4cb2acf15bc2ec4921a222558a1d2c3f50c2d04d62cb858b0a061b9c36c812f06da1cfc09a93470749245e33b9116874b0dec13d827904e6111c3b2875b06ea0e9459a8b2f166e2cecab48b2a874b0dd41bd9567002e017402f89211286245c09683a507464ecc0c59498aacf165c226844f2ace00aaab4d2212386287aab3c08f071202f426783f7091504d62cb858b0db21cfc373836d04f609e4281812f089e11341c483a507460e140aa8135002e023c05e82a5008a133c070547791024ee64638746826b04b4015805d026a51da7adcc5b15f230c463c8c41276606cc9dc4951926225427a9cf531eb61d0c7ab555f915e48aa498c7671261528e6df8db50e86370a498c3670b2e1cfc36a875106d2557c2c3844d04e6111ca51954d00be) (ReplayFast.packedGroup 6 0x12ac35f48cf888e2be45758af507b217a43b293570d8a19cc257865b119e119a4edc13513b6559e1ba947a8d870f3436149db86ea276aa28c4d72acd276e50389daa67f17b4341865a93b71a1c4988135088e276c99f858506de0dc41bd86e505ce55342f483771dc62e6c5c287012b7219cc341959317254cfe4ed813527463b8a4edc687026a111cad887370b0a0dbc1bd954d267e0f641bb8b9b0dea55e423389db095e230ca2886baab631a1c09a84470eca1cfc36d836b2a9a17a41bd933f07b20ddc5cd86f52af2119c25795b12b731d1c8e1865aab631d94ac3c6730d7555e637a882922221d1cab9c67326ad55361bb8b90a67f0ddc5c34687826a1a1c99f954795da4dde1b98ad4a67f0dd409a868712a30ddc5c44687826a25443438273088e4ddca8095470eca52bc9a5888b06e620bc5699533267d551e5758acf15ea0f649a59523910e222c437882f2a7a0a4c235550195f252ce1b98ae0a95f0dcc56e5377826a25443438273088e0dd49bb54a18e32229a9bbd37728f70ddc5ca537786ee1d945c88b8707b24d2c445882f267f4ddc23349a18eba25a24a8c025004e2682343c9bf12a211543439140a5370124049456184b6191209ac1350ac21d94932c2a105461b1411784db01253d6e42185129e0f54f4a3d846a9db70f3c2ff4e7d86ea2ce26d3c2711a5b4ca41524a2da6de17222b0c561026a281e3b2896912a211524b4c4a309a91ece28181a10b1515863b28a05140e04d43d994bf0ac228144b4958b140a1d9413c82731262111c9a5837511022cec59c88c70dea4ae436286bd165e128c26d867308aa02f4aa68745079a0e242d483af2a022caa3d9ca050eca1ecc503d47f140d1ece2b08a0512d209cc09a84470f6628b41ec8d2d16f62df437a8725115a20f42898d9185ee1c94456886d107a52042854d2d940a0dd44b44a2d86ea2c8a3d9d34b06ea221c445886f105e369c4578b2723362ca22b0ca0512d21584331c37516d1158650289690ac2160e1ba8b308ac328144b4876504e604d44988447145a4ea42c185852b2251fc1ba8b6f16162d9c16b87010d06198c78388871102138c3d988c716821d1c2b0870d0a9e0dec5418a3f02620ebc0ed8160945b28144b4876504e6111c1ba8b6d16de1bd45164c0186ea2c7a502c765071628143a8858511c125a63b28273026a24c42238d2d12d230c461b934b1102231c73e8c352752164c2c18585185656446008c278ce61af2600cc010e021d1c3a2837b0b520ebc1d5836d1b22309a73ec44704e630c49a58881118e25b43b2827912621bd495c86c50d7a30ac25184db0ce6115405e954d0e8a0f341c485a9075e54046134969826a25a457c8c79183e0f6473e8c772752164c2c185852b223b6c76fd47f18d93b6e62d8c1f18f22be43b28931088e276c42f88c31db60ebc1d5836d03b61b8417785c5241a16a42a78c409db731e43b2893106f60e24a0a8f5b0ce615849ce94af1db3128c22a4e7d87b21bd4223939113b720ac41e89da92d309cc223934b110e222c437882f12d2369e1ec953d08d6085403f82a492d309cc13c84472696222c43289690eca4ae43628c19095e128c26d80bd0b920e2492b4da58dea367632687229a5b111c09a8765126231ac6968c692752164c2c1858518ae3674a3f8c629b3b319413986830cc61bf444088c7282a1d141bd85a9075e0eaca60836d187a364637082ef241a153a696cc6b18ca09cc37a8765088e28b635e86732a8e197a503c6c50d7a128c9444a0187361c543a849e187b245924edc513036a11aa4e0c7170c7d254e17393d492630f1c254845489a708c415044c5929a1d4223cc36b03ae068a09ac1350eca0a8c23a86c483bb23644c6413583ba09e423c81352aca24c426284a308ea134426980bd292e525403b929b071236946ce8da70e86267c4e089e0926311e4376929a898b11e409a915504f207742238931098a525ca4a929b0db2276a262c479026a55942cd84c52ae6023499f493188f204d48aa827b04f2077422395cd12a624c4a4b949513b7166ca91827325361d9c4ed8a012b6239f448ac375122928064cc896f120e264cadc898293b734b44c6493188f204d4ab2859b04f2365426281cf294104d6498813488f311e4a818479052e11dc30c49c194022514087939692a70f3407e914108b511e64a9847908e22704251847508e255e24e0d3a912a609cc22394971381135625586c088f3254c13c81dd00f201dc139844709aa525ca4a89c1275211e46c88edb1dbe3b643558a2d140e289c4c989db2b0e285a6c8c9531b2202acae74d9192a60d9c223827309aa525c4e087612965254e09a81dd1b2211d44a98367089a5764932954c92a7254c09a4d91826a06842cb844f04f60774aec802b011e3642aecc8cd06ea232aaa5d54b0a8d575e057845aabab16c42bd55d38df62c52ae8c45b0946122a234c02b024a11a28b4d1690e41573e0d180af004e116a67ac5a919e9573600c801d034602e422d55c7803a0f04ae3534f8dea4d3aae5c34706695726443886f2909571e28e85230ada57160778124ab871d549474869909e21a2ae0c027003a04aaadfc4e3110556d616b82f8ab3b1bd4ac6556580465592a91c6eb2a45563e27e802aab1b04348d8557184b6190aab2c0b508b5553e1e7845aaa6f)) (q (ReplayFast.packedGroup 6 0x5886470935aaba35744244561f846e1852b0ec75b071645ec1b7961b85821d3ab0cc71326b5585e8bb86e8ac2b1b7c9adc75b26b5584e3328610ac230f0422a560f8cee53a2b06c449278d21a62d08869220547a602b91e8aa1753543a25415aa1648aa9e6c5ed0d064f34a0a560b8ad2288ab04c5a929aa53a2a5ac4f32969581e38c825b0bea1902b02c38505ce0cfc4538349029d580e270851cabbf500491555d58cfa193c35745b58cd616d2ae3c5a9222556c627595d4aacb19dc32d86c70e8d52ce9e28385296555362d491a88ba3174439154978782116297bc531119f212442847558eaa233a0dad4970eb606d267ac2af2379020e041954c88d305342a7434f916e442a041c0830b2a0d3c37793710cd2119c377859526e219a4aef434f869e1d7404192f708d2115c25184ab19ea1cf435d4cf5a5ee020c1a7846908b20f341e085690a3926862d18cf488d35594333859d1342116c0148027003a0f341e084690ada147297bc08309ea16542c5834f25ee571cad852f7810616541a7875d0dde4bdab00c7190bfa1ba2affc5b10b463402aecd5d9172556fe1bb8afeaaf345c41b5555786e245741b6434f869e55360419579295f1bbc333859d26e14e8e1bd836ea357477c2454cfd8b6233f24afd22d0e490d3e04186ef0b2a4dc4334834f12be3b8c57e495f869e020c2ca86ef26e219a41ba93a2869f020c27a85950b16067c3779371069e199c498866529be19a422391ab295e2bd457f955712be2bdaa57d1ab010613d42ca858b033e1bbc9b8834f0cce24c433294df0cd2111caa694af06ee257c3349557172552be33495bea357020c377859526e2199c498866529be19a427a858b033e111c1ba95ff295e58044afc95f09561adc3478455017a0f048d55601aaae0dcc56f55ff89ea16542c5819f0dde4dc41a786691eb557f61b98ad2abf717e41128612abf31994a3e55f787a6501aafac7170dd157ce2ca84f52be30144ad5c04d0a454696ad591a4abdf1a0c99f91c32829185e30b827cabdb0e241b555eba2d648aaa05d40b290957a60ca8370aaaf4cfc3269556abcf138c67d55e586ea52baaf1c37515bd578623395df86e60dd45704467a8f62be2041c08308ce199cabcd57908ad57761ba95bf86ee2e6aadcc10d0a19185e2fc8616aacf1a0c37e874488cf020c233554786e62b6a9c8c2d7113e4e42a91c3d92719528612d94a088cf119ca28c765264146862f4922b115a21b44428607050e4d2a8c7caff1eb70dcc5734969821229c24aec6d50dae18fa233c765026b25a422b408388ce04d4041895d0cd24dda7a6c4af1e0f19cc35f4d918a5e3b324aec37508cd20be26b86be88cf04d43348083073f2e241bb8aec810704d4041873d0e6a0e7c1a7c38b0cce537c33487350ea61314255869312ba02f20dac38b0989020e09a8669010654043349566810706d41b980828517216440f4083836a04d4334828b069e3c1c8c78ae7026a19a4041947f15c9020e09a86690e72537c333873d0f66111c4178ad10e020f644988d91234211ac23380c701061e567ad8872810704d433483d90cce24c439e87b329be1a94a9e821b0106257c3ca84ab0fda1154169801d078204b47a651a18bd2111c414887f0cb619cc4af4d9187b236428c7c37503693c1e09a86690cce26fc0da434f826a19a40da8665231d0a2e3348735088e0a2c2f48f0707b20dd456f8ae70dfa4cfc443886f0c0a1934572834f0e522b4456b82d72b7d3c1e3338669137f0dd4569428b8cca19a48c741b5826a199422381b52b9a26fc1ec91a126960a2c1438f06a3430f64a91495f8c8645c48d0819f12bd468612c86bf09464682502c573144526fe333837715d5254e1bb8ae8905f1c64ac893c50b0e26fc1078953005506d609a86690cce19942238b91170e2e6cadc83d90e02281409a8669088e0a543328667159e2e445c385e90e020f644a3873d0f661a94a2886730956196c22a888b110200741e0882f118e04b423584670e8a1d1c06381b509260df41bf82cf1e99514633486671262537c39e864322e2257c0cf86bf094611541e7863f0dc20dac26d9546940b19a43328b910bd22e6c39a8a051726196c443888110de231c302864d173251443948b8f1716576e2d48744abb30ddc57b55cd86ee2bd2a28c73d0e6a5142adcc6670cca19a439c844717222e1c5c283d905ce56e438c95cd0956527c22a83cd0dd1573e8b893c4ab9b199c4989570ab7319a43328b910bd21cd45028b930cb6221c43786050c9a0d3c5cc439f833e0e7c2c586df0ea1564e43a88aaa43f179c37b921ea19f0b5c3828772880718643098403219d561e27d91dcaae71c6419d520589f651e22b0c5f50e32158209ac1350eca4812aa3c387017952ce8b888a6a73b0b049ce51dd8e2e367620f8544869f1c3c1a74a05a3ba2e6a1a7c34f0e55233e384874c826b281409a46878dee367209ac1350d0e233caa34a0786ea30da467c687026a233a4edc4af2b0d25460248098919f0dd44a84687826a276c46794b3140e1a1a9d1c37315c91a1e09a868713b6233c22395b9119e24c41b9844715ba2b9457393a30b0a4f14ab9837106de2b4446186e506f61c043a386730d06564c56f55b986e62b7457386f5272255ce2f488852ae6196a467ca07119d56c622a95798946) (q (ReplayFast.packedGroup 6 0x4cc2242c4870e7a12128fdc62b23f652ea9ffc1bd1d354dee20f855f088525364a68759299d4a3e35793ff21dd32a62b185dc8d2f1c4434b874e99471844afd946e991b19cc357494d929a0e2c9804a7384f20dba4d9c1f52c3d25361c58b0f03de07d438886d50dc21b7c539875913661d4c642873f129a54fc2c4837706ea2e9460596210532068c0778306990b1a449bd4a738eb216646428b0f03e65c8c539810907164c0c9808753251e323437987110d2232ac9de8ca31952193ca7b57238eb226cc0fa81ef2c3e02f4b90c75305821312b0fc395072602f2a65c2eb05d21c64a6585f52d6e51bcb0f96f8ae3f3d54753815b1f4922fe45f922aae3b02b4057869eae3702dc05c869eae331b7c37080feae2f035404a43f18bee0fc430857158f761e0ab89c6390dd15c462728510abff1c6432255818bf208a43095539809e04aa68fd5ff1a3e3472781c5f91e05417627e83d0a0b7050407f4d0daa723432829c3290dd140168068f0505124172800c7172b013c0e33286129def416c83a82851e053bceb7d86be9dcb3b948298ef705124012772cee505020a3c7794ee59dca0a14800570fadf2522e27d948aae170dec88b570383aa053a971c03b25c55b7e17083029eff075407a814c99f733ecb6f8d0e9d270f040154e879d263ce4743815d1e553a6e072813c9d273a6c749815f1efd3a6e0ac815b1d35434e24c90d288a70f34229433786760cdc0ec814eacd71bb4b8586ed2e0659aab86c2c70d45507e297941eae170b7ca45561b889e120a19ec33d0669579eb0d95e719b55c2638c96f90dd15c1e19d970581f21ba23a1c74321615c0e38d9580ae030b8c172802aadf30ba4b7c521980964862b7fc31f0dd15bf629f85390dd15bee05680af0d455be6175802aa22b1bd488a477f8dea1dfa848c6c90a15347e2d48cfa9417331c2248d1e8e8742cc3a1909093ff282c4ff85a113e15bde38d84ff05d61ba28d3c71b234d2a3e5478a9d0b622a429b9caa50b422a6a0a5c14b26e55bd607880f30dd15bce2a780f70dd15b3637a96ccade303dc2a54d0d8dee3432b77c6290ee54bce1c392f2addb005c011805d00c6101c22056d7adae2842b75c37b14215ba69b49374919f1c1c27584490b6245cc467857a99631bd437d8cb0adcf19343288c6eadcb16c4b0756e38bd2196ab70c4d708855b7e2248cbea2e716c48b956dd86a24e4ab6dc4cb2db31564b5656d7a7965a02b6ad6b9060145ce2759172ada71d642ec569b97f6086463d4bc7ad362f1ab68c0750ae21112b67c6ff244e1d12b66c6ff0e023242b65c82510655a3e2f4821905ae5a3ab3ec4eb2cf95b261399680a7ef1bfc2d884eb27ee1d12b63d1c914054a0e2659282ac3713942758cd8a74b192c33a93a4873b0e74b0d836aa93b527488e56c58e2e1ba4a97c5fb2a5d4a5633383f325291f7e2fe87dead8716c42be560387a6580ab51c3ed0a45489e9138532a34b19dcb51457d915a22ac4279111234a15f2ab6c6f52ad9541ea838606ad83154c2a456bf855a034c8de56bd868e5aee3b283aaa69f48849a788c4a8c7518c45549f98aa627e2b5cc223046600aab5bc71904b617ec20c8644ad6b21b4a9e56b3842a454ab58c2d70e02220ab57c35b27255ab620f843aad57199c245522987b21e54a9e51938b4650b49149192a38719dcb2791c30cb95aa68b8826aad4f48cc25e56a581a61f72b51c65127495a8603a8440ad3f2134a07569d901a1e32a83c8712a0d4e969d2889510da2214a2182872d015726ae49680a24b449439347e185521f82b4dc37318694e4637d9390ad331d4c13986730cb95a5e26d86bea24b4494a21567d8e0e04dcb3e56958e0e0b5c44e56939a8254f2b3ed67d0af95156a2a8892ad23029c42b85b8aaf30b9cabc88a6ab631124ad8568f8ee621aca21568d85ae1c1c441568b8936209e413844aa76f4edc3a4568985de555a967c04d259d5a1e9009442ad0b04040b052a18e1a157495056838d9215f2397c55d0e5d4e962f486b105060a349d29680a7874f0c2e24cf98b4616a467c4a8f8b4616a45475477a8ee5a062f4865c8eef1a0c3bb567f8cea31caa13d4272aad59f64678532a4e3130c938567ba68a59e6a4e865aacef106c34e56758a223504a42567394a604dc5e556718b421712b37c047025559b6332961308661b1288ad1150e490e9633583a4acd713f411556698582599e3ad8752accb03e40a854c7a98e170ab31c8cf220546e622391b8acc30d649c3565f846a1852b2ec4a308ad596e33b95deacb30d749c956578b52568ab2ac4eb0b4245d2b29c25f0c8959461fe8614ac9f19dc3808744ac9b09cc32e564babaa4ffc9ca563d8bea58f2b24c71126b55876086943a91c32384b0e56478d22132435d5645883e110a3efc2550c8909d60fe876f0fbe09d2b21c769101e0f8ab20c5f50c2958fe1a489c6ac7b107c4e0563b8cca53d2b17c6650c311606b178580a2d745ac392563989ca4472b1bc4b52c6b19dc357542d89ca50b28e8c2370c310c5616b86fb062944ae8e8912aac67588c1b556318b5245f2653c6f50df61bdc653475588ae12ac3aa562f832a5882b16c5ed0cea1972601c6fb0df2300ab15c6450c7e096434f5629ac5231542d08c46ac5316a42d18c38ac4f19dc889562586da588e17682ef0055) (ReplayFast.packedGroup 6 0xdd44a143bb861a25ec09c8133077614d42d4861d0c520d6c4744629a21e22d43da8629020e250a314c16103be250a30ec535027225ec88788ad107a04cc1dd85a9061a017c00f80171f4a169c2b588e9128604940838f248b4f277c9de810f128514d609983bda9fa0c321ddc30d027204cc1de83ba8a530d6ca6d43bb8e2a269c16b871113d21d6c3a086f300c6017c392942f116622ac1bd88790ff21d4c18c8673048a0eec31485290c3a3eda1ddc1cd0d9a14a424e83bb081a207440383828a531bcc36e806300be3ecc316864d0c9e279cb3689ec877b1c54388830d12f604e437985a10b4e14a44d789f705ae443ca1788ab0ff20c641de84e31192275a1dec2b7108a14d41008773077a423a294c139061a1bcc294872511561fe4422853512ea0b5c18c86298c524e424bac7152e6114a64bd85a102721c7c099806300be1b3436885291f6625d44648f9f0ae925d6031805f1f661d6c38a86f30dba26a4887942f11660dec43c96670ce618b4326864f13ea59b44fd48c98eb61b5436f85950c4f162439f94df03690c364bd813902661b5436f897111921c443ad89851e5616844ba830d09c625b42ca85890e7e111ca6f89912afe262a186c13312e23cac46481390eb61bcc030805f0e4a22b445988ab10f21fe4313830d1f1e1c544b28711130a1bcc36e831906261b3c1bd87530ce618bc326864f130259b44c8430d908a1bcc29a871512ca1c444c2805f0c5618a4311830c8c4f1bcc38889850e2a259439288ab00c614bc09b88db1e860c3c1ad8f410e961dcc31390a69e8704dc46d835b2e513cae464871512ca04e409989710de6018c030805f1e563d0c81d8f8b026e236c887856b115625b44228fe589c614c27a1c13302722324795871512ca25c4379872511561fe47a186d10a5a0c627a1c6f3027225ec099897111921c544b28725116a21944558845115a20f402f805d22ea236c7a1896d277a171408081db2e853d0e09989710de604e4464871512ca1c94455884522ea236c79580610ad6411a795c71512ca1c444c289710de6017c795862b0c52188c39088ad11560c34296830f0ee53cae38a8f2b12c93d0603181370622236c1ad908c9e57018c02f8fb529b204dc1ad88da919304e44bd813312e2018c02f899d0b5223247da8f2b11b604dca6c834712c93cae0308063207a017c7da956d21460c441a48964919325ec0998971133a16a409c806100be3cac8238f91209625c4296899d0b521c7c46488db026e25943bf87190c3e2612464c971133a16a42b588c912d93cae03180611d42261432186730efd3a86315955a944355b41889463221d27fe02f83111f4d04e609c893da9ba265a09cc93d02665ce4a6e973d0e2a26e4750815713de2774379806300c2017c4ff903b1f1604e451090289d4327bc4ee805f003e005c47d812b0aea04dc0868f2a93ff138c031835b13fe4ef441d88450a6a0c441c5908c9443018c02e80611d4206040c38f411fca043c0888066927b5ce4a6e813313de3d0cb9e87110a5e28842ba835b13ba017c00f8017127a04b40878f2494432884030805f1f1e188c7e44f43ae725374b9e871513721c44510813313de277427186f300c25cec42385330a623d0c82383110c5643243a590fc9e8704ccb9c94dd13de25ecb9e87151372277427186f30e222884b9d88470a62217c8be88fb05ae17140ed974710765d14b77875b0de601847a181810ee60eb4312874b20995d160ed88fb00be0174ba2574783b645f447d805f00ba4ef4ba2c1012e853a8e9218ea2ae870d6c0c5574187a612bc21e573d92f65ce4a6e8a2f02665cbc4ee89ef00c6018402f9741208e3f1c871973d0de61d243a283110c5626e438c8a20ae8325ecb9c94dd145e04ccb9789ef13ba138c4648574ae7f5cec42f573d91865cee41e93bd13ff043c49e48c980c601744ff88c3119220f4432850b2b0356042e149ff8de6018c030805f0e921d141bd86730c86556438e49e392f627fc2d485a313c523a647e85a911d15ce6b05813313de536c1a3835b137223ec09b8f2191f625ec05880a900be007c00b893d024a07dc0ef81071e415cde02e806104d6005c01093572e4a199411f57358cfa42f2b99c3f92c255cbe51785a913dd3cc64d385a9137504ce099855327e904ce09993f489cf0d6c0c841338e1a53c438987170e361bccb978965133a261439288ad116a157c41e87b510ca007c00b812b11b625ec4b688cd016202a403081f72932241428685132352077c27385ad0b9205840b38f31006a0334122824302655cbe38d972f2e630dd4484572f8de61c9445687f305ae018402e855f29320be4b96c21504d524ae1ba892aae570d1c137572980c6018481494218a5e40c2970c2df22a525ee030805d04de0d444bd4fcf8b2a16227e6c03328424b827d5c0cd01a20592186cfcf0e963eac7e6830d0a52227a7cfc35b1f3d4f769ee806a8efb0b5c3be8318a7f74fec3905727ad02085413982a0ae4b19a49ab572381260a929bcd379115956061e984af087d55a633294f787f251f2a1cc59b2ad14eee37e93baa4c312449305277855e49da9ffc15927fd4a562ce929493b319ac4ec40c5818a50e29e0c66d2b014eae2ca93aa82d303b40b44eed8b323bb2099c0570265478602b91e0a6631d9c9e04487837e))))) (q (q (q (ReplayFast.packedGroup 6 0x24f44a549858c9e2d742fa89758c2624f6118892b846a23ee4898ada91e323c456d892b11f62d844ba8b63245624f43288b5d29ea2d6a4bad47f06ba516c5ae86e10dba454c3098af316b60864325900c91f71d04495894b16b61d9447886c512ea26045b1864d11f62d724c0c35d227a10e4138497595b648ac5b1835d119a09c48ef900492971d94b1d86c50d7a186425386a3058a10d4135492b91e22b6c47d8b5d12962d8c343892a9297085456d89011255250e1bd83aa927b193c915492b96b608d4489c37315e5243e1b783af039e485a47dd47f121d23c64788b5b11f60854480890fa3362d8a480c97b28fe0d743b08b5d07560ec41bd81d311fa2d8436286bd058e485a47ed5632402280a47dc2a1233623345b148f78c761102478c74104620a844668b632456184c2fa8b5d0c9e2d849ab876511d31b14468c4c925112336a3f835d1ef6441413448cb8682467a464c0d3092646f2452c5e910e22204b938606901319dcb8583ae900f1d941d7464780a23a4a314c66926e1189e9bc919a8c4b017cb1280f50055187624c8493094243c229ac86d107a182c17b85108a57034c16684bf10721fba1b0c03101ce069406481992e2a01a2121c49707721032100c1d102e207da0c5c1cb25a504ce2ca953080a70054075935a802b03ac4bd806300c2017c09994ff221e22ac888818b133a16a4910877f06f619cc00a8965067e1b9432489852ace262a00ac18b12f6005409994ff133a014c46d85a9221e22ac42283610da245d2029d10f1156444491085a90efe0aec46688b510ca2114456883d0df2018402e805302ae15ac4b684e3277a45944af85c30a6614c412181bd01a212448fc91e124162884751418b802a04cca7f80eb03160804295897b221e22ac888861d0b52568c29a877f136a19ccb9b461d868e26ea295c97b068e3cc44dd89af0efe19cc29545ef87f219b4a3e4535a21e22ac88886f900c6018402f85a924421dfc1bd8673067e0b5487385348b4f03244528031078908060758015026653fc0c582d704020d6c1b0453580c6018402f903d1f221894296877286c304cc4bd94ff0b521dfc339910f11564444031805f00ba0d8429588f12b465cdc47b452b80c601843214361a21e22ac888922106fa16a43bf88b510ca1ed43fc86f9026e0c6474a8fb51d42127c3b58fab03c6171a100c0eb002a04cca7f818b04020d6c47e420186c225ea0c5c97b221e22ac88888ad107a08040c585a70ad623f41b0c1370c5108064bd80b100c2007c10096051375080688788ab2222018c030805f0b5248843bf90a320620dec3398ea1066a190c4d7418b80c216a42f79220826704cc4f780eb28b604cc1ae89ee826724f4a6e8133031604dc0ab8f208317080409980eb12f65374b9789b906c2018402f818b07420b9c19f436180be3a241b08f3b02ba3cb21b0c15b02be3e02100c01f002e04cc0ab81248317017c0c5945d1371062e030805f06c104ce00a80eb12f6018402f82010266060429a94dd132e062c4dc836185ce0cea0c5c181020214ac51783612766062c18897288a6b080400a897b0ae65cba099c20106b604ca0c5c4e30dfe018c030805f00ba14ccb678e951f223ed4423849f0c56032441e8e9722c904ce100801512f6017c02e818b03b604ccb97899706c214ae2b589dc86c35cfc2e241338ae600564bd852b002a04ca100d4dd11f504ce02f805d031e5c7c47490b4802b14ac4bd806300c2017c1b080150dea466c455911129fe16a49108e8d21c6411c7e38f7302660adc2968ea101ca07240ad813b04024b7a00ac3610a560054a6e89ee802b25ec031806100be017402985a90dfe537474690e3208e3f1c7b988d1006214b40ad80e511f606340ed853513ba23cc4fe85c510be217442791110402440c91c92210772005440445358a5a1bfc2d485c510be217441e91110402459491083b5002a43b21b0c52b00be01744ce8535031a076c30e8361145d18764f8897b00c6017488788ad116a20f443285c513c623cc30e89de8a6b27c44bd805f00ba23f474381db06ba28bc88788ad116a20f443294c513be23cc4f185c48a5714ac29a899c8bdf27fc818452b80c6018402f801f002e189ca6e94ff0dfe17bc4cb90e3208e3f1c2968a2112ca14ac09245efa9ba03ac32386ff00c6018402f90e3208e3f1c2968a2106ea018402f890905ce17bc19f462792f616a4a7f461da2ca5d042e4430d80c6017c4d3954911b9090e07284ef0a6504e67d38e9d1d5103ae121830d01d614d2099c06100be411c1888fc681d704e430e80eb0efe19cc03081390e3e090c099871d00c6190a30ec0eb0272018402f95cb0bdf0decab6452b870a018402f9558877b0dcc48043bb86e6252a059c0b5016619a434e42438162007cb1081a32c4203ac186897b027204cc37982430b2a165c2c28725115a22d441e88650b86244ca7e80170152024c9de9165021e243c232845f1e2d03ae186813902660eec1de94fd01d61c4449540eb8de61c5439288ad0a5614bc30e80eb0162007cb1081a30486165448942438eb61b5436f862681d720f49de80eb021e242446581110de60b5c0ab806300ba014c1ad97291d4a090c036889f0f0217bc3b440eb81d60394286461d8e2a53f4b98813706ea23521dec133077a25ec2d4830d0a6b) (ReplayFast.packedGroup 6 0x48fe0868ac8a44f1a3c35e4a8f951e4dcc557433f8e320cfa8fdd687142146b61a896baa2fb073cb1049b98cea26e4a38516d8e2254da89ec38b075544ce107827ca25b4e34aaa4a3d94ca0dd451e50fd846243c63368612a1cf036c0fb50d98b3a0ffc28e50c98e261d42229c4fb08a53a3e02a805700b63a3a5c3c0cb0d5a2e1a0f4c5c103d1428e7449246a11f19445b3414589e61c6c0a2854aa11b1bbca70504d8b4653a2825c6f90b4245b23a4c6ff244e1d22823c5930345410e0209716a08301249cf503d809e147281dc4eb2879403633b865ca00b2ebcb404fc7809a455c09281a106d93ede33586189f6b03bc079858a9f6713449894fab8582485a7cfc8fd15993e4622783d09f1f188c5104f8b8c460adc91f4f81893e258a7a1c035076e118c9968f41818201aa79dc1bf01a21e8a79cc7510d313cc6139819506dd3cbe1a3825b04d13cb62d19111109a5a0c3a24f2b8eb6587c3a84f258b3a1492790c5d901be177278bcf172082436431590f89e2f3c5c81b861f20853c5e311862121b53a8e7658f2f034e3ce2750c49f03f60ed48fd4e9d85fe0ec274ac2c70d3d1f1e37787c69d1b00940924ca98b3232a2744d24d05913696311876a976b0ee424b840e9767128cb084bb18fda4b725d7c1fd05021f725d6cae506e62bf25cec07b05520a048de4b8785520b4240ac8150f2d2d765328a630b5229c2597c0f52e052c7625483c7084928be31094bd0fb6202c3294a21a686103c4ffc00d13fb004c8e049fb894212542e149f78cca4d5a4f8c05700b20c624f7c735054127b633482a093d30d6cb5d49e78cfe16b43a249e382da277e076815093bb07640a949d7907a53124dfd2f3075526be0a2819093531bdc95d494f86ea2e1a397c0cb1d2201aa395c2c50d351c363f191648e17123c25f4305860a26fc5c3435989e6154c2a2435580a208fa183c70d0e5d0c161828bbb0ec20c145dd835928be2ef41aa8b9d0e5644cc385870d176a2ebc44885730ad22ec45268bad0b5204dc27196cf0d062eda182c355173a0c1c5da864d0c9e2ecc5dc82350cca44b430983d307f21b945d6910b115a20f45698513020204244d48304860f0c1c5d98651129e2ee24bad7010056045c181494f929e5b741a896bb03a626bc345868d0d1e2ef405e81f512e926beb4b86bf099202f41618643085e09ba4d4c357149926462cc84d70ec64e02387c1090a25143e03a937a860f0d545ce86f1129e08d42fa861507a60ff41f583f92e022eb41838101221622b441e850f09c2138c3748717175d0d564c88bbb068a1c3c983919f009a0d545dc82df129e59845d9864b176a5adc12d96b9256a0cea4c8c2df068626a44c88bb493530d0c16f894f0e32096c19d93872d6e0c0411992b52d710d561a28354932319349c38bb29303138cab5850c925704842b58520923f1bdc341874492271b9c370854892031abc44b860491e323c44898981123e2d8c495890116c124ae1ae96592d7644f413881d301b6567a480cb5d0e6a0d741d5837b2ac6231c4808b5b28b644f413886dd086e185248fc98116ba23c4489873513222d8433e891f0cda2b6c5af85ed135e24ac1d5837b2ac6230c44282830cb924ae327965a923f26045ae88f1122626445b0864f0cfa248c48f8b5b12560d1c88b89af0d0e2c241bf837d135124ae5ad899112562d824c8c6690cca2b6c5ad8b5f0c9a26bc4c888ad1b4926064788913130219a456d89af27265aec13881d31377036c03a81f6930323c44898980932321b4a21821922862bca4c0cb6128fe2d8c37a898106a22bcc4c88b5b0ca248ac1b988ad11662b6c44287790cde2d7c58e867728165b8c4dcc45f0d5d2646a3f8b630e7226424c0cb6128fe2d8c39c898116b626462fa897b0c2a0f4c1fc8b2f0c4e2cfc38b841f0fbe51bc27f96f293032d8c495c6f50e6a194491588ab22220eacb758b5e922708544958b5b12262d74a3f8b630dea26045b08651224e17a45af498192262d74a3f8b630e6a25ec3348adb135e0eac4bac37b272625d435f89438ce64452489c7350e8226445b0866915b626bc4a18b631302244a4d7c351122526462f386fd11fa192c1bd912716c60d741d5492b8cda24aa4c0d47f2dba5aec0e9945b227a1b84181817d229207dcb8680df0d7d25d60e984c901be02f40fb82c32359250e32693bf10e222cc6d2493d89260734b5f49018cfa192c2f386fd10f218bc120826891e323c44559111127a51fc1ae876116ba24044ba8b611286558a4bac76113021b12480c97516b60854480497586ba516c37086dd236e26bc309493d96c624f45ad88f11156444437a89910e8e0dec4568885137225d24d7c9af15e526e62f286e506d659345af49af8462551a4c8c67326ae26ba4c2c23525c124f65b186f511e222ac88888ad110a24f456d837315e626443a3837b130a4dd24c8c991135f2d8433b8b5e927b26445b0893d11e222cc4ce8b5e935322ac88888b30ef21abca7488c92a21267633b88a4932f07341be88c893231d945b186f511e222ac88888ad110a1b1435e86730e8e0dec3b288070756037c1ad81f7039e0dbc4c2c2732d022d7a49ecb630dea23c44559111115a22144bd893d16b619343288b5d16c21d9436286bd0ce61a3c3a38b5f06f65a04139890e927b2d8c3a0898516c2)) (q (ReplayFast.packedGroup 6 0x5e8e02a81b9248a5e5475881d503a23acc75a80790192507e43387e7283d5e7e2168ec8a48b5e7c0e98eb5248a0574bd0c7ad1d015e7e3d68e812f3e01e475981cf1d6a0574bcc579f9d023b0415d81b91d7e097c75e8eb71d9a032c01984a124a15e760658ebca48b1eb476684a103ae3acc03c81b91d020324bca9244af3749ac7595799816e3af4851ce811d820ab406497591d6e428c13f82811d765e5e106827ca83f480c75e5245a83e49147625795855e3af2922c079248a00d476584291d855e4e0669250af235e4c31d9790af27149c01497852f233644762578f8c765e162568424aea7029404e82a707725d4c30d825d0d36009475b803300d61e0440b840d0a4e5e14bc6c1d902a95d4e04e933b00665dfab57c2c5095a1a72145cec3076a0a2a517c00f0f5b098c75f400f9d96003c2188ec4801f3b2c76684371d8628bc75c8ecf01b6017431183b5093a103c40f91f5238a20d41588ebb0582003c75881d1251a485c2558ec91d8e3af4125c0d30d5a1c2a007ceb91d9e188c76584371d860ed4766849d081e207c8e282b11d7620748a28a2f001e0c4475f8ec104ca074c75b87ad1d79003e125800f031528be51784371d9528be7678eb91da25abcbaf8a2ead5f5d4c7674a2f9d6e5abc517537388623b2a3d6c2c101b601747d58ec926e602f2127c1c900ae0c443d691f9240e483c007824e8f5b002400587acaf1701ec0ff94c2aaef1aacabb5789a64e07aabc3ceb1065e3b02bc2cd911d615c1607b9704a64f055c0ae814d1d6116ae0e581c703823ac47598eb5264e16ac7405783902e5d9c88d91051d8a5e0630d8412a4bb124c92e577f9d7e097c75b577daebe3adabbcd7791d955dee0df82ad10cd5de60bc8ebeaeef472c126577585563af2bb1d76f1d895d162498ecca7b30f0c9ec541b9d7e0c94758537383f60aac24880d309563b34763807d26e63ad40e092d729854dce03e849100b64dcc40f91f5238a47e412381cb038e0c2c75893271d654dce1dc840f25af188c76745ab80b63af4069803300d61e0440b91d70b563ae415581fb2ec6091c768830b09563b34763941b0486072c0e385271d624f3c75945ab9d7a034c019806b0f1620e43c08817091a16ac30d92d71da212ac7668ec700fa090c293852f1d623b2c0b99373165e0cbc7598ec1038a5d122d5c48d01a647bc76384ab1da21aac2d584c0aee7036c18d8e812ee300ccbb6576f893a3b32bb6c0cd00d55dae1568ec0a50f034c94354fb8d123b3a2c2c2c109561a8ca9f845508ae1d5c014858529f609f2166c2810599208e1928ebe8b57127c4508413104616ac766428b8c3e5abc9e9828b0ca55da60e78eb4aecf0c8475f51f180f647c2bb2c01329755d8e0698f8185723e02bb0cec3176711bc5d951c189423b328aec6a90c42457403d80791d760d9c759515d855601648e082cf03f207fc13f915d1d754c2e310931126155d7e1328ebeaebb3accbadc1c71d994c46000800b262149de9248e8090470ed47618007001a124406982af1d9610dc9288e808d1349dc30f82af0d56034c24887eb0fce1fbc8fa88231072104c34484c10b523b3296bcebd055e034c7c08eb925ae5d6612f8ebea5af3af415786ab01a63adc01992d6aeab5d5475a920d01ea3acc0e2975787423b02baac1bb1d660d6c7bf57538d523af2ba8cf2d10755d3e29d85370dd15d3634d8270a41303249044a8d92d22a32ba5c71b0a91293e527974b15aa0434567574b820e04245c44a4f949e28c40878a4aae931d5c864574789d659e27afd4031ebd3d9eba38f6708c63b22ba3c46508be3b1aba2c2ad24a15d0e1da93d2ae8339fc732862b1c2d5cfe0288406ae7b011c09654bd80961bb437794bcae77013c09654bd878252f2385c45f0e154c2e15c87989c33070c8a287bf0f9a04f498581989c1f383c31086231ccd383e70c861f1c1d5ce60c08d7cae6f48cc25f5731833e550ab97c011081929265208b33021a2bda4b4ca4912d22bfa8cac4e5232a15eab94d63b04ba09aab93c25b04dd5c5e25a85c89dbb1394084850c9d473b7475145e38ac6178ab8ac3f92969540e33695028ac3107c2b0570b8ac654eab81c0d3175d59e622496790af55bce017927f1e815bbe37086e50c7d5bae3728614a9d753ac77e56d384c61912b5fc4370c315abe75b86031d8549f62c9858e916322c493e942aad0f13ec2c844038cd6100ab41c66b0c2159b627584492d1a221c32d5661823205042ab818eacb314042c4564dac0a09ecb19560580560684b1249d98bf208a44ec5559aab230d291fc6eb0dde1bc463d923f19dd567e120862eaadb1ccc39c86c4aad71bb43789567adce318c3278c66aab703940e5813caab30f646115555819a032c718554783f6092aa98c27906d553f6436860aa9c301fc25a846ca6fb034c16449a985ee26a28e4d1c90c094a9e98192a72da64df41c98395242d23c64788b64a9bf0ae41558e38a9b30aac1245131892244c412154bd88ee101aa2fc47b103551760669242a8b711848f6542f83e65aba9c6c6ed0dd61bbc67453878c9e2ad29bccb39021a2bf2674cce119de192c6745373829a009412e532d8d261af2989c6ed0dde4c4c327865119b94c4e37686ef260f337c3268ce6a5bf2dd43258b7ea5a7043c5a452bb88361512926c4db0d89) (q (ReplayFast.packedGroup 6 0xd445c87bf1d7a3ae4356863b24a21afc12d89b68f7f4c448f147bba28a00049f041c58622091a0cdc8b101c6009c07a8eb300f247c492291c11da20b1475e8eb9255201640e2819b1d8a3b3498587be833747c48e08ed1058a3ae40cd82c11d7607fc45892d70491066e8f891c11da20b1475c805901ea3acc75e92a9248a02ec03c88b101c6009c3e9920f0f76066c8fc41c5a3e2470476882c51d720b0475d81ff1d7a4aa41638ec1017603d475980f901ee22c46c7861b263a3b140e287c10491470675e942b1d02015407a8eb32552491403c88b123821e843f692a924063b3aa15d1f128563ae415e8ebb25522ebc1308eb6a8574aa492280f51d6601e476684a128563a0492e92a929715456954862b2973539cbbe542ba48a0ae615c8ecea48b03d4bae51f1803e003c8f880bd017e491475c805901ea3acc03c80f91162038c0138ecd038e4f7c3dfcec709321efa8f8d25923e11efe05387bf2855496692c979d1d0149665178eb5019e3af28f8d2591d8247c475f83232ea947c624692451d72016407a8eb300f222c405387a123f21efc8e291f529723b448f884a91d8a18acbb2848d081d47c607a8eb300f222c424692451d72016405387bf01c647c2a5cc0e3095647c6a5c8ecc838b071445880e3004e47c40cdc19b092e15dca60c45b1d8d52e6a158ec6a7bf116c22a85970b154c2ea0e9784a583007c00780bf117202f42538ec893fb27f420a525d8c423b3a92cc0f506f603dc1b6524590464912927c03324a1491607c80f7004a363c12e92451d8a18f631a863d0dd1491607c80f7004a097407a8eb311621eb4740979d2eb6363c31987ad1d023b4424f861b00f21dc28e6d5171d99451e0c58ecca1db3b2418d80dd1d6a3a040ae9248a0a7007c06e9280916322c4bca8ed09f1743b409f48b1aa2a0a9c0718025116212b42558ec51d9a3b1c7c5825d0616414c758852f031643b68a38242a0a70094a8a82a71f16097407a832f29813e2e45884ad1d8a12ac76383b91d9a545405280e3004e006400f8d8f0c36103c40c87bb2c4650ac31980fd1d6522c6153801f2a2a009c00c80251b1e588c458863304ba1a8c1cd8a21aed63af2319c6332e2522c60139515054e038c01280f90a0603f4758845b1d663b1c510861b0c763b144588ecc94430974351839b29810f161d08eb4849f0734baa83231d8109360e0925c848b0bac07c9052801f28847649745001e3a0412793731d89003e0078eb514423b2445c824d1d72091403c800100123acc0ea81d71d623b040ae83c521d909160078eb514423b2445c8245049a3ae40dc87991d9a0adc76081d903ae4c2c7588eb327be49243c381a91c31003e5108ec9117209141268eb90372003c0e781d31d023acc9278ec0917303340689244848b093c76282450b774dcc74042458b76093475c82b7048a3b0498591cd2f3516ee30d8ecb049e3b141268eb9037202e405b84291d9e3b0c15c80351da2494403d807d00f23aec7638eb3163a54fc0eb97490d45093e1268eb9049e3ac40ec8ec1056e288476481d11d6a034445c8e8109221dac3158ed114423b241278eb103a23ad4068849103aa3acc03c81b9049a3ae402c81d91d820adc43388311d9a170445c8e81097a117492e86a5014e215c05c80b70c361a843a085bb0aee15e47639251297200d476148b994423b24248824f1d62075475980790372093475c805903a23ad406881d91d820adc8fc91f511723b2a127cd91049d22e621b8ecf25823b0a127ca211d9222e475a80d10922093475c80590372093c76081d71d6601e47c59259049a5456bba8eb89f17093496b8eb8849f288476488b91d6a1244068824d1d720adc96b824e917328847648491049a3ae400781cf03a63a047598ecd1d82033429788b894433af47678f8b1d0228bc75a824d1d7206e415580cf085e3b14311976f144147ce18895349f173b3c1268eb924da54540648eb503a23ac476681d31d82498c18886230a5e3e2c00991f2aa2b49b41268eb903721fa4762862314420adc760930b2a2a47368e69248a617074c0ec8eb502ba3ac215cc2b9261549b6766849d24c73b143f4c42d1d9509360dc824d1d6a28bc0e781d31d023b2c7598ecd1d8201e475f825f1d7a3adc06582ad00661f5c3f4424d849a5e823f4cec9085a3b1424e9250849b1fa40ae8eb11d7e0c9412f8eb70066075475980791d7a076476082ad1d9a093476880c9037249b4aa08ebb220a446c30d92631d891fa675e87e92553033c06592459d6a28bc74047e9816e3afc131825f1d023adcbb487890fda5e4476092451d62074475a95410fd23aec13f9796a48b3afc13197911d820ab474097690f121fb476692a904be3adcbd187a9248a5e647688eb5039e4f7c164951705023b1488d8ebaaf235e8c3d492a9037207640eb95151d624f7c7629245027a3b44bc8872caa2b06e40ec81d71d624f7ca8a8eccaf471e04bb497a0a4070abc901576980de3af2954d7591d6e3af43d68e8100660c2c06580690f021ea4bcd8ebf064a3ac495497992ed23acabcdc1d303b2075c75a979b1d611f5e2499250849b470476781b92f463ae415c86212f4a3ac4765815d1d6a073c0e98eb327be3b347608079062209348f187d7019a4514764818b085a3b12bd2c2b90372074475a80c92615) (ReplayFast.packedGroup 6 0xa2c740818b1d6e0814a7d8ec51d9a0a2c7408055001a07343eb8867005a20c420a418b80660a04937413f80060af475d82c51da23af4954828b1d023b3c35497591d6e09dc16686570fd63b1c9058bb30f81000e030800f00063b248f28ec7031604fc762418b80063b24030800f250104fe76680031d9201847678ebd05163a0400780bd094e3b4430f82af227e04f61278ebe8007018475e828b1d02003c76780bd027a062c76286891da2066c255825d1d9a3b1c185813f283614bc7c58243000620843c5976c827b0a2c7408ecf1d7a4aa4006800f0c7a3b1431d84a908463b447668ec704b609540aa862b027918f630d828b1d023af435692a90d123b442558ec723de207c3f68b8705a63aec13f9170859b0aa4166424f849e18ae0e58eb08b7b19bc9a345bba64e3ad2252d5470066497a20ac02b077e0f1c761870b1d8d0a2e75e975f0b7a3b4402e84151d920374007828b094a02f475b85bb1d9e1aa415392a9145e3ad431081fb0492453490782810fd63aec96e82bf1d8116f602e84151d920374007828b094a02f495482c11d765d7c5d78eb68517105476480dd145e3ad402e800f1d8a16f41458ed1094e02f416282c1058e3ae475d8ec10562483c3f595412ef90a2e76284151d923b3c354975f086a0a2a2dec0dd1d9e017400786230c3e3ae476882c5242910562dd8ecf0d5a28bc75a84151d6216f43f78839117a3b322deca2f1d6a003496e8ec11d7e05d490845ab855612443119287106a47d490792e8882b0aac9548ecf145e3ad40de93731d8a12447c7420d89224afa0cdcecd03f2016c45c848d040a083475b8ebb05021f8405d800f027e16aa0c5cebd0d5a4aa425684a91da23b1c0c58205041a3adc9f88eba831712a47638ecd095a3b44954800d04ba04fc09e97a0827f072c0e69786827b015403e82af091a55dc9289403005a0efc8a040fb817e01aa053c179029e053429c853f2dfd003607d8ec52ede3b3405380fb1d8a038c0cd8eb103161ec441081cb0a5e22c475e840d2552003490340a7814e3ae40cd8eb1039603ec762852f11620c2c75e8ebf2552098c12f8e811d6e00cc035878b0fa64944410861b29d9029e75e819b1d62072c07d8ec50a5e029c7408a2f1d6a543476740a7a552066c75881cb01f63b1429780a71d6622c401380fd0c563b4409e807d1d8e12ac0d0845a827b066c75888b103963afc07d8ec50a5e038c3d5920702ba0c44bab8eb481fb4d0c4ff8414814f03ec762819b1d62015c45880790386029c75c8ebd01fa4aa430d8ecd0a5e12743d1882113f903f607e8ed103363ac40e1807901f63b1402b88b11d7a4aa409e87a3104204fc2558ec71d9a0ee4297840c827f03ec762819b1d62003c07e8ed11d7a04fc766852f003e02f495481c3116201e402b813d0f46216c01396fb0e8216f42bb8579298104fe95480fd1da2029c75c819b1d6203ec76282c705823b0475d83112ede04fa07ed25901f63b1424f80a71d7218ac0cd8eb1038601e402b88b10f421e8c8e2882101fa3af4a8a94bb1d02004c0028415026e476a07ec0fb1d8a127c0cd8eb1038622c403c80a71d7218ac8f140a7a4b204f40cd8eb1038601e407d8ec51162029c7688ebf04c63b3c740861f0ee1029e03c819b1d62070c458805701fa04f4053914501f63b140718025058a09741859146827b03ecbb140fd832a066c07d80fd0c7a3b2409e82c324b2066c75880fb1d8a038c00f800f094e485c05e8eb521da03743c08e810f5205748e6463d9d7a49640cd8eb1038601e407d8ec500ae22c424887a105731fb49668ece827f066c7588079038622c402b87a10fb24a9209ec19501f63b140cd8eb1003e003c07e82c5027a123424880bd1d920c6c06e8eb51d7a3a040ae90a2827b066c07d819501fa0b14960861b03363ac40e1807901f63b144588ebf04c61dc474040fdae325bbc31f86e301fd03ee0cd8eb100ae22c46c7813d057204fc75c863b1da23b3c07d8eb300f2070ca0f813d027e3ae412c801f001e02fc45c80bd094a3b2207dc0fb01fa18f209fc13f03363ac418887991d823afc0de83c48f333af43d68e81057204f430d88b125524c443cc47ad827e066c75887ad0b76003c09e82b903363ac45178eb5037a1eec8298ec91172186c6c78ebf04ca3af475b8ecf29ce457403c8ed11d6618dc31891868f77186c12c82bf1d7a3ae475d92a92f151eb676083110b771eb475c42b98fd25d14764413d827a1fa4764413d9d9a22e40cd8eb10396124c2dd802705721094293819b1d6222c407189b7027a1eec3d549b7827e0c2c0cd8eb11d9605742148ebf1d6a3b0c01a87d31d720c44bab47d39162441475d807b24a10ae609f830b03363ac401280bb091a1294256825d1d9a3b247688eb9039622e49b982b91d0104fe0cd8eb100ae22c409f848d095212942568ecd1d8e3b2476881cb00fa22e43d188391d9610a47618ecf0d4e1c2a09fc13f228a1e1c9b98e811d7a3b2c21487c1a66a3b0a3dfd333000a091a09fc19b1d6204fc0e58ecc827f1f04760819b1d6222c40718027027e149c9b984251d02186c7658429085a3afc7618ec91d9e00d445c97451d7a1efc3568eb924a218ec19086bf136d1f060cd8eb11162038c01381c92956149c212861b26e63a047658429085a3b0c7648ecf2e8a)))) (q (q (ReplayFast.packedGroup 6 0x1e4c6a28d310ad62b1c0ef8a0b10c222bc88789fe941759c44ffc5531a211e4e35d85170b3a27fc51087930e4a16642ca859d141628842b58a8103be330c45a88652ce2154c6604a218892165428b8a2e93ff166435d851713fe0dd45108c6093ff165435d8b870b3216744ff85170e6e1cf42a9856b151e2a9454d942510d206cc25a8f6b026a2b2a5c3c517170e0dd42a98a21188d2e1e0ef8595284a28be1ba8c5514430d44b6f49ff9986331c2a9856b19822a044fec1df28491e4e37d8c8306ea232c61246bb96fa1e4c5b785e90b321674594859516b211245b287370e7a154c5a584eb0b4221a4b3c84af096a19cc35d8b808f2716642b48b830b3a2ca42ca8b5908922d9439e855329ee2d2c5bb84eb0b4217b43c99678936f157c94549018b464f0a45ccd1f1a9516f636a85bc8f271be427591030b42214445788490e42187c2984775ae86127c3ba40c38076030c0d38793033122c69b38614914712d4357485ba08e4a7a411c86d0fe6521c30347ef8abe5a823f4c3852b2203d491247db8eae4cb23ebcca32bf64d9ca3791d08fa71d9433486c48f835bac8db47bfa88218523ddc3d90c091ebe20095208f5b17d4b2847ab8e6e122a3ccd2e1009a232a3b8c41f2ae11dae39381610f6a22d2385c5fb084218fa344c6692571195e364850c8c7b107ca64462b845a4b822ddc5590a8d121e013801d024910462088109021a2bea208cb37020e30ca006c00d1df23b9c1408ef4878b2dfc0838c7a86731cd41d54327899644e218ec5a11a290c6e68d8cf91a650af60e790e685731b7c37383388517192c2f3890084ef31b43278c74849f13d437a852307a6502a123c3f31e49062e1fc85210dc6584a09fc4eb2d8504f61e9862682771cdc39a848323fa122207ec66d046253d207dc493039a219a070c0492509004e1639412801f03bc0d1400d801a41541449006801b0a3c1429002801711d49cf801d1db1002606893048007002451080fb0616003c75c80131d620a2c740800d1d6a057400480a5000602fc75e80e10552002c75d8ec5220a5d4c30d8ec71d2e5d8207dc0131d620a2c740800d1d6a05740048003017e3af415482ad1d763b0492483670f024764759400faeea0022006c0091d7a0ab476082a91d760abc76882ab1d7202940098eb100163b1400687811b225e0a006c0031d7a00241558eb92ee65dfa005c009055a3b041548ebb055e3b441558eb92ece446a004c0030012002cba2831a80170024145800324da0382004c00905163a040098eb100163afc0ae83c4801700240098eb1000602fc1458e811d7a002c3c38789001a1f343f68eb5059206f41bb9208801b0e8475f400b800602fc145927680133af400180bf05163a0402a80131d623b040e4800923f2483c433878100163ae418887be801703f40098eb11d8207241458e8100aa000c05f800910ce1e040058ec3001e00b40198eb7040a000c05680a905163a04006825d0c3600ac74983bf1d8e44fc762400f80263ac476081c905163a0402a8003017e0024433878101f5002e1458e81006a003a004c0fd1d82004c75880030152003403d807d0002002c75d8ec700123adc10386471d86003c3c091d7038a5d6475c400f800602fc1458e81001a003c20a8069063616ea004c0031d8203f40048eb506360a2c7408001017e4b64767400985163a0400480131d62072400180bf001a003c0ae92470f021e1c40187a90f9a3b3445197890b520e0a07ecec101fa3ae409e813b1d860024000830b00263ac476580fb0f021ea421491471d8903ee1458e8101f6000a09dcebd027a002418580131d620724001828b1d0204fc18d8eb502ba04ec3d787d9266d04fe00180bf027e0ae43c4413f85161054740413d8616004c75881c9000602fc1458e8100aa219c3c0813f027a1054761413f800602fc1458e8100aa0c6c75a84871d7904f60098eb103920a2c7408003017e02a40068d8f1d7e0c74193813d249e3ada09ec20527b103f60098eb11d82072400180bf05163a048e7830b00263ac476081c9000602fc1458e811d96057475a831b1d7a03f476184291d8a04fc000800b26124cca07ec035082a49443c0800b23ae091a009c13d03163af41278eb9055604f429380fd0f02205c8eb92d70492004c20840fd85163a0400180bf001a003c07e9255029903f675e824f1d7204f4293830b1d9a0aac1458e810006127407e81c11d6a0c6cbb687bf000e4c543ed40fd800602fc07e424f801a003cbbc88230299062e1278ec4827b00340079779029d000e001813d1d99000e3158ebb04ee062c76280631d7a000c75c82ab05163a049548055001e0af48fc807d1d8e12a405e82c11da218f430d93108c7b000c75c925d047118ae13b8ebd00063ae4155828b1d024aa402a807b23f20af61458e81057a3b2490584151d86062c76284291d95105601a976c857b062c93142779d96062c7628ecd09265e7a127c53d1d95062e12780a30315093e0018eb925ae3af4155828b1d024aa43b5419b82e6053a07ed2d701f9062e75e80031d720aac1458e812552062c30d976f0ed5062e75e80031d720a2c7408ecf0c4608e489b8ecc827f015443391f924a21e743c0920f000a492409b82468007000c1628ed11d7a04fc76486ab092a0af475d807b05863b0415380612552) (q (ReplayFast.packedGroup 6 0x52a42c4844f0cde31d44c586af095e59341fb808f198d47661af87c321da462463b51d18b2e3f42876c861115e48ac3aa947a8f870c4c62d8a6b03be0d7c63a85c50b92168c25784b5189e307c2cb92ef1862462463b86f5230e22b43e1883d21d9473e3b2866524993b3eb928ecf0fa544e6345839093d748b4887435f8626119c89c880713d631043b28c5b13162be41af85a918f258843a984c5039e3eac3e9435f8626119c89c96bb100e076c4f58c410eca316c2e28861115e21248878c7706960d7c6058a6b273645d461884eb13fa313a89cc9eb18820c4c2338c5b070a0e2c6058c790e0e16a489c49eba54231dc189846718b6262cb9287d3095e129c26d8d4b25e631e440386f503b627aa2e8c71709f6107c2a2831318b612d4352846726b631e42af855d14d631dc0ef86f50eaa17428e6d239035259c28e0c4db234f11149658442a33f15a49d65137a26e31d28c3d3950e4244dc636515d98ea0c4c62d8c79096a57ac8a6c75508cd44f6535913d0ad231dc1898c5b221e22d44329141a3522be289ec31318b6149c63c8c310aea450489e8c74a283138c1898c5b14d645042e18861109245d47bd8c0aa2830c4c62d84b5183e45041898c5b096a307c2cb93a8a28319bc233495f8626316c88788b510ca170c1898c5b221e22ac422877f0d0219f433f934f1312263425a8c1f275a30c4271862712be14c479d8821041944fe08f83fb0a4144f62339139ae4a1f4c33984af2a15446ea3f8c76a1df15bc511500787d214727ded4630e413c86a0087228eab31d413b86510ea90c4e3b3831298cb0fd4a84445784b6572a189c313200e319463b8457223629ac2ac856318823ef46184c658ade115a2f0c67d1dbd115e87783130bc2401c63a8c7908ae592c6364457a23629ac57c831308ae31e437a913d0bba3c842ec913918ca44fc8959140a28f107c38b84f30a8945066278a6b15f21bd489e8c65227e262c91591410a3a54ec02784870f26588cb128371098e520a8a0c6e709e604fc620513f8dea2be45358c31025204249158dbd27f63f4445686cd183e21b43dd513d8b32164c6188c4f09ca1cc608493fa88af401c63a873108ae31da89cc0fd28f51cc61ae8730a26f19442da8c64a2574eac5d99348a23707cc7b9c35b076117867b981f31ee612bc2f04f73895e3dcc61891038b324e027e8caf906ee1cfc3378b949ee729ac2579007062631e42838fd10bb2164c57c8129189e0424a1d8843116a3dcc2d88c4122061ca420f8c770a8e442cadb95911815440e63c8c7518da1a6433e8f76a1df288c63b50ed82120ddc286943b0a262e542708c4f07a619bc2c5848b032a01fc0db4fd194d60c4c803856f0ab231dc6208fbd95f231d463c81091302115e328827706ee3ef2189c457062616642c98c3115f2313c2b88a6b021250ec41e88ad0ade156463b910f18810c4e22b83130ade31da189c4571fa20c4c25785df03e629ac8769007131609dc6418d45136543b622b8563186243bc45a87b503b650d46058af9026e04240b04313862650d4605431388ae0c4c7e8c55918810c4e22b857114d6442c4558845026e0c4c7e8856318610c4e22b93890ce615c45358137200e31d488588ab0ff222cc3bc840921da1abc1bd874b0ca209dc1898c650482532222bd0071316115c2ee85d9095e4a9c0f78c4121da0e4c88c50ed98ea570c3a98c8318ee19cc13b928ea147129c009445788ae533a7decb950eab03f4632445788ae07cc53544578b3230c42c98c4f09ca2be42cd900702123ef43aa845718ee351413b8c6d0dee4fea7dec15703ea166c7de809300325114b104fbd8b9e164c2cd8c1f1402302cb1081ef294e56947de8c40a0ab3b0c2bf505387b227846a08604a00f401c95c47e382121f8c9de50078cd2119a801c3d90c4d134e33684d29f1f3ae4882836a9ac33e3c6b086831acd3e3e33b867d1abd3e2e6b28d6d0cea35aa7b5c07700aa0304a77433d867a05327abc5ed0d0618ba792c1c1037e22fa768c4d70ae93b3e25396bb2726037c0094ecd85821a82765d4550d5d3b2633e828a9d8f167428e4ec5869a0d0c0944ec38bb244ac2ee4ec18bea57d275fc5a922e93af67f18f8902ba3a7a75dc2671d730b0c12e4921924221aa75bc449293a196a75ac84f10be06cc2e242df85be59aa4e3c38505ce271a759c7132a6d07c60f883b09d631d6c89e4e979dc62b92749c491097d205601d83e1102a0212740c05700aa05923bac05b0ee9364627186f927f50d860af83609b1f121c2ff9179003604926a5d61f2e91351638886958d2a1d32699c3f51f6d34c6ba594790292502268dc01b004a049a542c2ff27d929265248a850212043c5344a85950a041c6174d1581ae025a688d0910e49331e245859708b61212661c6772d01328e1a9830099071c443a84b878a9a08f421e4aa589324fba517c0550556476a510c253234d282e1ec967493ff03ccac749fd8cd242323c9c0ef039e068a35dc0d70adb011c04943458f260d142b485531a2d0d163c986bb0a2e16742ca859913fa330c6698cc709d615b42d08a8103be0d14641917510922184b38434595020d14612810706963d5a4fec5990b2a27fc3c986bb141611242b48d4b0ad627f45664a0b8ad234d21a2c345233d27fe3c985691ad51e4e35d85950b32) (ReplayFast.packedGroup 6 0x17413553279082192c993532f80c6018402e844304d6132c11896eca65b026c03453278bce50ca98ac1c103cd4c4e2a9856300a54c4627194f8a61b19d4357530b81924f72984c0352f254c162f3864b0c09178e2cc85e297235794ae68b90a21b13d488652f795c60dd45cb52a986d21ba20c7c56b031d269e37c86fb134d24b637c86fb173e0ddc58241f186b607c20c7c12106a624b402e805f031d24b649686e706a64bdc9545301888e0f42954d12d12ea0fa495452f785c624b2974c66b07fe1674a87517f87f215a48bf87350e6e4eba92ad2550d5d26c636e86df0ad226c20c5c56b03152d36230889a967f2d3459f85b116c94b6699491df0b3646fa92cd62924b2312296bc7330e761762966c733076147a603c91e899271be46495233891e118425e9233010d4b062b185990a494afe8848522a3ef0ed48fb52b59a7a35746ac8d55278e349a8fbc05b093e47da955d12b0a414aa6884892aa54b1ba4281c50325494a9e3f484fd291d4a96280802aa53f42e43559074a51f4ae439e8d94864f19bc193528baa262062260c4950d561302941c5ed0cea59e2940c759260217747ab85d88caf20f432b52778e4622b44428f2105021972937cd3b1a0a16a46ad526d86ea319a7b5c15b1ed5498e2558454a4bb01e49554e9181963a4499a525998c216c461d4cfd99fa34fa92ac45f0cb5493e37792f4a48f0e2c1b55245a72a4d54b16522d81063b7a811c4fb0a913d260018f49050a3d3a5f8cbe917f62ffc47e8bf0a03f1044522810f14d935b624a95769acb35946b6864b1ab93bae7759023050a407a912cbf117f6192c5f4521587ce316a8e8c0310192057c0344f8b80f60aa48fc4d619ac23e2a851c76323a12a363368a8d278251ba3cac3d90f2a1eea4abd0a31dbe15ac22a848712ad48262b192db0a4a4e64903c4f90249480e2b58246a3e315ac9d651e3896a1ad28edc2312c5e4e8468682a4951b476c308496992d22a3459d8107186d476e9b3823b0c314766110822f005515fe279857e95172a2c9bc8109020e30d2545ca8b148e043c53743c5878a2b228e8c4d10d89467e1339105053d4666219842729e5461e07b978ca2e713ac2d88530a2bb0ddc5a44c938df61bd4649514d8dde53428a0d6cd0e0e32ca89fc4eb25ee40ea69acd1f1a6944ae08c811f0055428e2ca912a9eaf037c85149b78dfa3d5a3f4c717136d0bae17587e88f8308d43e0436183760d820e2c2b7038944f637f95daa26f113cb2c494b8cca252a896c56b227d31963378c6493fb1d944fe45bd8b3616f288dc49125d91c2e38b870aa1db18ecb57419b83a2066a871c59d2d453ece3338fb29fa34c4c9c64f41805e3d020a2c55702893f3e2a9934c989f1c7c6274f3b8cd20a923afc75f287135163ac8d449dbf16549a44d418e264c32686c0d928bd323617597068acf159c9984c798dfe45ca63bc3932cd131d6065933a98db006495a4c5b8b2e586a627c6f51a1931062cd928298631d5cb234c1f85d25802605d74d04dd2be606b881a94d713cc7e781a2931b035c049498b809a46624c4c1250252013c9d549818932117c2e091292d9623024afc4c9117f1a3435f485d8b3619ac26583f5090517461ec912c88cf55bc8d44379aaf61c9a1afc5e713c2192c6a087ba869716a4a6b42778626316c2e88c41131631e42d4834b18ee0d7c8ae8c1f04ee22fc42e8c0b06fe31d488986ff230e22d4432867f0d022be44c4898d2bd6171425d886708ce09fc4af8379227a06cc2b58981186121761af8c75131631e41a58c770626316c2e88c410b52457460f827722261bfc8c388b510ca19fc34088bf1312263418595eb0b8a12ec424cf25265d0d2e4c58c790ba231041af8c750626316c2d4834b183e12d42e1885d2222595c76f434b940a29ac2e88c41191a313c2758c6d069621246054c6da8d61744620831318b6262c63c85a906be31d463686992e6932366468c0b233a055c2e88c41131631e437f831318b616a489e4c8d8ba2310442484e3233e30c2424c5d118820c4c62d898b18f216a48ba884910c245025cac75b26c2228a4c5c98b270a31da4c5c75b15f2262c36c8b9523a2307a5cac35f229a3f4257cc5d118821be41898c5b06be31d46278b95183e461c45688b5109e219491c967103522be25cac31318b60d7c63a84b51729262e1af914d1e76174462086f906be31d439088b30ef23f4460f8c8d13153f461898c5b06be31d42e88c410df21c8445987790eb6228c33993889e770c4c62d835f18ea12d460f85971b3b06d42c4476b826e1daa5cac31318b61744620835f189e4534825498b8eb6165c7e886d52a6d1f0e3ad94ce8eab1c4c3ad875123ba15141c996768bc31d849f94277a26e09da2e8caf90ba2586463c45d186be31d43aa867d18da1c5c2e88c4f09f6178463b90ed13161f0a2e8c31318b6168c2e88c1f06be31d43aa867d18da19fc340831318b6149c4c4898d0bc231dc87691370f86170c2e288bf1e76157c20f88210826438a2f0c35f18ea17843aa45d186be31d43aa867d18da1d041898c5b0ba2313c2d1915d22351d563a0831318b60d7c63a91d9139231dc3aa8c1f096a4574b2585a318da1744627498b8abe36723aac6f50626316c63a9187116622ac3bc911106ee41343a38b95189e0dec3aa84fb0b2e))) (q (ReplayFast.packedGroup 6 0x132426d80bc8c6718cc35f53d98b121cec3744399907a27821cbc397073202f2319d56d0c654f5e09193e0a787100428f851d07da3caa200c59d09ee1b2479584010a4918d637186350a9d40f681e851ea7531bd42d1916aa4db1cf439b86bca2e7014421f4d31888e3b7a4e3c347138d250e4a1854e8c570dd4522433b86761944326839b1a620dd43154d3186761934328839b16e518aeb73862b06ee2fba4d7c37516e51e6661987e314d90cee19d917327b20e6c5b589af0f321664a5a89f907d24ea493647999a9a1bdc1a38b6b19be2ad408485592aea3d5469281291a3613ec3cc8d30a753046c9d449af869a156403a81f3135d45ce9ec9173286a356a8b9d3d91a0a4f0c1cd8d4d06764f5c69294590b621be4888884529d2187c8b953d7956a2dac3f18cdf27ae49b29f0c11b00554f0e19d8767069207cc9e153d98c9e0e6c5b3837518c618ac98b53d79196158c08d93ab07d24ea2500c75914014f0e1c283ac9a6f0dd46354c6d87d23caa4a1c13102c10d0e37a85a30efe1a9c8b5433b868634ec3278d3706764e021cdc385068e52821a1c39b16d60d0c315877186ee2f9a1a1c39b27110cee1a1833a873731b43278b67068e52841bd839b16de4d3c5a089430ee131b63278c6d068618ac19d931786ee2f8a636c64f070a0d1ca50837518c50cee8a182330c561bc4173871904b60cec63680631d5a4c5caff4c8d991a0cda9d7c5a90efd4ea646e92e0a72b318c9c6c37516cd4e269368b6aa7032d6c1ba8c569d470d44b6f82e122a6088c11990550de227fc751811b022e4d9a9bcc9ff2be94dce39e851ca6db13f4751536785c2454c1a8823322c25b7c0778126a53f4a7c857534383be5c5a9a0d7030d5d4cde4b289b2a6630d6c989505585c20d444c3457f89e6166482a45518aa215fa82ad4470aa24152997c35128cd4c4e3b39456a5e7166ca5252bf86b63ad2955c0d7075d4a9e1ad83aaa54b04dc7d44f399e721d3a940c86b10fe5a02938c59d0619425e2798ea29e031cf41524eff83a2054a77dcf011dfe118422f8efa9dff425c2328efe9e033c0485484632131485e154901ca3cb1a743a946958e261a526a5c1e3237935066a08d4aa3c325c4b334d9dac2a36728ecc3531d61465e0fa80bca2570d447584015802a4afa88cc0152ac1442600a92a48a0700542815047802a4aaa7d5c015254d262e00a898a9eaf00548ec4f2b802a44aa546c01515193b3e00a8f569d6b005476748b1802a22c24ffc01513fd3ab600a952e9d470054b624d31802a34c26a5c0151a95321600a91e4943700549ec4647802a191a009c0150025284e00a964c941f0054b8449f5802a58124e8c01526cd270e00a9582937f005479549b5802a3eaa4d9c0152c6526b600a961e934f00544d949a3802a485a4bdc015137d25d600a897492e3005464247d7802a1f5a487c015121d25b600a970e85bf005416f4965802a4bca49bc0152e01241600a96f891c7005493848dd802a5ae246dc0152c45235600a96248807005420148af802a51ba44bc015268108ae00a822a817b005405e485b802a4462015c01500551b2600a91088c1f0b8450d45cf8b4227aa2c2c5e70e065b1a294c32313b90eee44b88a2861b19bc8a541b58ca202c20d4c6cd0f7503ae33793a8816b168405a943b232e20ec0d4969e816b06b475a940e816711249d340b1aa4656b2054c01525024f5a04ac11700c70054b6a4061a6b61b5436f875b0716320c3a984c52c4206840cf85930b12216c0da86670b09017e00a973d0056442402ec3ed1d8d014e35d8125025203cc3ff4023ae0a053a010d6b111890056a6e8014803f0ed41f0401786a61d9c0f983ac802b14a4030805d04de4db41a391e10776005498980170ece174c2ac89a70e4a22ac3fc801f12da274447189a305ae54b48c5401f8ab2269c8f093130e4a22b441e9499277a53fa00bd313068e12bc4bd80eb00a652fc293806300be005c2e4854f09c252649fe830c802f217c430883d115e1c9436486fb12ca2374adc89a2802b00549fa8052802b018c02e844100c209ac1a380b10152017c011801f002e132c00a812b265e101c04a86ed0c1e4d1c2e78e8711aa411c7514015a686018c02e844107a601841358215003e005c01086ef07f216641aa8015016a049447993f52a76269c99b8a0f0166487c78b89c313ea112450943bba3c20eea1dec76527410eee9b6806300ba0eeca6d834712ca1bec39288ad107a3ab41ad931311b625b41de80eb0aea24141e9843e920b018c02f850b09c2153a1ded3130ab225b44b8946112090eee9b683bd0775249e3bc88c90d5d0eee030805d2e560eec030805d1d5a4c4c4d1826f00c201741ad88dd021a09ac3e98215046226d48d189ac8777536c1a383ba802b452c9a393f500290ef69b6837500c20174493826b04620ef2493c6fb0e4a22b4436806300ba249c99889370ca210fc030805d07a65cb4305536da3c253c2998c06300ba008421f93310fa60d528f0c06100ba0d4413749098e6e0ec20f0c1e123c10c3648481df061902d605a80230cde11528eac4b723a94d860848794a6ab167c39f534d8b2a4db29a4c491081928763278a1ca687018c02e96e0943b1bdc50e4f218cea09da50ec6751e41283e50e940d141d4cde37186df00c60184322533180c2) (q (ReplayFast.packedGroup 6 0x3d3e7a6833f240a0ddc4e5899117362e3c7a78a4b2216077c45a886526be48b45c64f4f93962e6c4f48f4f06f64d3c5c55205827a49ea7a6c375067e26444e588f11e9a0dcc57387650df6442c45588b52222219478383af03b64d7c9168ad89e9b0dd409e91ea9a2315ac9d5433f867e34441cf4f0786f60e241c3874727c23c1a688c33f08db0dd49bb433fa40a0cfc4e58af528a22bac1ec827708da54f44398871108622cc688446d95ea2bac5678aff08da09da673c35b28c911b61ec919b05260a1c456882b110a11b47a69680867f2e446739451240a09dc1bb8305245254f4527887313d2210c19f89e11715339e09e920524f62e4410a86fb0c060ddc39288ad107a144c0848a4f06b65194673527b86ee2e12902c9cb06ea51449028b911eb6466c1b988ad060a5ad45705205827a0dd48f586fb2409493e1b98a30a40b2e443018a54a3d70dcc56851db86ea2b9c3138ad68c7b1c5c31e5199a4f24eda4a9c37312a5322e37c86fb1915459e33491daa08f411c15050f7935a5c3284bcbf32bb10a8e06b82a2a04734c450f4fcf9a564fec4794f4f867e27a279ac66f249d3c5ea4d8cb09d2b1bbc84b4d2b834204ca673c37714952f561bb88f0979b2d6c1bb8bd8974f2e9c1bb8b1094ab0bdc8d74985816e0e24b74496d86ea2b423dfc75b254e07c434a89ac884704343929433115a180c41e8f34871b0d5c37882e122865b7c1118233022e3ab49bc433f8e2e1d940f889650d1a4fc4211870b26ae49b435f86e30dca1b5c3338ed90a9e509c99295b686770fbcb41413da86a04f2175d6f5024d0b7e138832104d504f619d838d027a0bac1fc885d0e920b7c19f8f170f7d10161fc84048f7f0cec09e83f90e920e34175885d17a91d2611a87be85d704f41c6833b0e92193c17583f910ba0cfc5f942eb85e20baa3a4c38d05e204f419d83f910ba34aa202c56325b643c427b84f928710f361fc80750ad64af42fb84f722cd0bae09e833b05bf1c6c27983f90aa63f3cb8a873d080a0b7cb60413d879a0bac1c6833b12da193c09e8985067e30ba09ec33b130a25b432783cd05d60cec3a48c3f18e604f4aec496d879a0e3419d896d130a30ca4b6c33b130a0cec1c682eb079a31f46218bd5027b04f442e474985d60e3419f833a8ac304347b686ad1e9d0f363a483cd0c9e0bac19d856112da193c1ba8b3292db313c39288ad107a0dcc79a94c507a62f3442ec66d2a1115862b08749879a0bac1b9864f071a0cec19f8a5517e608c44e8433fac0e1c6412d94c9095a3a54a65927b067d15860ab82eb071a0cec37687190bea096cb0394c92e3612b40118e9508ad0f361c6833b05e21844695431386f61d22175c38d0676158434c82eb19ce408c327855910ba26144b6831318e63074626867708920f32811c33b071a339c17585610d3226141898c7d2b12156442e896d28820f3687b893108b20f34a3c4ce785d60cec4e3856119ce193c1b9837514aa156442e896d16a22ddc37a958d0c222f0252aca550c2308c43084ce7871a0cec4e382eb06ea1584178837319ce291437b8725115a22ac4429111204633c467582e72799408e37b8725115644444568885107a043479a943307a6085430c86150cda1b945fe93cd17e9339e3768ce717de3efe2c98f718cda4d1a42ec71b0cd621743eb8149204525b67df893124090bae19d838d0ac20bac11a823112da2f5478bc64f2bb125b619d82eb046208d41c685611a56193c5f942eb871a0cec4e385610d3225b4175864f1e2e4b84699827718b230746398677096a576433686190fae05248cc812914923dc278bc33b0ac20bac3278bf30c2319b430c83fd0c212fce1b995e285d74b8419d8bf30cda1f5c38d82ea97e70e345edcd2b17ab2e5c1bb8afa92db0cec69985610dda43f430a83fd07d64b844b68f170c9e2f541b98c5904ee3074626960d18e52f561828bdb17e62f54b068bec9e2f0cec376871b0c2a0ff41f589050dd25bdc45782531a6625b422c92e1071a43f44e385610d3247ac2a08ce71e2e34aca20cc2104ee11246284d2b86e64bda673cc6f19ce358c695959d157947ae19d86150dda5bdc45782530e360ff41f5890523d550e611b8225005521761fa84cb10ba455421d54338e4a22b441e87f32b660be219fc5f50e321bb4a648641083a0cfa9b9c0ef22c143c630a86190dc64dca3dfc6150f7e17dc2fc93d68c2319b49e090f10c221b74175542b815a02ec26f433f8e325c6c74a8023067d46168c284dea83f03bc1b6438d871a0cea4e8c075069a09c21c6c347077a0e34b5d4611915e27443084ef39de6024216fc0ed024a013416f5047a5360a8a309c76506f6309c88a440587e2184437185f9208d0b7e30c8613080a2742115c22b0bee0b7a26accc709aa1212a0dc5f91e5545e68bc96f4a76f51b48218444a147199c8514c6d8ad623cc63693aaa67b2d041ba8c3c8e9316a4271874927664edc08081312679504e4c488f2a81b16a48b5433b867650261c296bca8071d9425384db22320ebaa00d1490d4534662b5918c99fb33f468c53fd83ee0eba9fdd03d02494fd628f84330a454fce3b283390d794fc634684230c7d489e3b292270179052e27d814aa51f2dbc5f5808119990e3e05e81f5251d0e361c7838d27c14fbe3b19102a7db1bbc27a86e8a7c3) (ReplayFast.packedGroup 6 0x136464782771842310c6068c7d14da233c6288965033a504a647c4cb06ea2c945a38b8116222de452288cf12ae2d5234ac343098e132c3b384d90d2a27064d683af03de5c8442d4695a66204f464986950ca22a0c39288ad107a21a63858375187a4ef4616470b96624ef45a04695823a1a546108c4318ce30cc8018c7c8d2b04747d595a086870d0c1fbc85d1a1a540a1a1c34307ee154c34a864f0ca21c2c8a38c628e170d0c1fb86950ca2193c1ac938c8d2b04741a183f70aa61a5463391472dcd1a561a183f7023a154cad0864d228e26ba1fbd3f106861bbc257811d027a323c34a866f0b3a452c4e086ef0b3a19bc8a583f68d2b04741a184af0d2a3174621895718a251044344695823a4e2432683f72c9226ba1fbc11d027a323c257869486870d0c13f84af0e160fdc3278651145a4edc9f74a2d98ae318c6168af5264a2a0c5168a66a7e7077c2e453ef8ca204f48f0935585ae1bec39288ab0ff227c445a8865222222cc3bc837511e22dbc4948b6922d6279c2e48a110cee16bc864c37d238e1aca1fbc70b0686133c26184af07ee1d6c4d690c887ef047409e93891962320c62e96e718662bec38b83f726a94c9638b83f69907193408e89af0e2e0dd41fb8423966e108c522470b895e1c2c327865127dd1c2e1a184cf098612bc08e93890c9a1c2c3ad89ad264a320cb7353258eb6320c4d7470b823a04f4647870b13833174621940d18f91c2e08e813d191e1a561ba8b61168e50345c04343a7e658649f986950ca2193c08e942b027a22fc1a1827718ae306c6318c6b2c1a107c38589c118963b643718635883e1c5c9924343a7e61a5408e942b117e1944327813d06ea23c45b78b6706861c5c20f870b13822d3c3218ed92b5218d495f9686a7e71a549f8c6510c9e12bc9f7d28f276e592463153b786ea59245b3528f8ca229541ba827718ae30f43df8c6a94ab23c45b78b6916821efe33b96088d2b04749c4864d095e4a3c52a869518ba5b9c6198afb0f7e4d5680f8a6d145b077c51646958eb626bc34a84df01be533a52ac4af251e04f408e9389285622fc52a8c5d2dce31f420f870b13823b64371841f0e2e4ea46289325ad0e47742a792bf8abe3dfa52ac13d023a32c49c4864d0e4a26bc1ba88ad083e270459b8b2510da17941ec8a550c114a3e08e938924260e6609e8c8f27121c941ba88ad166e2c941cc8b46a42730846218c3307b21c327d5c375166e2c945a39003170102a62b1871101510fde20f87ef0fbe0f9c1fb802b02823eaa8f0cc0706ea2c2a644c6f90df63222647c6f90df6323a8d6c6771aa1428e1fc885c8323064c0768190a00f54c405e4d958dbe1b8cb154cfd80ea01c421a92db240e4b024abc5951dbe128c4ab48bf894e1a7a3e8c55324250e3e1fc962e823b04743e9811d0d1222fc26d84c9257e1f441c74c8b85561cba5d1c3fb009a149245fd451023a22fc3e949bb8d92257c092802b07d200524afc56b0a3e15ac8038f2a917f132426d84af023a1a244e589bb0dde19a44fe972520aa259431486730d1e257c45f880728062e8c0ed836d054a1b9c049804b0ada14841a2919b0efe22d492c886506ea17244784ba3845e1b240ce8f571d5a10641f483d12cba31b47e3934c9343268467e4b778df61bdc64d49bb823a26ec26d87d2937704744dd84c90fa526ee08e89bb0fa31f444d6917d100d26ee4dd811c9493067c2c749bb8d1219a4b9287d31d6a4afc3b2945106a20e3c347896528060db404186e70db616449aa495f80360884b9148bfae4a1a3c33488bf0fa61c5c20f8965100e500c0e894e306d9067601380191366235413c819d01791f463ab866912e21af21c7d3252e49051e17784ff028e067407f411d8fa204744af838f2e66473c36e89be92bf132434886be8fa30e3c33292b90fa1254e2a484290a9d1f4608e838f0cca30c48e789ad0dda1d5c99088e126e2167c0cf91e08d2754641d7438f823a26ec26b92b90d7e1cf43498691071e07bc6ca47638dee322a1dfc4e5287909664988bb3088104768d6876309ae4e848d684d727de46b48518259023a4d9a12cc259235a428c3e89337012e0efc4a9864d16ee0dd4639495382524a3c5418002877f096409e9376823b135c2b883572732463494883bf11ba047420347d1a35a135c9f787d112be46b23e8d1ad09ae4fbc12c91ad09ae04f49bb92b90e7a04f45c8864d1492466c45687f3107a3c2c2ac89530fa230bc9de8c3e8fa30dd43e895b492a7254c5d15337adf65a5a4ddc259027a26ec99b537983425a22779c0491de54c96b8686a3016e4c929bbc07506b61a6a8d6c259027a4ddc4ddd6dd06a246b40e989bb0d354dde3b2825926ee473c4fb93a1094e1a8cb8680b72d760d6c992537784b24cde5c8864d212d1a6e138826f0d360b1416193f2a64b1d949fe43598e2e107c1ac520593fe1512783c6e70a8922fe913868d26ad0cfe026802a84b30cfcb6e8351235a074c8a18223046609649b389910d9207dc26d80731e0d09663b2807503e209bc12c93e1117e02f27a7c0b704fa3d361c493749e0f09bc170863292bf50bc9b343eba4f62ba219fc33f2c7657e41f583fd12be473c4fb868f26d24cda19fcf4d067e04f43b2899113963d3c57488f115fe1bec88588ab116a44444328f07075e076c9af922d15e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c5c3b3933114da440c57d8c3308221c94456883d28c2144c621831387a65b62109c11d06ea084c18984c7898e193c847431384260dcc1ba811d027a0c4c32785cf15bd0c4e2e78bda8427084c082856306861664785421386e60dd40828343023a04f4109831301fa2b5456896490ac228c4b68850f07a6476a2b0c6fb0fca563456b8ad909171564ac343138ca20dd45989331025228fc2b087e50ab22d02109c375027a3c5c5ed80fd26620c4a0c8c27b042504b60f9835b0ee206440964423846e1eb2189c42316d508963b381f318810416189864f020a122c2f883f9044a2174aec422587f217bca7b96410e7a0fe411b82251376005407893728be3122c13b81050dde0c4c328864f18ae318c5c885f118364bbc2ce830d187a31ac33b93ae8be317c4b248c6a8be312d43df83591879122e08283130c9e122c2f883f910ba425a2f8c48b06261944327938c89170414189848b0b6a17bca7b873d2e2a0dd41b9830515b612d4b248cfc8917041437783130ca20dd41b98b9116b6122c25a86a7163e4bbc2ce830d16824ebc5b7448b8ca204f4585964926a9041618986510c9e04f4082848b18c657642e7cc650b9d122e18981050ca2193c1a1813d0c6a16d46168c57180e2bd45c886fb0cde122c61e8a2d264a1ab40948a67150636c4aba81df1e96312c7998597074f0e9c39f448b8cde02d46259215089a0f4c386444d8b2e19bc2458483011e023422685f08c6b041413b8313023a04f44a185f512ae2bac57984b52c922bfcb0687bf15e22bbc27d8717083e58f4b1584ab0c69255e1bb89430bea041413b8313023a04f407e8305171e12d4b248d9517361c5c20f963d2c1a58ac5c684ab09f618d24a1c313020a19441a18c2d18ae2bd460d84b52c924a3c2878a67150613660ef936f2e2d041618986510c9e0dd44a18105212e31945b34105928611741b98375062619441a1813d0b6a13645c88b3116d21bec3378725115a20f40829325150650cc289943b042a0f4c5a782a52952316c047808d0be3259450941058df61c94456883d125224945988b410e16138c8b28111020a4e442f985f12c85250e1ba83130ca2193c09e8943212e173c5b34943827a0c4c328837506e6136416b86fb0e4a22cc45588b50ef244443fc886513e2250c07e8903060a2b8456d84b512aa5c5c0e0964915ce279c50886772191250e1b98375062619443278b1f16b612d49db935489b3478407e8ad086270c4c4a18c6509b1250e189811d027a2f6c07e85cf84620fdea8184d307334ca4a0243138686047418986ef07ee317457d839925de16741f98c430b9e077c4f58bdb0b520c3463e45cfa20e4e645364399823a0fdc647831317b604746108afb18ba0d0c1cc835918850e6609e811d181a1bec13b839914da077c4f585cf0b52314463e877b8b2a36721cccd190732102462885a1227d0fde08e877b07ed24e62b593988ef70474189834317b604741ba8b6b16f217a409e8b110df61c949c888ad116a138443687b50ef62d1c2a98717083e5ab4b22850f0a960f4c0328a450262501c17b81628ef71bec39288b50f6a22b43f9886d06ea2dac5bc85e9272224e449a84eb09de13b45aa83990c5604dc3bd95b502c6058410d821726151dee08082f72bee4d321cccc6d0442339a189c11d06260fdc6474313827a04741a18399186631746068afb0df6255c1898c430a1e1c5c20f901f14da46c488581df18a222d427d87b512850c4e5ed866f0df630cc57d80b518a24854189901f0ef64ef2189c07506b6339c758822f18fa0c4c5094957823a0e64619813d271230341a18c2107b2255c287901f0a261dee3bd910a92af04749099388873304749c48399023a04f41ba8b3716222de437d85e919064e442718b468733047409e938906860dd458886fb0732143c21144c796e619345b543f7935e1934ad0434387ee193c1a184c72c92425a31ec13d193a193465244d9823a2f6a263c9c1098e04742da834317b6193c84b44c7868604744e084af098e255c1fb864f1f56425c31e84d89f5710144e044d999fa09dc6ca837715fe2bcc575960d15e1131e1a1811d138212bc1fb864f1f5613642638fd904ee451c31e95d8a28f04f46499003159e2bb457f8aef0d6719dc3278af70c4e1c943bf83d3115a22cc2d8964128fa22143bc8af1046e089439e86b30a060a0c2c48447143d400e1bb8b8b171225943b38725115a20f41d793bd03e6293a7ecc767098e136408e837506e62b5456f863d12ca2b5c3f28a3103e60eba31ed63d0c7a22fe16288be9f570fdc32789c1068612bc08e942b117e425cb1e8cfd04ee36541bb8aff15e61efc5774d9597162e3c3df8b9a99fb0dd41b98ad715c223c43df8ae693830d0c1fb865117211dc60f98fd88d2b1dc45b543f7823a2f6c1a1c3f70686131c26c8695138226b498149c1823a0d0c67e86510c9e1a544e0939499fb0d0c34a8767027a15fc08e8343027a3c5c34a93311382323cad08375084527062ac84c7083e36549f246958686131c3b384d913821a52647d6e718cd1a561a186950ac6132c09e8cfd0ace09647d58c8f0ca2400c1ba8277187a301c60d8c6b14ce233c625500396de2c7c5858b69168228fc4678b4e991f0d0c34a813d023a323a7d5c4f524fa23cc0778988991f159c2b184c70996) (ReplayFast.packedGroup 6 0x33fc6a485b106350c7667c831d063527ae06f84de8b8b35844f541bf831e33b42718a2906a61434420883b107a21c4888884510be47648a18d6b042a1bfc2d493b3227a182c2e18fe50b8a06fc15d84bb0cfa47da5d0cb7b06ee2fda5c9c5150dd12e2632587958bce1e5256ed5930e45283e9ea8ead141d2b561f9934c95131c54544453587aa47520d4c1a90a692aa625a88a32e2e255435a89fb055e07048e945578aae13cc7634a898eae1d42278c4f104eb4d74b71934b056a09d252cca451e5527661bd8a588803276420090d88c0b17a430296030ee529e62f491c894b3284c2578c5a94ab02bc8e04a5389764902522c2ed04f628c61b895ed001d28b61e98a2c87df19ac1f78c5a945f2aa425a8a78945b138496d493d8cee596c48b960f127a1aba513c2ad11911eb63d68b68942f407c2088a8892eb07fc4ba49eb8d3242e24e7cc01183527069f086c4935f3dd4757815f1ff125d614187dc92af28fc1ba8a6692870dd413b477d8df61df21fec6e707f9025617080948983034c26049378df245022a2c6e30a8907a606881e888070cec201492d8b2e44da19dc5f706750cb61969186919f13dc871479d80b61e723f1c05527b91f7e0658a2e8f8303a470c47bf855e35b22f8c37b1e61173e067977a801307040044545879e4f7a0f4c1c103d10b961cd85f1025a0b942e7842109fa1c5c2af85448b9f17c409682e50c1e08d40c78351125a005c39088ad107a00a417091432dbe555c7a782150202003c2e7856128221f043d693bd06ee2f0a2e7c5cf0e164ef41bb8bca8be30d4417096df20aa450c8b080ef00c60e6c75189df020208548db801726ce44ac08e8c930e4222b4455886d108a0fa496d87bf179a17c41bb8a3f16824a9458545f1974217c456e47bf802e510c30386cd0f7e2c3c1bb8ba48f7f1efc1bb8b5f168a290c75f8b7c8f7f005c52b8bdd15c21efc5e747c1907a335ca91943b1976158467b47bf83be1daa3d7cb35277a2d123d6c0171646174459a408d8cde02341524799a456267445947498a0611442c446b3820a4b6a319c1f701b6037c319826e8c4f056c7e44309a7ae237418443fd85c64f5c3d7893687d7179437296b30c0d0d5eb69843e85cb0d5c49b82e4823b0d4437384f909ee018a082c3fb07d24f5c364970a802f005c08e810487b708c413843058eb60e2c79c411d87d608d41ed4017820a0474182801707f9143e59b93bd168d0e362ac91dc860b04143278651023a005c28784c6802f0414182811d027a415400b419184aa0642109c3512285005e1098ea326ce01d42b88016860b0c141c6811d027a041482a8ba6871b0c1409e8651020a2c2c1bb905517410c16182838d023a04141fec4c706ee1acc3268626871b0ff4182811d0c9e194408284c70c1e4c5a182c3fd060a0e34082811d06a6063c30782e122865b7c04a821522c22614080800f0ac218d4386922916f20ddc5fa470d964a0ddc5dc4635966e0ddc5e2438d820a0c1408e83fd16d60ddc3078be6860b04141fe83570ca2183c1c682e122865b7c04a822322c247647a7800f0ac22f341828377163e12d452a43058ca22f2c5f2830517d612d43df45cf977e0ddc59843fd87fa173c31a81050c9a04745b986b386ee41545f74635820a04742e783fd1a9a354c88588ab222222b444282e1279a44ac6ad45cf87fa041408e84c70c9e1944287c37720aa2f8a1fec3fd0209065ea1d935f032e50b21fec3fd26ce0d44116932f25e201c413843fd823a143c82a83fd0ca2173c1a886fb0e4a22ac88885f1168244ac52a8b6f0d4e44f22f8c6fb0e4a22d43da837714a659ccb6f81df2d090ff62f883510df6047439288ad115622d4436888522221ed443283fd0c6a29145bc8b4716d604dc89596df22862e040808215269e44f42d4837f06fa058ca0389fb261245aa31ac6fb0e4a22d443283772256415452c8bd12a9a2ff2313d05517cd17c65b0837720aa2f7a2e7cb5b06ee41545ec450f883e1c5c2a987df0a1d16de33b913c8ac317ec20c83e70a023e42287cf0706a2454c181823324090b964ba802500c508d611a82e5194510766ad864d1ac50ff6513935d142d0b9637282e305ca22bcb2f43eb87f21d221edc9cf236e1f0468d82e5115d0d0e204843a862705444ef84f92a75084e2cc85630ece0d44378873f20aa450c338822304661b243ff409586ae0254b6f401786ae07cc00b8165a5d60764273412d8466505a082c11d027a0d0c082821302ca55acab38405025a0c4c3278a6918122bdc61786fb06ee55d45c98fbf189904b6b6883fd02590c4e109811d02ca0414ab38405025209dc1a18afb18de30cc80f8313188615647aa83db18fa1a643418f7687b74c0c1d085da862704743cc4165842609dc0828343023a04f418985b501fa108c20285611806143c1f587672c9210745768aeb120e2b3c5778aff0cee04b4519910f026e233c31391150efe1acc45a8af107b60dfc1be85b70f6a164cbc985df03b60592096c57100ea04b220ec0fd0ac210141bb8b89171610743f18a4a883b03f43b3813d0ac2300c2028571231a07c420e90028ac317d437685590e2e107cb6c87df115e13fcb7886e88627084c0828343023a04f42878651180e1bec3b393312206299c57a8c2d15061c94456883d28c2144c1898c3c8a1f)) (q (ReplayFast.packedGroup 6 0x576234ad5e12c920e2ca5388e10c86300c0d187210032009c45689b3107a2214139962d26621a546268af71dba28ca1cec38f073928ce4a48375249d2526525837714650e760318bdb17b20e74031894f00c6005c39388b30ef217e44788615aa0258dc8c745f99156444445987792bba0ddc1ba8949128e2f7a1cec75b07f2185437286dd0bf20e7413e924691f723ec5c7c37706ea2e3a5f0c84f18a2310ca2084eb0b012f7e49e827697bb250c5914bd987f2158c878494f89ce57f457544e786ee253a0a1c14309cd2f561ba8b28979b0dd45cd49c38e2e270a5e1c28f1df92f069b086c70ba12efe39088ad107a17445948cc128c22a021e1c3c314512e8637c8fbc9713199495c4b2d894e1d4a595d329131a0632566cccb1a4e11246aa4abfa502510a514c20b263521ce383887293ff1de44328aa88d2f1d6c1c9869692b3256459584eb165926160ef88b510ca5c5a4b8c5970b19256627284e3167921ce95996548e931d6c1d0875288771d5c99042138876110425182128d672f141d7469b802e2da42e88b228c871d6c05b80b9072a479231ac569233918ce1fc90f08c431824a0385e71abd183ea698e84812f25448ef8097013209ac056801b04b917ee90887508837111420d84de8b97574402391fd0122120c057954e8a071c84456883d10da50449df8d0b199e278467244858e920db2239c575216d107698691b92afd10662f3862e87d747f424143e7993a193c64d43d187a654821e5c6fb0ba10d464fd85ad0efd0d2eb8186b08613172c239858885fb345c566813719650b96a56931c85c7009c9ef42358dbe1b741e842238c962292109c0dd09bd06fe9838cee82772b2455f8f9f156d04b61118d648237192c56441178d921aca04ac1371a25018e895806306a24c4c031807506a2183c04a82e327890256031818f046a2814307812d06a202548a196df130a009c17091610346046c01485030202085403a86f102760f2c08b81bf002e28a4171836b06f6084cb6682e51d5a2f045f842e5974219dc50888c310da22145ee94072dc60f4c98042e3a2e209ba08bc07506a2045c34d41bf85c604ec031860f025a0d4404a91432dbe261401382e122c2068c08d8235140a063c0df9143042a5b7c51481010426171418496cd02fa0ea41bd8bf123f62f620dfc2e300c6183c1a8812d012a450c4c2802705c245840d180290de251ac75691090de628a4171813b00c608d43078351025a02548a196df130a009c17091610346046c0c78101042a084c5e6817d07520dec17e81bf1a7a4ecc68341bf837e21ac43991111086284428983d919a106fea218d43037e343a171c063031e183c11a8351228604b404a96df130a009c17091610346046c09d82e5194e01d434d86350e3e00a438e8bbf279e1bc428183cb1d1e040439088ad116622ac436883d0ef244441f5870b06ee2f945f58959127904ee0318351012a0b8401480751d463e3c137411b889e0f9c08d813b0c4108b66b090bc82370f9c08d4223883a193c3288d50820b48dc694406386a25b7c03182e304460414116936685fb33b48fd8ce0823b072c7eb41058b32041408e944c85c7018c37891530dce1b8437282e30d660bac0388bc280c70d4403196de84671b943708644842735ac6698cf324523572031c063070a084c116822306a22f8a031c35100c65aec9c981d304260bf411982230de20d2c36f86e30d920baa1a5c1f7178a18cc0398c0a86132e2466843038cea46b2093c43704dd046e09d88e3243a1212031c2130466018c09380ef05fa08b48b0406393fe084c17e8223045a0d4408e811b06120fa4031830314464eac38e8970860727fc03185690e3a145c08d821304460d44184811d05fa08b44b893ed079e1622031c11b0426088c1a8830907d204744ff822d28d6106403182e506062f8c379837b0c86098421f84af06962f7c5ff434b8bf62f4c1a58be08bf745741a58bd480c710641f4811d06a2018c220843b04c250ac2fd4be387524dd45e2827c93ff084c11689ff26cd2f065f188fd17b11c365b7837717d51a565998377178118d631a870d0ba21a525f1c37716e92f7e1bb8b8293ff084c119822313fe0d4408d83090aa62f7c20b87372a963a725efc35102360c241f494b497bb2fa45ecc37716d928a65148b7e97a30e24aa143cb88320f2c38e86e89173347c45c8d350b42345a5c4cced1abe2e246aa4bc386a209c25dbc6e10dce48ba3cacbed17861e545db46279eea189c7574bcfa0024db401549879ece3d7c7ae497b87623b3c1d5497192e21bc410794271e9a003a4b8c2e12aae3d3c00746438bf60b1c32148ddab220e143a4cb2f0669188605680bb12f512262ce84888baf175c3108623214d175e814861f206911c67fc8eaf02ba3f221a9c1f512e10b0e2eb92ac822f27a41a9826f05865b740f682230eca07c417e8987009a045c46e80bd22c21a343c9926d0e910eb62388ed882cb05941d64bcd86a242da5e5c017216d2f1605680b703ed2efe37882e1221117ee2fd8643292a0f425dcd47328852e4e018802f00050ff61378eb907550fb675d83aa863b19dc76540638b3a0474763851f07da046c1fe806286071bc417096df06062e4a18dc31d06350c0e37285fb0bfa4f5c1814ba78cde54925d2c137193128a61bb8bfa8637) (q (ReplayFast.packedGroup 6 0x2a1a386c06304ee1a44385cd450d2e0e2c26e46918bd2018ca4885fd0e46449c33b965b115a22cc4428779201a1abc338c1fd2d4917f661b80b11849143e031835301320d0cad084e786ea2cdc0588b248687319c6198afb18422f0453641ff994e3bb43b141c589ce09fc0318353013207145bb8721116621e43bc938906860dd45b38b1f03fe2da21a1c72111661de443c8c63183609dc0ffd30d0cea17b49228a1d097218bc0ff87dc838b0d4c0e2859900c61c9c45688ab10da143c1a18eed0ec617f4338912505e61a2a338c375129a2dc45a280610bce433c2758b528bfb3bb43b183530c86018c13b940b07a64b6c373910d22b50d0e39388ab115a21b42cc8063194e17f41ba856306865044179860486872df41a18b708bfb329c39388ad110a09dca0583d30ac64b6c96093ab0dce28c41398cc32c5a31ca287d111110a21b434885fd0ce2143a348cf170b320dd45888b7905ae1a2e2b186048ce331bc13b8e83279a0f4c37392da8bfb3bb40308be08a1f31f41ba8b80838b4cc40318099038a1c9c456883d0a1e2a0c2fe8375294e1c2a2feca83185a4ef4a538c3c8a1f0d4c0319331038a1c9c456883d11661de443688ab0a1e17f434586f70ce11a3651b8bab146919c61ba868b0bce4efc179877300c2529c4ac45fd907a19c4a46868d175617f452f468d910a304c4dc82768bfb20f45d58aeb28c2529c60a450f9e2e529c28741c580c64cc46538721115a20f404c85fd0ab207145418868838b0d4c27393310bfa15640318ca70e4222b441e868b243e523401f850f038a2efc5038b3a838b179c39088b310f24cc413f80630ece557cadd964b0cfa52240e6837b2bbe18bc02d83af055a034c0fd81ef0b9a23241648153052a1fac152920b241e4d1c994806b038a35ca287ca1717d2143c1ba8bbc8bfb4cc40318129013217f45418f748bfb0d4c0319331194e1c84456883d025217f4345834312d23dd21a1d48d07a6179c39088b310f2592c33e862d095e0d0a345c67106ea2ccc5d58b208ce330bc5ca83788bfb018c0948a171ee90e6615283990541178e3b38ca889cf139c2cc86ef06a60264338934689cf018c1a9809907972f6c1cf8b91036a0de4273953306e62baa1a9c0170d1250bc417867306a61a3c346868b09ba0dec88b80630796158c2f183a1216d0f2e04c81290e1a25a41e58f3d1eea08642ac8c03177e30da26ec76712960eba1a9c6890ece000c41792b90e7a0d4c3488767135a269c26e435386a60eba0c8c5fd03211516293893689ef12ac2a2405d89ee01724d8c9b122fd30262cc9208935319344d44bfb80c657625e6c063258d017e023805e849f1654127424d81a209320c8c2ed0321293e177941e80a7011c0294795838647a2061c1bb0185140e95c873d1e15025e30a837306ea2b62001d37700c6000c01cc03906e656fa001cbfb000619cc3b2911706f60ebc5e294008007329c5fd867300c602649bb809700062e4201ccbcd15cd000e95c873d09ae018c00185591e15000e26b85bf0e4222b444289910252140c6048a4f00061e547b780c7007248ccb714c0986e60034b64827697f72fec35f84c92d2e25925fdc76517f602dc1d781cf22f530065c788f097ff13d42ca8fce97f71d94b4b89e9105e4ff25fbc67311452fce25a87272a8a22cc45a877910ca2aa445189552e2e19ec33c81c11a952fc61e98101258106a643681a88a270264600809905e22a0c91588b30ef222b4442883d06ea2cc45b585130a1a1b345e48b6897df1afc5f5c67311492fa665a93bd1979276e60b84f1a09a276c9d443d590da09dca429443007e0f4c2f4888507aa2f2462e8afb17d2263c13b8885109e510462884f128e92fa62ca8d11296a29b4aa68c4297cf48ac459866917c71d9461388a4979319dc92a4bbd8ba230ca5adcb5b16d658dc5b44bab87b242442e84b95983a0f646174adba4f2345456d4b8d9a6e2dba56fcacf2a9a2e2a0d4c3d903510f2e5d58bbd07962f22319c3d90c1509b6acb8276813302641c2863304da0fe404c834710ba2bc2319c26d0ad618ca136c26d0132018c00b8347171a09c419c8d2d15bd09b604c834900ea0f6cae7826c971b0d1c13883392d7d2b7e1a38269233245c456f4af185ce0e14abc84850dba4faa242c2e7070a4f148b8848495bf04a483790191e3a3dd41448a4e95b71d9c2cc85de929707bc8cb492784e6491234ac711172918565c6837715e117e61ba91ea88db033c0e091bc86a707bc1a94099813219b415284d301fa0e62211c75b07160ebc8a4917d112d026604c962f0cca3c0c4a587db077a10d4b94409980c62f6c04c842300c6005caf0837506e62b445698adb0df612d439088b30ef21854986964917e50e765c78af28133108c03180170132524439088b30bf21de4478861515d50266031839d0846026400b871f0eb60e2cb0c92a7025215d480c8f1d1eea0a4c527442380c61a545ed40998132108c04b439f88da0e7a34ac063002e1a5456f95e106ea0dcc573890315a223fc915965b2c4e245c33b88b306fa0dfc4934adf8d2a0e7403180172bc20dd41b98ad105ae592403094a715be25649a846958ece0e74031801704ee1a54a4887210bf22bfc567965b10120a341488d151dcd1a56030869497b3139c5754af784ee19cc33a874f0e22) (ReplayFast.packedGroup 6 0x4524149c69d2ccd099e3348398838b0d6c03a83ed00360712001c017000506d609e83e6800702640018063171a000c0318099139e000c0318099172209fc054922b116622ac3bc9111036a099c4c18c6712fe2f7a133c37516b506d691588ab2222000c0318099172202a40da89fd03e219a43b2806309e24e020f8cc4b06ea2d3a0e2c35b04ce467c882809305421cd40f84003802e02a400181c505260dd41b988f117022ca44a0894517e62df2149c1c50006018c0548c7d18c2309457f834305261cd419c83b1070a076ca4891692e2d0a4e031800315fe0ddc5cd80a918c230940e28c7d0686369a0e2c003036a07141ba837316522b9ca0489ed13fa2df458a827316b217a437d844926b107163b28003036a1bbc0318c2515fe0ddc5cd86290cd227f413b834518aa04d422490f4800706d4054922b116622ac3bc911100060dd41b988f1038a0a4c5928911121a24f4591429386ea0dcc149922b11564444456886d0dea0e345bc83cb0bd2502ca21827307a60bcc14f82a10ee61cd439e84e1296a148c5a386bb2a5a48821c6d22b116a2194455911111661de4456882b0dea58dc9b189e72e2e478c451892f07190f2e91588ad110a2de42f48661088e112476f8b54871b3c9415791c6852748ac45a88651156444445987790dea018c5ed88ff12062b4c4f38aa92e2e478c45181e31e4a33d20e2c0a900060dd44788373245622ac88881b50eca0714569866913fa13c458d41c58eca02a4001837511e248ac4559111116606d40e2866909e227f4334972517d62d4a0e2c7650152000c1ba88f106e648ac45a886511564444456886d0dea06d4031940911fe240c56883512bc217a4a05944327220f4c1ee8217038a1cf4a5a8ad70b52488427795eb06fa0dfc29a41c5a11a13c456c4003a45622ac88888b30ef2018c00181c517b2259c4b58c2104fe2f7a0e2c003245622d443288b30ef222b40da80630152071413f83d4838b48ac45a886500c62f6c60084b512aa592c2d4876306b25762001d22b115644440da806301521d940018bd9183219a40e2400399ce018c0018be704ed000e91588b510ca06d403180a914663004a0480032bc20a4c1ac8ade852748ac456886d28861bd4a058293051a468477c845f24f242121a1c06306b61c9c4c28a70838b27f44ed41b599ce02a404c81c5027a0d0c26c81b506ea0dcc4788b6b163e24a44928bf30cc506d6054834306ea23c41b984d9038a04f427381b5027a1c9c455911111661de404c86f507962c5c488890d127a1a6a1a1c1c5068e04f4031812901320e3404c8063038a04f426c8343068e143c2fe922b11660e1419c899d04ed1366a0481c4871b2a0c7ac41c5802e0714054838d00c602641ba872711661de426c8b8d16b62c7a26cc0a9071a07141ba872711564444459877911e20dcc27384d9036b2f540da8b3a89b3018c1e58911121a24f45ee43cbac6e06d459a41c581520e34031809929220f2c0e28c5718ce299c60d8af51506136461641c58ca2285c61981c518410f2e031949101520e3404c83430e4622d443283cb18ae299c60d934315e90f2e04c8063071a0f2c13f83430d2209da1c6c017071a0dd403180990e4e22b441e888509ba2a0c5c88b310a1a27b433186cd04e6144c32e44dd86ea1c9c456883d00c604a434684dd17aa06a459d44dd8132018c1ba837309ba3cec99486690e4e22cc37a856717c62cd22b3c727115a20f41bc85d107be0f5c08695b9122250cc27482171d163d4406587e289bb13741cf438d802e018ca4880630152026439188b510ca0e3462b8a6715ea2e440ef85c9095e1f4a1c6c0630e4622cc1c6866917c609da289c6732e4902a61a980a88a1f0e341cf837506e61376a998378871b17f491588ad073e548c5ec4353868e0c4e3b38385075502a600b80a882cb07cc1ad876700ea15c40b241c587b246ba054c38d0ace0e3403181c506a602641ac80a917224e24644827f0e4622cc455877922221fe426e8375147e2c2c494892516822da416b918b127a0dec1898b8c89bb018c6448723115644444598779172209fc4bf898304ee24f43858c6a8627351434b84dc8153071438581c5071a0d641a980a900c6143c2cc86ef268e0a54649837506262df458a85e9281628b49c843138e4622ac88888b30ef20dcc1ba831311a624f452143138e4622b443688ab06ea16642b1831320323f241798605161e04dc5a2450f86ea166478b8b110e460b5c45688ab16f221b434540a986a607141c6870d0b321cc413f80a906b2018c601827728161c8c3b3850f14e20d640318c0304ee502c39187670a1e30442898c468a1f17a44598779115a22145e4850e8e63018c51981c5071a0d6456d87308ec72e2c1bb8aee8e63018c2b18f1d062640641498fc9170a04dc5c5470d86b2018c6218a6d181a144e09b856306263f22287c8b50f6a22ac88888b30ef222b4442806317ba20249ae893d03b63a0446f438da662018c0e283530132143c386838d06ea2cc451f85130fca2dbca538b40871b2a0c6168a67180e2bd437d87311b2213841c68c3c8e1b018c1e5827f0e1a1c2c1ba87630dea574a3b1c3750e4622b443687630e4622cc3bc88ad110a20f403181290d1a1eb4a0585e91eea15643ee8b1717922cea3eed4c501622c623b1c2f72886)))) (q (q (ReplayFast.packedGroup 6 0x6cc1cf85e90bf21bec16b837506e64c44b0c8ad683670c641a181b324f61bec0d6838b0eb617a48938723115a22cc5c788850ef20f2c5ed8af70d5e1ac432e84bb175d06ce0d6838b0eb60c642f481a915d22b3c37d91270e4622b414388850cba514457b8afa835b0c640468039035a566c0d4866f04fe17a4046845d04da1bec1ba8941128a449c391940b2722086c10b88ad11660f5c27284e9110a1dbc13a968b114906b60d4808d06320d0c01c866f0bd2318461b8aff292230444cd899f224e1c8ca058215007e22b445988b507a60f5c41e884f03c6219463e88a50cf219ec33a8c7307ba3154272943b113e06b408181b305b6503c3b685c90b4a294a1eec66f0ac2113426784c312ca284c1eac08f05490d0e0d483dd07da0e7c0d483d507da0f54a53806106860c642f4837306ea1c9c892896d12b222b417986fb113d0f561a181a90b360c640468375162a3d6c33793470bd21bec16b93111696449c17b93310ab204a46de43438ece0c6404681a906860f5461b838b0e4622cc1cf866f0b7a513c45243d58352023418c834307aa0f7403083e707db16f49ad43e786ee025caba822514950f760d4808d0b3600e43379347044a04a44b48dc087ab1d9c2f48aff15da0e2ca538aef26221c8416a88ad248e2214b4c4319811a06a4af0866f06321bbc2ce914b2b2a09da1a8cc55239a4bbc623431984ee0234aca83750e4e22b441e964916e226a4b0c87ae84db0dd458a42678db21622127c5971b39065e4a68cac82231d9c89192da811b018c04683d5035204440cb859d0cde1bbc9a3922b116622b40f186f528160f4c4ce88b510ca213c1ba8c5d049e31442d1846714da155c8e68c42849f167433786ef268e48ac459899d03c60dd462e86f528160f4c45a8865049e099c2ab811f188616a49a789d90b85099e536848703be4d942264197835248ac45983d5011a22b44369443042a078c08886f5281600fc337899d04fe22d44328885109e20f40cb837518660eec1eb859719ce30cc4c78a170a1a138427482670b11065e915808d07aa06a42cd866f268e22cc4ce81e3044a04a450b8dc082231bd4046940b07a648ac456886d288608541ea88b3035219bc4ce85e9110a22ac0f18afb16220b5c3b982a109c209cc088934b0dde16742239347237e2d8425793a90b122d52088c6f5245622ac04685e907aa22cc0d4866f133a22b4436944303c62c4457d82d70ee6085c49a940b007e22149ae827f116a2194427883d08ba065c5b08b3707ae04441a884e90ede209c13a41978dea0234a0583d307aa48ac45981a90cde26742f488ab222222b4442859b268e065c36d8afb16222cdc9e682d716e64c44b6d8b4683c719bc4528673099a1afa0cbc66f09a22fba046c0630119058e33783e705c2130c26789652e62401a046c27706ea09dc91588b510ca22ac42288ad109e20f40d48b0f125e24cc16b83dd16f209b45af808d16a6044459a859d25de2d1409f96550dce0bb44af8a4282231bd4272942d287656140cb951b0ee6039c08883b70f7a17ac3b7408d83522c3c5af82d7126648ac45a87b5115621143fc86f5011a4bbc1f991f1168a4d3452185a9026e04043b5917502c60c648d181e309de13b47e6408da4560f54456883d166a0de41e981a9011a339c10a822f243e2dc42b0844d1426130c2678964811b2cd42cb866f14862a1cadc91a30f5e138410a94a905420a94046896504f609e404789f5017a113c524426da45622b41ea8277035219bc2cd8767268e3cd459a822514862a1c09489d71b7a156413643dd83520f54337922b115644443b283dd16be52bc59a84f106f22d4c1e984cd07cf485422643dd8eca0f540d4922b115a20f42cd9123010652bc7d98589166a0f4ca8d8b5287ab018c1e583d52bc248ac456886d288617a44598779110a0f7497b43d586ee0f2c031922b11661de4456888510da0f545708ae30bd2510c1eec6772cb64d0480643d5a45622b443686f506e609dc57d85e9288619dc93b43cba8a206a21ddcafb18a230cc62e943b285a06949af438d8b522cf21a2c5a912a906a60318017068a06a41c686fb0006085489383750bd22c8a1c6c37516010d1600b83448353005c0d48375068b000c10a912504ed0d0e60194a7292106a600b8343068a06a40018215071a0eec37d921f0e46449c45985e90ef22df45b88b5f0eb61c441c591b50e9e2fdc5bc43bb8006085458a8b090eb6487c5868711071646d43a78b0f162219cc1dd9442871b000c10a838d0df61c8c456882317e253f21c6c215162a3bb458286f928222c3a0d4c003042a0e3437d8723224e22b42f481a916690e360588b02868b005c57486fb00060854a08827686871bd40018215002e48ac89388ad0d9a17a443687f3109e09dc587860b2b6a06a41e98101166a4d343e892c116a62d145af904b08be51d2133c44704e907162d8974681530f64288400380065924054809904ce000c3ad8063172250d40e2838b1d620ebc5e291490e92108c79d869c84cf000ca1a964900060d0c13341c58eb607121a1c35b1d61099e001875b01520d0c13380170006018c1c5875b01521c9c45988b510f221941a28bdb11f6253c92b9716868b018c1c5875b075e578484b88e122fa07dc2f486f7057a5a5c13586732b3d0d0e1c583af178a) (q (ReplayFast.packedGroup 6 0x2441a88332416209481080dd205a0ab41549025203a237c77488fb204e3d042158e9e91f744a42bc88f186ce3f4a46fd01d01ba40b406a8e9f2ee23ff414b915e919f1054813400981ba40b446f90208003037481690310926233c77480d501ae408446f8e9f00aa3f8c06e902d092602fc418800124ba055c75e8fd3205e14f4597400180aa20d4418920b0012000403448e181ba237c81648cf81ba40b48188493017e233c7f180db1d3e4084017806b0f1620e446fd2872065237674f802f01ba40b4249945a919f01dc06e902d2062124c46e88cf0011237606e902d017e20c425e88d388ca409c214902e919f01540398e9e918305dc7c440dd81ba09ba458c087050a0d9c80e48a5838240c2434cdc10e7d209e11880989013018c4048c708697067405e81a314e50c7650888c70ef251dc8fd834b063917260ef85c890130dd45ba47e59506023454547e38e0a1bf465947dd9626043c64347bd86ea2d5a3d7c37516d91eb62d494d522791eae03182768ed70edc2318aa52d3a02123b1c5192a711d3e5338a711d9229b23a4cc5d0c96315a3a1ca6714d2192c536432186424412244c48918d1169627585a48e63006c746472d8e5a00a4bc7470d8d4e12fa385ccaf011a327235ac06309dd1a6e1ae8eb48d2f17d41d2c3a501311a4600b93828d1b005cb2d468b847608a4015467b972601a21f8c49d07e119e606b929a8cc7016c03e849723f1198615595048b8b1cd43d545678a7a054229ac13d0119148e45c808d020b04144d08d088a3f081c031823e89cf0dd458944238846568a111c6750445137610c8063181d12162b1824688e70dd45b14405802e1c8a1f8c0cb055636921edc48f08be23021e2c03126750e3e06982cf24ce09fc22e904286a71ea440b852f093a5cbca8b43319efe157c9e7410593420412195c66b223d0c4e79b8e9902b63df2129c05500b63a92038c071065508b6699809880e3095c1a3825304b60cc4130807100e634cc04c822d0626096c7bd83470aea0d4ca1a8eb50b8908b669980991ef60d1c20283f9071e1b242918015116250d411680ef0b150d4e1a384848663095c1a383db06620fc41a38f7b027a0c4c239433184ae0d1c1ed8af084af0d4c12b42b9a8a2000a12bc25702520d1c7bd82570aea3d5426e90b684af095c0398071068e0ae4b5b825b120a0cdc29183c485730ae4195c34711b90ae61a3825700e6139c1e286ef00e2094c364851f06560cc415c451f868e0ea415e959089cf0d1c29143c58dde01c428f8253078a139a291d1591211147e3648015086e147a12bd435068e5c9c12b44dd827a2a2a1e2c6df09b9095e1c28256845b1a6445c822c8573363c3744257868e09bc1a38f7b0cc2095c2ba909320ea3e940e481291f4a3a9c185971f1eaa4f8c072942884af0d1c1d48257039e564212bc34706720ea412b86ef2292121c16191a7084a48d212bc535068e0ea494b82570cc20ae4138822f2d763dec9fa851f0a4610a41f9898d22921a84331813d025a159c3a18f5309124b7c1e281070c9628ba331d09520f23aac85290bb1e0a3ea47ac82ad093a07347b54535868e198415c8253252e14d41384661965e5642302c025003208fa2fed029093a40c22f5c13d222d174656692b4871b168c1c642a38546411a075c59701d517262e4935e828b051420b8f2a8b934644a1d45c384e658b22d2c5a12cf1159e69e8d0716da2adc6ac8d4f2a9a4ed4b2b43f19ef613ba0c5c6652e66062c1f8941a883b1c8445987790839155e34182768a6b08fc1aa95aa866f1c6419b4511910a330a287d3bd23225532278c64b277e19f447e93bb10d621b415b9111112a568c35786b10b5e2322277cee3175913b6a59871b090913a624388ce89cf147c21b852289bb1b8c3738c8c89b32cbc09944d1ad2602a2256c9212609122663d864b18e111b603a97268847480498243ed841e0a821f5c59d07d612221f3c1a524710cdeab980ed066d0ba61748a2087bb0b9c50743d1ab1209da1e5c0b701721a8a1a8c7ff240e091a1a1c6c912bd0c6692d924885e7082c0154287886642da13ad23d1e81070e2568752823b070c08e8f788387070c0e38fa684db1f4c4da972483ff586462141e3916a21944598779115a20ac9b18aa8836716742b593c2811b005c046411187e60442046c063011906b62659102811b02340d481ad0dde16740f1866f229607fc0d986fb04d906ce0d981a903c619bc0d6859d0dde452c046831903fe52bc13f85e90e46502c89388ad116622d41e98215110a1de4432935d06ea2d944a08b81114a0a8433c867b04e64d2c22391bf095e172435a846d0b8507fe0d481e30cde06b42ce86ef229606cc18c85e9011a318457f94910e46502c89388ad116622d41e98215109e2194a578c7d114a19d463983dd06a1078e04681ff007258641b981e30df21bec5cf41e383fe0c640d481ad06e6023401c96190bd21c8c89388ad06ea0bcc44f81e315ae13ac56c41ff836606b404681a9007223840ca961918061c8c456884f03c60e743b19239012d078ea57859d1b3906ce0d481ad0b3a1bbc3b39135036606b418c81a9295e592403088e103fe190c007910d07a2502a0d9c08d007106b618c8343035a06cc0d4866f07161d6c2f49507042a4a9c15283af178a108a0d9c1ad0632) (ReplayFast.packedGroup 6 0x55c0e981d1066a07a499491df1122044463280630fca04a479f41e980863f8c0e88f890076055c74f902f02b6175479f86bb24364bcc2b1812881bb05642df80c32052124401d80431fc6055c0008e0b03de071c74f80cd01ba012e90d8d15250a3cfc22e80190096056c25e90271f1220d41da814f23ea149c20640dd9c1600040ab80431fc600ec0ac81ef038e3a7c0668767018640a4248805b053a54947fe829b01b9071e9948ba723bd0566061902900b600ec0218fe302ae00040fb81b9039e074c7e99031204a01e40ac91df04fe289c8104159818640a40218fe30002055c0fb81d11f1240c429781cf1fa601e40e99025037245245e2849100b600ec7058e9f019a056c79f86bb2436117418696bb20421efc156903523f21a848fa9780824f071c81840dda0422e7480e40c3810e09ba027c15300c601c2022c0c72e6e021201dd02f0076049c813403b9dd200ec74f8465082a1e0c3c792e306ee226a01dcee9009e00640228ffd2066180c01d9029010f10c4817403b88ca00ec0218fe3076a0f8c817880f102e40c488d852f0a4e066c7c4404fa066018c774846500760f4c06384af00863f8c0ab8001204209a4356804f1fa6073c06184bf10661e3c043827f050a07dc80e8c090ece147c8f393a1142e3cfa027c6ad08ca031c0ab804f097e030e2499030809f119401d80c7106a20cc409878f25c6021c0d5827f050a3cfc80e81290a3e141c30083e48087055c0278e9f03d23e240ac902f1e7e10c421b8043087240a4813902d076a124403180d1206657147e980e9052e3ba40d3846501ba4b8c11580c30b821e5c8ca824ba04220e4125429783d23e240ab81591e7e013c74f8043205e10e481684312052018cae28fd300f212440de805723be40cc81082690d5a0e3c14b92168457119440a41e9a066055c0f4804f1d3e40bc1158439205908f6031812484572cbc2938a19086e40a481390310bfa446c2e091f5106a4a1c81041e9809e3a7c0ab8fd3047a3cfc8178437204e10e4218902d205240c40f481bb845610c4814805b087240b424880d1206603e421b90271fa63cfc0d281bb00f2382c81885c101ba3ba415a902513ba4b9c81082690d5a0e3c15482af203a40d414b9176856b01e48979020845710dc8138fd31e7e40c421c8431205a40a4031822b03d30694293911b103a1f340f4423d82ae013c74f804300c6453a115c07102a1013e0ed815700ca057c75e8f3f205e03b4818804f045614f42b3814f165e0cdc05c8fd325962c74813902b085a15e44c0902c845701940ed902f2062057c79f8ebd01da03240ab902904563f4c13a85070a3204cc8138035076a018c0928487008e3ba40d3876b102a1194815845d047a40b213ac063025108ae03281db205e17f402790310382057c79f8ebd01da032402a8157000207547bf8b2f067a149c13a8ee900ee08ac0ef95b706ce15dc1cb901d2d2216e415a8857206a20dc94e84ab205a40ac23084bc84eb003c1cb94a90ad908ae59785390a4e3dfc81480ed005e09d4815822b0ec6409c12184631fd908ae293871b2052382c180820b009a08ac50d8bcd204e09fc94592ec84eb2cbc29c8f7f0e3603b470586c313160c0403b8b2f0a4e0754076805500021d8c81392ed103247d43c791f925c60a9c642902c809f0b9c13a8ee900ca076c817815f1e7e3af4076815713be159c29390290bfa0bac813804f0a320b8409542eb876a5bcc20642758dca1b8403281db205e057c79f8ebd02ae382c023827513be154c1754275808e03b4a9340dd88ca5a9c97140db886240a206ac6530a6a195205fc48f205502be293911a81131254386400181ba40b405780ab015a40c424980010b823f8c06d88971d3e3ba4810808901ba40b405f90331e821ab49f440898002022481480ab015a02bc06e902d206217047f1889711a63ba2044c0ab015a02bc06e902d206217047f188971dd203548158333015602b405780dd205a17047f188971dd2408404480ab015a02bc06e902d0b823f8c44b8ee901b63a7c13a889a81ab037481685c11fc6408405580ad015e225c77480db1d3e124c1dc846101aa2d343c8878d23ea203412185a108950356056808984fe0a3c1428ffd26d24072000d031000240a406a8ee901123f8c06d833f11ba40aa19fc0db1d3e00bc06e902d092647b4199c0dd205a02bc22e84652c22409a044c07700b603748168089049a0cfc810408986660374816849320420ab41549025203a238441988250f1e022481583b908c22a94478408981ba40b405f80ad08a603147fe936904fe0d9c47d808888a7117423290270782498a199d035204201dc02d80dd205a124c05f80af0156382c15786ab0982093441a883310623f8c905878f10ce03ec92e80db0012072c8128fd31d3e23747c4802f25f240ac07a88b102ae1174232814d165e409c19984530416191a19fc6ad2065035606a826e80133a7cbb88ffc8003037481690310926000446f902b078e002477480d51d3e408415788e1206a20d4931920b08ee233a004d03101ba40b4249833f0f2e20e4004433fa062000446f902b078e23f474f80db20423f8c15782a9206a4074931845d22aa03147d085971ffa3cfc7da8207067d23f606e902d09264084470883524163d0247dc1a71fa5237e06e902d0926))) (q (ReplayFast.packedGroup 6 0xabc812929d2069011605f881a80874b742e787e68023007c79f81b1002101060228ee900823f8c00f8f3f036200440219027007a40bc00481e508ba10e40798e9e808b011423a902d00823f8c81885c1092602bc81480d108ba40bc25e843101363a7a057c04508ea40b40219027092201047f180d108ba007c79f8009206202bc0e085c103ce12f40d2883501363f4c8fa8e9f04d2446a022c0411fc6011481680d1003e3cfc004903103821704a1180af8086409c81780090f96482ca2e8e9f01b61f2406080090086409c3e5920b28ba3a7c8fa903100823f8c817801f223609a40f4835300db06ec7c4404580823f8c0f2902e808300040368ee9008a40b4137806d1dd2010c813902f000210c48149033076a12440208159081e175c2558013204a408435682ad256e14aa020c06d1dd2010405740c18a4e010c813902f102e1ea488d902904a640c2057c45d131901b60219027205e007c79f806d0a4e02bc0c280c1205210e48168011018e119488d8491035647d47e9883527ce0af2060c087015f01b403f8043204e40bc0048e9f018202bc8188253228a1e1c92140af9d3e149c0219027003e0024814867b04ea1e02036c01f205e010c79f806d1fa606ac00884391d3e409c01e800901e61174093406d8086409c817801f1e7e00240578f8901ca40c40368113205217f40734113885a40ba036d02f015e3e2481881cb003e3cfc072805700ee010c813803d0012000481680c70226124c81484a9223210c415391bb00d9044e24880e7aa2e14bc3d8882125d9010e817801f1e7e00240cc8ee9023610a48148111205a004406381b103563f8c7e984371d3e19ec3c08043015f03d40cd404588ea128c14d401184de007c79f801101ca3e240738fd301c605a481690330012408435681d500ea2cbc0a68307027a2b22008d02f00223a7c81680c7003e3cfc01b807f001219ec14b88a8802310dc816902725c61e443d391f500124bfc74f801f1e7e00dc81780110a1202bc08980db25c61e4440991f50f1a119403b805b008a0ed488d820d07c61da438182170c960b648ff40af803e3cfc07280e71f123f4c0bb8a19165e02bc8144011a5c61e443d380c7006e08ac008811482d305a48174045892201120b4c16901b61a94816801f1e7e00dc248829d204e01162328044853b10dc0b4c6a5205a007c79f803700123a7c97f902725f203cc3c0878b08c220e4815811b085240a48188009117a0d4c7f18f89033603d40b44253803e3cfc00485270a7a556c7c4419988ee000440d411b8a4e00240008077085210dc21990291d3e094c8169033019a4be42488781102e103420980110bae06642558f892062046c7f1829d2519046e00f8f3f0362170408d429d80260a9c07d9024833300249308135a28a545c8184127803e3cfc7e981ab1d3e039c0048001204e4bfc816902f094610b42e984df20520ed497c90330f02205c3dc93d3024e40d40cc86b70d7215dc09a4169818e007c79f8fd30356039c01b800902d23a7c4548069052f1e0c3d28373022505a60e8816883cb079421c8e9e83cb128c00f8f3f00020a5c3c387cd03ca06c4774829b8126007422a41e5801222940f24297803e474479f4275902e17f497641e5a042033c0f242698a4e14bc0f48b2f1f1107a629788c1205d05f6a2e925b07b505a60b7804e803f40bc00f85630ae209d205fc45d08ee02fc25e411b8182002497c878720621f3498a4111886640ba079d2f901824bf200fc01f01e63a7c03a827481e70194137406d9d3e0024036409b81a2002418c404b9d3e0024958404380963e2200fd02f0a0e010c81685150a32409c2a980f308ba007c74f84310a2e40cc814856b02b20834004856902360224333911b0d8a1d5c088809a82b347d441a902101a61ab4749408981124e1c55b411b8cd621748d540898c9a046a00fc0091c16033401a945d0f061e2c4088839003e0f841f2902907660edc8159033163a022430190351ffa4c7c31b898a81e7010c81685690ad614648138001206603cc232856d1dd103ce004801714fd010e81780f3008615ac2b490332056002400b8a7f158a112476f8aa281e7010c0798ed882231364a108f8881e740bc2b58063090d026e0048a8f2061010e22e8043205e05f404d8fe2808711740218fe3205e026e28384390a323a7c81380c9006a0024216806920521e0c408801e80871174283800907e64bbc81381691f12010c21c842d1d3e40a401a801f101e012e1a9903080874bbc261800900021ffc9d686df206226fc5474009a05e026c774804b1d3e002481680431fc6055c00085d303ee07448188f89085a10cc81485fd204e14bc17540dd82520494079851c8187018c39e87370586452409481d306a25aec8c2409b801240b40218fe302ae000404d81f70143174c817409b80963a7c02a8009205a343481380431fc606e40e781d303a23f4c81890251f1201e40ad8f3f0d76408422e847501960ab481583b709321e6c552404b801240b401dc439205d002600480431fc6055c000803b03ee1734817403b8012010c7f181d3252d00260619029092200ec0218fe302ae000470581590b7e04440e380dd1d3e026c02581570002010c7f181590222037404d80a10ece382c01d81c704fe0a748108e890011044601d80431fc6) (q (ReplayFast.packedGroup 6 0x7849c28a6e838f071c5379385035107a627a858b269a57ccae241a9835229bc0f08a670332071a0d4d60b03d229c40d48a5f041a299c0f08a6f21de085a106c20d21de08345389189045108365198a6f104e06a622e81a914e208343af8228841b08343b08729041b11740d4ca6f03c206a453341e9841a29c4115823b03d243bc114423b8eba2e243948228845708345388a6f03c2299c5c4822b04510836538822b041a29bc0f08a67171255a45ae8a69002e08ea106c9b10ad20834533422b8eca4a8453781e114ce466c45a8865171229943328a330fa612bc3098692845308ac114423b8aae444a114c22914ce29b40cc823a845307841148a6e8477298c5328a5f096a06ac3d6422b847612bc115423b94c629943d686732e4a28ca115c7d3146508a63008a6114ca1d04536918914c62d7437f84e328fe3dec534874314ba179c33e96572d9e230c462889f10ee0c3c20c421794da299425a86010e8229841ec874f28fe29a2106c1e1144629ba0f4ca6703c24a8453741e78aaa17820f0c71f011a079c53482770bd20784536913914e21a4410a8f2e83c302340f08a4b03d209dc2f480170dea48ac3cc940b115a22cc33788850ef22f2452f41e18e3e09fc0f041ffa09648e42d084eb096612ec3ca8ba083cf29bc04681e703d350d453841e794de1a1c456888504ee17a404686830cba079613993c483c329bc04681d3868e13b20e3c099046228ca0ddd03b04ed06ae33b82768353297c0cccc65129105f60be84990942436a0bed0d7093643a20b9c31f02a105be1ba8c2282d32dec5ab8449164d05665bd8b4915fa2d5c593966d1625052e3ee8c0e826b0e241d741278b9a140a08dc76501b50456012937882271bb476040f3840e03ca088c96506d5040e26e8c9e81b7036c2cb86670e7e1bc404140f3aaa609f206dc6670b2e1cfc2cb8266818f3d5c047c2a513de023c13d802a816b19dc18e40b193be5994a9040af883e1c5c2a7951f176e1b8c5e7409d84ee02bc62e80b118a2027461980170e4e22b441e88b510ca213c57d83bb016a07fc63e40af95f6005c05880af0dda1d9c1959441018e31f437a8099013a30cc62884e50e4655d45ed88ad14da08a411d884f110a15ec99f85b118de310c2fa87171386108427e855a818f027461980b118a213942c095af10a103063768f70816302c406080ae8163005c2cb80af0cd61174376898f13262bec9a3873f18ba1d6c63e8377172e031c60680db188602c40cf812e8163165c058812e81b748ac45a88651156444491085a92b8e43cc1be837f2bd627ecade40b18b2e19ac376873f034202c413c89ef125a1a2a058c1a10cd602c406d8a130d16039e1b382a081b7238c1f740c7870a02c44968a12816319ac11d83d4815f319c0588c43013a30cc88788ad107a031c62e93bd011a0c2c45a88651156211437c84e313262bec2088103015e31f42d493af269e43cc7f285330576127c0e481e0818f02c4621809d1866319c88788ad107a2784610822514da518457d40b1818e02c462e8c670ab242dc1a3808c818f14d463340b1816231bc633808d0d0e22ac88888ad110a09dc1739435279a31f2058c09d186616fc633808d027a02c43938c21115a22d441e884f10ca031c1e9841f17b650d49e28c7d04f20eec2b0814b11c61132063c09d1866319c046813d06f1027604e8003042a031c63381a9243e0e6c63740c7813a0306001823117b502fe13b8017281502be633943501190286ae880912bae0faa04ec59d0dde2f6c337830d268e31f400b922b11564444456888504ee31740508c6f07a24cfc82684470139028613b8afb115a0ddc5cb859d0dde221443680170142319c0469485070a4f1417383d304e609ec9a584472646023c00a86c9149e283a050cafb06ee17bc5cb409d9dbe314204dc6772829021e02395c480db1bdc56e862e80d32db4263922b16dd013e014801d047d012eab38488808b018c5128c2a8083074c873403d9efe59942c5401fa4ea3d02008c6f70fc500260b68a84800340bc0088e9f000201048158009085a10a48169033204e5174125878a802340bc2188001808a00f481480111fc60104815801f1e7e0024027902d000244ec74f8031019a4caa000c04f205a01140088fe3007a074481480412056000470585bf009605bc0348ee9018e11848984069a652071c24092d88097013c8168041205640a424b804b1d3d013e0088fe3014200447f1803d03a200040fb8173205d0116022902e809700447f180412056007c79f8009006203340be8069204e1e2c41c84bd08ba118457c8ee8808b149c0088fe3007a07440b9804e807b40a47c494211f12010481590290486007c79f80e5001204d440e403b807a4bb440e8821228a1e2c9968e9a802340c401d902d0b8201048158009008a40a4008902702fa021c74f4045808a409c008c011205d0116020902b077240c401d902d0b82034424c800908be05f425e8e9f106a01b48fa9348802300ec0088ee9206240b42e080d1000210dc0258835008900ee81881c1008240ac00f8f3f00120444813803d007640bc21c842d1d3e40a406480692416198a01dc09b00763a7a036c5272062007c134852f03d201b4817409b813a007c79f8111204e00f4818800900d21e04089902906a63e248108001055a) (ReplayFast.packedGroup 6 0x1bbc4fc83910fa24fac39e83fb06f23a541c94389a1460b9c38d84f30dde0e249f5839513f20e4439e8392872b0b9c1c490a327d64b846c743898aa613cca24814925c20b9c37793d5183e0e244c495b72b210e261c487d0847b052411e43938bfe28a41f6439187d21f421c4c3fb00550de60a4871b09fe254a1bbc5f720b90dae94b804112110d466d9873e84135b342a28d16840f0824103847922c50c262938b3f0b520c221a2c96506d90d06b3281730dd10cfe3dd86cd01510cf61399246866f5cfc95e433580c630fa199c37516850cae0468b90863b018c04e411f8b3a017497483ff0cd6047c9d580a08633018c5c8430f80c60a9a184c5a116b106d631e86510369041e04480630096041c115c4c725be2db20dfc22b037e33a4046864f19b902260448abd15620c1e3288808860309dc00b9442828707b40a142eb87ce59c206ec0dd0a490ba60ad85a685b304242e442bd8ca21aba0b9c0f702e50ad61a682e8832308840c842a7813a31ea14ec59b06110a6e3aa8eb2852f01cc52a42758462319404c426991d21af20cec4a70339099e2f6943e81d7078462f80eb18ba1d941ce916718ae502404641e181d6317434d839c81d709dc07581e11ef6317a0f0c26718ae03ac1ce871f002e0784337879904d1099e1ce80fd18b203ac1ce84d31ef609cc9228c5e81d70e740758c5704ce317c07e84d3124e3162133c39d01d6315c125c4d304622332075cc05011a317c13a8c3b01d60a74375876105360a5c60c85e9073a09fc4bc897d0cee071462491b304ce092c62c4297873a19bc97a40eb853630ec14b80eb18310a6e30086a50e9251fc62c40eb98760e740758c49140a066414d884718f20a769c28c608537011441e946115e50a5e02285e920a509d6046918918bd078662f813d04ee07841c88673000608540f28abe83c309dc2f48c5f18c207843484269a86a3182133c3d30ad24eaa0e7d591070a0d1c19c83ab07520a943b380d7039e27440fb41ad87e6132c2b181ad0b8a486c2ed42538eca459a125d30510da225443591110cfa558c76495a3132e1ac211fc67d0c9e577a11dc13d009608ac404810d011108ae09e8ce8838f3c8463d41698ad205a4031822882d315a4031856302d206ee2398c5e82d315a4115875b1e6a06ec0b48063038e154ca1a823b0eb63cd42b4855306ea2d24593942508922dea11dcc7b188a303c61184eb0b4212d4a6341bb83b61f0a0b4c56900c608a42b485530ac608ac11d806302d2317c62285a1284a59c4223885f252a213c0dd8c2282d315a42a98563045608ec3ab8375229a2d8c5a48169284908ee334875703b6201c1c98395138108ae2b486b484531ef4629420d974a3402081c103175107feb319654838f15ac2b481c703c7078c52341c78ad6071c0ff80630c5606620ffc0170aa615ac0ff81e3147107fe3b281ff045215ac1068665274212bc825806303320dd48468a3a841b018c4ab41ffa95e15ac2a982290e4e22d443288ad109e21b4001821528862a5c521837714ae47344fe8a9e83c7018c1ba8198838f08a42a9856b038e07fc53a859d03c507fe031819911ce23ac00b8727116622d41ba89fe83c715ac0e3855303fe2a6c03181990dde0dcc1868a50838f15ac0ff86f9038e078c031819904562b1c1b9820c845715ac00b806303320dd45198a350ad616741f9866f083a2902106c6ef14f649c452b41e3802e1be439088b30ef212d4451904b041a018c0cc86a503c61dec54f41e391661de4451867506ea23bc0f1420d958e19d456041c7802e1be439088b510ca22cc3bc88ad105607fc2b185530ad608348f1895504562a3c0e38edf0bde111c52d829126a508ae00b872111661de434a41c788ba07fc352856b1572071c046420d8df207fc2b5822b041a08ec55c839b011908ee2ce86ef00c60c34519420d8ad6005c39088ad10da29dc1068a7a845715ac2da85ef149a0ddc51a41ff8ad61bd411580170e4222ac88881ff047616dcb2b8a7b0b6a2aea11dc3f90aa615ac53a8a970b3a19ac2da841d152907fe00b85530ad608ec0ff88e7152e1bd439088ab2222279c456888510da510c04d8cc32c1e596c8d284bb03fa16bc3f041ff84761bd400b872111564444115856b0dde16dc910965706f607fc27a8a7b1576023456a8561183e04049eb819906e6468c52b8215142619bc1ea41ff8dea005c39088ab2222571c34085b7047622b4427856b011a0c2c0ff8a9e84771bd400b8721115644442a9856b152616dc559422b896a154c2b580172bd6026c2d48a968453158c2b580631479071e2b185530ad604f439388ad115622148888229038e2a4455793c504e62aacb7290231539071e114813d0e4e22ac88885530ad6071c53a8a810b6e29ea0e3c2290ac604f439388b510ca154c2b589552e2e2a3c0ed83850b2a0ea40e380030682085c1fc81e88453158c09e8727116a219418585530ad62a6453e88f911ea2ab4565934f275e16a415d89fb2bd643cc25b8848842f2a9c5498a77156a0d1455c41c7827a1c9c45a886511564444456884f038e085c5638a9715560d1453d4217827a1c9c456886d041b510c0f0c2150005071e54c8a7d15862ab456585a9269e40ec48f837b15422af426c84568333071c0cc8a66838f07840d44199833206a40e38a6703c3))))) (q (q (q (ReplayFast.packedGroup 6 0x7fe13f91771fce3fbc7f58285293e11d477041e9aa7e2a2494441e1863e03dc90641df8646076419682e483bb092415881fb1f2a4dac7c241b18a7a05e458e84251cd2009c98c856681ab1a9430d80d4806f06c401b81c100cd06de0318c66836b3dfc597831f291506be192818d82f23dfa0c2c0ab015a09f40b7c02505da0844b7e814e812b0254385410f80c6043a0a4ca8b027a1f92020c149276205bc3b083ab112201020b7c7610762288c0c281499ef651ac3b08c0b07fa09441374147acda2eea09dc7090d69049e03182290276049c0a1cd6904ed04ee114951b09ca20ec426813b06ea16045c1413b8b0231fa093d51b108220b42359183024e06bc57e41278e82049c1ba8118824f546c420883b222222048c181950cbe09cc8c093a32ac9049626b81272a5104867fd8f7703623c7a08ccb7f16f619dc5c1409987b24e3cb1c40819a625b8a03ed1711ddd01ee6118afd01022e6203cc3ff0cd61864b41833b03d2172a03bc07900ee101403c86f704721bd437d807b2c9226f203dc0790dee0e6c11c4077915a046403b8063110a01ec9ae81dc80f7260c1ba892880ef018c03c812104ea01e43328765010601ec03b80f3013101de3b286ed0cca1cfc03c808300f6005c03e80771e32199423e8481273a185a03dc079002e01f403d906a824325844c94119915a046446c87aa8233221403e807b143e58b49c582390ce645b4031899f06ea2512087c14504ad042e23a939e80f301e4877811880f3042c0908079024a042c090807906ea24fa03cc0631446281409d8079021e15a4472410f80f2288c03e85690aba274c7bd81ff134901e69cb807903320424483407980fa01e49a28851107e4e5cb0e810f11ad04ee4bb8375123904860858a0913e64e145068a231ef6018c4d581e1024227942aa89c9008a23b408693968243288c03c85b12cfa15cc476410b824204640858063144604ec2b988d682770dd451185730331042e0318f7b144604ec085855d0286251448389192c62242a0a1c07900ee077c08481b70f8a20fc9de837512e5042e08581e08277018c3b0813b052a423209dc91512dd0496031899882434e1408cc063127e0dd44cc410b86ea248a06fc6f101be0b0c88c8bd081e336ec6d886ab1b85039e1c386b28187165c18640538c1e0c4a008c359021627e403180e700a60fec09280ef01e205140f380c3011a2024b0c801107d20fe41e986ef026628c431488d504e635841bd8119011a20244358e8300960dd496f4119a22221fc3a396811ad5042e02983fb07d2165408c810b0285046639e814525de0e62085c6ef09e60514977855301ce014c1fc83e903ce030c04696190e7a1cdc2cc85950a360fec09086e1042a202400883d30a4e09fca4b862110d644440a3811903ee411c1d7826906f6358434c8747025a042a08cc62110d621fc404933700e6358409d82732d0235ac08c8d6682770a8c4d9837106f63dfc743813a82430f0c07b8912823334bc211410b8bce3a0c84590f910d621d420c862d0556090c40f87ed05920b2c069828a8187030c2a984f305361d6c334924d1a81030e97780c30cd24cdc3e9935711a2411a061c05307f2018c0f383fb07d2039c2a992ef028a09fc34c80c3023227e447985d112ae005c00188db028600947c7810b04ca26bc31383a10c49042e1b5800120ea0a1c7aa8ea702924a7c0858c8a8233014c28d810103ce0fe4061869925de018c1fd83e901ce154c0a286ef024a363c07880ef2dea04cc37985d1002e000c3918215115a1fcc1b888d50532478496495b5050e0522061c0530aa6051427994470b321d9c76140699a722acc2338b6880a7018c3e88119009a039c8ab812501de014c3e984c909b60d12029d61900d2154c511885d023208543e88101028a0d6402982f92b6a0dd436786cb16162c4c0da912680a701a43e880e70aa60464026812501da21742438a23042a04040a283590aa24eaca5a92ef0dde0664025812112124a5c1b580532292030c9688b871df605ba090c2650242111406f847080d315442a98a230fa2039c08c804d024a03b442e8215028a0d64977818d04ca048422280df00d20dd40cc804b08e101a63fb88b70fea21c4034808d1012280c5bf418d8aa21f440738731296a1cdc0a2835906d60ff20b7c14906ea56d45804149a53e0a9a090c41b08810466a5a873d25de1f442a982a52652271422240ff82de2c9a073c0e7296a4bbc2a987d11a2203fc08c873709e624ac8968ce71ee63d5c8a88417046a152a07fd65d0a9a01d421e40e78aa64bbc07f80e707d213cc89688d51366284cadb827b14b20d0c5958f0081ff01d41f48f5706b65982073c3e901ce03fc0a481210aa60fa4279912d1e5609ec15087350a8e45447b9414989e644b44fc873d05420d9c1b1827b20b600aa0a1c207005503fe07383e92a9205047ab40e781ce10ac1f4822109e644b42a992ef06863cac01581411226063407f867906ce512a073c14307d213cc89688db02920d0c795802b0e7a050407380fe82934bbc279912d07d2236c498802504f629ac1b841438856154c0a1414585ce428c15a8145047a154c38d84f30dde082c1e194490292286a11ec7d1009a4fac1c8855309e608f4a2442b5871205161bc82b502890e460318d8e86f3428c173871b09e6) (ReplayFast.packedGroup 6 0x403c02482f2814b14fc29c8179242210b472e917700a64aa4aa18fdb1fde4abc0948f60814710b413f855302f248448608e5d165e05cc0cd81511fb63fbc1858325065240dc95187d51ec2418428a9616810b05e4908842d1cba00a400e80850d92154c0b9814f02a202dc507869d15120f2a042c42d04fe021429c853f014641848bb843320b9028e00e8e5d04fe0a141408f0d201e48641bb8bcc810b00740bc9211165e066c7ed8fef25463d84aa1812a8013126413f8009215639ac84080851e2a0364070929d1ed243140518ff500a641a41409015009241044e6847f074d028e04f80a3014a057c8e887810f0e200c3e681eb0b5a0e0a070c27f010a3c5406c8898810b09fc1478285202a4dac834405383a226d2004c49d0932081c05180531c66390c36b827f22aa002c5d98da3051e00249b58e0480a7127424c8207091a014c4988b1d0a86133426789bf0d31014e8aa827f001612341e386310c6e021437393df00a63bdc1ad81b4810b24c4318863722aa1ba42c384cf253a0db2015c4a1093a006c0338499029a09fc005802b010a10b48388f1f050a4222042c01b00ce00ac13f84a1093a12640a6800b1e26419c142907e8057128424e8121091a0294051809f0942127424c814d005609fc07090a721ca02140148027079e09f405b80a6810b128424e800b1e2600bc04f806b0f061e3c8538179030a123422d845508ba132c04282011fe6042c01b81a71eca3f7c93981d5036a100c0b78eda81c32ecc13f800b078e455449883c9163a0eb42c5845d0a7a03d485c8f1f06ce00bc070414da5ca10b40be402b84fe00b401581219cf210b4733402d8dbe1c5c38c93cf27be00a4013827d016e0552015c27f22e200b409093df00560d9c85c90a7114e4f42090c6e30c8100ae13f9171005a083c015402d878e0f3c324402b84fe09f415f8bb3001645c422d845527be068422e802b005a0384a3490e481c310b478f90d12112432c147933520361e043c192fb10061e3c1c080850616483409040678036127425080671f9610b47dc4067803612647d7801b093a019c7cc827f0451019e00d806504fe10b41088f9c80a70b04899403d950a0bfc967401b8932127424984a1013e029413f803d1f463f047dd8fc51f62006c7948053029a00d42148fac80a706041e38dd5163a10a429d85370aa6014cb7a974f13160bec7c2966f1daa0a3c7cd40539baa527c27b80ef13163edc68d8eda8037124c2508fc5093a3ec424c8fbb1f86375404f80a5091a09fc018805300ce3df40c3814d078e2c74214974f0aba527caa78597003634cc30680e1198d006e76d810700364a14b5540679f763f0c0af816c80a7040424984a11f8a12747d884991f763f0c032809f014a09fc0338f7d00a605b60b68b1d0aba157c00b81e282db186c31d8f8d23a2472c0ee4067806209fc033814d8c3618ec7c6925f03b9019e0c386e51f862c74214855d22aa24c4b41811b020d00f624c849d0926128413f803d215e43ec87590dd078e05342a0854302da05c40338f6c82e339bc076898b202e05c4374831f13aa50720b8c27f22ee41b4140908280cf124c737849921d6128487d809f0062019c7fb81e10dd245dc27b906d01ea3dfc444830b258a4112033c0310926027c05180a502be4f6c03387810f0e069440187cd1fc207aca9581b082db127424990dd029a150c2a08e6f093243ac25090fb215e027c05180a5091a055c0b8816d1fee3db49ed81df0f021e1c98e86e910061f34a4f954f03d6046c2d6869d07060b1c86341df8062124c04f80a3014a4f6c03387810f0e069440187cd1fc207ac1b281b18b5a0e0c863414d893a124c86e849921d60f1c73784a121f642bc032809f163a077cbc7861b0c6e18c48639045088a05340b8816d1fee3db401b8f1b08ee51b20a6ce6f165e0d047f0830b0faa1294836936b202d00f613f849d0926027c2468235007a42848698179046605342948b2f21863f740d8830b064a07a481c87d520c506c659781b11fb9053686981790926127472f848d0a7e08e40c684f72dfa03dc0a680ab137e0f2a11cce5f06160c94191831f03d240e4b7e90630472527a11ec035258908e6032843f08ee007c787423382f2397c032861b047214e411e903904660c2c18f957d141e12948b990108467397c11e818d09ee08ccb7e423d80ca06bc21f83c1283908e672f8b2f09ee08e481c83250c720d0211cc241165e3f74aff81b193c63bfc7b192af1fe100f611a84990926027c052853d085200f48549099078e2c7401a978f0c360004035878123ae092415881fb20b24dac805403d885214f424c8493013e029424681790362186c31b86310c7600f473490cd207e0d0401a830b24d100f62468493093206c431d853d02f245544988597007a0194b9542358932127424984a1091a42cc30e90e102f206c429e83c7165e4f7c36f86e32cca0c94320410b893a05f4250801901da042c7b280371e2508461088f97050a0a0476b807f1f0d08a61148f9326d6002c7c1828f1da508a613f828505023b4c7c1807f8092042a01bc15f006d002603f8ee5050a417c9d593350f021ee41148f4901da0022114c5771c4652dc7ea81b502ae05c401b8fe884234dacb54420784fe435483e82071e220a3c142901326d64192103c27f0015)) (q (ReplayFast.packedGroup 6 0x343a06dccbf07a60f64683885d09dd012603f87090e26579c38888090e2a1b740248c871932325464085a101b6142c41d884d077e32aa06dc3d307b2327cb098cab250632ba024c74100521b8438487111012009c38995e701b601242f3968d10a206ba024c7410052036c01382d700fe1c2438995e70e22202437985a100922b3407f930e81b7009c03f87090e26579c38888090de61b740228d1d198a036c2f68d4281b70b5ca2983d307b234f4b098d471a8619d4b36407f8e121c4c013871110121c5406d80ff02e603a403f4173abce336464890cf10764b4c28640e98e121c4440480db01fe009c38a86e101d2321c64a817305ea4ef441d884d035f48e40d1c19522b505ce38487111012036c07f80e90e2a321c38995e7004e1bcc44e88430fba4ef207fc5e70bda3552074c0270e121c4caf3969510965a34443886110a20b5c06d871110121bcc3a080290b4221cc91c85310a66078c074840900b6102ca28845d004e1c2438888090de605cc0df80fe82e701d4379958128a503fe6778ce119da58b42c28a7903fa086c0b940db8dba070a013c7090e22202403180eb186a009c153804918d2036c5cc93a504ed036e384871110121c4c0318c4518d20d7c61186d50cde036c42093bd00c62bf4429886305d6030c62940db844609da027d32722c9012636e90fd0275009e031870909de1d5c38480630e263114075871110121b7437090fd0cd231a42f382772642308c36286bd0fb64f84339874b0b4a06bc6294019809e0cda007c38b001e1d6c953400fa6b601249c2802f00c20e2c0fa917d0eb6018c36f86e122b6003c0d18019004e024c22c80db151605a41a59503165a101c4c380fe81b70184007970a809307548be938503ee01241c591b52c3200bc14b8063245a036a024d14907161d6c024875083ab58648be838b0eb61d4c26282c12c924e142ba81f722920a5c34e416980c600bc27740db82d215d2017c02f04ea036a0e1c66b12b5036e9ad86dd005e0e94370924718ee4da2017c02f00c650d4195402fac921d6c1c580db03aa000c01787d3060a1b8492383ab05320ebc9bf8265254e01240e191490b9a110a017c38b0eb62cb40ee84db005e0d2a0eec38b0eb62cb4024830483ab51443ad838b060a4a9c2de83af229201220ddcb6b06ea02720dac75b0716243c3e1802f1369036e3ad838b036a13143a982c126d2000c06d824e836b0e2c3ad875307161d6c1d7802f254e0184b2484c501ce4524136869c836324c410941af833e0db20d3c309167e0e345a541a586660cd20cecced101217b465b8ced286e336a053c0d30926029a085c19d070101b633e864b0bce0c2c0cd806d2abe08fc90f85eb1166198443c8779241e5224aea849101a6042a0cec7d9014d066e09e8726831b413c12f90be80ef018c5e3404380ee010a0c2c077071d05f603b84f082e701dc8b7417180ee24f20b7c0770fbd05b603b877482ab01dc3ce40fb80ee03ea0a8c0772d21053e03b824c829b01dc928412180ee232208dc0772985042e03b941881f301dc93340f780ee1db207ac0770f4503ce03b924081c301dc43340b780ee47e2053c0770f41029603b876e814701dc167409f80ee46f2042c1a50f8101fe03181ba806f13ec95d402d8e8200a2015c565144500a600f802b005a00a2017d17d0f8500b60168037077a00b401b89f7005a00dc21d91cf0cca30c403f875b000603cc94d89cb002e26fc36e87152c261cac2198435209241bc8438f1d1d5e0a140178c8a80ff199461891cf2e4a1f4c4d6819d151900de0319435011a07c2016d435011a34940318c5106e609d45eb402b803e00ac01b802c80cf0434a1940498dc2491c63b871107160a4a01bd35b286a02343708711248e09cc13a8d23248a3482016c01f005300a49c287bc8057018c04b4029a70a018c62980630c2a018ca1a8275011a312a00fc01f06ea2d6200fc06318a9006e00d84a10926438200dd0df092a43a2005c00b05120a3c70d400b9bee0a146fc40098036019c0158009093a123424c8049085a01fc0bc800b0dbe0ca429f818d05c60542005c49d091a1264024842d04fe01fc014800b005a05e400f81af064a13dc1a096fd01ee48441b7401f891a127424c8049085a01fc13f8029001600b40bc801f0c8a00dc35c808506825bf407b80a70bf60f2a042c323048a2a241e580a6806f1a7434c80ad137d007e24e848d09320124216827f00fe00a40058eeb1766027c27b818d0616021401b801f20a10216778823d1e1100de246849d0932012427b81d501ea0f3c371842d00fe09fc014800b005a05e414782851ffe262c7a38037010a4ab40ff4085893a123424c8049085a553ca4f86e304fe00a4005829d005b367c70f82851c5900a62169177058209f48b8802908b6498c08d802d2a7d01fe13f907300fe4dac0058bc3201100b6016864480ff41cc13f905729d60a0403f900880930124216909e809305e4216907b0092006407b80f901ea03b47ed8f61010a0ca429f8eff255e3fba042ce5d04fe1ba48bb9061050a47f47864049885a41ec72e817904fe48448608085014601245978173033605447ed8fef06160c94194903725461f547b09061150a45dc80786e9051e141478689c50b190126216907b1cba09fc29c853f014a418414282811e1a) (q (ReplayFast.packedGroup 6 0x1bac378803d1b0e1ab415380d30c36090437680b5005e32c40468653193a21f439287eb11561fe445d8314816b362401e8d870d5a1bb437587390de219546ac887b102e35f412f8d7702a65a6c21482a51b0652f45da8d84807b03646c480d9007a38ca059c64b060d00f601e80ff0166032c05a806b0f1221643f680d90882381472b86030206042409286a921da39e2092c6ed0dd63564166813d220a388a084c61b11ee194c3548e7881ff03645d98e6b01b23624719803d1c0a00cc9998781102e109c7308103016a0ee463a93d30c3603fc73c40d9807a1ce408484a7024a0a9406c812d117e040a0a9cd770c063602096c6d50e6626b43a84125820645c40818109058a129c34f81090daa129c01e812501b226fa092c02f0dd61bc474b800b801636646c982811b2d04262168103016a00f437686d70daa1ccc37586ef0e721bc431f874d025a0424150910513a20b7c11d81292945042601e80b5085a040c36a86d70c7e1ccc3a686ed0dd6005c8b892251ac238e470482811c4d040e01e826a816b00f473b842d086602cc72d8d8d1c6e39949998781102e02d4293810925d902d673b8d8d007a10cc0598e3726661e0440b80b5085a39942198e5b076a1bac3778e7b093a103c206852f1bb6076408182c710b615d40bc8e468207186c36d80db065e0cc48828370816b363473b80b50c36040c21684331cca396c71b83b501964b0c3c08817081e042624e8e7a820700f470340b58e661b543a88699007a363471b8e071ca639ec73f80cb00660ab40e684a1029902ce0598d81007e35da028c0cb029900f639980b5007a097c36a86d7084e191437580511012036c34c84a70d3a0b1c3a840db9c1e5d02028c0b5007a097c36a86d700a2109c32280db005e005c34c8e651cda363471b8e171cfe537c24b80cb12c500f609280b5021200f408141478c462022081c2150dda1bac37786f1068e040c12f8107028e2024094814b9b72188c6d741479fa21bc437686eb0096041c0178ca7286500f608480b50dda1bbc2168d891c66395c06593350f121fb40a38dbd04be00f4709827f05560b220a3c6ed0dd61bbc378814882771bbc3788128824b0d6c05a4109821210b473b4109816a1cec39987391b1a110472d8035024a21a40848ddb02f2097c71b80cb1cca1bb436b86d50dd61bbc37886451c2e3e0473f813b1c4a4b140a1c30b0fc904ee25386eb1d9a014c0178df502be078a092c6ef0de2060409441099cca056c71b80cb27b61e041a98e7a82071b5c36a965281b71bb437783c108de101a05ac0db1afa38ec1378e47084e38f405a861b0c3e392407fc4a7058a1a7205ace3b084e38f471480cb0e761bb439986ef0e721bc405a973f078238fc1e28bb506a22084ae0878b02ae01ba05ace29019638ec23780b5286238fa074c2ab2eee4cca06dc0c31c5235f47248e47266a1e0440b97431c7a10b472140c38e6625ea05ace3b08f6366a059c035006637f2052c6991c91026634c8d611c9101fe094886880f70b849ba837106f606548c940778212143a030d4812b69013e37e80b4809319dc44388c52dad00a607e84d30b862022013d35b0092009c03087150e221c4c38486e1005e2024af3807701fe013c014807b02ca01fc689864b1a0d01ee024802700c200a402787090e2a00bc388880900ee03fc38995e70de61b8404c81e300fe04346878d0700f6282c2de8cbe8133009c38a871302c901fe017874103c65314420883b1102433c0cb8caf067a58b203dcc911a1e341cb478bd28053013c3848715005e1c44404807701fe009c03087132bce1d04a28802900f6327c6838acd2d1a21442c0407b804e01ec3848715005e018403b9451009e1c4caf3804900c61d0403f8103032e32040a584d080ff1c44a288709005e202407f90cf107620bc030874100521c5401787130e12018c339942f03c63b740ac407b89ae1d6436a86bf0e9604941d7404f8e1200bc03b802700c2012403186e118d2314c13b804f054e514434480631846112403d81a30131013e384802f00c609dc024807718d21c4c3888809004e018462980ff2bce1bcc325867500fe08940f1804f0ee620ec76e8afc809f018c3848715005e01dc6348049004e01846298713188a1c4440482770cea192c03f822503c6013c1ef83d7181e04dc352864302a62654370874105ba0b6c05288050716491c57e87e5025244149cd8f271e4616cc15b838280ff55640598c2280ef009c5c4804900c2018c38487150e221c4c40495e700ee359c1538caf1a2617b4867883b298a05940f1407780ee547401340778e12018c0a18709004e018403b87132bce1c4440480630e2a1bcc03f80c3173101fe33a85ed00c21d0427382d710022204b16947104e633ec2698147005101de01380610e121c4caf3871110122e2403186e106e6314c0e382770bda547461181a31d6d0126384802f00ee012413a807e81871b7487e407f8e12018c73e8c348093009c03080630e121c5438887130de600bc40495e7186a33646438ce10bce0b5c44f889d10021fec42a8881009233b461a82d719b64cc42de81e3196e06748c585f122390126384802f00ed009e0178027001e1b54061813a801f003c3e14027804e1c2438888090e2a1c4c37995e700fe012466c8c9105ae018c06d94530bda) (ReplayFast.packedGroup 6 0x375c73a8df11cc2057492583530f0100660058007000a109c01280191cae1ce439986bd058e132426d801327c206e40eb8e33099a1cec36c858b0a9a00d436a85490e721ccc35e93350f021ea46eb8e751be239ac6ef815d093249ac0b7830b0e5a384a00cce4f000e109c72b8e771c66002c01a8005000e009473a81cd0e661b543a886d90a92133426b86a50e761bb437786f101960ab499a8e91029a1e2413f849910b2035400c8b1d1c0216243018104804b001439c8733000e1af421384db00161a9494e80251c6a396472880cb055a1e1499a4025800a1a94003800b001a136c26b87390e661af40128033040237aa019c0050d4a001c005800d09b61ce439986bd004a04c40e68033006a38cc06582ad0e5e00240a64033884e1b6c6f68053296100962138e571c664cd494e87891762393a006c007000a1ccc39c80c30d79002e6c48d8b001635cc0e58007000a1bac377800d1da2055c21684331b063604297849d25da20748a28e9b2e7235c2006c00b000e10b4a8f400b9b1635ec00380050e661bac37787390016362476885270a7a360c02d849d09b6132421986bd1b1a3604976929d104235fc15681cd01ea033c6ba81d11346489c1628017028e35e2005cd7d02f23622003d56d000b00141ad8024800b00f437786f1000a00cc003803d000a1bb437581071ce1001e01e8007000a3844006800b0c3604ec6dd86ed0dd61bbc3788031028603a2002c00b000a1ab4012803d001a5554003873b0e661bbc39c86f11c2e012c3c0806b006201fa025c2ab00aa39ec24980fb24ba03847298de3039654ac6ed4025800e09ba002c025259a009437586f1054e00f400695550016001c37687330dde012c155834706b60ebc168870b06f61fac16b920b241e4b0c035800500625364ada87050fe21fe418b924b025236aa025d5551c22379c1ad804b00d61e2c41c88bd1c29009601e800d2aaa002c00386ed0dd600941a3835b07421c2c04c827f0146383415682d10fd6482c035804b8062012a051c6ed0de20aac16887eb24164b0c0358031027636b46da8605062248346d44099aaaa015416987eb0fce482c035803100960aac09d8dbb1b6a03ec6df404b8dde1bc40948dae804b00f400695550016001c00082ab004a055c96a40258dd61bc4153873b0e661ce409d835100620dcc645400d9afa0d6c01286eb0de20034153800b000e35e41558059007a361c06986ef009648fc01780a50132124c05a9115039a0dcc05140b58096001c37686d70daa1bac339864101690266375804b0dda026405ac1071b190296565810d19e10266006804b247e00bc00386ed0dae1b543208d8d0ce61dfc29a8d5a8097362402581871af9012e006800b000e35e41558059007a361c6ba814f1b15009609d8d70801b002c01e8d870d5a3632005c00b0dde1bc400681288017002c006c35b1c51002e6d886ed0dd61bbc37881491c6d001e003803d001638c400680d900960a040128e20809700f400386ed0dd6002c738800d04be1bbc39c86f1014a0a84882834d047600ce0948dba801b00f4720800b801a001c0198099016a002c012c3472209002e13f800b019a00941ad86ed0dd61bbc3788089020e36b490d804702563794076815d1b8d009600b86f10dda1bac02586ef043235643568025069a08ec0624025802e1bac37686f1009608646ac86ad0d4e38e4162825d004a0d6c37686eb0dde1bc4083966f1b61033671b8e070502389205ac099006600f40069555000e1ce41a391050542029471b8e07016a3892062c6ef1d8a36c2052c6ed0dd6005c9124099806600f40069555000e026488280a51c5237ec70e80b5a5860aa43c487ed26f902960198007001a00f4aaa8099220a37ec71482811c3902667148dfb01320a3496187890fda38a4169802f1c521aac0524033800e00cc12f8e47002e0266a1a86eb013100ce12f8205000e1ccc1fe400d801a097c6be400d800e363400b86eb0dda35ec01e8d870d5a356451586f10096034c39c82711aee054cb4d8219054a0a84a5e91051b0a0b7c192848f1afe35cc15681c90145001e0038d8d007a003405a80070c361ce473880331cfe18ec732843f1c8e097c062400d816a001c01e80cd001a18ec7388e7f006700cc703825f1c8d00ce01986ab055e0a34397400d807a0334aaa8255016a001c30d86ed0de239c4732895d087e124433983d306aa4ce4703803326661e043c188170f9e2ed473694bd22e238940069293274e087a066c0071b1903161528e07297a00cc9998e6d24fe47ba05ace37000f02d4003825f1c5102d605a80071af600f4718861b1bf25dc43c4825b10b2040a05ac0071af600f471880cd0c361ce43538e390c7638b421f8491016a097c99c8df92ee200cc3c1933b0f1e1f3c71794bd1b320a948b8800b043902d671480078c3600f405a80070d521ab4739863b007a397c21f955501b200cc961933b0f0639a43c784ab297a3684062845d2c21001e05a861b007a096c07f82af0212097c08195550c3621ec40588170f1601ac961800701b23824450863b1bfd042607f82af0c3602d401e825b1c820424724887b101618ec40b878b1c7a5db400388a081ff186c05a803d04b603fa084c61b020503feaaa80ff02071954046865281ff21f492940d99c06097c72040b584b6)))) (q (q (ReplayFast.packedGroup 6 0x21a00fc06325de010c03883f30ad6344400f404380aa0fcc2ce80570ad63444901805d00862264ae8405780c64bbc038405580c619bc31a84ef25de005c3358063068e42dc2b5825680a7066c4598779248a4c343388a1c80972fb45fa8be500da2fe2021c3f300e6133c22240418cae50ca01fc401023d00f60d3837524b100ee023808711a900ce2cb8008806300e4af093cd212d00b62c18c2c804b48ac455911111661de437a8a110d1a58d4b27837f06fa048200fc05d14b2091a00dc001224100661c292228027199469984cd0b6a0fd419d8ef30b8a1352005c1ad09090026031800906ea025c0058c4b049609d4629400b80120dd40058c53005a007c5118a050ad215bc2ae8199185203ac03b8c3880171804005808c801300245ab800d86ba0102004cb53012e00240468b4f04a62d54017801f160e1bec48d827f0d1a19dc00b9113222a1c8c0e6837d11661de4090963480133dec5a98b57001600bc004801e8017066c4559111115a2214173800b005e007c5a993cd07362d42005c097033622b4442871f06ea312c01793c5003e09dc1399681198619ccb9282a68013025c0cd88ab222222b444282e7279a03f45a88375189900160318c6a8003000439987390d7a002400080050dda1b5c36a86eb0dde002c73b807502d6390c6de82630c82041a005c005001a0994005400d80020014218895d02ee1cec37687330dd61bbc39c8e47020e05ac1a8400b800a10c421b8001001a002c73f400d80020014218895d086e10e40bb86ed0dd61bbc083826302d6036c0788dad0f3e36da005c0051cca396c70382631d42385a004c005001210e400280090daa1b646eb85491cea10bc73b80011cf239844ae800a801300240068001000a10dc2188e551cca38b47338dd31cc6397c00d86a9055e015c0e580d301f211940c28d9e801b002400087330e721b0436a874d000a1cec36b86db0db239e47198dd70a92176473a8e6f1cc20abc250805703961aac069831b27b210ac07c845d0361002600084092a3e25740048e791bae39d473b800b8a5e187c0d240098812547c00286eb0dde10dc005857503120022005c005086e1ccc39d85df00121024000895d2a3e1b54399874d000a1bac13180db101206946278725116a1ed40068ddb0a5e39ea004c0011c92373c7228e411c8e38ec71482af0396034c0b64001800a000413280050026002c37580010312002437786f11515004e73b80090002001400c8263002500660048005085e10ac39987390d8a1bb43758e331c0a39bc72b86ad0c063562009ce131cee1b5c36a86eb1cc219140a3400b8002002c09d80050002098c004873b0dae1b5439986eb0e7221a46de8439086210dc1ab814b1011002e00281890015002600080050012076c0c1801900261bbc017800500ca1bb4378813d0a6a338c55c8c6b194204340b387b7069d004e00080091cf6004c1d08e528033000400486730efe445400b8013839a001413282631cee38dc7038e17086e10e421882ad00b207ec72d8e711cca00fc0698493014e0ed407991c501ee47cca8280e31bb60c2c94c400d800a10dc002818303b6019437686d70daa1ccc3758739087210c43628357020e059c044400b82fe36f2004c001000a003400484391b7a39dc000800d0dde001437686eb0de205240ba9550801300040068009000a1cec39986eb0dde1ce4378800b086206242ba86c52a3e04c40098db11b5636fc6dd8db910d217042d586ad027a03ac3be8c9680271bb437586ef0de205246b780452aba03aa005c0090015003600286ef0de205fc094400b8dda1ccc39c8e331cde524c3628e770d5a04f40468d3a8013001439d87330bbe10e42ee4001800a1bac3778e290002391c7218439086210dc7208e3d1c76034c35680750aea149c88d881f23ea1fb441a8e9308ba11946cd904304fe0b4a000ce471c52030c72080090b7e001437686eb0d5a002c21884371c7a38ec2d5800104c237ec30180171ab1002e06192d680131ce495c40078efe005c04694e51a7d0016006800b00aa001c00286a50e661bac377873909b6004c21684330d7a002471a8e591cc639ec0658035076a4cd43c087830f12482c3d487ed10b2035400c951f1bb23b440c081871b7e37cc07282e9037a4b749ff80f706163944383852d03f20b6c163825d27c238540eb82ab04063784331930f06c1006671a929d11763942004c7390e661af4219842d09ae136c35286eb0dde006476885272a3e04c494e80091c5638b401a83b5093a1034410878b00d603241008de88013002424e80251c964bb493f9334804b127406581cd055a0552004c0cb00aa39547269335039a0ab49058e91001202da00cc7390e661af4219842d0d4a055c0bc8181030e0094065801900de1e1c3c487ed10b203540188dd31b7237bc96e8e4d058e4f840eb80851bb900c603787890fda482c3c080cb00aa12741f883531b9237140e092dd1f1637441908dca80331cec39987391cca396c6ed801910d100967158e2d1b9a36c400cc49d0a5e00ea009c0130032001c00284cd001a002c02a86a50dda1bbc3788e751c66393c73080cb055a073424e80e10f02110473b929100de0fc403581550086055c70980310a5e37c4a9c88891b51004e00c8007000a132426d800b0e661ce435e929d0026) (q (ReplayFast.packedGroup 6 0xf418c4013804a09d401e8031002600bc0318b8d1506466c456805728a2000c10a80410059015e01e802f00c62e348cd88ab222222cc3bc802504fe004c1ba892516d6005c0b88b688063009413a802504fe004c0178063007a0dd45b789250dea0d6c39288b311561de4888801716d205c475a81ba804b01ac02b8031045a085400982d70df600bc03183730e4a019c45587f913e2005c01c95e1004a2f6c1de91cf099228cc4b289e8806301c40cd88ab222222b4442802f00c60b9c1cd803080e317e4009406d86e60dd400b80630bf22f6caf088ff004901ae031839e80af004c01e95e4808f01d42b887708027018c01e8013172201b4009827f008e015c289911480af01b40098063007a09fc0238765002e48ac45a87b500ae00bc1bd8807254e488cb5d81db02f606a45418c0704be3d141888160808f005c91588ab222222cc3bc806304ee00f44bf86f5008d015e13f8063007a004c4bf806d0dea005c13b922b116622ac3bc91110572011e04e868d00d6284402b9634802709d4031827700da00bc03786651712004c02387d7022a167a037c017245622ac88888b30ef222b4442806f00c61bd45ed86770d1a01ac508963501a6073424980712bb21a5c11b807305060a4432e85f302360634b8e809100fa3bd2039c01700c62e144a3802480e3005c91588b30ef258d434680d310f226dc4ba924480df018c1cd9409278a09dc5fd892717b501b60178063007200bc01e8275000901ae33b877e80d300f42d4954d22d62c7c25a8b6a80cb228cb1b967e80a7166401e8b690ac6002c0018ba306ea09dc1138116809b00f45b58375036d012e796942d0cee016a01ec063005e023409e819b115a21b40268003042a182c1e9944300a6012c27a800909e61b9c2708301104604041ba92c1007a15f45be404b809a000c10a806300a6012c3008017011a066c456886d0c160c041e98823020214842b5810e80a70234029819b115a20f4436813d00ca0cfc1ec87bb0c66040436382f7119602fa032c04d0006013409e819b115a21b4029883d042a510c30386cd0a1a04044658bdc80af0ab40e6812080a704f4026819b115a21b400182152886018cac58300809b51440258053011a066c456886d027a0d2423681cf042a510c017804d011a0dd45bc8b7d00da2dc2029c00b28a200bc02682f1011a04f4025866f00a6285c4b487992461014e046819b115a04f40268823042a073c025404d80c6012c046819b115a21b41808215039d012e0469409011a0e6c025808d033622b4029804d005e2ff4442877703ca5a02029c04d17ea012e02b802f009a02340cd88ad10da04f4300861b277e014c025405f8b12002202bc08d00c60e6c84b404d811a00bc1b9804d00ae018c13b86770cea0e6c639405786e60c72026c3730e3e0c3c031808d033622cc3bc9511057a034c4568373110a21b413b90050601011603180568003141c0228f7b028a0b9c0008d3d1a7e005c0cd8677222622b448b8105110a0dec9e49022800301346ae8d09199a005c0cd86f9096a22cc8b58779020a1abcac884f50b2a0c0c0d080032be20002026c677009a332c683805d896a1eb2026c677002e4ebc65c84b50135011602d82e70016009c0228ce30cee01740048f7b19c2066c9d793c5115a33541398885009a1794806405d804e338c02285a30efe3dec670405b80b6184466f81451a0a0b9c0058cc900ba1c647bd8d59002e066c456884f00be16642b18a011ab60194ad8800880cb13d49f6903d1a563ab202fc02f1a76066c45a88651a0a1be450a830b1ab649bc9a793af21e645ac15d868501a23c94085405d9ef635341738d59033622b4455888522224f340178d5a80b7354c8518cea80ab19bc021c59b0085000600083dc804700040114051800244d2026c0012915011e0009370808700049a3403f80024f5201dc001041500d6000873e8017582c005401f96261c1c5a4400b80860fcc00f8563090a002c96d805d0cde0c9c52284f90076017a00fc0550086002400f92ef006a19ac3378667007e02346498017020a1c840328b90807f00d433786b4806b018c01a403b824616749eb8a45014100d62ce803f07e601a401a824701ba013402382a509dd00d6000805b007e010c02a859d26e201a4274873f07e600d41d180512a4200ecae8405189f2031c277403583c6007c1f992ef0162010c45c820921363e9c17e8095041a00d421c90b121761ab483b4035801204e475490ff03b61e4c01a8901023a41dc157867f00a101a6021920303662914277405b80c6016c1f9885c80b716d42ce92ef079a01e4974403fa95e007c9778055192602342ce83f30086002400b8721115a213c01f810500b6019645a88651156444400b818f05c201a4032813f1a7e2dbc8d48ab880cb3414b078d08807f010c01f806300c900fe2b5803e80cb4ba42ce83f30e6213a4ae88047010e236c42e955680b74e048b584af0906111c880933c80af1ebc634404380b6015c2b083f3269a47c43378163089a133c261804312ca3f1c152405780024bbc00f80550e3a018c1f9934d23e213a402b805b10ba19bc8bc8f570549016e00f806300b60cac277405b87e647c4031934d0b3a01e202bc063269a021c0994055800216741868168808713d41f9934d23e2167423a858f00c6) (ReplayFast.packedGroup 6 0x19bc01980470086019c1b482a0808f00cc028866f05de023a01ac36900cd007e02d8063005a01a40168047000e013402c80010bd20dd4029839b006a005c00f802505ae012467385a90ffa01fc8e193cb231500d600880310736005c3808035118e28441bd836d007a1c5c673841f08d100d64168881198609cc91d829f00ae00d4a7040598cda53d2027c03102250136003827f00fa0104000866d0dfa19dc9e094cd115e0a8401e827306da4ee4b16404180fa17b437e80410cee0124059886f10ee013c4db9443261a1ac4a44805905564df406984910fd6027c907837f2a69011e037802c8083225444988852222023201ac01307b2015a00cc35b0031000e99880028023018c0f3801100f1008e373800880374cc400cd0ef00c601e4001d0ef0ece0104001801b00ad000e877804108ba003c017805b000e02140018001018203f42cc803500fa02640094003808243bc02d845d00c6003c04280070ece006400b802d004617a4001966d0892009432d857f110e004c41f83d92e21000e87780070082016c22e806300fe003c042802f0ece006400b8701009a00b40118035008e1edc0398887110220fc463800300be00244988f7f14220dec1d781db00ea16ec0124075826e0582001c4e1000602a400940738bd2330cb718273088e4f1402f801709c21b9c16b870111060122023c5e9111a330cb718273088e4f1400b805f05ae1c0427086d28083018c8778375005900ae1b983750081008e0318023020243bc02380708047178c03981012e161b8c36f802b2582158ca2385990ece178c0f781f3004601fcb8f84350bb101ce08081ef07424b041fd83e92e16443446a406f86ea00ba034c375009900262c5800880cf163c00440658b22002202ec19f0011015622880088087113c004403d8342002201cc501001100de2ca8008806b164c004403189f60022014c24b005100b60168027000900b6005800f000b02540168067000a0024352809b000200dc01c8077000e1124043402d800a0024018866f000e00f402180ea800b001c02e802d00ce165c3378035000a25c40d085970cde00d42b08088800b015407580050b2e026c0008031088e5b8c44088c7227a01a4097844f00e501760168067000a165c33780350062026c000807d0166001c11188c700aa568c07585a90f6601a427d8589088e113c5dc8215011d00163528004805b15dc22e802d006201f433e809b000202cc033806f006e00e403b800706be3b2421184ad2b9212d425884b9039a0acc0a8403780ce00c4352809b0002001c00285e9002201a40e28009005a020403e80b30106224c03280ea805b019c01686a5000a004403484f5006200dc1e992db00ba03aa01bc09b00021a940028007010220a40c88c6d1dbe111c44780eb0ac62ffa016c09b000200c401c8077000e00b403486ff09c60272016c0670d4a026c0008077091603ac25a848b01d6107c27d8717007200b4050807f0abe1fa43f7807526f60d6c01b81412e7627ac0c940a1a7e64644387409d8bd2142ca29883f05aa012204dc0fd18ca08c430883f6813317b437e826708921394443967b2b4e57ba04bc007007b026404b803909ca168c00085e9013600f4380964f2386230c139884f113e50b416a95e88137025c01c867705ce00b416c83852b2201fcb1f819527ee01a204cc0070132184401e40998b46593c46188850051025eb06800b00cd025602d82a6812305f403e408da01a4f2c508408190fe0202041c4f50c964b6c1e98e8310d621fc76f844728e2001a039c1a1011101ae031807880b7001c3b293212e4a016c3e986690992136c87b8807054609e40da928880b71d94334924d2e4a1a3c3e984c9017a19cc25793210d123ad44e58253000217a4932827312ca04d432e940303b607b410080df11160d14041885510ca1b9c5db859100e600242e3806b2076016a044c66f018d011607e807c80030004022401f8002007a014c0010051021e0008126810b000408c407f8002078a03ec001101101e600084ee80ef0004aac4073800222e2038c001151501be000899480db000449d406b80023402034c0011889019e0008c2280b70004662405780022c9a029c00116c501360008b7e80830004572403d8002303a01cc001186900c60008c7e805f00045c1402d80022bf2012c0011691005e0008b128027000459c400780022dec0318942800b000463f81ab054d000e27a800880030004009803d04ea002c11683f9002e2544001835b0ad601d449c909d1e0a09647558f432159000e000827503a6000c000806304ea00bc01c95e100da01ba001c001005e004c5c48765077a27dc33284c9031653dc07386a28003004c000835b0ad62f2a000c013000250240018765005e1c7c07380250cd227f400897251382148c339813503b6001a001c01313220006012802f0026018c00093310b3201543e3801700060a6411793c50022158c0298c9301ba1c841f488ab136644441bd800514220132002c02f007a0012000c025005e00f40098001002200c40168005ab320012018c0130016000c1108011005e1c7c1ad8c6d0ad6148c85a402d8026002c031803d19261c9445a88652702085c034933c8003009401780130a0e00f40cd8145068e0e1402d88b50752000443281db1aae34e48798d02804b))) (q (ReplayFast.packedGroup 4 0x134c011402184e64f1c2d184e500f619640104023800e016c042800904e600440098017005e00042f480230b46139403d8021ac9e008404b40238002001c02d8085001209cc017806d04fe006410a8091006200042f487170076085400080110026005c3808063045e00b416b8023118621b43f98061113d008e3a3837b23ba02bc95f836e80130044009802f002e1c0402d8023110e220443788c70e8a168c00c8031042a08c40008abf2a7a08ac02b8221045e4c9401980af1efe0022011ccc32c5a0114000401d80b602140178601000e0b9cac893c5032a09cc00f8025003a1fd43f88881109a012cb16804f00f9007e9e282732b22065417393f7227a006401e88c30d16221401c803f2c5a01f200ed3c504e60bc400889c7002601c417c86cf0da24fe48064019803202ac05c805d068a1b9c00f8033008e007422a8064803f006402e80ab0172008c1a24019803e02b413c923b053e024c00e838705420ce405d81110032010a00fc003003e00d4021c8db0dce013439a873d009200241b28042809b1b9c15082a506c60da404580090e6e010e95393fc806b007400f86e7008e010c02480bd0126015401a829e80931b9c02489ef053e035c1d783650011012637383690011011e39e873700663c04150809306c64aaa021c01f0dce) (q (ReplayFast.packedGroup 3 0x18c03c800506ea000400340038006002c007400380d6000c031802c800700ac1ba802700120004001802a8013018c004801180b601e2004c063000f01a41534001800e016c13f802f010a014c0049591032a00540128011138e004c03f8063005a005c000801d042a0064ba8961c802f0b9c1cd8040802b4f14139913d003e230c28880008013014c02d8085005e001c00b8009004a44f446188c510da2214011800119865b8c22380152c1a008402b800b002500562f4802f0032085430483d300c60884117802d2d6213842718013006e00544dd80ef00cd008e89e88c3110a00a2004c05300b60214003800904e6) (ReplayFast.packedGroup 0 0x1a018c008801b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37476 : (runProg 6 (evenMask 217) (s37476,get4 s37476 0) p37476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h69 h78 h84 h88 h93 h96 h100 h111 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37476 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3598,(R Z7508 u44 44),(R u1 Z4 1)⟩,⟨(R u1 Z825 1),Z4647,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1756,Z5317,Z1756,Z1756⟩,⟨Z2560,Z6378,Z2560,Z2560⟩⟩,⟨⟨Z267,Z3800,(R (R Z7719 u44 44) u88 88),Z267⟩,⟨Z1077,Z4858,Z1077,Z1077⟩,⟨Z1968,Z5462,Z1968,Z1968⟩,⟨Z2834,Z6713,Z2834,Z2834⟩⟩,⟨⟨Z440,(R Z4054 u78 78),Z440,Z440⟩,⟨(R Z1336 u94 94),(R Z4955 u78 78),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 Z2126 121),Z5800,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3031 57),(R Z6996 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z588,Z4290,Z588,Z588⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5055 u78 78),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5998,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3351,(R Z7199 u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R (R Z7578 u28 28) u88 88),(R u65 Z26 65)⟩,⟨(R u84 Z891 84),Z4702,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1805,Z5370,Z1805,Z1805⟩,⟨Z2620,Z6474,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z314 7),Z3837,(R Z7749 u28 28),(R u7 Z314 7)⟩,⟨(R (R Z1124 u88 88) u94 94),Z4880,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u7 Z1997 7),Z5498,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2876,Z6811,Z2876,Z2876⟩⟩,⟨⟨Z482,(R Z4094 u78 78),Z482,Z482⟩,⟨Z1372,(R Z5007 u78 78),Z1372,Z1372⟩,⟨Z2186,Z5823,Z2186,Z2186⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7038,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),Z4327,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u96 Z1638 96),Z5216,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2402,Z6082,Z2402,Z2402⟩,⟨Z3388,(R Z7251 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R Z7621 u116 116),(R u65 Z62 65)⟩,⟨Z917,(R Z4746 u78 78),Z917,Z917⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5386 u117 117),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2661 u116 116),(R Z6550 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3881,Z7776,(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z4897,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2055 u36 36),Z5724,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2928 u88 88),Z6892,(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨Z523,(R Z4117 u78 78),Z523,Z523⟩,⟨(R u96 Z1421 96),(R Z5023 u78 78),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2230,(R Z5847 u117 117),Z2230,Z2230⟩,⟨Z3211,Z7100,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z714 7),Z4519,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),Z5272,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,(R Z6162 u116 116),Z2463,Z2463⟩,⟨Z3447,(R Z7283 u44 44),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3760,Z7667,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),Z4789,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1928,Z5402,Z1928,Z1928⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6638 u44 44),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z386 u88 88),Z4007,Z7826,(R Z386 u88 88)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z4933 u78 78) u117 117),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2083,Z5777,Z2083,Z2083⟩,⟨(R u121 Z2957 121),Z6939,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4247,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1440 84),(R Z5039 u78 78),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2278,Z5866,Z2278,Z2278⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7152,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z773,Z4587,Z773,Z773⟩,⟨(R Z1734 u36 36),Z5296,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2505 u111 111),(R Z6282 u111 111),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3524,(R Z7388 u44 44),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3611,(R Z7524 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z4667,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5322,Z1765,Z1765⟩,⟨(R (R Z2585 u54 54) u58 58),Z6398,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z271,Z3806,(R (R Z7729 u44 44) u88 88),Z271⟩,⟨Z1082,Z4865,Z1082,Z1082⟩,⟨Z1975,Z5475,Z1975,Z1975⟩,⟨Z2850,(R Z6745 u111 111),Z2850,Z2850⟩⟩,⟨⟨Z453,(R Z4062 u78 78),Z453,Z453⟩,⟨(R Z1340 u94 94),(R Z4959 u78 78),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2145,Z5806,Z2145,Z2145⟩,⟨(R u121 Z3045 121),Z7009,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z592,(R Z4297 u117 117),Z592,Z592⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5198,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z6014 u44 44),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3357,(R Z7217 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3671,(R Z7590 u28 28),(R u65 Z33 65)⟩,⟨Z897,(R Z4715 u117 117),Z897,Z897⟩,⟨(R u100 Z1846 100),Z5374,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2629,(R (R Z6494 u28 28) u88 88),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z319 71),Z3854,(R Z7754 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),Z4884,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R Z5503 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2885,(R (R Z6845 u28 28) u111 111),Z2885,Z2885⟩⟩,⟨⟨(R Z489 u78 78),(R Z4099 u78 78),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1377,(R Z5011 u78 78),Z1377,Z1377⟩,⟨Z2200,Z5827,Z2200,Z2200⟩,⟨(R Z3118 u116 116),Z7048,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u30 Z655 30),Z4338,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),Z5220,(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨Z2407,Z6102,Z2407,Z2407⟩,⟨Z3422,(R (R Z7255 u28 28) u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R (R Z7628 u44 44) u116 116),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R Z4750 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1879,Z5390,Z1879,Z1879⟩,⟨Z2665,(R Z6566 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z339 7),Z3885,(R (R Z7791 u44 44) u111 111),(R u7 Z339 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z4901,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u100 Z2062 100),Z5740,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z2940 57),Z6896,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z535,Z4191,Z535,Z535⟩,⟨(R u96 Z1426 96),(R Z5027 u78 78),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2238 u111 111),Z5851,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7114 u44 44),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4539 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z5276,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6182,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3469,(R (R Z7288 u44 44) u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3764,(R Z7674 u44 44),(R Z163 u36 36)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z4794,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5406,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2813 126),Z6654,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4014,(R Z7831 u111 111),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z4937 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2093 57),Z5781,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6961 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z573,Z4270,Z573,Z573⟩,⟨(R u93 Z1490 93),(R (R Z5043 u78 78) u117 117),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u100 Z2282 100),(R Z5870 u117 117),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3317,(R Z7159 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R Z782 u32 32),Z4602,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1740 100),Z5301,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2512 57),(R Z6306 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,(R Z7430 u44 44),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,Z7547,(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z4675,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1789 u36 36),Z5326,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2607 u116 116),Z6430,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3823,(R Z7736 u28 28),(R (R Z294 u69 69) u78 78)⟩,⟨(R u30 Z1090 30),Z4869,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1984 7),Z5479,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2859,Z6759,Z2859,Z2859⟩⟩,⟨⟨Z460,(R Z4079 u78 78),Z460,Z460⟩,⟨Z1358,(R Z4963 u78 78),Z1358,Z1358⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5813 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3055 121),(R Z7018 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z597,Z4302,Z597,Z597⟩,⟨(R u96 Z1586 96),Z5202,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6034,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3375,(R Z7224 u111 111),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R (R Z7594 u28 28) u111 111),(R u1 Z37 1)⟩,⟨(R u84 Z903 84),(R Z4734 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1853 100),(R Z5378 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2651,(R Z6514 u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z327 71),Z3861,(R (R Z7760 u28 28) u111 111),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z4889,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2033,Z5507,Z2033,Z2033⟩,⟨(R (R Z2900 u54 54) u64 64),Z6884,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4106 u78 78) u117 117),Z493,Z493⟩,⟨Z1385,(R Z5015 u78 78),Z1385,Z1385⟩,⟨(R Z2210 u44 44),(R Z5834 u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3123 u116 116),Z7069,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z663,Z4351,Z663,Z663⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),Z5261,(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨Z2413,(R Z6126 u88 88),Z2413,Z2413⟩,⟨Z3430,Z7273,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,(R Z7636 u88 88),(R u65 Z71 65)⟩,⟨(R u84 Z944 84),Z4775,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1908,Z5394,Z1908,Z1908⟩,⟨Z2677,(R Z6590 u111 111),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z343 7),Z3967,(R Z7814 u44 44),(R u7 Z343 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z4922 u78 78),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2070,(R Z5748 u117 117),Z2070,Z2070⟩,⟨(R u57 Z2947 57),Z6900,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z543,Z4211,Z543,Z543⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5031 u78 78),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2269,Z5856,Z2269,Z2269⟩,⟨(R (R Z3260 u111 111) u125 125),(R (R Z7126 u88 88) u116 116),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z736 71),Z4554,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,Z5282,Z1706,Z1706⟩,⟨Z2497,Z6198,Z2497,Z2497⟩,⟨Z3498,(R Z7303 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3780,(R Z7684 u44 44),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z4798,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨Z1952,Z5410,Z1952,Z1952⟩,⟨(R Z2821 u117 117),(R Z6682 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4030,Z7836,(R u65 Z421 65)⟩,⟨Z1288,(R Z4944 u78 78),Z1288,Z1288⟩,⟨(R u57 Z2102 57),Z5787,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6975,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z578,Z4278,Z578,Z578⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5047 u78 78) u117 117),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u100 Z2286 100),Z5958,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3322,Z7166,Z3322,Z3322⟩⟩,⟨⟨(R u96 Z801 96),Z4618,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1746,Z5305,Z1746,Z1746⟩,⟨(R u57 Z2524 57),(R Z6334 u44 44),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3563,Z7469,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R (R Z7562 u44 44) u116 116),(R u65 Z21 65)⟩,⟨Z882,Z4691,Z882,Z882⟩,⟨(R u100 Z1794 100),Z5366,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2612 u116 116),Z6446,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3829,(R Z7743 u28 28),(R (R Z298 u69 69) u78 78)⟩,⟨Z1109,Z4873,Z1109,Z1109⟩,⟨(R u7 Z1992 7),Z5492,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2872 u117 117),Z6788,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨Z470,(R Z4087 u78 78),Z470,Z470⟩,⟨(R Z1365 u28 28),(R Z5003 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2177,Z5817,Z2177,Z2177⟩,⟨(R u121 Z3059 121),(R Z7025 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z621,Z4307,Z621,Z621⟩,⟨(R u93 Z1591 93),Z5206,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 Z2386 126),(R Z6058 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3382,(R Z7241 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,Z7613,(R u1 Z41 1)⟩,⟨Z908,(R Z4742 u78 78),Z908,Z908⟩,⟨(R u100 Z1862 100),Z5382,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2657,(R Z6530 u88 88),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z331 71),Z3866,(R (R Z7765 u28 28) u44 44),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z4893,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2046,Z5719,Z2046,Z2046⟩,⟨Z2912,Z6888,Z2912,Z2912⟩⟩,⟨⟨Z512,(R Z4111 u78 78),Z512,Z512⟩,⟨Z1390,(R Z5019 u78 78),Z1390,Z1390⟩,⟨Z2219,(R Z5839 u117 117),Z2219,Z2219⟩,⟨(R u126 Z3204 126),(R Z7078 u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z705,Z4362,Z705,Z705⟩,⟨(R u1 Z1672 1),Z5265,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2423,Z6142,Z2423,Z2423⟩,⟨Z3441,Z7277,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3756,(R Z7647 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),Z4781,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5398,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2738,(R Z6618 u111 111),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z364 71),Z3983,(R Z7821 u116 116),(R u71 Z364 71)⟩,⟨(R u57 Z1244 57),(R Z4929 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u100 Z2074 100),Z5759,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2952 121),(R Z6921 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z547,Z4231,Z547,Z547⟩,⟨(R u84 Z1435 84),(R Z5035 u78 78),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u100 Z2273 100),Z5860,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3293 126),(R (R Z7135 u28 28) u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4571,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,Z5292,Z1729,Z1729⟩,⟨(R Z2501 u111 111),(R Z6222 u111 111),(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3505,(R Z7373 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3789,(R (R (R Z7695 u28 28) u88 88) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1051 93),Z4854,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1959,(R Z5414 u117 117),Z1959,Z1959⟩,⟨Z2828,(R Z6698 u44 44),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z428 65),Z4039,(R Z7842 u116 116),(R u65 Z428 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4948 u78 78) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2119 121),Z5793,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),(R (R Z6990 u88 88) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z582,Z4285,Z582,Z582⟩,⟨(R (R u30 (R Z1521 u29 29) 30) u32 32),(R (R Z5051 u78 78) u117 117),(R (R u30 (R Z1521 u29 29) 30) u32 32),(R (R u30 (R Z1521 u29 29) 30) u32 32)⟩,⟨Z2310,Z5978,Z2310,Z2310⟩,⟨Z3335,(R Z7178 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z811,Z4631,Z811,Z811⟩,⟨(R u100 Z1752 100),(R Z5309 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2542 121),(R Z6358 u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,(R (R Z7484 u44 44) u116 116),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3606,(R Z7510 u116 116),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),Z4651,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1757,Z5318,Z1757,Z1757⟩,⟨Z2576,Z6382,Z2576,Z2576⟩⟩,⟨⟨Z268,Z3801,(R (R Z7723 u44 44) u88 88),Z268⟩,⟨(R u30 Z1078 30),Z4862,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1971,Z5463,Z1971,Z1971⟩,⟨Z2836,(R Z6738 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z447,(R Z4055 u78 78),Z447,Z447⟩,⟨(R Z1337 u94 94),(R Z4956 u78 78),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u121 Z2128 121),(R Z5803 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3032 57),(R (R Z6997 u28 28) u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z589,Z4291,Z589,Z589⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5056 u78 78),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2326,Z6002,Z2326,Z2326⟩,⟨Z3352,Z7208,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,(R Z7581 u88 88),(R u65 Z27 65)⟩,⟨(R u84 Z892 84),Z4703,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1808,Z5371,Z1808,Z1808⟩,⟨Z2623,(R Z6478 u44 44),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z315 7),Z3839,(R (R Z7751 u28 28) u111 111),(R u7 Z315 7)⟩,⟨(R (R Z1126 u88 88) u94 94),Z4881,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u71 Z2007 71),(R Z5499 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2877 u117 117),(R Z6815 u111 111),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z486,(R Z4095 u78 78),Z486,Z486⟩,⟨Z1373,(R (R Z5008 u78 78) u117 117),Z1373,Z1373⟩,⟨Z2187,(R Z5824 u117 117),Z2187,Z2187⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7040,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4330,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u96 Z1639 96),Z5217,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2404,(R Z6086 u44 44),Z2404,Z2404⟩,⟨Z3390,(R Z7252 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,Z7622,(R u65 Z63 65)⟩,⟨Z932,(R (R Z4747 u78 78) u117 117),Z932,Z932⟩,⟨(R (R u100 Z1869 100) u116 116),Z5387,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R Z2662 u116 116),(R (R Z6554 u28 28) u44 44),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3882,Z7777,(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z4898 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2057 100),Z5731,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z2929 u88 88) u116 116),Z6893,(R (R Z2929 u88 88) u116 116),(R (R Z2929 u88 88) u116 116)⟩⟩,⟨⟨Z526,(R Z4118 u78 78),Z526,Z526⟩,⟨(R u84 Z1422 84),(R Z5024 u78 78),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2235,(R Z5848 u117 117),Z2235,Z2235⟩,⟨Z3231,(R Z7104 u111 111),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z716 7),Z4530,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5273 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6166,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3452,(R Z7285 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3761,Z7668,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1004 84),Z4790,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1931,Z5403,Z1931,Z1931⟩,⟨(R Z2745 u61 61),(R Z6642 u111 111),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z387,Z4010,(R (R Z7827 u44 44) u111 111),Z387⟩,⟨(R u121 Z1270 121),(R Z4934 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z5778,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),(R Z6942 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4251,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u93 Z1484 93),(R Z5040 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u100 Z2279 100),Z5867,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3304 126),Z7153,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z776,Z4590,Z776,Z776⟩,⟨(R Z1735 u36 36),Z5298,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2506,(R Z6286 u116 116),Z2506,Z2506⟩,⟨Z3527,(R Z7413 u28 28),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R Z7526 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z4670,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,(R Z5323 u117 117),Z1779,Z1779⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6410 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z285,Z3808,(R (R Z7732 u88 88) u116 116),Z285⟩,⟨(R u30 Z1084 30),Z4866,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1976,Z5476,Z1976,Z1976⟩,⟨Z2856,(R Z6746 u116 116),Z2856,Z2856⟩⟩,⟨⟨Z454,(R Z4063 u78 78),Z454,Z454⟩,⟨Z1341,(R Z4960 u78 78),Z1341,Z1341⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5807 u117 117),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R Z7012 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z593,(R Z4298 u117 117),Z593,Z593⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5199,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z6018 u111 111),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3359,Z7220,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3672,(R Z7591 u28 28),(R (R u65 Z34 65) u69 69)⟩,⟨Z899,Z4721,Z899,Z899⟩,⟨(R u100 Z1848 100),Z5375,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2632,(R Z6502 u88 88),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z320 71),Z3858,(R (R Z7755 u28 28) u44 44),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z4885 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R Z5504 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2888,(R (R Z6846 u28 28) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z490,(R Z4102 u78 78),Z490,Z490⟩,⟨Z1378,(R Z5012 u78 78),Z1378,Z1378⟩,⟨Z2202,Z5829,Z2202,Z2202⟩,⟨(R Z3119 u116 116),(R Z7049 u44 44),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z657,Z4343,Z657,Z657⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z5221,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨Z2408,Z6110,Z2408,Z2408⟩,⟨Z3425,(R Z7263 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R (R Z7630 u111 111) u116 116),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),Z4768,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1893,Z5391,Z1893,Z1893⟩,⟨Z2667,Z6570,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z340 7),(R Z3899 u78 78),(R Z7793 u44 44),(R u7 Z340 7)⟩,⟨(R (R Z1204 u20 20) u32 32),Z4902,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u100 Z2067 100),Z5741,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2941 57),(R Z6897 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z538,Z4194,Z538,Z538⟩,⟨(R u96 Z1427 96),(R Z5028 u78 78),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2239,Z5852,Z2239,Z2239⟩,⟨Z3255,(R (R Z7118 u28 28) u88 88),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z723 7),Z4543,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z5279,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2491,Z6186,Z2491,Z2491⟩,⟨Z3471,(R Z7289 u44 44),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3775,(R Z7676 u116 116),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z4795 u117 117),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5407,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),(R Z6658 u44 44),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4015,(R Z7833 u44 44),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),(R Z4941 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),(R Z5783 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6964,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z574,Z4271,Z574,Z574⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5044 u78 78),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u100 Z2283 100),(R Z5871 u117 117),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3318,(R Z7160 u111 111),Z3318,Z3318⟩⟩,⟨⟨(R Z783 u32 32),Z4603,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1741 100),Z5302,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2516 57),Z6314,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3547,(R Z7437 u88 88),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3635,(R Z7548 u44 44),(R u1 Z17 1)⟩,⟨Z859,(R Z4678 u117 117),Z859,Z859⟩,⟨(R Z1790 u36 36),Z5363,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2608 u116 116),(R Z6434 u44 44),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3826,(R (R Z7737 u28 28) u44 44),(R (R Z295 u69 69) u78 78)⟩,⟨(R u30 Z1093 30),Z4870,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u7 Z1986 7),Z5480,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2860,(R Z6760 u44 44),Z2860,Z2860⟩⟩,⟨⟨Z461,(R Z4082 u78 78),Z461,Z461⟩,⟨(R Z1362 u28 28),(R Z4964 u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5814,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3056 121),Z7021,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z598,Z4303,Z598,Z598⟩,⟨(R u96 Z1588 96),Z5203,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u126 Z2377 126),Z6046,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3376,Z7231,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R (R Z7595 u28 28) u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z904 84),(R Z4735 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1855 100),Z5379,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2652,(R (R Z6518 u44 44) u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z328 71),Z3862,(R Z7762 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z4890 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2038,Z5508,Z2038,Z2038⟩,⟨(R (R Z2902 u54 54) u64 64),Z6885,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z496,(R (R Z4107 u78 78) u117 117),Z496,Z496⟩,⟨Z1386,(R Z5016 u78 78),Z1386,Z1386⟩,⟨(R Z2212 u44 44),Z5836,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3200 126),(R Z7071 u88 88),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4354 u117 117),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1659,Z5262,Z1659,Z1659⟩,⟨Z2414,(R Z6130 u28 28),Z2414,Z2414⟩,⟨Z3434,(R Z7274 u44 44),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3738,(R (R Z7639 u44 44) u88 88),Z88⟩,⟨(R u84 Z945 84),Z4778,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1919 u69 69),Z5395,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6594 u116 116),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z344 7),(R Z3973 u78 78),Z7818,(R u7 Z344 7)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z4926 u78 78),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2071,Z5752,Z2071,Z2071⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6910,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z544,Z4215,Z544,Z544⟩,⟨(R u96 Z1432 96),(R (R Z5032 u78 78) u117 117),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u100 Z2270 100),(R Z5857 u117 117),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7128 u28 28),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z739 71),Z4555,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,Z5283,Z1712,Z1712⟩,⟨Z2498,Z6206,Z2498,Z2498⟩,⟨Z3500,(R Z7322 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3782,(R (R Z7690 u28 28) u88 88),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1023,(R Z4809 u117 117),Z1023,Z1023⟩,⟨Z1953,Z5411,Z1953,Z1953⟩,⟨Z2825,Z6686,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z422 65),Z4031,(R (R Z7837 u44 44) u111 111),(R u65 Z422 65)⟩,⟨(R u30 Z1293 30),(R Z4945 u78 78),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u121 Z2112 121),Z5788,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3018,(R Z6978 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z579,Z4279,Z579,Z579⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5048 u78 78),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u100 Z2288 100),Z5962,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3323,(R (R Z7167 u44 44) u111 111),Z3323,Z3323⟩⟩,⟨⟨(R u96 Z803 96),Z4623,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1749 100),Z5306,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2525 57),(R Z6338 u111 111),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3564,Z7473,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R Z7563 u44 44),(R u65 Z22 65)⟩,⟨Z884,(R Z4695 u117 117),Z884,Z884⟩,⟨(R u100 Z1796 100),Z5367,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2613,(R Z6450 u88 88),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),Z3830,(R (R Z7745 u28 28) u111 111),(R u7 Z304 7)⟩,⟨Z1112,Z4875,Z1112,Z1112⟩,⟨(R u7 Z1993 7),Z5494,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2873 u117 117),(R Z6789 u44 44),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨Z476,(R Z4089 u78 78),Z476,Z476⟩,⟨(R Z1366 u28 28),(R Z5004 u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2180,Z5820,Z2180,Z2180⟩,⟨(R u121 Z3060 121),(R Z7027 u44 44),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z625 u29 29),Z4309,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1592 93),Z5207,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u126 Z2388 126),(R Z6062 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3384,(R Z7243 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R Z7614 u44 44),(R u1 Z42 1)⟩,⟨Z909,(R Z4743 u78 78),Z909,Z909⟩,⟨(R (R u100 Z1865 100) u116 116),Z5383,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2658,(R Z6538 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z332 71),Z3868,(R (R (R Z7766 u28 28) u111 111) u116 116),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z4894 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2050,(R Z5721 u117 117),Z2050,Z2050⟩,⟨(R Z2925 u116 116),Z6889,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z514,(R Z4113 u78 78),Z514,Z514⟩,⟨Z1391,(R Z5020 u78 78),Z1391,Z1391⟩,⟨Z2223,Z5840,Z2223,Z2223⟩,⟨(R u126 Z3205 126),(R Z7079 u111 111),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4366,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1674 1),Z5266,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2425,Z6150,Z2425,Z2425⟩,⟨Z3443,Z7278,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3757,(R (R Z7648 u28 28) u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z952 84),Z4783,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5399 u117 117),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6622 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),Z3986,Z7822,(R u71 Z365 71)⟩,⟨(R u57 Z1250 57),(R Z4930 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u100 Z2075 100),Z5766,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z2953 121),Z6927,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z548,Z4235,Z548,Z548⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5036 u78 78),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2275,Z5861,Z2275,Z2275⟩,⟨(R u126 (R u96 Z3294 96) 126),(R Z7136 u28 28),(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨Z758,Z4579,Z758,Z758⟩,⟨Z1730,Z5293,Z1730,Z1730⟩,⟨(R Z2502 u111 111),(R Z6226 u116 116),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3506,Z7377,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3793,(R Z7712 u88 88),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1054 93),(R Z4855 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1963,Z5415,Z1963,Z1963⟩,⟨Z2829,(R (R Z6702 u111 111) u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z430 65),Z4042,(R Z7845 u44 44),(R u65 Z430 65)⟩,⟨Z1317,(R Z4949 u78 78),Z1317,Z1317⟩,⟨(R u121 Z2121 121),Z5794,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3022 57),(R Z6993 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z584,Z4286,Z584,Z584⟩,⟨Z1553,(R (R Z5052 u78 78) u117 117),Z1553,Z1553⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5986 u88 88),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3337,(R Z7192 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z814 1),Z4638,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1753 100),Z5310,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2547 121),(R Z6362 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,(R Z7485 u44 44),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3609,(R (R Z7518 u44 44) u88 88),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z4655,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,Z5320,Z1758,Z1758⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6386 u44 44),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z269,Z3803,(R (R Z7725 u88 88) u116 116),Z269⟩,⟨Z1079,Z4863,Z1079,Z1079⟩,⟨Z1972,(R Z5469 u117 117),Z1972,Z1972⟩,⟨Z2839,Z6743,Z2839,Z2839⟩⟩,⟨⟨Z450,(R Z4058 u78 78),Z450,Z450⟩,⟨Z1338,(R Z4957 u78 78),Z1338,Z1338⟩,⟨Z2131,Z5804,Z2131,Z2131⟩,⟨(R u57 Z3033 57),(R (R Z6999 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z590,Z4294,Z590,Z590⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5193,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2330,Z6006,Z2330,Z2330⟩,⟨Z3353,Z7210,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R Z7588 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),Z4707,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1817,Z5372,Z1817,Z1817⟩,⟨Z2625,(R Z6486 u116 116),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z316 7),Z3840,(R (R Z7752 u28 28) u116 116),(R u7 Z316 7)⟩,⟨(R (R Z1128 u88 88) u94 94),Z4882,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u71 Z2010 71),Z5500,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2878,(R Z6841 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R Z487 u78 78),(R Z4097 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1375,(R Z5009 u78 78),Z1375,Z1375⟩,⟨Z2188,Z5825,Z2188,Z2188⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7043 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z653,Z4331,Z653,Z653⟩,⟨(R u96 Z1642 96),(R Z5218 u117 117),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2405,(R Z6090 u111 111),Z2405,Z2405⟩,⟨Z3413,(R (R Z7253 u28 28) u44 44),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R Z7623 u44 44),(R u65 Z64 65)⟩,⟨Z935,(R Z4748 u78 78),Z935,Z935⟩,⟨(R (R u100 Z1870 100) u116 116),Z5388,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R Z2663 u116 116),(R (R Z6558 u28 28) u111 111),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3883,(R Z7783 u44 44),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z4899 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2059,Z5736,Z2059,Z2059⟩,⟨(R (R Z2930 u88 88) u116 116),Z6894,(R (R Z2930 u88 88) u116 116),(R (R Z2930 u88 88) u116 116)⟩⟩,⟨⟨Z529,(R Z4119 u78 78),Z529,Z529⟩,⟨Z1424,(R (R Z5025 u78 78) u117 117),Z1424,Z1424⟩,⟨(R Z2236 u111 111),(R Z5849 u117 117),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7105 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4531,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z5274,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6174,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3454,Z7286,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3762,(R Z7669 u44 44),Z141⟩,⟨(R u84 Z1010 84),Z4792,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1937,(R Z5404 u117 117),Z1937,Z1937⟩,⟨(R u126 Z2809 126),(R Z6646 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4011,(R Z7829 u44 44),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z4935 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),(R Z5779 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),(R Z6955 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4254,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u93 Z1485 93),(R Z5041 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2280,Z5868,Z2280,Z2280⟩,⟨(R u126 (R u96 Z3305 96) 126),Z7157,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨(R Z779 u32 32),Z4595,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1738 u36 36),(R Z5299 u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2507,Z6294,Z2507,Z2507⟩,⟨Z3533,Z7416,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,(R (R Z7529 u28 28) u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z4671,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u36 36),Z5324,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2593,Z6414,Z2593,Z2593⟩⟩,⟨⟨Z289,Z3809,(R Z7734 u28 28),Z289⟩,⟨(R u30 Z1087 30),Z4867,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1977,(R Z5477 u117 117),Z1977,Z1977⟩,⟨Z2857,(R Z6754 u28 28),Z2857,Z2857⟩⟩,⟨⟨Z456,(R Z4077 u78 78),Z456,Z456⟩,⟨Z1352,(R Z4961 u78 78),Z1352,Z1352⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5810,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3047 121),Z7016,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z594,(R Z4299 u117 117),Z594,Z594⟩,⟨(R u96 Z1584 96),Z5200,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6022 u116 116),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3372,Z7222,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3675,(R Z7592 u28 28),Z35⟩,⟨(R u84 Z901 84),Z4727,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1849 100),Z5376,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2634,(R Z6506 u88 88),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z321 71),Z3859,(R (R Z7757 u28 28) u116 116),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),Z4886,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),(R Z5505 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2897,(R (R Z6878 u44 44) u111 111),Z2897,Z2897⟩⟩,⟨⟨(R Z491 u78 78),(R Z4103 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1379,(R Z5013 u78 78),Z1379,Z1379⟩,⟨Z2204,(R Z5832 u117 117),Z2204,Z2204⟩,⟨Z3120,(R Z7050 u111 111),Z3120,Z3120⟩⟩,⟨⟨(R u30 Z658 30),Z4346,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5258,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2409,Z6114,Z2409,Z2409⟩,⟨Z3427,Z7267,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R Z7631 u111 111),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),Z4773,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1899,Z5392,Z1899,Z1899⟩,⟨Z2668,Z6574,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z341 7),Z3911,Z7803,(R u7 Z341 7)⟩,⟨(R Z1205 u20 20),Z4903,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z2068 100),Z5742,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z2945 57),(R Z6898 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z540,Z4195,Z540,Z540⟩,⟨(R u84 Z1428 84),(R Z5029 u78 78),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2240 u111 111),Z5854,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7120 u88 88),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z725 7),Z4547,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z5280,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2493,(R Z6190 u88 88),Z2493,Z2493⟩,⟨Z3472,(R (R Z7290 u111 111) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3776,(R Z7678 u44 44),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4796,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5408 u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),(R Z6666 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4023,(R Z7834 u111 111),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z4942 u78 78),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2097 57),(R Z5784 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6967 u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z575,Z4274,Z575,Z575⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5045 u78 78),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2284,Z5872,Z2284,Z2284⟩,⟨Z3319,(R Z7163 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u96 Z790 96),Z4610,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1743,(R Z5303 u117 117),Z1743,Z1743⟩,⟨(R u57 Z2518 57),Z6318,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R (R Z7450 u28 28) u111 111),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R Z7553 u44 44),(R u1 Z18 1)⟩,⟨Z864,Z4681,Z864,Z864⟩,⟨Z1791,Z5364,Z1791,Z1791⟩,⟨(R Z2610 u116 116),(R Z6438 u111 111),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R Z296 u69 69),Z3827,(R (R Z7739 u28 28) u116 116),(R Z296 u69 69)⟩,⟨(R Z1099 u54 54),Z4871,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1987 7),Z5486,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2868,(R Z6761 u111 111),Z2868,Z2868⟩⟩,⟨⟨Z462,(R Z4083 u78 78),Z462,Z462⟩,⟨(R Z1363 u28 28),(R Z4965 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2166,Z5815,Z2166,Z2166⟩,⟨(R u121 Z3057 121),(R Z7023 u44 44),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z599,Z4305,Z599,Z599⟩,⟨(R u96 Z1589 96),(R Z5204 u117 117),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u126 Z2380 126),Z6050,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3378,Z7233,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R Z7596 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z905 84),(R Z4740 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1857 100),Z5380,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2655,(R (R Z6522 u88 88) u111 111),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z329 71),Z3863,(R (R (R Z7763 u28 28) u44 44) u111 111),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z4891,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2044,Z5714,Z2044,Z2044⟩,⟨(R (R Z2904 u54 54) u64 64),Z6886,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z499,(R Z4109 u78 78),Z499,Z499⟩,⟨Z1388,(R (R Z5017 u78 78) u117 117),Z1388,Z1388⟩,⟨(R Z2213 u44 44),Z5837,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3201 126),(R Z7072 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u30 Z669 30),Z4358,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u1 Z1663 1),Z5263,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2415,Z6134,Z2415,Z2415⟩,⟨Z3437,(R Z7275 u111 111),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,(R (R Z7641 u88 88) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),Z4779,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5396,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6602,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z361 71),(R Z3974 u78 78),(R Z7819 u44 44),(R u71 Z361 71)⟩,⟨Z1235,(R Z4927 u78 78),Z1235,Z1235⟩,⟨Z2072,Z5755,Z2072,Z2072⟩,⟨(R u121 Z2949 121),Z6912,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z545,Z4219,Z545,Z545⟩,⟨(R u96 Z1433 96),(R Z5033 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2271,(R Z5858 u117 117),Z2271,Z2271⟩,⟨(R u126 Z3291 126),(R (R Z7133 u28 28) u44 44),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4563,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1718,Z5287,Z1718,Z1718⟩,⟨Z2499,Z6214,Z2499,Z2499⟩,⟨Z3501,(R Z7339 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3784,(R (R (R Z7693 u28 28) u44 44) u88 88),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z1044 u29 29),Z4850,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1954,(R Z5412 u117 117),Z1954,Z1954⟩,⟨Z2826,(R (R Z6690 u44 44) u111 111),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z424 65),Z4037,(R (R Z7838 u44 44) u116 116),(R u65 Z424 65)⟩,⟨(R u30 Z1294 30),(R Z4946 u78 78),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u121 Z2115 121),Z5790,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),(R Z6980 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z580,Z4282,Z580,Z580⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5049 u78 78),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2291,Z5970,Z2291,Z2291⟩,⟨Z3326,(R (R Z7168 u44 44) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u96 Z804 96),Z4626,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1750 100),(R Z5307 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2535 121),(R Z6342 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,(R Z7475 u44 44),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R Z7568 u28 28),(R u65 Z23 65)⟩,⟨(R Z885 u20 20),Z4698,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1797 100),Z5368,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2617,(R Z6454 u28 28),Z2617,Z2617⟩⟩,⟨⟨(R u7 Z305 7),Z3833,(R (R Z7746 u28 28) u116 116),(R u7 Z305 7)⟩,⟨Z1121,Z4876,Z1121,Z1121⟩,⟨(R u7 Z1995 7),Z5496,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2874 u117 117),(R Z6790 u111 111),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z480,(R Z4091 u78 78),Z480,Z480⟩,⟨Z1369,(R Z5005 u78 78),Z1369,Z1369⟩,⟨Z2183,Z5821,Z2183,Z2183⟩,⟨Z3069,(R (R Z7032 u44 44) u116 116),Z3069,Z3069⟩⟩,⟨⟨(R u93 Z637 93),Z4310,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1594 93),Z5211,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u126 Z2391 126),Z6066,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3385,(R (R Z7244 u44 44) u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R Z7615 u111 111),(R u1 Z44 1)⟩,⟨Z910,(R Z4744 u78 78),Z910,Z910⟩,⟨(R u100 Z1866 100),Z5384,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2659,(R Z6542 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3875,(R (R Z7767 u28 28) u111 111),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1167 71),Z4895,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2052 u36 36),Z5722,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2926 u88 88) u116 116),(R Z6890 u88 88),(R (R Z2926 u88 88) u116 116),(R (R Z2926 u88 88) u116 116)⟩⟩,⟨⟨Z515,(R Z4114 u78 78),Z515,Z515⟩,⟨Z1392,(R Z5021 u78 78),Z1392,Z1392⟩,⟨Z2224,Z5841,Z2224,Z2224⟩,⟨(R u126 Z3207 126),(R Z7093 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4367,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1675 1),Z5267,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2427,(R Z6154 u44 44),Z2427,Z2427⟩,⟨Z3445,(R Z7279 u44 44),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3758,(R (R Z7650 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,Z4784,Z969,Z969⟩,⟨Z1924,Z5400,Z1924,Z1924⟩,⟨(R (R Z2741 u54 54) u61 61),Z6630,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z3990,(R Z7823 u44 44),(R u71 Z367 71)⟩,⟨(R u57 Z1251 57),(R Z4931 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2076,Z5774,Z2076,Z2076⟩,⟨(R u121 Z2955 121),(R Z6928 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z551,(R Z4239 u117 117),Z551,Z551⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5037 u78 78),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u100 Z2276 100),Z5862,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3301 126),Z7146,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z762,Z4582,Z762,Z762⟩,⟨Z1731,(R Z5294 u117 117),Z1731,Z1731⟩,⟨(R Z2503 u111 111),Z6266,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3519,Z7378,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3795,(R (R Z7714 u44 44) u88 88),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z4856,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1965,Z5416,Z1965,Z1965⟩,⟨Z2830,(R Z6706 u111 111),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z431 65),Z4046,(R (R Z7850 u44 44) u111 111),(R u65 Z431 65)⟩,⟨Z1322,(R Z4950 u78 78),Z1322,Z1322⟩,⟨(R u121 Z2123 121),Z5796,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3029 57),(R Z6994 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z585,Z4287,Z585,Z585⟩,⟨Z1571,(R (R Z5053 u78 78) u117 117),Z1571,Z1571⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5990 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3339,Z7197,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z817 1),Z4642,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1754 100),Z5311,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2548 121),Z6370,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,(R Z7491 u28 28),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3610,(R (R Z7520 u88 88) u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z4663,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z5321,Z1763,Z1763⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6394 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z270,Z3805,(R (R (R Z7728 u44 44) u88 88) u116 116),Z270⟩,⟨(R u30 Z1081 30),(R Z4864 u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1973,Z5471,Z1973,Z1973⟩,⟨Z2840,(R Z6744 u44 44),Z2840,Z2840⟩⟩,⟨⟨Z452,(R Z4059 u78 78),Z452,Z452⟩,⟨(R Z1339 u94 94),(R Z4958 u78 78),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2136,Z5805,Z2136,Z2136⟩,⟨(R u57 Z3034 57),(R Z7005 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z591,Z4295,Z591,Z591⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5197,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2339,Z6010,Z2339,Z2339⟩,⟨Z3355,(R Z7211 u44 44),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R Z7589 u28 28),(R u65 Z32 65)⟩,⟨Z895,(R Z4711 u117 117),Z895,Z895⟩,⟨(R u100 Z1845 100),Z5373,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2626,Z6490,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z317 7),Z3841,(R Z7753 u28 28),(R u7 Z317 7)⟩,⟨Z1129,Z4883,Z1129,Z1129⟩,⟨(R u71 Z2013 71),Z5502,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2884,(R (R Z6844 u28 28) u44 44),Z2884,Z2884⟩⟩,⟨⟨(R Z488 u78 78),(R Z4098 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1376,(R Z5010 u78 78),Z1376,Z1376⟩,⟨Z2189,Z5826,Z2189,Z2189⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7044,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z654,Z4334,Z654,Z654⟩,⟨(R u96 Z1651 96),Z5219,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2406,Z6098,Z2406,Z2406⟩,⟨Z3415,(R (R Z7254 u28 28) u111 111),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R (R Z7627 u44 44) u111 111),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R Z4749 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,Z5389,Z1871,Z1871⟩,⟨(R Z2664 u116 116),(R (R Z6562 u28 28) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3884,(R Z7787 u44 44),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R Z4900 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2061 100),Z5737,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z2939 57),Z6895,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z532,Z4189,Z532,Z532⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5026 u78 78),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R Z2237 u111 111),Z5850,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7111,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4535,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z5275,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6178,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3458,(R (R Z7287 u44 44) u111 111),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3763,Z7672,(R Z162 u20 20)⟩,⟨(R (R u84 Z1017 84) u88 88),Z4793,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5405,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z6650,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4013,(R (R Z7830 u111 111) u116 116),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z4936 u78 78),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u57 Z2091 57),Z5780,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2963 121),(R Z6957 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4269,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u93 Z1487 93),(R Z5042 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2281,(R Z5869 u117 117),Z2281,Z2281⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7158,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z780,Z4598,Z780,Z780⟩,⟨(R u100 Z1739 100),Z5300,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2509 57),Z6298,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z7427,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,Z7546,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z4674,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1788 u36 36),Z5325,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2605,Z6422,Z2605,Z2605⟩⟩,⟨⟨Z292,Z3818,(R Z7735 u28 28),Z292⟩,⟨Z1088,Z4868,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5478,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2858,Z6757,Z2858,Z2858⟩⟩,⟨⟨Z459,(R Z4078 u78 78),Z459,Z459⟩,⟨Z1355,(R (R Z4962 u78 78) u117 117),Z1355,Z1355⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5812 u117 117),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u121 Z3048 121),Z7017,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z596,Z4301,Z596,Z596⟩,⟨(R u96 Z1585 96),Z5201,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2346 u125 125),Z6030,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3373,(R Z7223 u44 44),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,(R (R Z7593 u28 28) u44 44),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),Z4730,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1851 100),Z5377,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2635,(R Z6510 u88 88),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z322 71),Z3860,(R (R Z7759 u28 28) u44 44),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z4888,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z5506,Z2030,Z2030⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z6879 u44 44) u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4105 u78 78) u117 117),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1384,(R Z5014 u78 78),Z1384,Z1384⟩,⟨Z2207,(R Z5833 u117 117),Z2207,Z2207⟩,⟨(R Z3121 u116 116),(R Z7064 u44 44),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u30 Z660 30),Z4350,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),Z5259,(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨Z2411,Z6118,Z2411,Z2411⟩,⟨Z3428,Z7272,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R Z7632 u116 116),(R u65 Z70 65)⟩,⟨Z943,Z4774,Z943,Z943⟩,⟨Z1902,(R Z5393 u117 117),Z1902,Z1902⟩,⟨Z2671,(R Z6586 u44 44),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z342 7),Z3955,(R Z7804 u44 44),(R u7 Z342 7)⟩,⟨(R Z1206 u32 32),(R Z4921 u78 78),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u100 Z2069 100),(R Z5743 u117 117),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z2946 57),(R Z6899 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z541,Z4210,Z541,Z541⟩,⟨(R u84 Z1429 84),(R Z5030 u78 78),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2241 u111 111),Z5855,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3259 u125 125),(R (R Z7124 u44 44) u88 88),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z733 71),Z4551,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R Z5281 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2495,(R Z6194 u28 28),Z2495,Z2495⟩,⟨Z3489,(R Z7292 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3778,(R (R Z7683 u44 44) u116 116),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z4797,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z1951,Z5409,Z1951,Z1951⟩,⟨(R u126 Z2818 126),(R Z6674 u44 44),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4029,(R Z7835 u116 116),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z4943 u78 78),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2099 57),Z5786,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6969 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z577,Z4275,Z577,Z577⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5046 u78 78),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u100 Z2285 100),Z5954,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3321,(R Z7165 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u96 Z794 96),Z4614,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1744,Z5304,Z1744,Z1744⟩,⟨(R u57 Z2521 57),Z6322,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3551,Z7468,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R Z7557 u44 44),(R u65 Z19 65)⟩,⟨Z873,Z4683,Z873,Z873⟩,⟨(R u100 Z1793 100),Z5365,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2611,(R Z6442 u116 116),Z2611,Z2611⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3828,(R Z7742 u28 28),(R (R Z297 u69 69) u78 78)⟩,⟨Z1108,(R Z4872 u117 117),Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z5491,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2869,(R Z6783 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z469,(R Z4086 u78 78),Z469,Z469⟩,⟨(R Z1364 u28 28),(R Z5002 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2175,Z5816,Z2175,Z2175⟩,⟨(R u121 Z3058 121),(R Z7024 u111 111),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z620 u29 29),Z4306,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1590 93),Z5205,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 Z2382 126),Z6054,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3380,(R Z7234 u44 44),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3692,Z7612,(R u1 Z40 1)⟩,⟨(R u84 Z906 84),(R Z4741 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1859 100),Z5381,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2656,(R (R Z6526 u88 88) u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z330 71),Z3864,(R (R (R Z7764 u28 28) u44 44) u116 116),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z4892,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2045,Z5715,Z2045,Z2045⟩,⟨Z2907,Z6887,Z2907,Z2907⟩⟩,⟨⟨Z503,(R Z4110 u78 78),Z503,Z503⟩,⟨Z1389,(R Z5018 u78 78),Z1389,Z1389⟩,⟨Z2217,Z5838,Z2217,Z2217⟩,⟨(R u126 Z3202 126),Z7077,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z674 u46 46),Z4359,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u1 Z1666 1),(R Z5264 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2418,Z6138,Z2418,Z2418⟩,⟨Z3439,(R Z7276 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3754,(R Z7645 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),(R Z4780 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1921 u69 69) u117 117),Z5397,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2735,(R Z6614 u44 44),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z362 71),(R Z3975 u78 78),(R Z7820 u111 111),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R Z4928 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2073 100),(R Z5757 u117 117),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2951 121),(R Z6913 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z546,Z4223,Z546,Z546⟩,⟨(R u84 Z1434 84),(R Z5034 u78 78),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2272,(R Z5859 u117 117),Z2272,Z2272⟩,⟨(R u126 Z3292 126),(R (R Z7134 u28 28) u111 111),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4570,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1720,Z5289,Z1720,Z1720⟩,⟨Z2500,(R Z6218 u44 44),Z2500,Z2500⟩,⟨Z3503,(R (R Z7359 u28 28) u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3787,(R (R (R Z7694 u28 28) u88 88) u111 111),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,Z4853,Z1046,Z1046⟩,⟨Z1957,(R Z5413 u117 117),Z1957,Z1957⟩,⟨Z2827,(R (R Z6694 u44 44) u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z427 65),Z4038,(R Z7839 u44 44),(R u65 Z427 65)⟩,⟨(R u30 Z1305 30),(R Z4947 u78 78),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u121 Z2117 121),(R Z5792 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),(R (R Z6988 u44 44) u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z581,Z4283,Z581,Z581⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5050 u78 78),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2295,Z5974,Z2295,Z2295⟩,⟨Z3328,(R Z7169 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R Z806 u78 78),Z4630,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u100 Z1751 100),(R Z5308 u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2541 121),Z6354,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,(R Z7479 u44 44),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,Z7571,(R u65 Z25 65)⟩,⟨(R Z887 u20 20),Z4699,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1799 100),(R Z5369 u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2619,Z6466,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z306 7),Z3835,(R Z7748 u28 28),(R u7 Z306 7)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4879 u117 117),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u7 Z1996 7),Z5497,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2875 u117 117),(R Z6808 u28 28),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨Z481,(R Z4093 u78 78),Z481,Z481⟩,⟨Z1370,(R Z5006 u78 78),Z1370,Z1370⟩,⟨Z2185,Z5822,Z2185,Z2185⟩,⟨Z3071,(R Z7033 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u93 Z641 93),Z4311,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1595 93),Z5213,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2396 u78 78),Z6074,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3386,(R Z7250 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,Z7618,(R u1 Z45 1)⟩,⟨Z915,(R Z4745 u78 78),Z915,Z915⟩,⟨(R (R u100 Z1867 100) u116 116),Z5385,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R Z2660 u116 116),(R Z6546 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z334,Z3880,(R (R Z7768 u28 28) u116 116),Z334⟩,⟨(R u71 Z1169 71),Z4896,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u36 36),Z5723,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2927 u88 88) u116 116),(R Z6891 u28 28),(R (R Z2927 u88 88) u116 116),(R (R Z2927 u88 88) u116 116)⟩⟩,⟨⟨Z519,(R Z4115 u78 78),Z519,Z519⟩,⟨Z1393,(R Z5022 u78 78),Z1393,Z1393⟩,⟨Z2225,Z5842,Z2225,Z2225⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7097 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4515,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z5271,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,(R Z6158 u111 111),Z2454,Z2454⟩,⟨Z3446,(R Z7280 u111 111),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3759,(R Z7663 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),Z4788,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1925,Z5401,Z1925,Z1925⟩,⟨(R (R Z2743 u54 54) u61 61),Z6634,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),Z4005,(R Z7824 u111 111),(R u71 Z369 71)⟩,⟨(R u121 Z1265 121),(R Z4932 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2080,Z5776,Z2080,Z2080⟩,⟨(R u121 Z2956 121),Z6931,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z557,Z4243,Z557,Z557⟩,⟨(R u96 Z1439 96),(R (R Z5038 u78 78) u117 117),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u100 Z2277 100),(R Z5864 u117 117),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u126 Z3302 126),Z7147,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z771,Z4586,Z771,Z771⟩,⟨Z1732,Z5295,Z1732,Z1732⟩,⟨(R Z2504 u111 111),(R Z6278 u44 44),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3521,Z7382,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z247,Z3799,(R Z7717 u88 88),Z247⟩,⟨Z1076,Z4857,Z1076,Z1076⟩,⟨Z1966,Z5417,Z1966,Z1966⟩,⟨Z2833,(R Z6710 u116 116),Z2833,Z2833⟩⟩,⟨⟨Z436,(R Z4053 u78 78),(R (R Z7852 u111 111) u116 116),Z436⟩,⟨Z1328,(R Z4951 u78 78),Z1328,Z1328⟩,⟨(R u121 Z2125 121),Z5799,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3030 57),(R Z6995 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z586,Z4289,Z586,Z586⟩,⟨Z1572,(R Z5054 u78 78),Z1572,Z1572⟩,⟨(R (R Z2319 u46 46) u61 61),Z5994,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3341,(R Z7198 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z823 1),Z4646,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,Z5312,Z1755,Z1755⟩,⟨(R Z2556 u117 117),Z6374,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3579,Z7505,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37476 ok37476)
