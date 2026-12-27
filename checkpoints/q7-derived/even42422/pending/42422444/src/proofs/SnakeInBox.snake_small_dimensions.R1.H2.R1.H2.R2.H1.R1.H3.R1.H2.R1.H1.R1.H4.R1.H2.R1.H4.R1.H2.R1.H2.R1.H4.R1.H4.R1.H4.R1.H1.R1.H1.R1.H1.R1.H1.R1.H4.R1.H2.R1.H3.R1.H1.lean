import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s42798 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 57349) (lf 57349)) (node (lf 10478164982626875818004) (lf 85770363666460) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14161633475) (lf 8412634131997808754742) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780423) (lf 828750301493461000) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 106507) (lf 85770967089180) (lf 106507) (lf 106507)) (node (lf 55528894275619) (lf 1026932871938015272) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829040083011) (lf 8486529196882861523002) (lf 58829040083011) (lf 58829040083011)) (node (lf 16040911023) (lf 972854491231895564) (lf 16040911023) (lf 16040911023))) (node (node (lf 7674638256168252833928) (lf 6862891440528599253016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96768634421388) (lf 94566456229932) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027448521) (lf 13422755912) (lf 14027448521) (lf 14027448521)) (node (lf 3260675) (lf 7305631313796454940698) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768341) (lf 774704905868115996) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841239) (lf 126450682822708) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357961290) (lf 128657491050586) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3457325) (lf 972874282441244714) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (node (lf 2080595991) (lf 112155286732840) (lf 2080595991) (lf 2080595991)) (node (lf 15369609349) (lf 12214796342) (lf 15369609349) (lf 15369609349)) (node (lf 6913040457) (lf 828759097586614280) (lf 6913040457) (lf 6913040457))) (node (node (lf 95118293049477) (lf 900814492534374444) (lf 95118293049477) (lf 95118293049477)) (node (lf 56628540153895) (lf 8456421416) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053962173263995074) (lf 1026932871938015296) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 811091) (lf 7305604288900155785236) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 1035911484024455192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 918828890439909420) (lf 16040452263) (lf 16040452263)) (node (lf 981901281160872082) (lf 112158642454604) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3260685) (lf 891813892027105312) (lf 3260685) (lf 3260685))) (node (node (lf 119307817394327) (lf 7527091322972686172188) (lf 119307817394327) (lf 119307817394327)) (node (lf 1531963) (lf 1053954470104891444) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 1032312) (lf 6241869853) (lf 6241869853)) (node (lf 3424567) (lf 909831590682116158) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122437) (lf 3359091) (lf 1122437) (lf 1122437)) (node (lf 8191210140627843104918) (lf 100063611633704) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127007083520195) (lf 7822320309438543102010) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076604459) (lf 8191291192222633558024) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 109960223064128) (lf 1187975) (lf 1187975)) (node (lf 22542605918217) (lf 128651317035048) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027432077) (lf 15704342592) (lf 14027432077) (lf 14027432077)) (node (lf 8523817079) (lf 1071957876316946452) (lf 8523817079) (lf 8523817079))) (node (node (lf 86321931657349) (lf 8043681219631762702360) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466419) (lf 125355869110316) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1035944469373567060) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293463) (lf 891813892295540772) (lf 3293463) (lf 3293463))) (node (node (lf 7969822190145161576596) (lf 85770363207708) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35738356211743) (lf 15301640244) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610177917086) (lf 101166210834470) (lf 122610177917086) (lf 122610177917086)) (node (lf 3547567) (lf 7969903271426765963326) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852209157) (lf 3416479) (lf 40133852209157) (lf 40133852209157)) (node (lf 1335331) (lf 119852807749672) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 116560715481146) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315497005) (lf 8191020978444014092300) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731785) (lf 1106006) (lf 2214731785) (lf 2214731785)) (node (lf 90068884532267569981440010) (lf 819749695953223724) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 116561655005256) (lf 16040730831) (lf 16040730831)) (node (lf 1007707) (lf 828753600967917590) (lf 1007707) (lf 1007707))) (node (node (lf 47832446984211) (lf 83571340410904) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387172460461588500) (lf 12214255668) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526426865689) (lf 116556689244244) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326241) (lf 7674638259462424887334) (lf 3326241) (lf 3326241))) (node (node (lf 120407194820755) (lf 1026906483659030556) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015575691422) (lf 8486340043499488362550) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504007331) (lf 7969660047360073564168) (lf 15504007331) (lf 15504007331)) (lf 3211601)))) (node (node (node (node (lf 548869) (lf 3490139) (lf 548869) (lf 548869)) (node (lf 86322065875085) (lf 900814488306286632) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369576643) (lf 8412670160794827784246) (lf 15369576643) (lf 15369576643)) (node (lf 127008828350631) (lf 6125057697579801018376) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155085) (lf 9060122664) (lf 1155085) (lf 1155085)) (node (lf 55528894341157) (lf 981901273039798312) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385788735498) (lf 1053944575440011322) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958065) (lf 972878683977744396) (lf 1958065) (lf 1958065))) (node (node (lf 3422724115) (lf 702645112806801432) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 8486403088396713525292) (lf 4228259887) (lf 4228259887)) (node (lf 14027399313) (lf 1035937873511891016) (lf 14027399313) (lf 14027399313)) (node (lf 3514795) (lf 828753601236353050) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233367) (lf 918820090991247388) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802505322647) (lf 918844280247222324) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825607806998102042) (lf 1053962167626055770) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244337) (lf 122058139484202) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 6375596055) (lf 126450682724392) (lf 6375596055) (lf 6375596055)) (node (lf 1026932878649868420) (lf 1026920779055136822) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 6912811049) (lf 8191147077034557440008) (lf 6912811049) (lf 6912811049))) (node (node (lf 774704907479523460) (lf 109960223064116) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 88859811120682653817520134) (lf 15301640232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921869) (lf 14227767360) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 7305631310497920057364) (lf 2023651) (lf 2023651))) (node (node (lf 46732801122323) (lf 819738699360550936) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416622125) (lf 8634031084182186917932) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632852) (lf 126457528238156) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3211535) (lf 7969849211738563002400) (lf 3211535) (lf 3211535))) (node (node (lf 88520954912905) (lf 8412535038512355262492) (lf 88520954912905) (lf 88520954912905)) (node (lf 11585104749883086422042) (lf 1035944469373550644) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826911) (lf 1053967665586847844) (lf 1826911) (lf 1826911)) (node (lf 3440955) (lf 1071961177267748926) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074183301) (lf 3539315) (lf 11074183301) (lf 11074183301)) (node (lf 35736342732817) (lf 918836583665713192) (lf 35736342732817) (lf 35736342732817)) (node (lf 8486430125394151096454) (lf 8412616119798322495546) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288167125515646877738) (lf 5682263784414951669772) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1302663) (lf 9060679744) (lf 1302663) (lf 1302663)) (node (lf 2751782921) (lf 94562295382060) (lf 2751782921) (lf 2751782921)) (node (lf 5436465223) (lf 1053967664244621376) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 8191291198819703324692) (lf 8523800679) (lf 8523800679))) (node (node (lf 702645114753925252) (lf 116558433779736) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3959873587) (lf 11543756844) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 119860995244116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244315) (lf 999900283352629284) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 112160655638556) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 1032244) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913040483) (lf 6124949611188743929864) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 8191327255104513048646) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79790579942186610048679940) (lf 3539325) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6644080675) (lf 128649974513704) (lf 6644080675) (lf 6644080675)) (node (lf 14564270279) (lf 954865384040333370) (lf 14564270279) (lf 14564270279)) (node (lf 69826438291535) (lf 7674539165976971395084) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436088337) (lf 15301640203) (lf 5436088337) (lf 5436088337)) (node (lf 59926672416811) (lf 819749698637578284) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966972615) (lf 954873080621727816) (lf 14966972615) (lf 14966972615)) (node (lf 1711434936395595868) (lf 828759098526138390) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 84023517546408279848181766) (lf 954848888546983964) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503578662) (lf 954865381221548084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564360392) (lf 119855223881814) (lf 14564360392) (lf 14564360392)) (node (lf 3227943) (lf 891813892429758502) (lf 3227943) (lf 3227943))) (node (node (lf 981871590655615122) (lf 125354795368476) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 175926223028256) (lf 12214337590) (lf 175926223028256) (lf 175926223028256)) (node (lf 7315693667) (lf 675614713715015688) (lf 7315693667) (lf 7315693667)) (lf 3342673)))) (node (node (node (node (lf 286739) (lf 3244383) (lf 286739) (lf 286739)) (node (lf 87971467575436) (lf 981879282806915112) (lf 87971467575436) (lf 87971467575436)) (node (lf 14295867593) (lf 12214517814) (lf 14295867593) (lf 14295867593)) (node (lf 135805189808295) (lf 747672307753074696) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 109960223064104) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 94569074278532) (lf 1053958868151468072) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410282221763) (lf 981894675969933376) (lf 120410282221763) (lf 120410282221763)) (node (lf 974965) (lf 8191246158425383026700) (lf 974965) (lf 974965))) (node (node (lf 10403094675) (lf 83568655400984) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 7822338316140471222316) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 116561923440716) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 7969849208440028119066) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 1026906483658752028) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925142) (lf 1026930672914726964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 128658162139236) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375413) (lf 936849889374634032) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3457387) (lf 872488965) (lf 872488965)) (node (lf 12819112095) (lf 837769590141796392) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 100064014827574) (lf 1630279) (lf 1630279)) (node (lf 8120770601) (lf 972878683709308936) (lf 8120770601) (lf 8120770601))) (node (node (lf 253969) (lf 900819985864507399) (lf 253969) (lf 253969)) (node (lf 127005875298467) (lf 1032232) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928820162573) (lf 704576) (lf 59928820162573) (lf 59928820162573)) (node (lf 1859763) (lf 6494001592850987663380) (lf 1859763) (lf 1859763))) (node (node (lf 29139004465157) (lf 819738703521300504) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737416605713) (lf 1053936877918928940) (lf 35737416605713) (lf 35737416605713)) (node (lf 14564368595) (lf 8634103159368411021388) (lf 14564368595) (lf 14564368595)) (node (lf 3326223) (lf 6494001601647080685604) (lf 3326223) (lf 3326223))) (node (node (lf 119307280490633) (lf 7379535384781250838556) (lf 119307280490633) (lf 119307280490633)) (node (lf 104466155454618) (lf 704564) (lf 104466155454618) (lf 104466155454618)) (node (lf 69825364451359) (lf 128651317149802) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244351) (lf 1071965575314260038) (lf 3244351) (lf 3244351)))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (node (lf 88521357631641) (lf 1026922976333217832) (lf 88521357631641) (lf 88521357631641)) (node (lf 1646665) (lf 900822188511789114) (lf 1646665) (lf 1646665)) (node (lf 15973834954) (lf 666609713483513868) (lf 15973834954) (lf 15973834954))) (node (node (lf 1695903) (lf 1053952273028038728) (lf 1695903) (lf 1695903)) (node (lf 3288670217) (lf 94563771777068) (lf 3288670217) (lf 3288670217)) (node (lf 6375989323) (lf 126452293746752) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 8191048005539336503318) (lf 7986798647) (lf 7986798647))) (node (node (lf 954848892909928580) (lf 1026904284635775000) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388627) (lf 1035922480349102124) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 126458065109076) (lf 48934106603593) (lf 48934106603593)) (node (lf 3375389) (lf 7969885242734605287460) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897410068490) (lf 918820094346887196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251527134608588390430) (lf 125352782102580) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7181459523) (lf 8190984947447971807240) (lf 7181459523) (lf 7181459523)) (node (lf 3195211) (lf 8191327260602071187536) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79791760605869320014209030) (lf 3441023) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11208532131) (lf 109956934729768) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125705) (lf 119859250413626) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503516619794991923246) (lf 7674566187574735667212) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11879456909) (lf 15704342539) (lf 11879456909) (lf 11879456909)) (node (lf 11068532859376786292772) (lf 102266124582956) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1712209) (lf 1053952271081717832) (lf 1712209) (lf 1712209)) (node (lf 14093884496544902529086) (lf 999900282413105174) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100615985504407) (lf 85770363011100) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957911) (lf 1035930175722176564) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311240331416) (lf 983126) (lf 119311240331416) (lf 119311240331416)) (node (lf 3162411) (lf 999900283486847014) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 10470015004) (lf 1286173) (lf 1286173)) (node (lf 6644359235) (lf 7822320307239519846454) (lf 6644359235) (lf 6644359235)) (node (lf 15369789605) (lf 7674521149379438624776) (lf 15369789605) (lf 15369789605)) (lf 3473749)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 2214846491) (lf 1053936877918584872) (lf 2214846491) (lf 2214846491)) (node (lf 14295834757) (lf 8412697182392592056374) (lf 14295834757) (lf 14295834757)) (node (lf 1108012517094375590) (lf 7453232278088559411208) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112709673787525) (lf 125351036780555) (lf 112709673787525) (lf 112709673787525)) (node (lf 1026915284114751620) (lf 704552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314768067) (lf 109959216431168) (lf 129207314768067) (lf 129207314768067)) (node (lf 974931) (lf 828744804740546580) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 774702706844860440) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 8412634126500250615852) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 954875279242330188) (lf 14295916739) (lf 14295916739)) (node (lf 3326217) (lf 828753601639006240) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462613) (lf 85770363109404) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416630936) (lf 112155958018100) (lf 12416630936) (lf 12416630936)) (node (lf 120410617757850) (lf 15436021862) (lf 120410617757850) (lf 120410617757850)) (node (lf 3506485) (lf 7969849220534656024624) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 14966579355) (lf 12214255656) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821732469624815622) (lf 1035930175722225722) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621361843262521384) (lf 7674737322161552801800) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 385055) (lf 100064618807350) (lf 385055) (lf 385055)) (node (lf 1035927981061849222) (lf 125352782102568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285802504204) (lf 1026940568519524416) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 958565) (lf 999880487445282836) (lf 958565) (lf 958565))) (node (node (lf 83418980732527781374738436) (lf 8486340027006813945880) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215908654132681310224) (lf 8486484153190006341676) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232775721031) (lf 1053954471044661324) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162391) (lf 972867685371428900) (lf 3162391) (lf 3162391))) (node (node (lf 119309428072601) (lf 837755301054070812) (lf 119309428072601) (lf 119309428072601)) (node (lf 1564735) (lf 14630469684) (lf 1564735) (lf 1564735)) (node (lf 12913288357382577569822) (lf 855760903269236748) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3375425) (lf 999917876880851032) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (node (lf 88521290514584) (lf 102263037575208) (lf 88521290514584) (lf 88521290514584)) (node (lf 5973286983) (lf 8633995063081749282874) (lf 5973286983) (lf 5973286983)) (node (lf 7315742797) (lf 7305577262904345001996) (lf 7315742797) (lf 7315742797))) (node (node (lf 1140957193) (lf 13690830859) (lf 1140957193) (lf 1140957193)) (node (lf 58827831877675) (lf 94566053478444) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 8412634141893413404744) (lf 7449862223) (lf 7449862223)) (node (lf 8121147481) (lf 7305631311597431685142) (lf 8121147481) (lf 8121147481))) (node (node (lf 30238650343447) (lf 125354526933016) (lf 30238650343447) (lf 30238650343447)) (node (lf 29140480991253) (lf 94566456688684) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106505241) (lf 8634103163766457532500) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178785) (lf 828759099599880230) (lf 3178785) (lf 3178785))) (node (node (lf 102814874558611) (lf 8634031075386093895708) (lf 102814874558611) (lf 102814874558611)) (node (lf 860289795624386718) (lf 128651317035060) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789635) (lf 6124985639985762959368) (lf 15369789635) (lf 15369789635)) (lf 3342667))) (node (node (node (lf 7379382255801213173892) (lf 83565568262155) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15235080355) (lf 109959216431144) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013001) (lf 126456320278586) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943847) (lf 6494001588452941152268) (lf 16040943847) (lf 16040943847))) (node (node (lf 14026940553) (lf 1032199) (lf 14026940553) (lf 14026940553)) (node (lf 11812577444) (lf 837764097147093036) (lf 11812577444) (lf 11812577444)) (node (lf 1513254010252492816) (lf 981894677983346760) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3187075) (lf 8191291199919214952470) (lf 3187075) (lf 3187075))) (node (node (lf 819738705199775878) (lf 774704903586414620) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107859607) (lf 116553870213172) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 128651317035094) (lf 51133398278219) (lf 51133398278219)) (node (lf 3309867) (lf 8191246172719034187814) (lf 3309867) (lf 3309867))) (node (node (lf 18143888187405) (lf 8634112140179386712092) (lf 18143888187405) (lf 18143888187405)) (node (lf 1859779) (lf 900819989085880374) (lf 1859779) (lf 1859779)) (node (lf 7449927751) (lf 8191047997842755108872) (lf 7449927751) (lf 7449927751)) (lf 3424599))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 10478164980977407000588) (lf 94561490010152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235375299) (lf 8633995060882726027318) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 7674566185375712411656) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 10470088732) (lf 221195) (lf 221195)) (node (lf 29140078370853) (lf 1053954470104891432) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979623499) (lf 1026922978078392378) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994831) (lf 7969786150348663422988) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1204243) (lf 8043483061248158040088) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 7527172396562072010796) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 13422805064) (lf 14027432137) (lf 14027432137)) (node (lf 3318163) (lf 7674566195271317061658) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 774704906270769180) (lf 13745439023113) (lf 13745439023113)) (node (lf 100617327796375) (lf 128649974513716) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 14630715482) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522861) (lf 104465953177642) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335431) (lf 3178857) (lf 1335431) (lf 1335431)) (node (lf 4228112411) (lf 116553870114856) (lf 4228112411) (lf 4228112411)) (node (lf 15369674885) (lf 12214845494) (lf 15369674885) (lf 15369674885)) (node (lf 6913040425) (lf 7010555456314998652936) (lf 6913040425) (lf 6913040425))) (node (node (lf 112710479093893) (lf 11543085063) (lf 112710479093893) (lf 112710479093893)) (node (lf 56628540203047) (lf 14630469672) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173398212802) (lf 1053954470104891456) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 811059) (lf 7674539170375017906196) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 83570937200664) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 116559775957036) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 119860458373196) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 972878685319921696) (lf 3293453) (lf 3293453))) (node (node (lf 101715094462601) (lf 7822239228152575868956) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576050203) (lf 112158239719476) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820749) (lf 1035953266674679908) (lf 6241820749) (lf 6241820749)) (node (lf 3522871) (lf 936853188446388286) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 10000375941) (lf 10000375941)) (node (lf 1318945) (lf 100064014286888) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 900822185827434554) (lf 127007486189767) (lf 127007486189767)) (node (lf 109412288176133265261609034) (lf 8191327221019652587528) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1302673) (lf 1105984) (lf 1302673) (lf 1302673)) (node (lf 2751782949) (lf 8456699944) (lf 2751782949) (lf 2751782949)) (node (lf 114362968260748) (lf 983104) (lf 114362968260748) (lf 114362968260748)) (node (lf 8121147495) (lf 7305766418486741418004) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525703317) (lf 109961363914776) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691421747) (lf 126455380754476) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 1053958868151484500) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326231) (lf 909828290805055524) (lf 3326231) (lf 3326231))) (node (node (lf 7969822186296669536392) (lf 109961632350236) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823350956087) (lf 15435874356) (lf 69823350956087) (lf 69823350956087)) (node (lf 14966964382) (lf 5460866824533992112136) (lf 14966964382) (lf 14966964382)) (node (lf 3162439) (lf 8191327250706466537534) (lf 3162439) (lf 3162439)))) (node (node (node (lf 22541666230281) (lf 3441021) (lf 22541666230281) (lf 22541666230281)) (node (lf 2617548835) (lf 524328) (lf 2617548835) (lf 2617548835)) (node (lf 5436416009) (lf 8412670162993851039802) (lf 5436416009) (lf 5436416009)) (node (lf 1957999) (lf 8781316788803793485836) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 14630838362) (lf 3288473609) (lf 3288473609)) (node (lf 1417261) (lf 100067101294636) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 8412670170690432434248) (lf 13893198023) (lf 13893198023)) (node (lf 1007675) (lf 7674593214670058078230) (lf 1007675) (lf 1007675))) (node (node (lf 47832447049751) (lf 774704900767809564) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 1026920777309929524) (lf 1499191) (lf 1499191)) (node (lf 66526426767385) (lf 14630469718) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309861) (lf 8191147093527231856678) (lf 3309861) (lf 3309861))) (node (node (lf 120409073901723) (lf 1053928081825906716) (lf 120409073901723) (lf 120409073901723)) (node (lf 860289795624386718) (lf 837769594302578742) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772442819) (lf 8191020976244990836744) (lf 15772442819) (lf 15772442819)) (lf 3244369)))) (node (node (node (node (lf 155659) (lf 3539291) (lf 155659) (lf 155659)) (node (lf 88521223348365) (lf 918828887084204072) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295867587) (lf 8634031089679745056822) (lf 14295867587) (lf 14295867587)) (node (lf 135805726941383) (lf 6493992579054663139336) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 42334217805837) (lf 100064618266664) (lf 42334217805837) (lf 42334217805837)) (node (lf 88255274378863047984037892) (lf 14227767336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113813212455107) (lf 1053944575842664506) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040730801) (lf 999900281742016524) (lf 16040730801) (lf 16040730801))) (node (node (lf 5570207763) (lf 702645113209454616) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 8633977040986658373676) (lf 7449485359) (lf 7449485359)) (node (lf 941365585509941392) (lf 1035937873914544200) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3547567) (lf 855785094605422618) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346057) (lf 954848888547082268) (lf 48929945346057) (lf 48929945346057)) (node (lf 135801968320663) (lf 954873077803057204) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066955) (lf 1053962168028708954) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260721) (lf 999917870841004074) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (node (lf 6375858207) (lf 128649974415400) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276696379524) (lf 1035927977907241014) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 8121000009) (lf 855785093397463048) (lf 8121000009) (lf 8121000009))) (node (node (lf 918820095555379332) (lf 1105972) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 88859811120685952419553286) (lf 15435874344) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 51132458688525) (lf 1026937269984591936) (lf 51132458688525) (lf 51132458688525)) (node (lf 2023635) (lf 7674566191972782178324) (lf 2023635) (lf 2023635))) (node (node (lf 29139004497941) (lf 7822239225953552613400) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622121) (lf 954857687056285740) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308436063486623764) (lf 128656551526476) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3244303) (lf 8191210140623480274976) (lf 3244303) (lf 3244303))) (node (node (lf 101715631349909) (lf 8633895967397272535068) (lf 101715631349909) (lf 101715631349909)) (node (lf 94905178124557991190806554) (lf 1053958868151468084) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909938767) (lf 125352782266468) (lf 52232909938767) (lf 52232909938767)) (node (lf 3473723) (lf 936857586492899398) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 87045020344130017658339344) (lf 954865381221548072) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035937878814244998) (lf 8486403096093294919738) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407411962059) (lf 5903624713299868942348) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433735) (lf 954873081225707592) (lf 1433735) (lf 1433735)) (node (lf 26940786647049) (lf 900814488306352172) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 125352379449408) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 8191327227616722354196) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822122132367603810436) (lf 8486457120597125791768) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691405347) (lf 8634103141776224976940) (lf 3691405347) (lf 3691405347)) (node (lf 103367511405016791359471638) (lf 8486484175180238897236) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277083) (lf 1071957877390688292) (lf 3277083) (lf 3277083))) (node (node (lf 50031738724379) (lf 8412634117704157593628) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705591) (lf 1035953265466703924) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181475939) (lf 6493884492663606050824) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 8781650087062056714310) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2886000675) (lf 8053588008) (lf 2886000675) (lf 2886000675)) (node (lf 13490512009) (lf 12482953274) (lf 13490512009) (lf 13490512009)) (node (lf 69826438291503) (lf 7969687071156861091852) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5436219409) (lf 15435874311) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 837764092986343468) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 981894675970048072) (lf 16040714439) (lf 16040714439)) (node (lf 69826975227999) (lf 855785094336987158) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 84023517546408279781031942) (lf 10469310492) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 102260353220660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564360344) (lf 15301640278) (lf 14564360344) (lf 14564360344)) (node (lf 3260711) (lf 909828290939273254) (lf 3260711) (lf 3260711))) (node (node (lf 981886983952629915) (lf 126454307012636) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 175926222913568) (lf 1035927976698970166) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806309) (lf 6493929528659879837704) (lf 6778806309) (lf 6778806309)) (lf 3375445)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (node (lf 86321998758028) (lf 11543085096) (lf 86321998758028) (lf 86321998758028)) (node (lf 15369609417) (lf 100063611895862) (lf 15369609417) (lf 15369609417)) (node (lf 1108016365720846534) (lf 6494001586253917896712) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000834017453136398098442) (lf 327687) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 125355869642914) (lf 116556286296104) (lf 125355869642914) (lf 125355869642914)) (node (lf 129206375243971) (lf 13422362688) (lf 129206375243971) (lf 129206375243971)) (node (lf 958515) (lf 8191264172823892541452) (lf 958515) (lf 958515))) (node (node (lf 12013707411) (lf 10200875032) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 918828887755554860) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 8412670172889455689804) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 8191210137324945391642) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233353) (lf 1035913683047710748) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076626847213796245654) (lf 109959216431156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489244874) (lf 15301804132) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391797) (lf 972878686393663536) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3506539) (lf 1409359877) (lf 1409359877)) (node (lf 14966595743) (lf 100059853537320) (lf 14966595743) (lf 14966595743)) (node (lf 56630687899719) (lf 900822184887844922) (lf 56630687899719) (lf 56630687899719)) (node (lf 1621361843396968520) (lf 999900281473581064) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 385041) (lf 900819990092513334) (lf 385041) (lf 385041)) (node (lf 127005875364007) (lf 1035953265466703912) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124504285802504266) (lf 125351037157440) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1728691) (lf 828753600833699860) (lf 1728691) (lf 1728691))) (node (node (lf 46731190509573) (lf 837753097870065688) (lf 46731190509573) (lf 46731190509573)) (node (lf 91880723694654925561987088) (lf 94566053756972) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916693) (lf 1026932873280389196) (lf 14295916693) (lf 14295916693)) (node (lf 3178773) (lf 828753601907441700) (lf 3178773) (lf 3178773))) (node (node (lf 119309428007061) (lf 7822257242551085383708) (lf 119309428007061) (lf 119309428007061)) (node (lf 12752216218) (lf 125351037157428) (lf 12752216218) (lf 12752216218)) (node (lf 69825364418639) (lf 666609718516678668) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277119) (lf 972888582535184458) (lf 3277119) (lf 3277119)))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 88521223381137) (lf 1035930175722176552) (lf 88521223381137) (lf 88521223381137)) (node (lf 48933703852103) (lf 7822338323837052616762) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772434634) (lf 6493920523659648335884) (lf 15772434634) (lf 15772434634))) (node (node (lf 1695919) (lf 109960223457352) (lf 1695919) (lf 1695919)) (node (lf 25841543503907) (lf 11543150636) (lf 25841543503907) (lf 25841543503907)) (node (lf 7449731147) (lf 128650914381888) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 6125039690877872898070) (lf 7986667575) (lf 7986667575))) (node (node (lf 954848893111279748) (lf 1035911484024733720) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12550824099) (lf 1035922480751755308) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 128657088397396) (lf 66526426882133) (lf 66526426882133)) (node (lf 3440925) (lf 8191327236412815376420) (lf 3440925) (lf 3440925))) (node (node (lf 87421711769747) (lf 116558702215196) (lf 87421711769747) (lf 87421711769747)) (node (lf 96114251522628260181950494) (lf 126451891093556) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181459491) (lf 5534689829625983565832) (lf 7181459491) (lf 7181459491)) (lf 3244363))) (node (node (node (lf 110511187370117) (lf 3506559) (lf 110511187370117) (lf 110511187370117)) (node (lf 12013838499) (lf 13422362664) (lf 12013838499) (lf 12013838499)) (node (lf 14564335817) (lf 981886981401952314) (lf 14564335817) (lf 14564335817)) (node (lf 13503584176538449985582) (lf 7969714092754625363980) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14026940557) (lf 983047) (lf 14026940557) (lf 14026940557)) (node (lf 11068532857727317475340) (lf 8412553061706957799468) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396576851988690042896) (lf 119860189937736) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14093884496544902398014) (lf 7969849206241004863510) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100615985488019) (lf 774704901304713244) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 102262634922036) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 1032278) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 1071957877524906022) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236565) (lf 8634103132980131954716) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630403) (lf 109963377180726) (lf 1630403) (lf 1630403)) (node (lf 15369781412) (lf 7969669054559328321544) (lf 15369781412) (lf 15369781412)) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (node (lf 2214846487) (lf 94566053412904) (lf 2214846487) (lf 2214846487)) (node (lf 15369576581) (lf 981884782378696758) (lf 15369576581) (lf 15369576581)) (node (lf 1108016365720617126) (lf 7674593206973476683784) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95118293082253) (lf 126452897726504) (lf 95118293082253) (lf 95118293082253)) (node (lf 125355869642884) (lf 125351037157416) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982156300482) (lf 109959619084352) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974899) (lf 7969669061156398088212) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 837753097467363352) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 8486421102795223040044) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 13690912844) (lf 14295916691) (lf 14295916691)) (node (lf 3178765) (lf 101165807517728) (lf 3178765) (lf 3178765))) (node (node (lf 119307280507029) (lf 6863008536317934354460) (lf 119307280507029) (lf 119307280507029)) (node (lf 1515702) (lf 981896874993221684) (lf 1515702) (lf 1515702)) (node (lf 999919527894007962) (lf 15436071014) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522869) (lf 8191327243009885143088) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 12819095703) (lf 1026920777309929512) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 102262634971194) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1925227) (lf 7969885227341442498568) (lf 1925227) (lf 1925227))) (node (node (lf 647199) (lf 900822189115768890) (lf 647199) (lf 647199)) (node (lf 1035927981531652230) (lf 126451891093544) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027432139) (lf 119854821228608) (lf 14027432139) (lf 14027432139)) (node (lf 958549) (lf 855785094202769428) (lf 958549) (lf 958549))) (node (node (lf 86321931657363) (lf 837753102030815256) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702701) (lf 8634058105779951190060) (lf 11879702701) (lf 11879702701)) (node (lf 52232775720983) (lf 1053954471447314508) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211543) (lf 828759099465662500) (lf 3211543) (lf 3211543))) (node (node (lf 119309428007049) (lf 10469507100) (lf 119309428007049) (lf 119309428007049)) (node (lf 35738356244535) (lf 1026940568519524404) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967062734) (lf 855768599447978010) (lf 14967062734) (lf 14967062734)) (node (lf 3408193) (lf 1071975470918910040) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 88521290514576) (lf 109955995140136) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933166964745) (lf 918836586618650682) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742765) (lf 7453151215494289850380) (lf 7315742765) (lf 7315742765))) (node (node (lf 2214731789) (lf 14227767303) (lf 2214731789) (lf 2214731789)) (node (lf 90067113590792198824411146) (lf 94566456131628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 8633995070778330677320) (lf 14027448523) (lf 14027448523)) (node (lf 1693419988264583256) (lf 7969714098252183502870) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 47830836387863) (lf 126454038577176) (lf 47830836387863) (lf 47830836387863)) (node (lf 1387172460461703204) (lf 900819985864507444) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526426882073) (lf 1026937271326900308) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211553) (lf 7010555472807673069606) (lf 3211553) (lf 3211553))) (node (node (lf 120407060603027) (lf 954848890963263516) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015844192430) (lf 8456699956) (lf 105015844192430) (lf 105015844192430)) (node (lf 15369789603) (lf 6493920521460625080328) (lf 15369789603) (lf 15369789603)) (lf 3457357))) (node (node (node (lf 900799099506311300) (lf 900803497418096664) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1017911383462019235) (lf 109959619084328) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 972891882211819656) (lf 128655343566906) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040943823) (lf 828753600296828940) (lf 16040943823) (lf 16040943823))) (node (node (lf 11879587985) (lf 1106046) (lf 11879587985) (lf 11879587985)) (node (lf 96768634421388) (lf 94563771875372) (lf 96768634421388) (lf 96768634421388)) (node (lf 1513254010118275088) (lf 125357748158536) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 3195139) (lf 8191327228716233981974) (lf 3195139) (lf 3195139))) (node (node (lf 819742003801809030) (lf 94568469331996) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 135802102669479) (lf 5771886644) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398212635) (lf 8456699990) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326251) (lf 8191327237512327004198) (lf 3326251) (lf 3326251))) (node (node (lf 51129505521685) (lf 1035913684658733084) (lf 51129505521685) (lf 51129505521685)) (node (lf 13624729795) (lf 900819989488533558) (lf 13624729795) (lf 13624729795)) (node (lf 7449927719) (lf 6051252706886319079432) (lf 7449927719) (lf 7449927719)) (lf 3490135))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (node (lf 88521223397525) (lf 819749693805658152) (lf 88521223397525) (lf 88521223397525)) (node (lf 13758963907) (lf 954863182332723254) (lf 13758963907) (lf 13758963907)) (node (lf 131407143526599) (lf 7969714090555602108424) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 352267) (lf 1026906483658555403) (lf 352267) (lf 352267)) (node (lf 55528357437477) (lf 112158239719464) (lf 55528357437477) (lf 55528357437477)) (node (lf 99739700883462732043010058) (lf 1035930176930496570) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1076488969238724782) (lf 855785093665898508) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1543675923) (lf 85772107743256) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 8043681230626878980140) (lf 3288719403) (lf 3288719403)) (node (lf 114912724066449) (lf 8634103157169387765832) (lf 114912724066449) (lf 114912724066449)) (node (lf 3350935) (lf 7969714100451206758426) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 819740897712701468) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642742935) (lf 8053588020) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357895706) (lf 14630764634) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178801) (lf 108863999754282) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (node (lf 6375596059) (lf 426024) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276964864194) (lf 8486529194683838267446) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 8121016393) (lf 7305703361494888349704) (lf 8121016393) (lf 8121016393))) (node (node (lf 112711552835717) (lf 11543830572) (lf 112711552835717) (lf 112711552835717)) (node (lf 88858040197222780681601030) (lf 119854821228584) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 112158239719488) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 7969687075554907602964) (lf 679987) (lf 679987))) (node (node (lf 29139004465171) (lf 83571339853848) (lf 29139004465171) (lf 29139004465171)) (node (lf 1071961176731410598) (lf 8412670155297269645356) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 51133264076821) (lf 8634058123372137234508) (lf 51133264076821) (lf 51133264076821)) (node (lf 3326221) (lf 999900283084193824) (lf 3326221) (lf 3326221))) (node (node (lf 119307280507017) (lf 819740899860201500) (lf 119307280507017) (lf 119307280507017)) (node (lf 11585104751532957909034) (lf 112158642372660) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820701) (lf 1035953267077333092) (lf 6241820701) (lf 6241820701)) (node (lf 3359035) (lf 972881985465417790) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (node (lf 35736342749213) (lf 102258876825640) (lf 35736342749213) (lf 35736342749213)) (node (lf 127007486173379) (lf 8043681238323460374586) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133265261609002) (lf 8781623031379431981064) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433745) (lf 125353386082368) (lf 1433745) (lf 1433745)) (node (lf 26940786663433) (lf 819749693805723692) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 1032256) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 8191246162823429537812) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108257235077) (lf 900803496411463704) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959857203) (lf 128654404042796) (lf 3959857203) (lf 3959857203)) (node (lf 65426780905495) (lf 116556286312532) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162395) (lf 936849888569327652) (lf 3162395) (lf 3162395))) (node (node (lf 7969822190145161576584) (lf 8633977032190565351452) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 69823350956079) (lf 15704342580) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610177917086) (lf 5682227753418909384712) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211591) (lf 8781623061066245931070) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40133852274697) (lf 3473789) (lf 40133852274697) (lf 40133852274697)) (node (lf 2885984291) (lf 125351036977192) (lf 2885984291) (lf 2885984291)) (node (lf 5973286921) (lf 8634031091878768312378) (lf 5973286921) (lf 5973286921)) (node (lf 69826438324327) (lf 828747003226963980) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5435957257) (lf 14630469643) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131685) (lf 8412535047308448284716) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 8486457146985404858440) (lf 14966972619) (lf 14966972619)) (node (lf 1007725) (lf 936831191234199574) (lf 1007725) (lf 1007725))) (node (node (lf 84022336846697872777953286) (lf 85765396955164) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307680279) (lf 100063611633716) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691760790363645214744) (lf 1026940568519524438) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162407) (lf 8781442903887011250214) (lf 3162407) (lf 3162407))) (node (node (lf 120409073868947) (lf 85769960734748) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356162593) (lf 900819985864589366) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442787) (lf 5903633718300100444168) (lf 15772442787) (lf 15772442787)) (lf 3260753)))) (node (node (node (node (lf 286731) (lf 3162463) (lf 286731) (lf 286731)) (node (lf 720662262378037388) (lf 954857684640038952) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369609411) (lf 954863184614424630) (lf 15369609411) (lf 15369609411)) (node (lf 135805726941351) (lf 828752500516749320) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 80999653353768227677749252) (lf 102263641554984) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125905692565667) (lf 1026937269984591912) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 102263038083130) (lf 120410416455883) (lf 120410416455883)) (node (lf 1712305) (lf 7305766414088694906892) (lf 1712305) (lf 1712305))) (node (node (lf 1812127763) (lf 837753097467265048) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 900814491527741484) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1053952272021405768) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 972878684917268506) (lf 3383707) (lf 3383707))) (node (node (lf 18143619751945) (lf 85767678754844) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010591510958326464662) (lf 981894675969933364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 119855224127578) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309873) (lf 855785096081817648) (lf 3309873) (lf 3309873)))) (node (node (node (lf 873787397950718084) (lf 3391851) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10805829787) (lf 8053489704) (lf 10805829787) (lf 10805829787)) (node (lf 1026937276964814980) (lf 1035927978309894198) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 8120999977) (lf 891813890416492552) (lf 8120999977) (lf 8120999977))) (node (node (lf 918828891648401540) (lf 126452897726516) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 88859811120685952352403462) (lf 15704342568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551710733) (lf 116556286296128) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023603) (lf 7969714097152671875092) (lf 2023603) (lf 2023603))) (node (node (lf 46731190542357) (lf 819738700836945944) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416605737) (lf 981879282807259180) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262509879316) (lf 13691191372) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3260687) (lf 8191291205416773091360) (lf 3260687) (lf 3260687))) (node (node (lf 119307817394325) (lf 819740902544556060) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911276699) (lf 116556286296116) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451415) (lf 1053968764695822438) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522875) (lf 972886383511928902) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1351813) (lf 3375481) (lf 1351813) (lf 1351813)) (node (lf 10625473221738958618640) (lf 102260353220648) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1035941177416278150) (lf 8633977048683239768122) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 130857656139978) (lf 6051198665889813790732) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695879) (lf 13422878792) (lf 1695879) (lf 1695879)) (node (lf 3288670245) (lf 918828887084269612) (lf 3288670245) (lf 3288670245)) (node (lf 7449747535) (lf 125352782102592) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 8781650059574266019860) (lf 8523800631) (lf 8523800631))) (node (node (lf 954848893111279762) (lf 954846691940007960) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12550856883) (lf 1026915281094344748) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038389123694614) (lf 981901275455766612) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293467) (lf 7969849213937586257956) (lf 3293467) (lf 3293467))) (node (node (lf 85231410240267290920763402) (lf 8633995046589074866204) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705567) (lf 1053967664244621364) (lf 69823216705567) (lf 69823216705567)) (node (lf 6778806307) (lf 828739306377019400) (lf 6778806307) (lf 6778806307)) (node (lf 3342663) (lf 8191291228506517274698) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3422871587) (lf 8456241192) (lf 3422871587) (lf 3422871587)) (node (lf 119311039013063) (lf 1026922976333447226) (lf 119311039013063) (lf 119311039013063)) (node (lf 13503584176538450182222) (lf 828750301761896460) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9731940489) (lf 15435874315) (lf 9731940489) (lf 9731940489)) (node (lf 26941055082509) (lf 7379535393577343860780) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 13422477384) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 909828289865531414) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87421443301523) (lf 1026906483658653724) (lf 87421443301523) (lf 87421443301523)) (node (lf 11437512780695877238806) (lf 12482723892) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311240331416) (lf 15435874390) (lf 119311240331416) (lf 119311240331416)) (node (lf 3309863) (lf 936849888703545382) (lf 3309863) (lf 3309863))) (node (node (lf 981886983818403986) (lf 128653330300956) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1597507) (lf 100063611715638) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 828744803935240200) (lf 7315693605) (lf 7315693605)) (lf 3391829)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 87971467526284) (lf 1026915279751708712) (lf 87971467526284) (lf 87971467526284)) (node (lf 13758963845) (lf 100064014549046) (lf 13758963845) (lf 13758963845)) (node (lf 1108016365720846502) (lf 828753600028393480) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017453136196747268) (lf 1105960) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1026915284114751620) (lf 116556688949288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314784459) (lf 1026930672914726976) (lf 129207314784459) (lf 129207314784459)) (node (lf 1007735) (lf 8191291194421656813580) (lf 1007735) (lf 1007735))) (node (node (lf 14161191059) (lf 8043555118842196099096) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 8043699245025388494892) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 8486457149184428113996) (lf 5839151123) (lf 5839151123)) (node (lf 3260681) (lf 8191327230915257237530) (lf 3260681) (lf 3260681))) (node (node (lf 88520954929301) (lf 1053928081825628188) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651826838) (lf 109959619084340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489244826) (lf 15301853284) (lf 122060489244826) (lf 122060489244826)) (node (lf 3424565) (lf 999900284157935664) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (node (lf 10671579287) (lf 918834384642424872) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 102260353269818) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621351947657871400) (lf 1071957875511640072) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 647185) (lf 900819985864507403) (lf 647185) (lf 647185)) (node (lf 819750800901554310) (lf 1053967664244621352) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114947084) (lf 128649974693952) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 135255098540210) (lf 7305658332095684329492) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 46732801187861) (lf 7822257240352062128152) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 119858310889516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564368533) (lf 1026932873683042380) (lf 14564368533) (lf 14564368533)) (node (lf 3195157) (lf 8781397866791225835556) (lf 3195157) (lf 3195157))) (node (node (lf 101715631349897) (lf 102265050841116) (lf 101715631349897) (lf 101715631349897)) (node (lf 12550815898) (lf 128649974693940) (lf 12550815898) (lf 12550815898)) (node (lf 69825364418591) (lf 666609718919331852) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309887) (lf 999910180299456586) (lf 3309887) (lf 3309887)))) (node (node (node (lf 581639) (lf 3506553) (lf 581639) (lf 581639)) (node (lf 725166411895472272) (lf 1053944574500093992) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5436416071) (lf 112162668904506) (lf 5436416071) (lf 5436416071)) (node (lf 130857656139978) (lf 828743704692031500) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 927837191354318982) (lf 109960223506504) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 32438747504683) (lf 1026915279751774252) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 8456699968) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 720658406570197014) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 83570937479192) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 1053936878858616876) (lf 12550824083) (lf 12550824083)) (node (lf 48934106603545) (lf 14228062292) (lf 48934106603545) (lf 48934106603545)) (node (lf 3490077) (lf 8781623046772594769956) (lf 3490077) (lf 3490077))) (node (node (lf 102815008792731) (lf 8412670146501176623132) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309487) (lf 126452293746740) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504023779) (lf 5682263782215928414216) (lf 15504023779) (lf 15504023779)) (lf 3260747))) (node (node (node (lf 110511187435657) (lf 3539327) (lf 110511187435657) (lf 110511187435657)) (node (lf 15235063971) (lf 1035937872303685672) (lf 15235063971) (lf 15235063971)) (node (lf 14027399305) (lf 981886981804605498) (lf 14027399305) (lf 14027399305)) (node (lf 13503584176538181550126) (lf 828752500785184780) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10805715081) (lf 1106040) (lf 10805715081) (lf 10805715081)) (node (lf 11068532859376786243596) (lf 8486340038001930223660) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396576851988690042896) (lf 8412697192288196706376) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14093884496544365527102) (lf 8191210135125922136086) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6715326495144419672198) (lf 7527046286976412385308) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091735) (lf 102263037575220) (lf 105015777091735) (lf 105015777091735)) (node (lf 52233044189267) (lf 125352782102614) (lf 52233044189267) (lf 52233044189267)) (node (lf 3244331) (lf 7969849215037097885734) (lf 3244331) (lf 3244331))) (node (node (lf 18143888236557) (lf 1026906485001322524) (lf 18143888236557) (lf 18143888236557)) (node (lf 1663171) (lf 8412616117599299239990) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 8191029983444245594120) (lf 1892455) (lf 1892455)) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (node (lf 4228128799) (lf 100059182432296) (lf 4228128799) (lf 4228128799)) (node (lf 15369674957) (lf 125356540198966) (lf 15369674957) (lf 15369674957)) (node (lf 9076870067985174806694) (lf 8191102041038283653128) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479126669) (lf 9060728872) (lf 112710479126669) (lf 112710479126669)) (node (lf 1368103) (lf 126450683002920) (lf 1368103) (lf 1368103)) (node (lf 1053955576194228418) (lf 954875276826345536) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1007699) (lf 8781325800401094754324) (lf 1007699) (lf 1007699))) (node (node (lf 12013756563) (lf 900803493190074392) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 8633995055385167888428) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 1053954470104973388) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 828759099197227040) (lf 3195149) (lf 3195149))) (node (node (lf 88520954929289) (lf 819740898383806492) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416630936) (lf 13690830900) (lf 12416630936) (lf 12416630936)) (node (lf 6241869909) (lf 15704457322) (lf 6241869909) (lf 6241869909)) (node (lf 3359031) (lf 8781623053369664536624) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 14966579351) (lf 1035927976698888232) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 102263037624378) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030211084363) (lf 8191246156226359771144) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 647215) (lf 1035930177937129530) (lf 647215) (lf 647215)) (node (lf 8486322024707295297670) (lf 126452293746728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 15301640256) (lf 114912724082829) (lf 114912724082829)) (node (lf 958517) (lf 972878684514615316) (lf 958517) (lf 958517))) (node (node (lf 117108257235091) (lf 10201071640) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686289) (lf 981879284820557868) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 112158642733132) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 7969786163542802956324) (lf 3227927) (lf 3227927))) (node (node (lf 6789122479188201341064) (lf 1026906483658850332) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823350956091) (lf 1053962166686400564) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610177917086) (lf 101166076616740) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440961) (lf 1071978769453793374) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1630343) (lf 3375485) (lf 1630343) (lf 1630343)) (node (lf 88521290481808) (lf 112155286831144) (lf 88521290481808) (lf 88521290481808)) (node (lf 4899528713) (lf 918836587021303866) (lf 4899528713) (lf 4899528713)) (node (lf 7315693645) (lf 7674512144379207122956) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 14228185172) (lf 3288473613) (lf 3288473613)) (node (lf 90068884478223274941366282) (lf 7379517379178834346028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448519) (lf 918844283200045128) (lf 14027448519) (lf 14027448519)) (node (lf 1040507) (lf 7674584207470803320854) (lf 1040507) (lf 1040507))) (node (node (lf 47832447000599) (lf 10201530392) (lf 47832447000599) (lf 47832447000599)) (node (lf 1387172460461703188) (lf 954863182198259764) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526426865737) (lf 1026937271729553492) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244321) (lf 7305703377987562766374) (lf 3244321) (lf 3244321))) (node (node (lf 120409073885339) (lf 954848891365916700) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015844192414) (lf 7379535399074901999670) (lf 105015844192414) (lf 105015844192414)) (node (lf 15772475619) (lf 828743704423596040) (lf 15772475619) (lf 15772475619)) (lf 3490125))) (node (node (node (lf 900803497552822404) (lf 10200743943) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1351717) (lf 954875276826345512) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 12483231802) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 7010510422517748121612) (lf 16040943791) (lf 16040943791))) (node (node (lf 14027071633) (lf 126452897923174) (lf 14027071633) (lf 14027071633)) (node (lf 11812577420) (lf 11543248940) (lf 11812577420) (lf 11812577420)) (node (lf 114912858317001) (lf 126457259802696) (lf 114912858317001) (lf 114912858317001)) (node (lf 3227907) (lf 8781623039076013375510) (lf 3227907) (lf 3227907))) (node (node (lf 819742003734659206) (lf 8412490002516081475612) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669463) (lf 524340) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 125358956118106) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375405) (lf 8781623047872106397734) (lf 3375405) (lf 3375405))) (node (node (lf 51129505521677) (lf 1053928082765594652) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161600707) (lf 7822338321638029361206) (lf 14161600707) (lf 14161600707)) (node (lf 6912794663) (lf 6125039683181291503624) (lf 6912794663) (lf 6912794663)) (lf 3178841))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 286725) (lf 286725)) (node (lf 88521223397517) (lf 837764092583575592) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295834819) (lf 116560447045686) (lf 14295834819) (lf 14295834819)) (node (lf 131407143526567) (lf 8191075019440519381000) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 614411) (lf 3489988615) (lf 614411) (lf 614411)) (node (lf 55528894308389) (lf 116554004594728) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291179273090748661770) (lf 1035930177333149754) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958097) (lf 891813890684928012) (lf 1958097) (lf 1958097))) (node (node (lf 1812111379) (lf 8486204919017992585240) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 109962706092076) (lf 3288719399) (lf 3288719399)) (node (lf 14027432081) (lf 1026930674257133640) (lf 14027432081) (lf 14027432081)) (node (lf 3449251) (lf 7969732114849716273178) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768329) (lf 900805692213329948) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322663) (lf 8456241204) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584816600607743361050) (lf 1035947769519194202) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211569) (lf 118759604551722) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3228009) (lf 1335443) (lf 1335443)) (node (lf 4228112407) (lf 125351036878888) (lf 4228112407) (lf 4228112407)) (node (lf 954875284611940484) (lf 8634103147273783115830) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 8121016361) (lf 7453277314084833198088) (lf 8121016361) (lf 8121016361))) (node (node (lf 112711552966797) (lf 11543085067) (lf 112711552966797) (lf 112711552966797)) (node (lf 88859811084653856798556166) (lf 119855223881768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162635) (lf 116554004594752) (lf 59928820162635) (lf 59928820162635)) (node (lf 111830139851395718072385586) (lf 828750302298767380) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46731190509587) (lf 6863008534118911098904) (lf 46731190509587) (lf 46731190509587)) (node (lf 1450033) (lf 8486457131592242069548) (lf 1450033) (lf 1450033)) (node (lf 12544308438262711230546) (lf 125358016593996) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 3162383) (lf 1071957877122252832) (lf 3162383) (lf 3162383))) (node (node (lf 119309428007063) (lf 100066027552796) (lf 119309428007063) (lf 119309428007063)) (node (lf 11585104751532957909018) (lf 14227767348) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241755165) (lf 1053967665184194660) (lf 6241755165) (lf 6241755165)) (node (lf 3391803) (lf 999903583229689918) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155205) (lf 3506547) (lf 1155205) (lf 1155205)) (node (lf 35736342732825) (lf 900822184887795752) (lf 35736342732825) (lf 35736342732825)) (node (lf 927851487757353094) (lf 109963645616186) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288176133265261412394) (lf 5534689831825006821388) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1695889) (lf 126452897726528) (lf 1695889) (lf 1695889)) (node (lf 3288670247) (lf 837764092583641132) (lf 3288670247) (lf 3288670247)) (node (lf 5436465227) (lf 1035953265466703936) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 8781541973183208931348) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670533) (lf 112160387203096) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187603) (lf 11543707692) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151174) (lf 116556688965716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195163) (lf 972878685588357156) (lf 3195163) (lf 3195163))) (node (node (lf 7969822190145161560200) (lf 900805695434719260) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 69823350956063) (lf 983092) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859683) (lf 5903588682303826657288) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 7969930297422576746566) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (node (lf 3422855203) (lf 126450682822696) (lf 3422855203) (lf 3422855203)) (node (lf 14027399367) (lf 954865383637680186) (lf 14027399367) (lf 14027399367)) (node (lf 69826438324303) (lf 7305604284502109274124) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288604689) (lf 15301927012) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131661) (lf 819749698234925100) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 954873080219074632) (lf 16040714443) (lf 16040714443)) (node (lf 893021) (lf 999881586956910614) (lf 893021) (lf 893021))) (node (node (lf 84023517438318590189256710) (lf 819740897712603164) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 900822184887795764) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307448473) (lf 1035947767908483158) (lf 119311307448473) (lf 119311307448473)) (node (lf 3211559) (lf 855785095410728998) (lf 3211559) (lf 3211559))) (node (node (lf 837756402579759250) (lf 119857237147676) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 175926223028272) (lf 954863182198341686) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 6124994647185017716744) (lf 1876069) (lf 1876069)) (lf 3293521)))) (node (node (node (node (lf 548875) (lf 3211615) (lf 548875) (lf 548875)) (node (lf 87971467575444) (lf 94563771711528) (lf 87971467575444) (lf 87971467575444)) (node (lf 15369674947) (lf 954863185017077814) (lf 15369674947) (lf 15369674947)) (node (lf 131407143297191) (lf 8781388844198808289288) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 9060220968) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125905692565637) (lf 1035944469373550632) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206509478091) (lf 954873077803057216) (lf 129206509478091) (lf 129206509478091)) (node (lf 15973613744) (lf 7674701295563557027852) (lf 15973613744) (lf 15973613744))) (node (node (lf 10134659219) (lf 900803493189976088) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 900814491930394668) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 109959619477576) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 999900282681540634) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233365) (lf 10469408796) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653869361651925158) (lf 13422362676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 126459138850916) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326257) (lf 891813893100847152) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1089541) (lf 3441003) (lf 1089541) (lf 1089541)) (node (lf 10805829783) (lf 8456142888) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276964864132) (lf 1053942376416755766) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 6778593321) (lf 936849886690279432) (lf 6778593321) (lf 6778593321))) (node (node (lf 918828892453707908) (lf 9060679732) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 127005338427555) (lf 983080) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132727140365) (lf 116556688949312) (lf 51132727140365) (lf 51132727140365)) (node (lf 1859795) (lf 7969732111551181389844) (lf 1859795) (lf 1859795))) (node (node (lf 46732801155093) (lf 819738703118647320) (lf 46732801155093) (lf 46732801155093)) (node (lf 26941055115281) (lf 11543429164) (lf 26941055115281) (lf 26941055115281)) (node (lf 12544308438262711230484) (lf 13691240524) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 3293455) (lf 8191327234213792120864) (lf 3293455) (lf 3293455))) (node (node (lf 101715094446217) (lf 837755296893321244) (lf 101715094446217) (lf 101715094446217)) (node (lf 12752216242) (lf 116556688949300) (lf 12752216242) (lf 12752216242)) (node (lf 69825364451407) (lf 126452293894246) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162431) (lf 999907981276201030) (lf 3162431) (lf 3162431)))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (node (lf 10625612834976808763408) (lf 12482723880) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1035941177349128326) (lf 900822188109135930) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15973834978) (lf 6124985642184786214924) (lf 15973834978) (lf 15973834978))) (node (node (lf 1433759) (lf 1035937874518523976) (lf 1433759) (lf 1433759)) (node (lf 2751766537) (lf 954857684640104492) (lf 2751766537) (lf 2751766537)) (node (lf 5302214727) (lf 126451891093568) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 7010456384819777716246) (lf 7986798679) (lf 7986798679))) (node (node (lf 954846693886673028) (lf 10201251864) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282388643) (lf 1026915281496997932) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 125358553464916) (lf 1777753) (lf 1777753)) (node (lf 3326235) (lf 7674737337554715590692) (lf 3326235) (lf 3326235))) (node (node (lf 85232590831888008332066826) (lf 918820093944234012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 125352379449396) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 7674476113383164837896) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 8191327257303536304202) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79791760605869319544422404) (lf 3408255) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6644097059) (lf 954873077803057192) (lf 6644097059) (lf 6644097059)) (node (lf 114912455614601) (lf 102263037804602) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503584176538450182190) (lf 7305631306099873546252) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10805715085) (lf 15704580202) (lf 10805715085) (lf 10805715085)) (node (lf 59926672416805) (lf 7527109346167288709164) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125297862) (lf 1026930672914841672) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 14093884496544902529118) (lf 972878684648833046) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 100615582834835) (lf 1053928081825529884) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957927) (lf 1026922976333217844) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564262040) (lf 15704342614) (lf 14564262040) (lf 14564262040)) (node (lf 3326247) (lf 972878685722574886) (lf 3326247) (lf 3326247))) (node (node (lf 981886983952621714) (lf 10469965852) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 5033746499) (lf 7527172402059630149686) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382426148) (lf 7305586267904576503816) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 1035922479140667432) (lf 1302559) (lf 1302559)) (node (lf 15369674953) (lf 119858981978166) (lf 15369674953) (lf 15369674953)) (node (lf 1071983720075411622) (lf 7010510420318724866056) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 95117487743109) (lf 327691) (lf 95117487743109) (lf 95117487743109)) (node (lf 125355399856260) (lf 119852807929896) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314800843) (lf 1053952271081603136) (lf 129207314800843) (lf 129207314800843)) (node (lf 974947) (lf 8191327223218675843084) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 94568200896536) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 112161729380396) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 8634031101774372962380) (lf 14698586323) (lf 14698586323)) (node (lf 3293449) (lf 6494001599448057430048) (lf 3293449) (lf 3293449))) (node (node (lf 84122774184073) (lf 85769960456220) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 954875276826345524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489179290) (lf 128658296356966) (lf 122060489179290) (lf 122060489179290)) (node (lf 3473717) (lf 1071957878195994672) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3244399) (lf 1409392645) (lf 1409392645)) (node (lf 12819095707) (lf 954863182198259752) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 12482773050) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621361843396739112) (lf 7969849198544423469064) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 385035) (lf 1035927978913873974) (lf 385035) (lf 385035)) (node (lf 1035923583015338118) (lf 125352379449384) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285601153036) (lf 14630469696) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 991349) (lf 8191102047635353419796) (lf 991349) (lf 991349))) (node (node (lf 83417800140907063963435012) (lf 102264782405656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11215908654132681342992) (lf 8412697176895033917484) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 118761551708308) (lf 1035940072535146572) (lf 118761551708308) (lf 118761551708308)) (node (lf 3227925) (lf 101166075953188) (lf 3227925) (lf 3227925))) (node (node (lf 119307817394313) (lf 837755300651417628) (lf 119307817394313) (lf 119307817394313)) (node (lf 104466155454618) (lf 8456421428) (lf 104466155454618) (lf 104466155454618)) (node (lf 12913148743045081579550) (lf 855760902866583564) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3350935) (lf 972891881070067792) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122439) (lf 3539321) (lf 1122439) (lf 1122439)) (node (lf 725166411895472272) (lf 102262634922024) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 44535120453641) (lf 8412634134196832010298) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742821) (lf 7010429357724455305228) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187857) (lf 13691314252) (lf 1187857) (lf 1187857)) (node (lf 58826892337187) (lf 1053936877918650412) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449731143) (lf 112163608428616) (lf 7449731143) (lf 7449731143)) (node (lf 16577773750) (lf 828750302432985110) (lf 16577773750) (lf 16577773750))) (node (node (lf 30238247673875) (lf 119856968712216) (lf 30238247673875) (lf 30238247673875)) (node (lf 837769598262853778) (lf 1053936879261270060) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882121) (lf 14228111444) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522845) (lf 101166210170918) (lf 3522845) (lf 3522845))) (node (node (lf 120407194837147) (lf 8486457122796149047324) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911309471) (lf 128650914381876) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772459235) (lf 5903624711100845686792) (lf 15772459235) (lf 15772459235)) (lf 3293515))) (node (node (node (lf 684626317392527492) (lf 83571943735320) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12013854883) (lf 1053952271081603112) (lf 12013854883) (lf 12013854883)) (node (lf 14564270217) (lf 125356808634426) (lf 14564270217) (lf 14564270217)) (node (lf 110621361574202983892762670) (lf 7969732107153134878732) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 11879456905) (lf 983051) (lf 11879456905) (lf 11879456905)) (node (lf 97318390243469) (lf 837764096744439852) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010252525584) (lf 8634058121173113978952) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3162371) (lf 7674737329858134196246) (lf 3162371) (lf 3162371))) (node (node (lf 711652314142883974) (lf 7822194192156302082076) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 135802505339063) (lf 109955995140148) (lf 135802505339063) (lf 135802505339063)) (node (lf 52233044189211) (lf 126451891093590) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260715) (lf 7969885243834116915238) (lf 3260715) (lf 3260715))) (node (node (lf 15944730714125) (lf 1026906485403975708) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 8633977046484216512566) (lf 1728707) (lf 1728707)) (node (lf 6913024071) (lf 5903651732698609958920) (lf 6913024071) (lf 6913024071)) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (node (lf 6375612447) (lf 4295393320) (lf 6375612447) (lf 6375612447)) (node (lf 14295867525) (lf 128655075131446) (lf 14295867525) (lf 14295867525)) (node (lf 8121016421) (lf 8781397851398063046664) (lf 8121016421) (lf 8121016421))) (node (node (lf 112711552868493) (lf 8456044555) (lf 112711552868493) (lf 112711552868493)) (node (lf 56628003282983) (lf 8053768232) (lf 56628003282983) (lf 56628003282983)) (node (lf 1053962173398221003) (lf 13690830912) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1007667) (lf 828747003763834900) (lf 1007667) (lf 1007667))) (node (node (lf 14161240211) (lf 10200973336) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 918828890037256236) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 112158239801420) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 855785095008075808) (lf 3244301) (lf 3244301))) (node (node (lf 101715631349911) (lf 7379517370382741323804) (lf 101715631349911) (lf 101715631349911)) (node (lf 1515672) (lf 1026932871938015284) (lf 1515672) (lf 1515672)) (node (lf 6241869901) (lf 15704506474) (lf 6241869901) (lf 6241869901)) (node (lf 3408183) (lf 891817192172601406) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 14966841503) (lf 1053942375476805672) (lf 14966841503) (lf 14966841503)) (node (lf 113812943986883) (lf 7527172404258653405242) (lf 113812943986883) (lf 113812943986883)) (node (lf 61030076801067) (lf 7969930263337716285448) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 81605370723245044590002182) (lf 102263642062906) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26940786663461) (lf 128650914381864) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980237) (lf 15435874368) (lf 13758980237) (lf 13758980237)) (node (lf 2023543) (lf 999900282278887444) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 83571339952152) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318457409680) (lf 981879285223211052) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232641470487) (lf 14227783764) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277079) (lf 855785095276511268) (lf 3277079) (lf 3277079))) (node (node (lf 7969714099905612644488) (lf 85769960554524) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356211759) (lf 119854821228596) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967062686) (lf 101166210785318) (lf 14967062686) (lf 14967062686)) (node (lf 3522881) (lf 7969885257028256448574) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 88521156264080) (lf 5771886632) (lf 88521156264080) (lf 88521156264080)) (node (lf 5973352521) (lf 8043735281518988918842) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 7969660049559096819724) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 14227767307) (lf 5435957261) (lf 5435957261)) (node (lf 90068884532267570048622602) (lf 7822239236948668891180) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966989007) (lf 918844283602698312) (lf 14966989007) (lf 14966989007)) (node (lf 1007723) (lf 6494001593950499291158) (lf 1007723) (lf 1007723))) (node (node (lf 47830836371475) (lf 10201579544) (lf 47830836371475) (lf 47830836371475)) (node (lf 11363716796102272647188) (lf 100061329932340) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48933972287513) (lf 1053958869493825620) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277089) (lf 7453277330577507614758) (lf 3277089) (lf 3277089))) (node (node (lf 102815008776339) (lf 10469687324) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015844126878) (lf 102266795671606) (lf 105015844126878) (lf 105015844126878)) (node (lf 15504007363) (lf 7305577260705321746440) (lf 15504007363) (lf 15504007363)) (lf 3178833))) (node (node (node (lf 900803498022609030) (lf 10201653272) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 29140078338083) (lf 13690830888) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829174317131) (lf 12483280954) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911055) (lf 909804095509184524) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027202705) (lf 9060728952) (lf 14027202705) (lf 14027202705)) (node (lf 11611177100) (lf 1026915279751872556) (lf 11611177100) (lf 11611177100)) (node (lf 14027448525) (lf 128656283091016) (lf 14027448525) (lf 14027448525)) (node (lf 3252619) (lf 828750302701420570) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 8633850931400998748188) (lf 1253401) (lf 1253401)) (node (lf 105015642841255) (lf 125351036977204) (lf 105015642841255) (lf 105015642841255)) (node (lf 50033349713947) (lf 126458467762266) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391789) (lf 8781650069469870669862) (lf 3391789) (lf 3391789))) (node (node (lf 10477894764999764770828) (lf 1053928083168247836) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235342531) (lf 112162400469046) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365639) (lf 6493974564656153624584) (lf 61029808365639) (lf 61029808365639)) (lf 3227993))))))
set_option maxRecDepth 524288 in
private def p42798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd8c15a5147a1ba1f8a8a2c2d108ba1bfe02786fea2871c9c05f4aeb87462baa8a0c29b054d44be89780be9087218442186a6a27f0ef4518513d809e0b0401a8068a2770e8c1e75139a1ba1e2289bc4c10a1544d60c380e1058a0c1c848513387ca0ce2898c6ed0ce9424602790c1102a1db41528011000e4242860c04f0e2e1d0486050b5a16a0aaa897c72d0f6720e43d9512d821a088404283a306ce073488a912ba1721d223bcc8150ef144a6087912682f301640bc512780b208f40bb47cd8f6e1f32892c7b5224720543a647658eca02fa394c729017d403605f84f9201a1c9a890d10107d5447e078833ea23b437c12550a784e2429a88dc1ab073d446602780d9011a01ac88bd0dd0e3d4456086816485b70e8c16d507b80b641ea889c31b07bd444604282daa21f0cb41f5510d877a0f9a885c229044e41c41d3886f0f4f21843d35109a1721d72883c8390eed44163f487b70e49111e02e84dd07e6111a391c779102a1c8a881c0f105ee0cfa867c0f105ee433a880c8510f7943fe18c82b4a1fb1ba4427886110bd43ee09a8d5ea17f030c06490be8db71adc28885610b3a1b6a384c7090fe541ee18c907aa1f321bc402c861100943de3318614976b16b45da50618d8e0da416383e68f4b41843d2485190a6214287ac72f017d1fb643087eca1e71af41a2835ca1e30f9c832d0650f4943be1a2835aa1db0d241e583a690d721b44359070a1d703d40ce8076a1d3138406a50e789da1702382c0ed0e0943961388290a12f1af484b50d780b208ec1ba8174a12f0d1486b4773817e425c3b9477190b21dc2871c26b0c060ab2870c84b0ed1437e3ae90dd90961c4a86dc1870495436602880bf216e05aa86bc35b20b20e9a86ac86d0f49434e07e825c8f0f1dcc3c383348e3b216c38e4ff5a1020cd2386c6a70dd23fd442046f38e1a1bca868c6b70e1a41c2867c0450151431642d8772a16b42d43b450b180a643123b2c72710b21c6a382c03b01511c0e3e680bf0e0a1cc237cc7650eda1be4381870f0f9642c2866c72b017d1bfe05f87270e561be437f870f0f8e42c6858806ca19702fc21b872b2193212c3e350c78eda20543e550c584d60a9a861c3ef0a8610f2860c069000a05923c3c85b0f0d42fe01e8076a17b136c06a50bba16e02fa859d0b3017d42e6425873ca16f1cf485ac84b0e5542ce396903102c91e36381878ca163002421b473990b21ce2857c051212542b60bf8076a157014401a80e1030e42a6034907f817e41fc38750a7863e016c1b982b4a14b20e43a54a538cca294a851c467085142861438d6aa13f1f0c3ac508da11a1d9284ec22102c9426e42c8764a133015c03b474790b61d1a3e1c8590f85425e42d8728a12b030c19f5093817e1c9c37c875904991cfe39f88390ed542460b28069211f1ce4846c8590e1d422e3ad873590b61cd2844c7030ed9421e437882d90c220b214dc76d017e1c0c39742938526007414d508584d60a92841c11703dd420605f878520ff2164393507d80b60c7c83dc271056901f602b807ca0f301741f9844aa0ef007c83ac02b05214026020900890bb1bc4386c86b0e1a0f7642e86e887b70f7406783da8f4703441ef470b8e161e8a82cd0590f4941ce13b82790d691b6e29487f30db61c263848854a0e31b043ca5051a0a21e923c9c8610f2541be19383e6a0db1be43ef84f4a0d703f412d5069847e0f7c06985c2a0cf40a401650658e1a1ee2831c6cd0de5418638687b907d1417e1f4836b0f721e76436879ca0bb094c0a1820e8f2b1b7437947078f2a0fa438387bca0b721ac82cc86d0f21415e1ae902b8dd240ac3ca50558d6e1b6a829c15d06d5211642286a68fdf214c3f747eb8fd6200e4368802a0a321b4426504f81f60cfa826c7070f420daa3fbc86d0fed1d4e3a9904b90a61e52824c15d0a91411e36683c306d1411635d85510a1e149a821c01b0052109a820c273076940fe02b80f700ed402e1fd900aa07b138c1fd84a294fb29f468c862d1a2538fe81e8e3f08aa38ea81ec45f08b238e281dc3350eca21643c250398186031c2de47af90b21eba81bc05d088d40d6004800500021324229853d086a059c819c7c9206320e439f502f819a00b2816c6e9103e40ae4298862a05309cc13a86b4a04f01742718446a04b1394251502389da0352810c1150a41407e11985bca03b131c27b501b8052054280cc0f5045e067412b501781ea015c0da8076a02b03d402b81b708ee01e2406c8591019097e0ca810f0295096612f80c304b1404e067825aa023015c07b807aa01f1f0c806c8590fbd402e271849a84ab08cc12a500187ea40022dfc4dd00ba119c1f984488b7716fc06885baa013015c07c847500f5401e11984df0b81401602b84dd08de1122801c05701f211d403c50018976136c24d4fff89ba11bc2234ffd8dd20f9c42f88610f753fee2cf86e1090619647fcc5811fef1ba44018ff590da217240ec86110393fce370859f0cc23fc61788fef8dd21e0441f88649fdb1acc3558235046e0e427f5c6e10b3e120c2c34fe9822a047c1074fe7909a3f96436886a9fc71adc362855b0db53f8608f81e89fbf1abc35586190c260c8415a4fdd8d6e1b1c36d4fdb8a32146c0164fd98d6e1b6c34d835a9faf1b8c1a483bb07493f56658855719253f4e608855717e5) (q (ReplayFast.packedGroup 6 0x2421a51c9908a04da884c53b049a44240b3503ba0760a9a8e3c13902ce1ce439951c58a8605aa8e1c0eb0f0d47060738786a37f059c89581cea37b0fcc22751ab854a46ac17051bb8f1a0ce28dcc5f5089d46de275844ca36b1c043c851b3864646c627580d484eb0a4413a8652a35f0c8c1ef502da05a17ba3c3c3050f0d46b63fd8840a3570d8c8d4c3a107b1464607984c101591c8e046872305b9463637491878f7e0fa28bdc3f907ee1ad28b8c22510314576034908f2139456626684f4a2af0c8c1f051538f3a1e428a6c30505ca09943c3c78705b9452e07a81a9228b00f484c514381fa142a8a0c10f02ed0e560c3909c871b0e343568394a18f431c21b472b80b61caa2d5c22b0b5544c626c9130a15f0894857476581021d9289ac053228142d602990b48de71b74379501b8096406a899c0872289446618391528e07133c381510b8442442a37cc0550df142ae10d90aaa1db014c8c842db810a0b6a871c4cb09f143461849132a187021c8a55097810e45c2831c31322b93f5602a90e290db134486148698dba4342433c081223121967ea8cc290c3086c8c6485f80ba45ea42dc21b2299216610d913490a713248ab484b81024562422c6e3212d20fe37190ec907b1b74831406d809e01b2034c04f00d101be027806e80d7013c0354071809e01c2323c6df0c8d192636f86488c8b1b7c32246438dbe190a2c4c6e10b11161637085848b031b842c045ef8d7217ba0e6c08303990a9602982a48123020404840958102025216ec08505b9073e04181ce83a3020c0e8443980aa10e221bc055086d0236040808c890f021c243443580aa10d221ec055087910ee02a843a8553014c15442ad80a60ab2153c053054d0aae02982aa82d701440b5416780a2059a0b4c05102d105960288164890b021c242408f8102023a049c08101250d7e35e835e86bb1af41ae43618d7a0d82295c6bb0a5514be35d852e8a5b1aec29645298d7614a21adc6bd06b50b8604282e08913021c24446ef8dba1bba1d2c6e30749161e37085868b071b842c143ab8dc60eaa1d4c6e307510e9e37183a68a4f1aec29346f18dba1bc237ac6dd0de90b7e04282de80ef016403b483b833e461a41cc85310891fe642987f88f43214c3d0481f90a6207a41ac86110bd1dfe430877e8dfb212c37e48279096209a3ffc84b0ffd1cde4258736903321648a146f790b21bda3e7c85910691f0642c87ce8f7f1f043df47ad8f821eb23cdc7c10f351e0e3e087828eaf1f043ab4809903220223fdc8190ff51fce40c87f28fbb20643ee475590321d52418c83f10611f6e41f87da904320fc410470190da1c02415c86d10551ede3db883c90531edc41448178f6e205a3f4c7b70fd1205640a883a8ec720543b148139072204a400c83910011d7e41c875e8df7216c37d46e990d21ba2431c8670dd1217e42f86e890932194374484790c61ba2353c8490d4d210642386a68e03210435340178e02005a37ec6fd002d1bee37d80168def1bdc00b519f81c2013c8cf51a78746088c18783cea2df014c8b7509d821a014484e519d843246728d2c0ed0076426287fc05b21fd43be35e90ee9fff01747ff42b580b60ad215ec05b05790ae602d82b8856f016c15b42bb80b60aea224c05d089105d602c817482fb01640be407980ae01e203fc05700fd05de02c817680f7015c03d444b80ba112a226c05d0899409e1fd9026a02300fc8085015808240528d1c32321d143ae02c803b21d546860c9824ca33f4474034519d8106041c0f981cca337178c01651998f2e1e0641f87808e271c4c42587892265465e1629132a32b08bc0bdc05902f5464e02c822f033a05d289dc30901ce0f94199512f857e0cd2856c03b01da015c85651158446014c1b39114866f0f9419b51238fbe13da2d5c5ab21b205ac2d787410f6a0f4a2d5c5ad0b5644bc1e9444f80ba113a883c2330b851d2e883874aa10b43043dac8150f691da61898053044644ec3b490848edb448c3b651918626088c1d1908507a61da63b4884b0f613bb67b583671dd91f663db87d8a31f00fc81f4077807a01da3a2c8590e894636082818102c9462e014842ca31308e48a4518780b608bc1bc8174a30b08bc06a5183805610b28c0c271052d45fe0b78120a19709c414a500388aa432a3b9c77305c11cb602090028aff015c01f807a8af715fc2bd870c817f1cb405f517d807e405a896c053225945ee07f917989ba03528a4c0ff135f137c06a47658eca02424cdc99b078626ba39ec19d00b205dc00d90ea80ef065c03b472b809e02fc027872b10961cf48a48164a2ef0f941255175810a4362836c7c30e1d1c9e05f906d0e4d1c0e02780870e0645528b9c7470f8945c61f7914aa16b42d405f516f861a42128b6c7df09f145ae3e287d190b61f428b4c04f017e1c9c42c870f00da001c8a05167867a035285bc0bf216e059a3e3c0bf0e4e1cac42c884b0e1e1f1c0358009086945961c283e2a2c703c48b0500fa01e13e28b0c05b063203528aec223010645728afc36721214576086915b86ce43628acc03101211cbe05f872f102a20ec33a514581c6133c8a25155898e013c1f79154a2af013c8aac457086d454e07184d50bfa45128a8c0bf0e56437403647318e6202fa8a7c6ed07a54536027818702cd452e3208488a293) (ReplayFast.packedGroup 6 0x4df61fa849aa6f703ec12d5379861603748665377a0e60ad23ebc4870ce220543eb53758afa07428a7c22b062e453a9b9c221021a05aa9b8c051045243d29b7c4030d694db60ca8176a6d70c341565369809610a4216853508f54d9e08d817ca6cb08240a95363844e05aa9b0c0ed00f54d7e02a8603065f021c320826b065e0a9c9aed35d0edd0cbe197877b85ba1dec9aec7b70ce10cbe197932da65a19c2325c4e70c96100c24e535b909220c432153598cc212ca991c6990d364c8a952c5f3009a4a929abc5d70c9d12e6330808b10921f6c25c5355891e130a9a9c0a705f94d46204841b0059462e00d918aa69f197c142934d865a0bd29a5c3c307d14d2602380aea68f1af499553459eae3dac3208f72a687211c825835aa45748ac0364ee99dd23d641b38f8ca6830c3440c533f82ba3bc2420c8410fe6149a99ec5a321f94cee33186f09d3f3a9c74f81f51ca94ce6097933786ba4cd63cd885720a94cce14b82fea66320843cb532f86860d72996c81521e94aae95586e8a65740ac8775329909e1e4c877532789061602829c6d320a54c9628785550a514c8e294932186ba4c7e3cd87f4a63b145c2cc47ab90621eaa92cc4cf24b14c6e3718834a6331b1c98c504da09a21c298bd31706d54c661b59055262f1c2c42b5315868a415a88bc03100d6445c42553138d8e0d241ae915306d539a60fc81f31cd14c4641c8870a61f4a842934e7383ee39ca986d08f02c94c2e18c9304a613011c0565307810a0c1487a530584e20ada8b5c4cf07de10f48b58488a607134c1f7860308794c06301843aa5ff043485b52fd862608ac86652fb831605a297cc6c90de14bde07d92f584620352979c0fb25e308cc06a52ef87d21eec3de879310a23f62976c03f00f121ae435884ca5d7172c2f75245a48a10d2974ce5f0316391a87cd0f90b054b9e07e80ef1cb94956264845724aa10ea972c64122994b8e01884a9011d4b86024814ea5bf183c15e52dd844204340e65147a28e13d296dd11701194b6607284c7216d4b5e327903ca5ab400472d52d3863e0ad2968c105021a3922967c11d03dd4b3637d8710a16f014485b512b844207348958166a597013401652c981ea06dc03c52c78bbe4b1636a86b4a587027c17e52c1860a099417282dca57f135c2fc8436a57b034c06382b7003a01ea95dc235022e05f2956c4e3255942ee10d90bb02d14ae61dc83aea56f0f7c1d6920ca56b03c405652b3a0961ef22d7c5af0cce1bba958c0a704294abe7f286ee82a704440f3414d82a6006c0a652ad87f61122955c757040510be35185ee884b109400f842ea55303cc05652a7808e12fc952c3f5084d4a8e1a1879b06b54a863f98862a53f145c29b45898b5a162294ec0a703ba084a323c65b07ba20ac323529b86860f0c1b54649909220c432452998d5e17cc02683f7084d1df6415877ca52f077494ac4950b314a4e3d4904b21e54a462d48594a51f154c9408528a51b175c326528b87720ec2944c4950b254a1e0ee8594a50b0d041ae52838bb600b2940c7f324ff215482a527d8cb6192293dc6c120a949e64279054a4ef176c2ec802ca4eb145c2c951678676459a933c59d24cd440688083e8a4e7050c29b5271826a080a937c55321f949b64188848836706cc10746958dd21a5482a5269810e021493450fda1fa4152935c80710a24152934c5cb0c91499e2888586a4cb014c3e590c92112433400682a6a4c7021c2698818a4c303bc06a525f80360a4292ec3f308d240da789c04701553b461d183d29d9f3b3c110925c9d9f3b4476782291e253b46113822304563b4292ec22504463bd292dc2d124b30fbc22e9257886e4956836806ca4a708cc07e89aea4a301442a1886d206605aa927c03700a2036c92688610e371ce438d524d83f20232925c30907ca0f3a924c5dd0c99491e18483e521ea1ed41e75245a0da01aa921c03b0155464e08b9192a48308d408b81e68b1b16347f0523f86360cfa14cc6b5205200b42ec8298a47b0f9410e919ea477089c1b3816483d7079c0f5811f0b2548e61058258a46f11e403f43ff88da05e41ff91d8a33717948cd52358ae616f2919c4df0b8548c6302860b0d690ffe1b8837d07fb0ffc1fe86b48ee7021418783a30ee548be86282e0a45b11742fe806f24574234153511586ce445439f82a49ddb3bb47d05229a2f6109a913c46d206d489641c88070b01488e18d904ea443410414b513d84c644f490fd08d054948768cc82f0a437132c40c521980b208ec06a5217a22e023a90ac46100d6484e38c92118fd213e2907c01b213148368ff83dea3570c34135808500a6433487a90e10ef246aa905c1a3231d482618e833ea30b01648c2520786224332902c0d30a15480e1d1830f0e8a1dc4900801105c148061d18223039947fe1f091fd869a0ed28fdc31b047e45228fcc23f204547de33d80d4a3eb043c0be51a3847601648d151f38bea11228f8c24d011e1c743ad51efa2f610aa8f6c2a7002a10da8f5c38907021ad28f4c4e9089d479e18385fb0ce1408e1919022a3cb175c32951e3a1be09328f0c3f323bf13a481b47238062036439151dd868a0e928edc47700f9476626e9036a3af0d6c3c987bb07cd47560b39031002d474e26e850aa3a30fcc81b51cf87e6109a8e6c8190e621c3c3e6806d2397))) (q (ReplayFast.packedGroup 6 0x2b063168ac0a95f1a941ad48338a22029c23e882f10661fbc40492670392084ca56c1230a5952ae36683c30de152a612880d4a94f415442787ed100a14a493394a58246072410954a1814e1034a5094a3819a128aa50c40d0842128c01680c701a2076410982110276097282cd05923b9527e37193158d7a4c52a4ec55d19fd526e2a98d6ea9330f0c9979497a0b61bc2a4ac235022e07a2a2ed055109e1e4c3f6945ca9271c1c99754918aa6278aa47c1c907615236950852ca9170f5c1c8490b826a04bc485461b8c36213a3f5c51124ce1fac29354898ad238faa43cd7f290b16b46b65483809a0a5aa40c3f509454a3e287928e927b06f449e547f8cae32f249ec56f10ca508449e547d803e0a5a3a8c75124e227a23a8c751100651ee9338d7ca67f16b499f5425a84a0712435c86b20a951e63628bb6a51f04d4880c6c5251d3b068808fdc9d7f3aec76086ed1d7d51de35b86bb175951d69e88413119951ce423904b265d51c636f86bd28b2211c3248d4f13d2412c351813506b942ee02890ba8c931b7c324546f877a2112454d3d111511d4e3a98360a8db070423b81bca8d704d4a34c52f263e0d82465d3d11195519e35c9458a8cb11b430b546382220542a30cc790cca31faa2fc8e711de22ac44188dd0cae1b7c95554598dbe195ca2c545d8a52516e352835ca8b3172c32452ab8d7604d495554578dba1b0487e54558dba1b7c5ec54538dbe43f2a28c22d04b51f5e26987d6a6bf0c149af44b98b4e12e292dc4cf24b5442610f9108a45b0b2491643ff834e0ffa3b9c2230ee55076072941ca72703949c9537981024de2a27c0eb06714bf602992fca34303848d0525581ca4952928c22924a13b461878ed0a22b0c4c88a470381ca1c0a885c6dd22154dd61129374a603135c98052f786364bda895c10d2255493601b924c8b13144c2c442db861e0b6a871c0e921c5434607390d0a897134c8615097899e425a7eac3111fa921b602a886c90cf00c443353d5847250529b6c03727a94d86117936ca5d7195c97551658476459296fc32125bd41ae1e1883c91e308fc8ab48e9846641aa430c05110c1212e06c884a914f00ec9b0458d847216323bed44b0102021445388e90efa23c2a26c3f50939512e453828911d1512630186f8a88f07742cb544583ba510e2ca94418d660ed2a1fc4e924b950f60ee941aa4d309c415a477d85e61df49345325825e4c92a1dc319057550e6013801b052d1f1e3e38003001e4912a1bc271057150d692b82a8a8671b541c994318d621862a17c5d70be550b60c393b2a857038c37c54298d660e4aa13d08f00d548f60c680332479439601f90e4a84b05ec8fa81c6a2770b9489d46f9a4ae1be2a11c7e309f14dae276823f0b813c16135936a9ce701240a84e6b9cd639cc7825421a74e38c2a0fc6cf0d8a1b2c6d74fc78daa17543094e3f9c7e11747e352db80624b6a811c05701da408aa0ec46109f1490e0769242a837145c2ca54198d6a45eca0bc5e100594b6e06c92db00d1505627292fea827178c249864ca8235044a098973050e25f2a09c283050a2642a08c96312da0a244b2540f81f60972a06cca90aa6330aa05c319056d502618480eb2019501e02380a8a80b15542ad8d54a807007c81b54018aa623829ffc3430e194e263019388a7fb081c05553fb8a1a149a9fcc59d0a22149a9fbc6ef1fce415215fc263057d4fd633c8616a7e7163c0f451f1806e036c8f853f18436039c85b53ef8fda149a9f6c5210d6939ae0fc81f31cd54fae35586b3072d4fa606680c1226d4f9e7de8fb50c823e229f2c22927c7150c0b353e1897640049efd29f084d4f761148164a7b7089c9d953d98a4604e29ebc4bf015549fe28787fb8d8a151c3fd927ea7ab07e406d808e8e6f04e439b8748a3e307e48f853d38d16185a9e8c8f50c6222529e7c36710b114ae3f6852aa79b1efc1f353cb854a4f260bf836307394f1e3cd8360a78b1b1482a53c381c60b141838819216e1c3c0028068a78309ac89a50b1861a42c289ec2c122794efe1b183e0a77b1b541cd42bf857e4e42891c81922454e360ee938ca66b4cd487953bb88c638b27e3c46308ca3f1a137c84f0fda14ba136c26f04da1c029dcc7c9219240c4866800b02cd4ede2ea85f2a76b1f443b353b38626457a30dc79306c1185e30d86a90c2d3e1629a85689e033e141738f8e9cdf164c0f44e679cce3c040fb8e6e9ccf07e40f98e66a7631b0437753af892a193297fc58f0b8137de1de90709baf0fbc2424dd584424bfa6e3c84f0f260d6a6e2cdc51bae370c0fa8dd49b8b37146e381f71bed37160fc81f31b89495e00a800724ad4eb62878526a3af0d0c8eb487f90fe23842ac88cca75738c40c48deca75306046f653a7a74e061c0c68e98a74f3a9c0c18ed6a74b0ab439f816aa7470324060825c9eff3f2c7bc85f91efd3f2e2fe85fb1f954e861e1883d273f0f9c9cec7bf10e937fe6fe82c71bfd3c5e16482d11e2d4e6e6ed82c91d614e6698f90f2a72f017402d93958baa18629c9c7150f92115c21a800900d5492e10e924aa7230c1c89a46f98df20a9a82fc2210446417a9c7c11d0226083a9c6c34d07614e2e1319389862a0a9a03cc03b01da01e29c3c04123b54e162758448a7071a0c2ee8612a2cb0c7c8b25381818e0314342537f897e) (q (ReplayFast.packedGroup 6 0x724a21553d88fa34bca958d28aa774edc30b868f1f8e41eaa9cc6df0d7611f45a48b170cb21ba4424879b106254ac09a8361168654de13e93b6aa1f54c4379950eaa6b0a241b0550f8d761b7ca90950eaa6704d4a2d55218cae5482a98c6f32a521b7c35d952f95a6218c3ee847d2a5b549c5ce552b8b9e199432155298cb619645665527811612daa92c81f25d5548e1dc83b2a5474a8c3744d31a8224baa58ecd310cbe197458e4d319696198469855218cb6196458c42f39fde0bcaa8fc6bb15ae2e84a8ec6610116546e43187dd096d51c609a94ca8de751c424684910de653dca2181e303ba546c46e94f0aa37169444194f092d318b44b45519808a02aaa38d4450de6503665389d32203169c6884ca78b4616944e44c9daa260f8246dc34329fd1bce8808d53288a44044e986f322022e9c6aa86bd0dbe236c64e8659106a213c65786c120aa503465348db8d7a1b7ca22847d11b651c468886590dd21efc3858d57180e2a2c1a183c320c151c636f834d076a0ebc0f283b91a2219647fe832715160be4313828d29f6354246dc6bd0dbe236c1a0834d1a22196437487bf0f360d6c13e82f9064e0f9c6ab83c3180d237e1e1918c91b71af436f82e3075e0ee468886590dd20f747fe87bf1fca0fa46ab88db11be51c46a79071048a0924182935b09b218b47fa5517a6620d7aa88c28714d554261438ac2a9fb0c9c17c5101a88a44044f68d9d29fa2f12a39d49b29954406379944522021b7c35d89ef13e22724360865924d643f2a2ec6590cae3282880d10116fa330c09a94cb281a32c25cfc6590cae2e7a880c6df0de61aec23e95092a2e04d48808d2d1b42196437488490f3620c41ae83610d4609f432193b70cca3662880c1350dbe1aec88086c128ba154ca888d1b18221964a3955118dbe1aec1a683b5075e346c0e483b90cb24aaca888ffca20304d436f86bb1a5e1964374879b06ba1a948808d72aa2f1b7c35d8bc717922e74360865921fa54562a98bb0aa270314069833b093a0bf400f80aa970319945c054938786524aa88c089064e0bf2a84c6bb0de6511423e95091b22367c4f68d2b178a197436e950f826a542e43194d306ba1fcc352852caa131aec36f950d2a16364ca848d2caa17543436f950b24d6541aa85d50d0dbe1aeca8586e9026a1e6c1b0835d04fa0d0417f83b501120724955550d8cb2195c693550b8dbe1aec5e08b9d0cae5422699c6590cae34caa84c86310921f744109503896e540c97555078d76218c87e87f30d32149aa82c6590cae272aa81c27d01120bfaa80c5691edd4c8e09a932329c153fe13e835aa9fb367c360949b026a09bc82a54fb8baa17cc14783f5205e1272a7bc51f03ca1652a7ac55313c1538e26d849ca9a71e643cd87f30dd21a74296545ba8b614b2a68c6bd21f94a86950852ea9974c8ca2e52c7869a4b1a515c3fb09c61272514c6b3076124f65148a2f1456199497c4903808211ea379d44500330064a7b94fb0de653d400c8025207a240c49e868f067a0cec8ff801b082601ec2b48e3f19c124f6273832329c5240e00c86f329ea53eca7e893d0772009423e94ff069a0f541da94e323fe0724a6594d129a6518c27381170d1e0c9c25f82ff04fa104c03d8569037e0f9c3dd8793100a0d849338135025e240a49ed4fb0de60064a7a893d069a53fe8ab83e106761a3a49ec3b529963f840f494d328c600a408b84a301a60f8425f82fd05fe104c2f890110d6a0ddc49e54fd8de653d400c903d097e0bf417f84130ad2404471f8b8ea9f7006401283af07660d4c1aa94cb299947fe0f491fe8b0b07242c246f38de60064a7bc0d12901536636086cd184149ae2a989de8ea30d341eb83ae8de7006437983b3076a0d4c1a683e101a60cec251947d05f11bce00c81c9299607a41aa83af07721bcc6a98d491a9e35546ab8d3f0cae16b443446f3804e11f435d94d924d61b7c37994f7064e0a5c17f80891ffa195c3a846f3996e32c465e8cc50b5a1b2c379526ba4d6526c6ce54f98cae3ff2a6cc6bb178a2f045e48bc717722ec432b86c129b11bce32b86f2a9ef50e417c54e7876a51d61d7823703d10066248848d288607940f1801928ea459ca73828d05f153ce6a7945f9aaa4cce3168a8a8033510c0e494f300320224a2f40198032008c99954f5897a1a3417e54f3891a510c0f181e5092253c68b394e329ce0be417e8273097a0ebca77c3230d1d53b61a18dc6a9d72f1ca74c62d1449539e8b3802d29cb029417e535b8dbe172c32b935aa9c7459c96180d4a9a3030ca684ab38c62189455954df814e5376a6e94dea9c3186c82a54df9fb614dc1fa813f005953761fa8535005a076410954db8d9653662d686f2a9af03441f054c78822531aa6acd9d298b531467f54cfa99e14daa69c22d04b653460f480c70052128aa67c111299b0fd4016526b9b3a35bc6c08d9f0d8a49ac2c454cb8036007c0f480d10945532635b86b9179d531e6ce8d910c5633faa62c5571add23569e888d4a9871044a60d3d1119952fe9e888d2a97b4f444604ec187863b02468d3d111a152ee11b83dea973048c87954b78052007c0a754a3814e4ac4108812303920d7435285868a0b141406a46db8d821b6a012c025294552d68909054a94f52cc28894a6a967154c6b546db825e1b6aa58c1c924cd) (ReplayFast.packedGroup 6 0xf74987882b0aba54ac2098cfc9d3b07c409a903d168619948ff8355076a044408b8ec71d9a3a742a18b2eaa171b7c2d281f10d762d2432d83dd100647fc1aa83b50392499c6c249d98dbe1aec4ec48a388fa228aa3dc34d076a1d440f448a38dbe169435d88a3069a2d0432d83dd10060ed40e4947aaa0f08049a154f38dda3ff2a58c6591a592496096892497672ecc5e35491a9620ed25ddc34107692ece36f85a50d76080481e847d1766195c9ad8663177653b42d286bb07ba200ca4854ed8d5a1ac43095491876a07249338bb89777169432b86df0d760f744158bbb0c3e2f528ffc1e923fd2ece36f85a503e21aec100903d08fa4d0c00c949107ba200c4158bb307ea128c27f84e72a762f245ddd52b17852ece2d28bbb17a214445d98580a923196c569534387ea12825d9c5ad176547fe8ff83b2a517150c73050f78d7a4d0a4fad3210a5d232e06384db0de70cfc34744b58cae196c56a420193ea080487b8d571aaa1bcc5918d53096a53dc20988cb0922196c941827d251527f63df87830f360fac4fe82f4a50717cc2109282a5174a2c67094738aae34fa998c6bd0dd21efc3cd835b0d460d043218663075e1a3c1dc906ea5171b0423e9055109e1e4c41694f52a56301c9458d50a1ef08045d349fd83f20d824fac20129e52796998836093ab4ccc6a748838dba1b04a68420193ea1bcc25a8201288a53dc20989d5092211f44f889e50dce220c4e189ef13da15743609055109e1e4c416952b13d617549db827d084253d41ad802d134e1a8c15886d521ee190a4f2c9e528e615744e149e58dba1aec4fe89c71302196c43187f3208a2792a39c6c10dba53444bd865b13d927d64ea89f4a8b31b541c949f384fa17ca4eac9d51986516409a86f313aa08042d286bb08fa27cc5a386dd08fa367432d86e910921e6c418932f2a5630849458d9893e704d42d286bb1b3e2d2436f865b0dd21e6c9978c23069a27caa2cc9d5178d4c3e36e92a18d764a824eac9d5026a12d410084130b4a532c955c5530aba33b2880cb770c62287a4ead101178a51542d282010d7612d423e865b109220c45e4952b08261aec2d2884710a22f0c4ea928b8baa1b541a69271876a164435a51018de62b4a592c6bb261d08065928201288a27ba6add4f50f2e20849754b2584022c94a2289ec994f53b47ee4b279b8e4152592cb2504021bcc593944524d627c44bd86c105122eae82a8b81909e207640e92ea964f51144f44b25840227d24fcc84710a23f74a22898493eb51144c7496981e21a3a100c4b50de625a410089f5026a169435d8da716aa0a2432f95311b6127d609a85a528e5080637984b512d208046c986df0d76169432b8847103e26545a349f38dbe1aec2d2865b0dd21d5c423904b026a0d841ae86a30c920bac17292711ffa27760e4928a93b3195ca85420188fa1bcc25a89690dbe04d42d286bb0402228c32b884720964cbca9a8ae291471b7c09a85a50d7630745a0932f0cb640aa100c6df026a169435d834d13b2195ca2c935b108e1ba4042831120961d5ca2183af2a6a07241dc92ab0402036c57e85a5026a1aec36f8657108e412ca9a82451692228c1b08ffd0cce0a1c7fa49d9826a1694a5994ca92d325a45e2498984860faa4b4c969131127565c78b610aba3f724c4d4550b4a1aec5e08657108e21445e38b612a2a3f724bfcb81170d25de5e48665178525a62d286bb29ee124423e8bc126b6510c2c88bc7069a2f24455866517861b5435a85e1005a1054350c62b171d12d6a2284b50d42274c25a91010d43511465344b5a88a1bcc35084b513ba1b744c586bd13b225dc32d8a2b08fa2124418952b13ae25a44ea83f5093a136c273953a92d325a44ed44b58de61a8425a8b291a2e022c6af8bab08fa198436e86bd2a3512d63508a2b0de611f436f84b507ea127426d84e72a76355c4bf86bd1312196c42488312a5635424c4c6df1622541c593497f8dbe54a45d494772a7912d635086f3096902be02280ae896b11f44c48bad0d7a11f4a9086df1656218c3ee86e90f06356c144935b0cc6346404584b512fe0bd24c4d52113121b7c35b88630fba549c53e49cd8cc625ca4c4cb250c5a28324bfc4f112e70c9c34746a1a88a28ac379950f12e626244e689ff12fe198436e86a113e60fd424e84db09ce54ec4fc89fd0d8627f4a4894d08d43198414489fd0dba1aec43188470fe6207c2f786a12922149a4c4c6f3288a543c515898907ea127426d84e72a7627d2a83c6592a7927d636f86bb08fa25ec32d8849106227c44e5d52b13d5262637994452a1e25cc23e898913021b7c23e89cf2a3e27d24c4d44513962622a82c28929eb0d0c1ad49cb8dbe54144e5951f29ea541a4e5c6bb0dbe5414423881f1396265614492ea931351144be89830d82262442790550aa625e24c4c81d1a6125ce35d8a2b08fa51544c4899912e6265432c953907ea127426d84e72a7654f44c95539932a515423e89891322547e32c86bb10c6211ca2c87dd103e12dc17592eaaa1f1bcca87951f1b3e1b745a294431a560724330808b25554dbe200936eaa631b749e3d3c70dd1547e23e94552a3d543e51586f32a62543c1fa9539093934de36f8b1f1a7a34dca9fc65b2a7b2124418952aaa73136c273953b0dbe1aeca9c865b109220c4a9e808b2556)))) (q (q (ReplayFast.packedGroup 6 0xf0c45181fb29320d7433187932a11160635e80190a2e16540f1943d0dbe16045cf86571106211c2a7904b193a4a7c1d7812325092e7e35e86df2a1a307444188470686153c825835d02464a7a451c517292654e476045818d7a28ac00c85170b2a078ca1e86df08fa1604423904b10a22e7c9ad861f0cc6544c64e83af0d5a1ac41a988a31b352e7e614932f2a723f72461d43d173e230c462cc9f0b4e26ea461c47d287a2e7caa1834d0d7a53dc28b88c511864d6c3329523197d2316a2e834d0d7a145c36f847d118a0f74415952b2a46331aaa1cccd0c5a29b25cfd43d173e550caa2862d2a8f29fc2d3896aaa8b349c2d389e8aa871b0435e943d0dbe543487e88470a9e412caa0d29f07ea048c24e8361018e09f478982feaa7f1b54a0c5539824654d62a78536973f2e7ca81cd2f0b4e27c25cfc581069a1af436f88350f760ebc1dc83e7064e0bf478980c7289925de5e38019287a54c45e494c90a2e16540f18977173e2dfc515847d26b6198c4bf9513193a0ebc35686b106a6228a5cfc6c12a622e7c51581e30dbe11f45e08b610786187c41a935b1786198ca848c9d2a0525de00c943d2a6253244bb5531973a169c4c74977869a0064a7b943d0a2e11f44558bc126b625dca91c6d5258e1ad424e85e1018e00b4a8fcf132a37013417f49dd93ba41c2a87c6bd2545352e1e18ffc9a2b352c2cf8d14a10f1994a95908725f1344e32c86571a25542e3568618aa131e7ca2fc369053a185a8fecd490b42274a100c9731ff900661009001040200648fe93432a12517c6aa5509a07a54ec273840d0945517e00c8d510c4a104c6704ec78cb23b1a8fec01928be47f2a79c28929430f0c8eb549181a60344245802d07c252161aa83aea3fb00646a74ec7aa56421ca334bbb8cbe20d23f5c59d0fd51bae2d286ea973716742d18b9a976b20543e54b018b961b7c35d93ff15c5228e15a861c86b304bc294401986b2080400c88a307ea128425184ff09ce367c6c08d9d0d823304347832716022ed482a4b0188fa213c42b88050f7e499c1f381c92a45228e41986bb1b22367c36e8bc5168a197c405c2890dd221243cd8821085f10bc1ad401984020d64419801904020d64419880b268520ce2ce8d80901708041fa847d06b2228c4f680a7004a20cc19382ff28720134016835320820ebc0e483b91b02330493393cd10151bae2ce89e68b03196432b8d3486b3228c10086eb177640f41fa84a309ce128427f953b06b216042ce8d7f1b06189c551458188fa1b7c35d8ec708fa1b7c35d8b010a222d0c32d884910c620c4404952b290a16025a1cb430c4e284a59fc1c907692c0636f8b352a7e35fa1acc3f5094640f427384a109fe54ec06880d30dbe1aec23e8ecd17920d645ac8d8d0cb6218c40494f286b33b341ac855d0826340a1acc47d167e0d6436f86bb29a2218c36186c7101230b48fe926686b3144436f86bb08fa196c5a98b011306173c36194cb20aa048c42788051086499c1ac81c90766083c1dc824325dd2cfe36f8b3f1b0e196c36194d097772eec37554678cca1b243774bbb91460804a33859d13122eec4f354678402006293cc511164900669a1801904022eeea5080a713b30a3417f47f18686210c93c46eb8fe2228c100847d28ce5244a8585110b3a1b7c35d89d91b26195c2e5935b07ba200c2c092670dd607245dd49d98a22167436f86bb0d82543c32b85cb13b2211c386881f2a11543e5a0865b2966220aa85d4a71b0554261ac92eaa9234c3c5dc8bc70a2212d436f86bb0d822f042e583dd0e1a200c1a09490a8cf11f45e48d851d9a1b7c35d94671b562d6432b8289108e0f74825880329ea499c8fe8c30a8cf144476686df0d760e846ca865726b6519c4ec83dd062204a4401858124ce136411281cd0e9a205430f8674a3fb07248fe4bbb97761c32a79d267039248341d94833a6a600623f8c6df11461aec100847d0fe24d0c41989ef1986364c6c186570b3a14449ad83dd26a6200c19394f30b0120ce10088330b3a529ea838d7c90671b7c35d820108fa00640539353064e529c32b85cb2a0e144441986432a1218b4531550987ba3ff440186ed0b01541e3168aa2a94f1b04a538d7caa070d041d754a38cb2220a987c59d177126262ce85a31a451fc636f86bb040211f45e487f11d9a00645e693531b5633546c683270cae211c41a83dd20961eec401898929453b362ce8d84979b36543168ab08fe31b7c35d847d0fe236ac6c68d330b3a211c40f950925d51fc66ca8d2f1b0a168c28887f11767154c6b947f18cae149c3f888210fb6540a451c20111462ecc1fa84a1178a367409a85a529962ed6209949c9767228c1008bb3176a169409a8ecd1b221b7435d8bcd16893b3635d8d8b1b522d5c3708bcd8512197c9e34bb58b4a1aec23e8bbd28aa2f645e68ad70a22197c1ee8803176a16025d9c2010b4a07c400c9342914716940f8950700321b7c35d8201207a11f44518bb307ea128c27f84e72a763684763cb470cb60f744158e9daa5636625d9c8a30b4a07c4a8380191766080423e81350dbe169435d8d930cae211c1ee904b10062d1c144835f06820ed40e492671b05228e10088a309ce5202451c201207a16945d981352a0e07c400c89d90dbe1aec23e88a307ea128c06980d109fe54eca858e9d0cb6) (q (ReplayFast.packedGroup 6 0xa241a186cd12ee53d443887910f2a15d4380498f869a263c20e8d331b26195c23e9491a57236848438d989a671b542f086b49197006410081fd13f234cc69888caa8f70a241438a1aa8f316b46b84d319b0616844f749f98032080425ac41d1b2508060fe934303fa12d400c82010056128c27380d101a60d4c00e8025207a10745e0861f13f22f0a30ec6af0d56187225ac01903fa009425a841f29be00640fe84b5040251e42f38d30a8f310745e0535b869a51ec08883b4896b00640fe84b5004a107c25f94dc931f00941a683b503b2107ca6644b583fa12d44c7534f81a6535a4c7c019004a107c1fa9491094512d600c820103fa1b7c20e84b5004a263c28d947a931f0d344c7854f083e533c1da498f931e1adc87e86c128f1263e4c785a117714cc61a19336a4db1adc87e420183fa08049a14fe39a5e167c6c24d69993e167c65b4201840235a400c4a5b8c56296a69bc6c11a6d35a631684110c5629ca69bc6c51ad1161631584111a0508060fe8201003234dc2c24e9d8bc21b5430e4d37804a40f420e841f07ea12fc20884a301a6034427394dd06a62c9c4fcc5e1132a0ebc35583e10c3b0ac430e4995804e0d4ca0c83af0daa0f822c2c41d13d108060fe81f10402127c25080d301a200a48ff4201803227e40fe85e703e234c435b8e9d0dbe195c423881f1fc608044ca8afc840311f435b935b0cc61b7c32b8863101212ec69b820107721bb42c283b29fc711f435b86570dbe21244188cc516920a2425d93309d3b1684a834d378c56104467949f983fa4d0c0f8801913f234ce20e8d3187ea12fc25182ff01a60344665d43923fd2e0635883ae964f363c3128cfa93f30064593841d1b2a27e420886df0d8233ec3aa94d0964f00642d0841d1af925de40f85ee918718b44b8461b8d6e211c82586c1265e54e487e4581a53e0fd4025842883fb0064a7b943d03fa160446188c5178e25dc30d86bd08fa190e36f86431a5925de35e8a2b0dbe11f41fa849d09b6139ca9d8d370c87196432148c392ee0062321d26d118516060fe80190b02107432149cb8d822642417cb4905062ac2321c01929ee50f4a98864307ea1274379c0d3018e136c27386f28c8711f430d95030d82190c4e5882f2096214482a854f2a81272ea8186e71395190e2d386428b0300642c08977883a07f22c0c1fd0b020064a1e94f712ee28ac35b86df1702211c82583f5093a136c273953b164e220ca6886c313f52e0600c943d131d25de32c89c88b030064a7b81fd0dbe16044bb89fd94561adc423904b07ea127426d84e72a7627f4593c54f253e108c091902f06c2176c4f949fd910653444c8c6c31b3525de32d8659162e196400c94f70c36190e6948625082e335a2c0d4f70d6e07f42c086df08fa218c1ee87dd105625dc23e8bc92a562f0c30dd3b7051a53ea2c0c659173907f600c861b03fa50f44f741fd8b02186c5e386431b262d1c0fe8cc2903b409c30b41fd851220743dd81fd221e2aba0fec28903f607f41b087970f024d3c55746438b02186c5e3864311972d1c350c2890cae1af436f8649aa4a211a321cd930c370064321861b287a27a2321c6430c3632f2321c6430c37160432486a1003250f430d841113224a7c09188810512232c4f2cb070aae2cba4c8c54f1197232c144881d109e4154360897b8c56340a465c62b160d190e00c943d0b021924350861b08222d0467d86430eab155c6b546438c861a8e1418aa88c87190c34b86a3164d190e373847d1b2a1b0482a884f10ae20b44fe8643064e198c25d868e8c37186caa28755253e048ca08888193ca4baa3aad5450eaa18ac4e14755aa8a159c4bd890513be0a245c08fe28c3755142d38b170512186c94f89910246279230dc61b0c56335a30dc567128e346c095861b1fc51a8600c943d2a622f0435080188c93160400c88811196192400c943d0eaa1adc36f8847103e34c44f447558cae196c4be464988221adc36f847d1996211c40f864925d618ac1448b068c931adc28b85950392192409185370a9e34ca324c6df10c61d54423904b04060d841ae8b410d460bac3244d3391063652665c65713f3196c5a048cb803250f42c0888111961adca9086df108e207c4c889e89197160444095210d6e1b7c4238863103e1f744658991a5d618b41448a12919711f46939527168122062c08019287a12d46658991110210444fc4881803250f423e88cb13261adc9ad8663110127e6315898691971b7c35b83dd105654ac4cc4881803250f444086b70a2e165436f88cb093a00ac00f92c7299e153c4fc48cb81a6232a665c5810032332c5e086a188221a82665c4b50d6e1b7ca974977aa5a2b4a2c0c5810032145c2ca94f7091a12440f194c329e1228e1a683d5075d160600c94f7287a1b7c4bb86bd0b0234cc46288a31996211c40f951125d523164f785a71a59228e69988a30d7a1b7c6d08c212a1e0f0c13e94fd1ff9228e36f86bd1a660f74415847d1146230e74e8da091470d3428b86d5258e1ad424e85e1018e547c817458192ee0064a1e88c3114623142c0545d8ace14da451ca2b003250f42c095032a8a187c31688a312d54a1626d84e70d1d32761e183431fba3b0498c884f109a215c10d8793105a1e743df94f50c86411c1f38667173f039c15f48a38d82169c5ff8d290686) (ReplayFast.packedGroup 6 0x554454755539a2219646a955518c4a189c53755259f663eec269952499cb1fd43f9879b10aa3f62547cce50c622a3a2afc55f1a01553e1a983aeaa9b0d0c3638368aa9316746c15541865a0f9aa97cb9317a618a4516552d9b0653162888d54a843360c6aa859d0a592ab65e38b8f0aba2e9a4cacc070aba2fca48ec59d196d1b6e36d944503ba362c2e1848d115751042cc46db8b7612cc20985690842103436d891d11560d344ca88a9075e2ab4a6e48ab8b7612cc00c86db082615a445595412a9d265600c8421069a0ed40ec8205029e54bc02b80590389247636d842108261034259891d1152531ca6e8995075e2ab61bb8aac923b1b6c209891d1152265625984130ad2108420694c52a9d24762dd84b300321b6c209887b0ad20d343a883b5123a5534455952e923b12cc2068421069a0ed40ec8521075e0f543a885bb0032104c45482152a5e53744ca84c100f205dc2258e3f28422472556c0270a422ab2955d4c7075d21ee43d92ab2a5921ee69f8d550aae338236dc4b3082615a421086db2a920e74aa7802100ae016406080c910fe4f440a7825d284221eaaa7c4b30842104c20694c729ba009c2ed8521029e1ad4a7d86d72506075413883af132a455c069954ba06e185aaa4c6db0b7612cc00c84130ad25304aa0c42108261034a6294dd07360d4caa083b52a924aec0e254c5a98e537401385db0a421ad436b93b7076a4aec1cd94c48db7104ca60954b0b7612cc00c8421081a5374013814f08260d34a7d81d52a9a085403c8027081a1084290953f08961b6aaa6c20704ba141c26146db8ad208542608e3f1286340c6708d010db633caaa5c5bb096600642098569298254be1a68421081a54bca6e9021155a54e41a6840d0842537455695412a920ebc1c481c4aa930ed410490090985550610283b4aa5f0d342108413081a537401385db0a421ad4a97953986ee0ebaa97c5db069a17cc1d78389298b070ca62857eaa5b34042a88d70aa4f3bbc7b78e311f263c8c9e78fa4aa4b3ee47dd8eef1f5a3dbc7c98f871f6608a49af55238d821b1c3618c2caa3f05dc1c644b38966145ca1e81dd0b32544e2728b56896710742599512a0bb050c82e93090425544e5dc8bb1173a2f145e48bc70a2616b435b8ffa977b1b8436f8bbcaa2313942e1550f873e0e3436b5509923e156c5d854fba4f20ec4a78c231041d2e863308ba0a9bf531c1d853598fba4d62a6ed4c7005a535e0ec83b4a99f533c2ad856319d9533e4a18557129d531e1a9835500594b66082808725b15316129821501da06faa61c5db04f5415e35e9056a4f3083c10980ef04b9362637086df1b111a5642b8694a213167c58b508b8d8a1b1c6084d978272422c1264d3b87ba200c7f544b3896634e628b943d03ba34962cc84e51b16170a5abc41d28992ab61a985db0d69238e47186590cb62c82471cb570cc234ea46cc8d90cb2196c58f48d996aa198469c47db9676198469244b38966367c5a486df0cb6107420b8fe31a0636846b986c50aae5342321d39f0de116c61a18a7f0b5f0a0c1ad45758b5a4ec2259c4b31b061b0465b8d81166a238c47281f1081e105c2118cf30c4a35fc9db94c304fa305c1a183c329ea475c3c8879b0f260cb41988fe50f3a215c3dd94ab20d6411c1b58fdd2696199c10f93910ac6004488444b3883a1b7435e8d970aea2c5c5a384830cb2167c42494570fb6105c259845f160d15d636e865b0b5e120c69688d70d82103c20b842319ae189469493b7298609f45ff85752a1d16be32d86dd0d7a53142d78c210402543ca9b86428b5f196c36e86bd0d82105c76e9279276e09f42ba86e928ae1e6c1ad83431fa515d636e86bd0b3e2ab46b488d906860f0ca7a91d70f220cb41988fe50f3a16bc83590470b6215d41369390a98b1af4a6288f50402190c20784170846530aa62c65b0d7a103c20b84232982530c93ccedd24f1530e1a685d50daa1ad47ed82b12933186430a949189d640da93cc6dd1a5233f42cf884928ae1f6c7a7c45f09653b7636e952b106221242cf862519ad365e35e8d9d168a1074695859f0cc2515c20b94c49b1708fc1d94aad982e167c5ff49fd8dba1b846c549f98246090c10749ed850653d24ecc6c729a1263e370927892ef3b742a18f4e900f151c3fc880691971b14a68461b8c36232c9a148d18c5a2ab230dc025178a009400c943d119653dc4688d9d29ee50f428b8d9f1a5636444f688ef0dba1b0432e85a70c36534460f854f0c3e0d3494f8d97009654fa468c3f5082e108c24e88d1005a031c78989d91b3a367c69589ed168a1b742d3866113f9232e0128019083a531a30ec65f292512d6144902c83fb0a241438a12804b07f401293428403360c2cf8d2c804b08045e38019040207f4012903d08fa107c20e84b50d6614647ed84a301a6031c06884ff09ce0ebc1f0861d07721044298807b1c7e341c6878d090cae421a25ac8cb12ee029c00c81fd083e080401284b50cae0fd4a6e84a306a6034c06883af07c2029c20f802508fa0d34a6e8d33292112d625a801892ef232c00c820103fa00944bb86b30a32128c06980d1083e3f6c4fc898f07c20eba4c7c6570a32128c27386b3207a11f430e949092ef1b7c4c7841d1b26195c2e58977168e3084a49c2892a1d25de35e8d8319862d1c6d08c210786))) (q (ReplayFast.packedGroup 6 0x158e35b94528a4b0d0c40d89d8896b1614359835306aa0d3425a8bc51b3a2d1460f82890a4a23bc653854f0c5614dca478cfe8a4b161425a8bc5168a197c1a68c1f1aa6367c36e94931a4a20ca25ac58506aa0d4c1a086b30a4a12d42bc854f0a6e048c0a181470c924bac4528917005a158c2038b068af3192425a85250b0a0d3409488d10b96195c36f86b90efa20e42c38ae3166a2d2457e87f1078615e48438c9c8b0f172c32b85ef167e161c60b4649a9d212d62c28bc70a4a195c5a385cb11ea1b7c1aa8353096a2344100841f081600b2292d5170c9216141a688d116023b3436085252ada0a242ce8b228a4b1b0429293329603195c3508b2315c62cd436385111601545ea748648a9d7301c2ce8c16a5d70a24a8b92ea9037153c40d8536a91f051c203802c941f144c50744b58d7212d2468cd250b0b16145a2865f1b3a234469c8d8113fa1ae46b78d9f0b5a18ac4318cff0b3e10446954d3b8dbe167c69d481b8246415a2c2c81b0b0a18b44688d392a0e2a64315862d11a21ae428985ad1ff629cc2088a7e8b0f1ae460885130b5a18ac7fd8bf308222ffa2c2c81b11a234e42c28586a82f177ca0b481b91a234e46c194eb168e0a246b88da128f21b2c975881b1fca4ae695c879490c7144c43194db10120ee4a47858291a3557c4688648aabf1924ab494eb0c92195cab2956b2abd55b66a48b3505121492ab5c6570d8218b40fe8a8b0a4a220aaafc6b916923b34aaf55698c5a559e545855315312ece5d98d56a5df07741d84d5b8b3a14444fcc5ad10d5202e32f880a93bb1fa43b0486b909e21344028fe513ba160a410c6c110d5207e97789f929c11e5e32f85ef85120d0c1ad8797104217ba405c6b9101510be40f904b085d19260948d931b3a2d1c5e3864905120d346ad8c208c932d1c5e382891b3a2d546aa86b90ba65594aa48648aacb07741da4d258d663492ab1c77f0f752d5632f865716a9558688284f2aabf0a2434a555da9ea2fb25d5c62d146d220630f862d15551fc636387f08a4b2eac2928880a5471b7c951555b8ac2154c4a75559877246d2aa9c0bf102616da766cecd1aad46d636585130b5a43e43ca45878cae1b7c35c8d851ae63f8c697851307ba120c4018586967f36148da8b488b0f2cfc2c351b58b961b7c35c8c231ae62f2414483430a261b4c8da94f4aa6f29fc2cf8aa2aa53028c10a536f83ba12449b794c6aa43072410754af86aa0ed27f9c283065a3fca9cfc32d273d5086835905ba0b653d2692c1dd1a4a4a1a9b7c1410146084a990c41f0816531a98ed2b306b949be0cc819f041d1416273936f094513f627e8504a36301748d84feb83ba4c7258ed52116393d3e1fe844e9dbb1b7c35d86489b1304bc9904d1586424dda5dec04d05212e862a19254973741547f386f096a703442854b158882184a4c4c6b728ad23e6272849e8fbb011c10946db809a41d421345d1aa2216620d9c1b903650ca61988329017d04a636d85d102511f6e41a886f0ddd174e36e86df1b6117460ee9445076a1acc2cc84b387ea0736272849c825304a45e386db025212cca3b84b3096e2e9c56b8bbd04da2ec2094c6db025207346c145b186420ad20e6c1cd1b3a144435e8d2d1b4251e47fd41cd89663552094c6db025212cc25b87db13fa12cc6a486bd04da358a094c6db025207342e8426d8d8a49ba0e6c5d32aa21b8425984b70fba16c435e86e110c620242888feb0106211c82583dd0f3a07c41d088390ac2154c895826d11f2308c1a186c706da0d6c0e6905684db1af4370886310123fac041884720960f743ce81f107421b04608834306da0d6c82b8053039b09b401c81cc90731af44ec9457184516c635e9551108e412c58b85b117fd1f761a684b3096e1b8435e955110c620242e9851116a634bc441869b8aa6346a2e9cd9f096612dcaa8949b110517462598d170dc21af425b8d1110c60f7442388091056412c2e98d56839b1b847fd88391fd608942e881070399174e2598d5309062374a958d51276e106c204827d29ba41040e494af1fd512de4c48d14825304a42598b9a82532c5436d84b3174207c4aa8898913fa1af41d088630fba1fcc404869b184234b46d088f711e654b46c18d9d2ab20d0c3668ffb0e1a120c25b9421044a174c2e88037025207360e690a5002d1a6e4c486bd13fa1ba43cd869b1b121574a4e899519ae33cc24183431dba0d6ca9b8cfc9b13262435e88630fe627649fc8c169a2f345c33086591651345e68b865b16212e8668a89fd0d7a34446aa8c0719c235246a9955309061b1c87e88630fba3d3a58ac4b3162a2e6e55686db1736362256bd52917422b5a5cdcb9b177255444c74d8989662e9a58ac6db162a3622aaccd2d2a5a360c7f58d9c9b130d346c45557841e084c07780ac9b13080446c86bd1b12218c40484b31a5a54b46c18d9d16a72cfc7f54b0f961e18945a95359803a00ac2134d159a22167c6a44b158db634542598b1511c61a6a68ac4b313fa1b6c68a8d570d7a34445918ce11a92354caa988830906218c22f93589a2b0d3436d84b3253233843128d15258b175496249fd8dbe27f234dc9891a0636142ae898e8d2b1a543cd835b0d3e1a6c87e4b159312554435e887b28ad1f6e3ed86590cb62c52aa8d5510cb2555632d8b16aaa334ac3308b44951f) (q (ReplayFast.packedGroup 6 0x28e45228ee91dda3d9c7158f9f010e44626f5cf891ee23bc4787912d1f4d35e678886630a9e164c22588a70736069c0d981b906c607242bc8d791bd616b46798d7f0c522a8a6f5cdeb153b2a7c5388625153937ae6f582d1058e386c70c8de71c22376426580eb010e08a4082830521b137ae6ed8f611eba11546764ddb8592389c7128deb1bb617f408292509af33c444fe844b114e23546628fe3156200b41a881d30d6a46bc35f8d211af20b441638e171b0b0f946fe4d799af20b246c28f5e9af338942a18dea9a4335e46904e1d8b5a2a8a6bccd7b1af22edc32c94d08af3223c55893f7154a2a7c1008578911f223c7b182d11c39223e16382c91c5122364468efd111d29161e183cb148922469e888909e230c8415b4efd994e2b0a722cb8305ee0a3404d80a72532011c21383f3208609f44538e4525c20e7c2b8887b2af638c47d68ebd1f72164c3fa845d1c422e3c0978be29c8b011c21383f3208609f4453817f0ad221ecabd85931f7e142c27080d301a2131415b83df03de55dc9378ecf0fea391477e86ed1e213bf67cd8f8b1f9e3f249af8f7a9c8b3e747228fc51efa3bf416894a89f7f21ec2b4868f1c7e198c68195752642324c1de8fbf17371b045cd4fbfa8f233e2788cfc11c6e3e647ba8f112af23efaabdc5bb0b32075c2e184ed09be1a3aabcc087044a4462abbcf0d1f0e3ecc7c98fad1ede3ee47dd822526bd0cbe18a832eaaeb4fdc680556d8dde1bd43648c85077a333a9fbc6c127ed4f0e02993c29707029c023942f17064a9c1fa8b570942033427285170b2a076c016956b8bb617ca5c1c2f90d1a0be419d8b83081e55ac0238fd9114e112c2b7957504120e7c2f985db1b0e0adc064887f07be55b2abac5370d5e17caab9c5170b32082494f557198760f2c5f6556f98463614776556d9f6e3ecc7b78fa51f5a38c47dd8f0d062a180c1118702aad7011c7ec809b05f20cec5c1840f02861a342f986af0bb6112caaf88cfa7a2233aaafc02d2ad2557c2775569805a035412881d3041d557e2dd81db0b31547e6608665197d545e1de9460aa1f16ec92d85c29b0b367c69784831b092e0e02380a7084e17642f9497f92fe2e0aa30d46118f5536e1038117037952a607193b2a92751e46c1525b83ae09441074fd98d120be26d7ce891f263ecc7b78fad1c6203742fe803124b5234e0e9813b04a20832467c891119e189c4694d879fb600b409f853690ab2a3c445855d188d09be1cf826f0246523a3fac7f51586343c3148dae8feb2a3c3fa93f9154e189c6c347f58fea1fcc3cd88551fb22f22a47c215042609440f7426fa0aa09bc54752b99b424ae46ab545382e206fa97cd2f91b314f361288240a71f31a48778baea6df029c261533f877a2db299ece3125b63a2299cc6b3071d4c8662285ad18854bae6618ca90aba324a95cc55d1a0543e666a8cd10c4a326a82dcfa51f260f947915049877a0e9249dc3bb1275388669f85ad1a912f8e4ab85ad129d1f1e02a87c6965b012c0a748ff87860ef45f148fd877a22ea464c113022a1ad2463c0c701a2097245fc5370372085245ec351071d22e603d825300f922de12994a8915f08c41ef489d968a3d641648e20911f30c45fd8625185922365ed8bd50c4e28ba445d0ef077a4162444c6631666175c32984e70be60fd4026827d051a19e433e82b7165a126c344868705fa222404d802d01aa076c28f859523f208f4119938f041e1ad409d950e9113015c02e8889111634e41cf889d111e22e44468627116d22369e8805d00ae2244457888c91734f4402e8057119e22bc45e48b7a97e22fc457c47b077a06cc0e4884491172274447888b115b416ca55488b916e222c31388b8911f23244478627118d227647f889d0c4e23f2444c889115a189c4574f4b85a2385a7a1c6d70d6935de2e185948ee709ac3b94d458b3e536a69cc05901920f7c1c64d258a3e165264ec39f2a3d307e1dd91d6968b0b1c1688e14967f1adc2a9933c9667175c3278b3303ba510c1d98323047e4832599cae70bae193c596c68926a52c161da83af03aa455a580c7710eb12b9e2eb86530c9e2516273937c922b2cb458285591229157e274847a8aa325142af8550928b35144a6855919cd15464a2855112a9256623d8903213123e647c802491434f44450491983ba166248bc6c91aed23be1cf838c91a3031406183e091972ccc5ac8ae7267e2462452cf371e9619047a146498b5a1922431c32d279920e618d83e090371b7436f8d5e8efb0f0c1f346498a2641222f7d10509ed161e38e80928b0b4e7437845798d9616b428990f90ddd12d6365885c825304a425a8d930af2161c2c285ef1a4e167c69c8d7c8bdf35ac2ab85ee8b0b16142c3c579096a04a447385870c924c84693859f1a4a35f2324c129096a364c6ca86c10b0e34e46be8d6b20aa21347f286c10b5a4ae22c3c579096a04a44738d931a9e36542d1859d0d82349c6be81dd0b0e1acc1a0859917824dbc99c89588b0f12d409485791a9e1674ab28d7c8af315e42a784b50252364436f8b410cb6364c2c386b306822f0482b8123296614dc6a74587896a04a46c886df1682196c6c986b70b0e34e46be8d951ad616b443145ef882233ea2c3c5790b0b12d40948d932966353a2bcc4b50252364436f8b410cb6364c5e088cb1ad5) (ReplayFast.packedGroup 6 0x153c2b8817f0fea3afc40f8aeb0dda3e0c7c68e2b1f3e3d9c18880e300661174301925724592bae7d38f951c6648f4792498f8366011c05384270bb217cc17b891500561a3c7888047084e0fcc45385691c7e2274539491587360d34a9c917a91971b0498b927a903f3e5c7d48e35247a3c9a128c1d507ae09440b88240836706cc9db8047114e232c1718d85103e245420e840f2612030406180c701de03c470e8d870d1e009c13982710cf22d5cab981ef2aae4174299839f1a6640a40be860b2a4e38fc44e94cf14f124560238915084e0274953881f11960b8c6c281b3276e17542fa88a70522008c1388deb067e1a3c33f80d5042e21ec81b94990daa0e6c7c98fb31c623eb47b783072265222e16c888a922b232c17181b3276e011c83a48cb83664edc023881f131e3614673841d081e4c2406080c3018e03bc0788e1d1b0e1a3c01382730cf22d5cab985c103de555c82e8533073e34cc575817d122a533c4654ce7903e263c6c281b30baa4edc02382910056109c04e8deb067e339a6f5c02b01a61a0481b953a99cf011c148802b04e2339c67cc6ab2931339e023829104e209cc13e88a71a6621ec6f5498f83664edc02388a7014e026c14682f71dfa19fc285898f081e361c02e8e3f1199263e0d993b705ee026c053828d1dfa19fc28586630baa222413e8047114e4a9c213929907e638fc43d957b0b2612dc4c7887b1ebe340a4c7cce71a1a33744c78cf89ebf4fdc93d8b8f26524c8240fc1b3276e011c2b4841d0a6a207c6c293090186031c078868f0cf22d5caab8291004e07bc54e9274903f15a429a840f083a06cc2ea93b7008e026c14682f711123bf433f8b57103d3d7636a8f4b911e1ad277ec68f0a16034c26e86171f8e0ad240fd3b7051a026c340867f103e52fcab4856e918323fcab8481fa76e0bdc04d867f0d02198c146854f04fa2a742b792752ad20084064939711aa22a49e888c103de1afc9fb8f0f103d38661ed956e972b2e546538bfa917b2f6ca348d6090c70ef45ee4855a05e032c34241b383660b8c6c2804710aa107498480c3018e03c434786632702175c8f285f326fe09f414885172052218c94f82091aed218e17180470a6a555c0e4854f0d7e022445e8e1918fa330c1de86f1108a21d44318a2c9c33153c35f9055109e21343c98fe50de233de66f83bd19e343bc8804cdf949e18c4625c627189530f6019806a917b2ac46d09055109e1dfc3c988bd065a0bd4318866119bd22f65c390ef187921560d982e3008e4a9c8f28855064e03c4056833f081a032c0698303063a0c6418d8449117a09f42b482e31b0a11244538e3f011221ec6818d010d822a3c82a884f0efe1fb417a8f4b0cb6149c2878cf0917b12942f992830d621aa445e839b0ad221ec3ebcfbb1f0e3eb47d983ef0bf219043eb485583660b8c6c2868f008e4a9c8f29381015a10349c288a729823bf470c827d19ee153c71f8d01155a4bac5478855293a0b646234cf785c6011c13e9381015a10349c28663254e361445385691c7e340436e80890d6e1b049fb90550b52213c3bf87ed151e4fe47a588350a4e196c286859319ed3d2e37382f519260cb45394f0f99260ef49904e19914e17cc94186af0d6221ec2b48e19073e0e6c09d816f1706081c0904efd85c6011c95391e5270202b420693851b0a229c2b48e3f1a0529b65218a59077629b2776ca45227e28ca774cac91a7a33545ed8ac31b1a1af47f94edfa0ba533a767cc7d077a330a722c28321dd38a665683bd18cd389e1c98e2582361ad2553d3f9154d387606280c307bd386e447838e9c333e4c7a382e51f0d2d465b982d917ad2b266d882d9191906ce02381b31b0a2b2407880ad067e107420680d31c31285e5a88631142d386622488a729122c3a6edc45527752c3e5848a090c4e2c3245ec8bd072e0e7c08b926e959306cc6c2868f0cc6376c95384bf09ce192c9bf85f30a2e09f498480c501860f7c0238291004e09c481486bf15921b5a50bc625142d2b266fe8c9d1592050ca9a4ac9a0aa213c42687931fca2c3c3788af121de0ef45644dfd961a2d465a8862914352c3e5878b589bb706cc6c2868f008e47949c080ad083a376a6f5c39b113a280c5028ca71435376e6c28047114e37ac2f982910056376a6f5cd85114e17646edd3850ad238fc583488f869e223a69cc05b019634e26c2c047232135e611e81c495d73c3482d8f8715d63e92690c39b170705bc0df41b397060bdc2f881b3254e22249428b56911322243274a9d8b76145cabd498f8cb2263a447c3510059223626f850a83672e0c8f285f105ee0a3404d80a7008e391420781b30a363f6c81780cb27d215e6342868e836709f4023844b2af606cc1cf856f1b0e016402d80cb019a21fc3429524836755ec2c9844b008e229c0f8817f028614dc2a78d7927d2142c270802d01a6034415b83df0366536c10781a11bd60e3444e8a9d1c3a22320d9c54f0b260e6c0d381b303720d8c1a881c90d6a1afc2bc8dfd1a42376c70c86ed198a223c70d82d11b09386e7ae85431dbd38667a58f5a9bfb2ac470e8a9c9bb7348470f82d11ec934861638dda911f27f47f18d208af315e44478aab0bf23f2c7bc4d798a9e05fcabd844b114e07c43478f111af22274448802d29b6083c12881a1235e3b3c1c6888d1bd6))))) (q (q (q (ReplayFast.packedGroup 6 0x211c415904b2a5643bc6424991957e32241de8e36917b0bb445e8129168e25867e28cc3122b31f45e3888b1b3923f66aa85a31a5922f617694bf0366175c8f285f308fa4a9424a848f04fa2ef432786790cfa23f45ed8d611d9a22f46c68123025e072410688b712c123f633188fd19863c946bb48fd875e0ed41dc81c925f223f448a939f195a1fac65d491595261fac55248fd96561fac59e48a19f0e3e4c1738e8891234e0434747d7a97a4f4447e8f968e4f52f4450910f11211b6e6ab85a31a5d182e11f83b085db1f5c0d982ed11aa1c9c9db85d50db610342108bbd052209c448a84c309fe4024aa58cf9052209c46f982991a66182c2b4839b1b5d24569db86db08420a441388bbd1be609f420685d511aa207425d8cf928324b14305839b172a15a47d684551f6d1c9e92b82ed8fae06cc17693b70baa1b6c2068421052209c439384c309fe40242b49499206e4ef46d74727a76e1b6c210829104e212945de840d0baa12ec40e8cf90cc64b1435a93f717360e6c305856904563e1c7b78fad1f263a247db8085061e014c264845501ba1c9a176c91524f6213c3c9899102521f5c0d9856905da09f467b927b10ae1efc4268fe5109e1e4c5cd8e772a3d263e1de8af08af32d4c2bc4915942e24544c7482f905e2f22176c2ed1f023a0c1758f3c905f20bc63f4e779736550449e90ef28c10bb673b82e505da3a0273bce7705ce3ce2690c3bd074d292e3768f52949329242d18a4a97b348cc2cb4b0f8422446c10949918fae06cc2eb91e50be60fd4952827d1be62ef425d84950d1e198c33c938513220ee41d787f527ee15a458782111e1e22e471f4b0f83de030c2bf8e3f1e1d26465cd87f4835f06bc1cf482f905e43ba416c49d0bb24a923ebce9b036626449049257132206cc41684c301fe0cfc1819191025216fc804840d29823f2c79384a5064e49ec42788570efe1e4c3df83eb07ce090c1e383bd161e15a43eb839f1a4205fc941928504fa1b9c17a91f106c22db2416d25f105a41543618d0b0c622af2416d25f1d3646441fa84a308fa04a4a608f2713220c9c0d9884f10ae1e4c41687bf07d6090c91e827d17b243bc643862518a12f665ba8bd517b22b6c2e782d924f9497e74d83f52322128c09494c11e4e264419381b324f6215c3df83eb048648f413e925ea50b1b0436e86b721fa196c63d4b0f942e2c3a92fd27b10ae1efc4278793042a048c1f38361267d48f694181db04213c9e4c88e9b03663c9c904d3b7081a108414882712a961a2c26193b708420a44138868910393c9e662919102523c9a678ccf11ec9448634684c293233a6c8c89075064e06cc36d944d24124a6491e824322420fac3de885113224152890d12124f548f60948211042a04440f785930b5248f492bcd030c62189455e523da4f61b049fb884d1fca545c3ca5209a3221b6c0948cc51e4f49ec427879316fa3d9479390ee9a4b076c6924e9b81a63a6a8c8c5d70d12193a8a9c31d0c9d44fe2eb912d8cf2193a36dc6db276d22e602088b896a7030c5a95125846a05da880ca8f0aba425667e862714e541d606790949fe7387491f4fcba702482274dc0c7067d2ef61398bbc9be7009c92f4c1b98e60f2c60d4de19be63ab46f081871d3536366b087eb1b193b6e08281669c0b19ec9be4df39c0a37cc0c68eda9c0b06040c18e049f8b2d1c5578283178d3f06aa8945696a32d4456c4fbf8c820b727cec40109353e6e11d93669113175c4444d77a5f221d43df8d77198523fe47f947927ce334a7ccccc3078630826bbcd77168d3e5e45088912a8252f2383c70706b534861cf813b1a412cee331864e96732cec3328b389f131af4a3b4917a83e245a7bec38f034e0e5a7bdc31f056d3de619186849eeb041c90091251da13d9661c862518653d8e0e9820f045e0482564cac916b13d86366929a9ebf150c6ea4f29991a0eec6184f2794c60a0c57e4d219a420e7a792c3bd18f93bce1de83e89d7f0f0c5ef4e37aa824acc8774e359eea3e6471b8f2910b23bca6f5c3a3121935deaa08aae99cf3e947dc86ed1f752c1628f81db12d22bae0e6859892d3164c2ca849d03b640ba40fd4f522a64a6a298c1d70b2906ce02381b3103e1074207853110aa2bac0948d85261219e44b44aeba76e026c14682f71dfa1a0433f83b5160a075406a86d5272d21563569397298d14c640f840f083a06cc29881292612030c06388550936479242ac1dd0a2e35da298c81f03662ccc29895130c3514c60d98b330136207c207841d008e14c414682f710aa1a3c9f4850b298e3f6c575485590aa0ed41d78b0503b20f54817868490ab0d5442a94c68a6306cc04d881f081e107402385f30d5e1ac435485db15d6142c17c83b5075e0cec34481d524320f8415b853107252bae066902f1413361c09f81d90242083c0d094fa8a63011c1cf844b0a6253046c34531828614c4a60955e903f06cc40f85d5276e4a9c02391e50252029c04d828d05ee109c94c8efd07e64b1c3408b05056a542a4c7ca17141124563138b08903f06cc40f8129254e479240fc1b3008e029c21383f7254e026c2ec85f305ee246448a827d07e600ac821898f0a161a1c44680d301a2131415b881f22f60ebc1f083890ad221eca92481f914e07c41a692b70766081c104881f10f605f4a92481f913a) (q (ReplayFast.packedGroup 6 0x3342b893b7051a0064211840f10aa530439347518a2e146c0f745718ae200640d98751105e00840648d39073e2c3c0a181ef0a2e20b2417c0cd003206cc2078723084615c47ed802d027e084c08b882d105e22ee19d82fc905f52ec15b838c905b22fc1cf47518032233c06681b305fa0334207842303661c8c016813f042604740ed8215045a3f6c19e833b0d1a1a24a0786d70896557c35a85d709411c9e7ed8a0900591c8e2ed828d0be515c606688cf003206cc207842305fe0a34a6e4551a04e154200cc0cd03660bf4066857100321a342a8902726dd15c600c80cd276e0a3c21383f303660bf42a8c68d0d1254ea00cc0cd036600642a882ff0ae2231c17e828d051e503c3468889019208cc9b794cd081a3494251455180320e7c06681b305fe15c4463855105f91bbe11681ee8aa30334147807d05c606cc0f8930b0d12222441685508ae30854108811125c115462b886ef22021542377cf871f663dbc7448e311f760c3413586410e4509be2fe8a74803303340d982fd0dde06cc066801905fe404413e826f02fe0b8c0f8840d0e4d1bbe06681b30dde0bf2393c68d0ad221ec22587268ddf09bca5f817f019a0b8c0d981f120861bbc13e828f051a404421394cd25320fcc34686890ea215a443d87279c7e263ca978727105e340c58781c928dd1d4634683f3064e52fc48c8da12a5e22ec3a891670b7613ba45dc82f1f32475c6158bf90c5229023facf2919a909be066826f03660bf2137c0cd036609bc00c82ff051a0a3c0bf840d0896404413e82e303e215a443d868d131e4dbc71f8b0f08fa2a3c0e487eb0fea076c01688d5115252f4a3788ba8feb1fd46488c4528de2e324b0c4ff26a900660bf80cd03662ccc2b4887b0dde0bf417181f10d1a263c00c936e8ddf06cc17f80cc803300649ea8b0e84df05fc06682e3036607c44b082ff051e15a443d888905fa4044346898f253221ec2b4827d208617c421392a507e638fc68186c124f6213c42687931fca09bc2c985a90dde41c467883bd1896294a137c4b704dd25860bf80cd05c606cc0f8856910f60bfc4b082fd131f40449858e31267a0b247b74961819a06cc43d82ff161e077425b839b069a0a3c91486bf20aa213c3f68a8f0a4e4fe42878d670c4a33aa48ac02d03b2537a3ebce851ece38ac16492da8de707bc064802c8c8f04ec8bf4299a72e3f6a066c0cd0c8e103c20e93b7009a09f42ea8299052209c489686f3153a04a44fe896111b2330c3eb8915154925862a79499299e1aac939493d877a525c877457985b20bc2066c98f019a368455886311a0503360668579127a25822bcc6470af2145c06681b323ca125c49e8cc3167a08448838594967b072463e8bc71f8a51ba49ec5790c8e0a642a78b3d253d191e43d82988af3033414c8ae7127a191c211840f0a9e3b7c2bc86af0bb614dc6c3814310fd15e657385f31be607bc06780d120ea15e259ec143299d24f69759101127a37f2066c0cd131f0a6420e887a819b06cc4c781dd0199263e10882130252012c8f283f5084e263c82e93a2819b0a64094887b131e4794066937c95934e9c70093a91bb92a9656c8b1f15ee2cf435e90ef0b3e40aa3ebccd516b22b0c5ed8c8d15920cb4141921d1c89191e46c8dfd0c8e1f5c1de8aa505da2efc5e98ba317aa2f5a552ca8515762afc5528bd58906421a3ebcc7318b6167c3eb46478dba334c5c28ccf1876329465d82d90d7a1994241859f0c8d294e5298a5491430d14690482f9932333c3148a6a8e4f3214627862914ad0bb61418e3685330bb414c8727227e1bcc09493b704fa107454e882f1dd22d62417c8e30d6e3f8c34a8bc885331c9c14c82ed1692368420e88e3105e145c37988a096731b8c36f8c8a905f1adc4fe8fe321fa1b0c5ea8abd05061a5214cc72705da235420e8423131e2ce46d085170bae23542f98df3177a0a6435f882f20a9310e5d290ef18b920be4278793105d2ce6176841d15cd20ae37086e318e91c9e1768727276e175420e827d225a1bcc4158a9d8a2e228693a859904722a7474d85c2905704a44158cc3122a2d1a415c1290dba49ec360884f10ae1e4c3df8c4310562ce41de90ef11412ce635b899121fa27ce638859f18a92646330865b18b120ae93d884f0f262bc48778ad28e4f0bb420e87268faf1b746448a5716e6316c63986bd0506120c41547278e4e04a43eb896192c237f249ecfc512291f5e1768423081e1c9c094927b109a215c7f287bf0fae264449e851724ea16642d481db27ee41c401685db2a2e4fdc93d884f0f2604a44bf8f6513e643ba49ed27b10ae1efc4268fe5109e1e9c3c9812918862ce466f83bd2a820f9c49e90ef05ca477259cc6b715e20ef45cd8b3922123f02621c6b71ad22bf4a2b8a178cc2196c65149918e4e0bb4379c6f316ad1c9e176841d0e4e0bb4a5f898f1986175c573851718fa2f1c7e283bd28de43bc0e487910c9e16547f286630b521bd2393c2ed083a1c9c8f248bd949a18c462148a1aa822892393d27b10ae1efc0d982ed0e4e1f5c45e85d715ce125c327867d0d12264494f88a102860e7a4c8c535042a22dc2b74727931e4794066872726fa090c0ee8210931f108c20794c72aca2b9a45ec5d715fa2b9c327866327ee2e6c2d49445131d0bb617688bd1b4120ae4c8865b07ba) (ReplayFast.packedGroup 6 0x26d29afc02d03ca537a9aac5d700520d5432791e5076a139c0f2849a8b0b0be417f80f101550d1e1de85851de504961a3812506b9407e191864e95a7163c80f46a3944a2f041428ad283fb07f43518b40a143428454c534b8f861ff299fcb13087541b68368e18a67b1c3c0345339813e0c02993c4c11e254c961138edaa643186c2c9531d93de04d46aa495b8ac2256a4edc9db025e265a98bc0f301da11ea5f1cbe312bd3f8e0758fe2a6231b541cb43a9868a0b641d452f98b4a415a970c6df0b9630aa96dc6e31ff91006200858b09454b1e464802ca56f0e3c1c9823b1c4e05da518c4ed14614a9e24a9446a50b13b427292488c1708e4305527d911e54fa6f7c04f00a201546f74d97804600749554333a18e0b2c1994af3820a086c6cb48cf8076233a563caf3158e0a1c503525787960d241d2512d8a264c9a77fc5dd2259399692b8eff1cc949e608881150b29497e33c9248a4af07e4732524d9f3e17f47b34cd186260aaa61cc6ab26712fae6688c3907962faa923c4d72891491606c806ca47b08740748730a46f137422650f19fae0eec8784f3b9e760b341618f589e773cec1638f329d5b4e749a54ea19d423962754c01f00f53a9672f8ea503ea3ab2750cea903ea3a82732ce6d03e6399290ec26b09ae2d6277fc1f71dfd482655b8a2d0512286a5e7c283050a2f3a562cac516c60a0c5724ac5850e0a1456250c7806a431a8fec2d100e1471601a806aa2ff4eac0c981871ddd454615d82b706f641ca89cc031011914962cf8524a26304340b35125821a073a88dc4e50b1e4df2884c4e526f944062b981e8a1fb0fe42144333a2720cca863c2cb00d142ce16490af8bfa1be2843c53d0ac942062338446a0bf0fbc2678436a0bb00c4035504d89b651327e5c01b1f9541161a483a6a05708e40f35023847a05ea7f1c30b210231d27e5c02908513f160c08e549f830c1419c4f9981f248da7cbc22f04b93e06074824c9eeb433c13d4f65a4f208bc1074f53822e44925dac0f504b92c8627183fb089d2c7e93284371637003c00a9134963333144f8824712bd12ce2cc84b30b292c4e5da86709623136433b436d80a2014c1b64aef86420aea566c1350b4a532a384c7092789282e42693c492eb3d945898b1f159a282c313862d0c622c6c58c8b030baa4edc20b827d16222c847a98cdf24f6169442789750f2604a48778aee9ecb2c4c58f85570aa62c0c5888a0b0c5a105c58c4f558d5e16542cc840303993d4e8968b1a9e9b4c443ca4f4b89ca126a407c5b7039e1d1c4074f3d98ee0f2c60e4f398bba1852794c4990b253c9e02694cc9e4b050ca874cdf8aa6337c93d4f0f80b2537c08b802c9e0f1b3440f4efd8afa3c22774c30728553b7e366904d10793b4611681e69d5f013c8a84e83a0e60ae243fc033020e07cc07081cf10fe01aa740c2290a763b6a73bc0f900ae08fc4d74e3787f640f496b85dd089d386626783ef0869381e23391e09bfb087c8d04df58442059a6eac22923891c6e9b6871b10c136be23c80f9111933ae67587ba9b1b038c0364d898d8a4cd26bbce0710c237d26b3c0e110c200cca134d398bba193a690c1dd145133de7d685fd1edd145608285150a9133c626b826316b133ae3d388f4991704d499748fb8286517247ac345074d239e7b488e18a863dc246ec6e3068a1c02466d2cd00d9225644a88cd11e9235e1a683ae919b4f44466862d1916239c46e88fb0826500447088d724f6168c66fc84f0fda4eb2651c05d00b6016464bc6d50aa21ac41cb4c919702193a645c62d082e239a644c689060132163078f1098eb0c2ca274c7384463b4259ec18116791bae37591fc98b308fc8114c4b81b64932415c6dd10552ce636e8b38988b1af4a644c3b821e4d82615c6bd27fd16ae02885aa98370c5c8984bf980a242ca5ebc21920bd2f5610e92469777020c8574b8d80a24ee25acc603218e4e2259ec21b1db5216e0c3939308ae40c442d8013000a4912587c0831ba92a9601f9066953b1ae45dd4a8fa64a0d146c44a538bbe40da525c13521e529162d1904494670d14095933694630c749794a09a63a3bca4cacebd1c62060c777498f808201f2106c04700960832493c3770d69245e1dd83e691ff0d141de870691ab1aac3568120919f03b405648b9a99a1662459cf071d5e3d340668f391ea608947ba48a98d621aa41c8487f8e8e1c42417c6c1122d20b630686b48faf0ef44934727847e0f7a2b8cce10b46335a2a8c6d50c310a66a6387268367265461040cd9e9a292c7aa40198032107441780cd0ae24edc146827d0032108c20781b3053215443eb85351b0e22a4a5f93d110fe329c69c88b28faf084c10a822d04ba0cf417e45518366033400c857108464edc1468299105e103c2ea85511a721b547ed8f4a8aa315c400c80cd0366050c10a88b90426108c9db828d053209f495d81c30a9e154445494bf27a2329c4594551803203340d98143042a084c2b893b7051a108c207802d03b6154433f8681116d154600c85bb0ae203340d98143042a22e421193b7051a0a6410992bb0386153c41783db04a607240bf827d05c607c477e8327227e41ec2a887d71c32090c41688cf24f618c442b8f0f0f7e4f9c1f58c96919f23fc60d482d948a2874518946f14650a661cf839b02861b5414c882c905f))) (q (ReplayFast.packedGroup 6 0x170aad7c0f71ca656bc16382cd1c9e56c672a90a71c9956be07a8e4b00ea11c472f8189122556b6009801502ce1cfc15355ab8f921f2c818908902ce004415355a99ffe3972ad3c05701ee0352ad2c3a12b4707c40f355a1843a0c2440c5595810a0c3c8664e1b9c365674aca959f833e3952acec1a71ca9386e0d28e1aab370c34728508d89c2170a70dc19d1c3639748468e5707020e24ac88e5909ae39dc1918e62ab230ff47ff4e1b8346016426484c7099a396472d8e6307f62c8481395910daa183c0398e1aab2b370c0e383791c9e0b24aca5599a5ce565e26484cb1cb248bc73055959b8605fc1b180b5098a397c0e3837d06e20dd472b908d1cba13242308e5900e23d3c38785f52b294236725908d01fe03e47298dc3038e0f941bc8e4f058a298a846c17100b205fc1b18e5f190e370c0e3837906fa0dc4727908d1cb20ff423391d8ab2b426c668508d816a02f4262845b09ae398c06a831d1ca2394c13582c5054a4234038559387f63ffaac8c4c50992132c2668e591cc2398c1fd903700ea47e2ac7ce5506f2393a965d17b2595563602d90c700d23934017827122f600b2ac5ce552b130de47235587822e05da893c21f043608647308e471c92045ca348e5f034a449aac2d4011ca9560e3ef90e2ab0351a472f557f8082114c72f84512a1601f2abed5651ca603ac165803500da1c643f484c52ad155ee0be8e46aaf309c417f5577aaea0074235807aaaeb031c235802b206d55ce81b80c700f54a2e8fc928a9cef135473b8e60aae308c4a07473d845e1cf2ab7c0e500d9405e02090171ca955a607584f8aacb115c2298dc3202a397a897c2e5225d557e1bc8e54aa7301bc16482cf1c9e49a47265535834a1cb2a92c45108aa54923bdc3110ef554be35986ab0bea17e47a78e58aa4f0dcc72a5525a04e3962a8fc3ef1cb2545e23593e8a78302149e0550f842e087c9198e60a67b0aac85a909b00064cf25acc0f916b211442bf4b59862a135c30182c72a1e20dc338863b29922d641f79513a09a396aa87c60309ae43248708437002a4e22a85c1bb1ca953ee0758315058a115c923504d89764132a6ec2331cc1536e073821f29a139de2648e771cb9530672890b10ede1edc338863b0c82396c337c58f207918de05885fb058e42c43b787b70c6e1904a608e5a8c6f0ee42fd830723ce19bc26b84cd09b2134c72c8e5d1cb653241fd85fb058e0c1c15386371ffe370a31bc76f105218dc83888750f7e43843c4833907d21dbc84d88290e1e18dc8fe8193104153462fd82c721960c1c89a94c984d63942a24c5fb24565122a60c0bb139a52fe2fd82c7060e3944858876f0f6e19c431d84bb145548ae001800d2455502604384c722d148be11984e90b85457e72392e922bd403e252900f1cae088c9ea8e48a01f139405880b9042e3de41ef863b074213d4728922f0fc13b5e1658e4c98eb132402a84551dae403c63a82d1058e0b346e18e551c9e39348be90a71c96395c10e94bf257e003ca0454bf9dae403c63a82cd1c9a0b446e18e5522fa392c1638e4f214e395c10e80eb0616132402a90c9219a432e0428e50a01f403c16882c7059a370c72a8e4f1c9a45f48538e4b07ca395a807c5f908aa03ac26490cb201e10da949d00f0875432e07584550992508c00a8009061603ac76b833505c617e422a90dd21c2209c03682a70c6a370c72785e70082432c726920b85ca394276bc45501d61324908878e9d3f3954732c1a3034e370c22d8e5e99570b0c726920b1ca9321e0d18e5498c74a4c47a45afaa824acc2d741538a6e49cc0a94c299cca3a7a5f5ccab077a318a5f0cbeb190e0eec616493f985233341dd8c8292772fac1e183bd17c124c63eb893b127d1f5e3eb893091833c8c700818b1dad1fd646087f49d7f3afc5f494bd879630da86dc0e121b532b665689bf026a2e12a54c3a305c152760c38168a92f13ac642860f0056113aa3bc21b0a7a05a2a34c4c908a613e2a30c01f08913ac60428eb0a8bb00740555457809a10b288bc0d9222d05460218150a89f012c0a85449862a50c61649168a42b039490a541f850e2aba9cdc4eb089d3ce62a98cee9e2f05b40904f0189b242aa73cc6791e71383685b8b8d1bff004c21a4dcb9b960b241618e0c9b973ccc1678e1493af3bfca1d4993876a08dc1d74907920e275c0978992925324a46e582c71b9124a616482d11cf11f5e3eb8928924b3c5c6ff490b921624944cc4e0f85860b247074e0b9c16244a75fc3bd1d7d382e531824712d51fe69cd87f9058e3762704d41f1e023824a0f8f011c15218e1e18862a857303c63483bb195d507e16682cf0586384a704c2c71c11506632e8834a80303dc0dd807ea7ff03dc9f4c04100f54f4695284249a77196469d53bd8d6e3ff259fc6c5167d4be628785530a513f5e09a92f89d4b3f748288fd69cd739ac75253bb8d8221729dcc39f07213ab6756906a9d630c3c5fc47f985920b44758454d8ff21532798c2d921e128261a28a089e030b2416882cf1e613a860fa87069d0f3c047434e679cce3a829d5c6ad28614ea625484f4a74f07d4126500380aa037c8015173a19210da436c86d22e64dd29d1c02b00520d5a9cfc6df0cb2169c41a5397936a1694630502b805214742cc902b0b254e4e18d83b5046e03529b0cc710b42) (q (ReplayFast.packedGroup 6 0x49a498594bf06f60dbc1b185f50c0e396435a845d2516398411c8e49072a1d0c81887cd0e2a4b2c035851f0012214c21b8e5d099e4b52200d085113e398c6e180e11cae085c06880cf009e431c1b1907b1c9a00d457782b500d217d4306860f04c2394438790dd20e6396418795950ee2496426a8e5b1cc2100411c863b29523922863cdc301c2085c06890c71c9a00d48ae80691c921c3c11c87391cc252742a1853b237756fc72c50c7913e398c6e180e11cae52fc72c845d251601c4730870f04721ce4846c3951c9142166e180e11cae085c0678e5306120f94168833306c646ec86043339b86395c1f2830901c249a4726920b0665227e6e180e11cae085c06791e7211a392411c8e610dda227c72982d1210a43441b1878924d243748638e4c913f370c070908d1c9208e473091e71cae033c064889f059e393472a827124d24a2c985837b06de396430486b5023e4b2a44fce6109b2227c1b1907b1c9a42ae86590aa913f395c73086ed09b2038410b90c1102a306c2fa930b113e42ac726508581c20f94168908507a152fe067860f26094a2e070821708ba150c26a87c710b60c5c1848e5d1cc61a2c729508da3ce085c6e18083211a39642fc84d708ba1bfc94582cf04e23932846c24302aa0724120808323ce03443318dc3297e00ac13c82711c9a113c1678611215641cc269908d1cb552fe8f38dc3251613342698e5d1cb60fec0688467206d4a2e0868083042e033c39551e7862239428d9c363056918de02e80d506060c7c18d8e511c9e394c042826b23660a9c07193910ede18dc3db846323ce397432094bf1cb53e6e26284dd1cba118c07284f89e030ac430786111cc6057c8398dc31e023e6c7234f0184e2393401a82cf1ca20c44042831f00462e3406a84c509d213747308e5d0452118c0728eae971b08c411f8e4b1e0239820afc01d00f6577c00e807b08a242647288e63062202141588271063e009c2fa84d702be10ec5c695e31c8d2e363e4903102fe405c725821b171a059c07380e925a2394c72e82370a0245820afc0272bc6391c0af8543047e3982846c64f0801057e7268e470a7a397c2a18e6104c2008c00e80d509be139472e8e5b02be370ca85909882bf0fbc02a803522aa1c0c3e2815f0df50c3672882711c9a008c186860f0f1e4a2c72c430d9ca209c4726802b00464e6c72c85431cc213b48fc823f061a441c8468100abdb39441388e4d0056008c1888e632bd247e473085431cb257ae307939aabd30c4473183051ca61e3c18655e3847605f2ac0d5811ca13ac618483171d61560618283111d63394c73180ff09c24582137c36300aa13240728eb10e1e437484d826f1c8e50d472783731cae578c728543588ba0b242fe943484df017c758870f0f865604278845d08620de40d38e4f08f60b241374eb188ae03940bf91fd00e2471472982c91c9a393c138907b06f23ac4723558182fe13246e180e50bea115c02a885322aa10ec00780090026396c035870f0e321ce43a287e92b02391c2a195e71cc2058c272881909ea129488485730b1e170c724823f03a20f2472b558182fe370c22b80e50bea214c004806b0e321fa40d39580abcf05fc29e81651cbe086c0dc8e4aabcb13947304eb181ca0c6422a805b02fe13241b1837306f60dbc15b8e570bea089c7588e4d238a1c3c3e1873910a6004c0b24eb1844e4b2c0818eb11ca1578e1139594abc3391c80b80f70082426403d946d01ee01ec84c817f06c606ec72f9009202e392c72e95dd2bbf11ac72c55dd81d251dcaedd4690fd21d0aaecc2b5004e05e2aebd56f059e393472a837920f5575607d9184a00b016c1c186b522f6046c7ed85209d5311bc7549004aba7010484c55d1a0123972ae7c451089946ce2fe85fb1cb246cc73155cd8bea394418c8e530642398c0288303260e205433a80d3019e1bb4ae155cb9ca2021418c8e530642398c028830301a6033c07584cd0e621ca43db87470ce219d432086ed1cb639842e285730b1e392496895c987460742ae2c22700a20d9c9d290cd21b2438400882aca74b002c00693a4a6e70ab439f9372865f134c197525584360874893ce47070a395a3c7c0850c1e396402a80d7018e030c06292551b8603e407a95a71cba392c72984c9060a0b941668ff5066a1e3c3f49126a4ab183c72c80d7006a1174167806d0e1e1c5c92a878d1ca6570618282e50669495607f8e5d24aa13242668e590c1e398a92ac0fb1c9603fc72e80d701861ce43e180350bea0214ae08e5924aa214c00995c501720c3c1888e571cc6181c30695c71c8e061c2a181651cc20d8c47855c7870a05f4712c1191c49571602790ab1032391c10c821d1c92395c1c292baab8303fc72e80c7006a118cab787190fd25074adfd25d1cbd0c3607f8e5d2b7e035c07b8dc301fe397407d8e4b061a393c06295c51cb2570415b55c581f6392c07b8dc301fe397406b80c70186216c2a195c38b863982ae0c02b018e113aadfc4c7099244f672d8b211cb10c36042818704360c34160913d21564ecc1b184cb099a395c73088f11cc556f60bf81872b7705d472355b9860a0b948d49110aafb150cabd51938452089410f8e471c92392c8c9957d1b854036265900cab6f114406b8e5d25ce03e42368e4b1b86397c0c991fcab6b133472e55b3847e) (ReplayFast.packedGroup 6 0x391c84e8e4882bf08c411d82371c96423472340c982be03246e1955f1c1903260af80cf019205fc85d8e54819303240af822f1c960384027823d1cc208ec72b8911042e033c034871721ba1e3417d82b504e23944726913b2b2a394c26c84cb1cc60c363458e5c85f7557c0af40c982be033c06480351c9a09c415b82b50daa0e0c0b992ca82bf244472382fb1cc60f446e1830d00ca057c20043d181860f4472c8deb113d0f4670682fb1c8e01440679577056e578436a86091ca63954731830b202e392c07383631222085c1b9836f1cae1ad41f290d10f0a1ebc93183d11cb61bb4730858b0b75227e7068363202e392c17d8e631c8e578472980e7113e10e6a938e56861b0bec7318e471222085c6e18065080203841868e5f28064bec818871508ca01c217dce471222030c06782fb056a10e464283631cb237ac6e181871c9608b411982311c924b447308e57183637526f5c17f2ba50bee061801d05f64264a85908485f7370c6f58e4b05f653726f5cdc31c8e090c0c3830d1cbe06fc6f542fb84e2393401a8e51010a09dc48882171c9608b41188e49076e395c1d1830f05f61a2c72e846301ca132c75742fb9ca2393472982fb05ca281a60dc73b0e8643143e68c1b04c209c47268e5105b60b8c172904f1ca5306e15b8c850bea396426a845d218d100672582311cae08cc730822d1c9224440678401056e0ad421c85f506c6398c84e8741102a306a200ce4b0462395c1168e49122209dc72883b70746293a186cdc3122203840c3915d1cc610e41388e4d006a01a438787390802085c11b830d25a2059a8aecdc3030e0384488821718e6057c8ae8003000a479c5fc515d830e24440af80e1042e4574034800b26194576032804f1222085c070815f22ba42a47248317046e395aa01cdc31cbe29ec29d949d1cc1484606880c308e2500c03d508582fe383480b891103820dbc1bd90852aee10e4af095910d1d421672f8e471222421472c4e0d9222033c15a82770186007484c95771cb238347238e550376397c842c53d15313836728823b046a08f40d28e571c920edc7308e5f074614e452649118186033c7068e47210a244490882b5003a321e6439098a4233834ac550859c1a391c06180cf02fe42146e19099003a557c15a50859c1a391c0678e5524160de49344e0d819e38341b1952f1b862444032818700ce398c725920b045a08cc138930525a2398464285f51cb237542a184d51e031d0c3e6843a9c1b030c06782b5003a09c4706817f2132482c6e14e0d9ca2021406782b5003a0aec02880c31222405c03d8e4b08a23834307846f1e02398c72e8e570622133407492112479383606782b5003a030c488807b08a2405c72590991ca202141388e4d057617d410b8e59210a0b3472a8e530376397c29e868b1cba03a4264843b1c1a1f2418790311cae059c11b92d0a10b396406782b5003a030c488807b08a2405c72590991ca2021410b8e6309ae0c4472a81bb210a397aa97c0c306c6055480b8e4b2bc2394c1668e551c9a00fc2bf909902fe06ec72f846b20123964aee8e5ca97f0e6c72a49119b86085c067949d059e39847268e5524d24c141bc837306de0d8c1bd8e471cae1004725822d1c924b4484e8eff1ca21cec3a083a30e8e1ed49ba81d1229e396c2b985051cc510e606782b7190a396415a83630bea085c4888439270e370c22e949d1cc21354aaf8e470a86431ca54d03302d1527611e823f0466391c2008e4a8873033c15a81711c8e10e42a18e61047e08cc725950b080110e606782b502e2391c1b182b70bea085c0b4874320621f3438a950b1b86117403780090871244606782b7190a396415a83630bea085c72f8459122205c4723853d02d21d0c81887cd0e2a10e421d8009099201bc72e928ba012370a488ce5f01864a2c4888e61047a08cc7238e4b2ba61002488cc851cb214e4488528b9cbe08ec11f8e471cc214ec4884deb9b86085c1388e4d006a482c6f58e57046208ec11b823f1c96391c9688e6101c214ec034908f02cd37ae6e182712416394413b83b92516392c1168e49076e37aa945ce51061e0ee46e18271241602147268035009e085c07090a92516398411e84011c8d4a2e26a94971cb1482e1678e4c94f7397c9748193045e392a032ca7b1c9608bc97480651ca929ee0c98e551cbe0196639817f019e29ec72780651c8e42ee1bc95d898e7135c26684d31cb2397472d8b8d88da409a53dc5fb05920c5410b8a7b1c8e08bc72580e12892114422e84631cb2111c72e4a7b862a061c72582330462398472b836705561dbc3db8c1a80cb061c72582311cae08cc73086ed09b239540aa92e900a231cc07280651cba2e3485d88372192431c0318a7b08da3962863c543087531ce1188e57062e08cc73086ed09b208b47248083042e033c05f87310f661edc33a85f505760d8c6398e50a17708c472b83170466398437684d90cea2e3606880cf0bea54bc8a8415f8cc60d8c06180cf056a0aec1388e511c9a021418890bb171a057c6e150bb86c639441888085019e0ad400e821701863954200909900f655dc0dd84511cb2397c26b90858a7a383407495d0913f085c18b84d7113e150c73082391c924b440418bf8913f432c85d44019b86038472b80cf0192227c731908508020b3c7268e5504e2)))) (q (q (ReplayFast.packedGroup 6 0x1e3c2fa84e71cb613b473084eb1cb24a2c181810300ca39441878e5707c645941b192fba4a2391a3c7d28b06060084013806501aa39441878e57056e1e3cad852d1856e20b6303882ca5271714730528bab36393a931c229044a087c7238e491c96045c032959f02ed484610f900c9f3717ec18a82c9054e1dbc3f48f9aa3cf1904728519f8daa0ac430a4023804e0194abd84cd053e17d4015805100463944042831121ea206440a87df0ce218ec3208e5b09c61274252952509e9008e01182290436089c7308e4b1cae13a497b515d862a150c3019372a277133426b8e5d10be396288ac1870436040c00292d12b46467a874c30f1ca1423e11390dd00a20a7c85d400b844e014414f818720c6423c38790dd0e7205940058fc51cc6525c72c84c921775654728508f853e4236231806aa0c7089c028829f00060024002803502ca39343a190b926161f342fa88531cb2183c7318fc5899a0c5c8664d8d858a36327dfc43721921f8c8714df582fe09726f5c4eb00ca334618e95a6990b0c8c53dc06507c1244618e90e89077038427dc19300d510063b7909b0f9a1c3c21b800900dd0f460d090d285f720ec72a42a386223efa0afc08505ca3fd2064c06506060c2cad38e52816f0b0c1638e4d2022394a03fd0891e0901960328dc3016e114406193e880cb02dc0328e5d00fe396406884612b7d02de0328e5d053e032472780b7099639840af8dc3059232120afc0651cba02dc2638e5b00fe39640af8e5f08e2409a0afc0c91c9e019472e80b70996398411f8e57047a391c1198e4b04724b4403f8e59098e396c1fd84cd1cc60a7c0c4923b0e861fa427d84a5145619e49cd40b780ca397414f821702be0a8c72584011b86244472b823b046e08fc72392d11cc202dc1e88e5f0a76059c17d874287a310046e1950b08020f4205bc0b700ca397414f807f1cb203247278217018605fc0c48fc51cbe11c497694011c9a0afc729491180ca397414f815f0802370c05b82a31c9603247278053042e0c4c4888e47047a403473049118192393c02980651cba0a7c05b821706264334870807f1cb20d9c156801124222fe43d7c1891cbd02de0328e5d053e01fc72c80c91c9e03440438083016e396c72483fb046a08dc11c8e471cae3984ae2853b206e11c472f44018546392c0328e5d053e032472784010106000c0058e49046a08dc7238e57030e509c91d44018546392c0328e5d053e057c0648e4f042e0b2464291691cc20c4c72b90bb00e21c6417dc7e921c50a8e0328e5d053e057c0648e4f042e405c11682311b86392472b8083062650c214fc0e501d21eba0afc5f500fe39640af8dc308d601fc72c80d10899057e2fa807f1cb203440af82fb0899057e0648e4f06260a8c14f8e57217642140af42fb8192393c17d8e5f14f60b246fa80031bd50bee03f84691cb101fe0328e5d0192393c029821705f6391c11d8235047a08bc72b8e491cc2392c189808301d201fc6e1845720190ffe0358009086d01fe17d8e4707fe10040d2807e8803019472e82fb1c8e08f47308e5f08a614e467643ff80ca397417d8e47046a392404182170192393c029822f1c9603a411d8e57062608f4730845120190bee0328e5d09920324727821707fe397c2008e4b01d20bec2a18e61047e08e472b8e4925a20c4c1b3808317f205fc0c383d19b8611dc03fc0c300fd0bee0328e5d0802392c07484c90192393c02982170186216c6e189111cae08dc724808319a20f4458790cd219210ec22882fa87a333440328e5d0802392c26480e90192393c1838e5307a2114494943d180ca39742008e4b099203a442d8dc307fe0f42668c0c9183717f4727491180ca39742008e4b099203a40648e4f062617f4ae2440180ca397426480c91c9e405c11682330462370c7248e611cae03942a1906287ff019472e84c90192393c29e83ff1c96405c11682311b86392472b80e520c50ffe0328e5d01d2576c0c480c91c9e51dc2008c1a87a3561472f406580ca4a2a17dc17f00fd01960648e4f05920ffc0708e4b045e08b41188e471c92395c1b3806505f644543a09031000e422438a83d10bea3342032c3ff01c6394c032868b1cc50ffe48880c91c9e0b2410b83ff1cb217f422e8b1f0626395c85d8401210b423c03843ff8192393c1648911042e383472d8087210a42340328a7b1cc642ec72b913b1c8e524401483ff1ca944ee1898367216a17d48db50bb846208ec72581871c8d42367068e5b010e244406895bf1beb032472782c9190a39842328df4a10b383472d80870192393c1648c851cc22444228846d1cbe29ec6fac0710e1e437439c92fd1cae08ec11b8e471c9214ec9688df49c1b119c8134deb94f603247278053042e42a40418e49046a08dc6f54b8d85920c54a2449118192393c16480b5190a39842688e5b1222114425d8b52922302d46428e6109aa3964488870f09a2396c0388b8d14f532160648e4f042e08f411f82331c8e321472b4deba2be395a60dc3671cad244684d80c91c9e24442fa90b11ca1244605a80c91c9e085c60d8e571222398411e82331c8e3216a168e4a983708fc730891189a22c8472d489f81ce038c3d7ce4b202e370a200c217047608dc11f8e4725a24f8c730433986160ce21e8c06900de039422e8e5d0b7e396217dc22f045a) (q (ReplayFast.packedGroup 6 0xf8c081802904d60d9c1db87750f6243341709111079e0f4c31d832d0cde45bc730876b0b6640c49b143b7a1c246e478242db8206018c723822705b607441f180850ae61c4c1db8e4f06ce16ac7308029089e17d4782876b245e1ecc9258e4a8e2713a42718e610afa396a1dbc3e300c6391c1138051076e4c1c40a80290e26398c9ba85f50c124b5c72d86410ce11d361b182b8876f00a426283b70e27183c22743b7898a398c2698e371cb50b6e0318e47044e021402883e30e92429486e80bf052a393c16d83211cc6133472e8c73098a018c0148fff206e370c22892e923f90b6e26280290042019406a844f0c1e398c26695b7206d0a563a687b50ef21d24870826b06ce0b6c152832d234d018e01480631cc60edc3c5801b052a03140318e63063a394c1908e4f0faa0c8c72b889f07c639544868dc30eda05fc732819f00e21c4c725476d852a018c73183211c9e1db4728801b018a0c7472987d522de0d8c032817a921b068c84c47d5858a321c6e1476d852a018c73183211c9e014c08b8e490646395c72883a304d60c74729889f2046034c04183e3020600a43b390e1218a1d1c86682e103a2133c31d9032876f0a540318e630642393c728826b063a394c44f83231cae034c08b8e49023604641f185f52462396416387d50eda0a9a031c295121a394c18c8e511c9e491c3b380630bea42c465582c91b85018e9238767052a243472983191c9e014c08b8e490636395c72883a304d604641db902301060f8c81e872927c639643019389195639546e180e100c6392c0cf8938a7c70a5406993758052113a923c1171c920a544868e530636395c72883a30632393c135902301a60f8c0818029218a1d1c17081d10c761904819c5730946396a486c29501a6046c08c80292066393c4868e59232f1844227490da066393c44f91971b86135c1688e55022e392414a831f1cae39441d18119076e408c04183e3004e0de415c85f527c61bfc732890ca32f0a54062801b190d40ce163902307c640cc73084d90bf6227c9e08e5096b3227c30182bf1c9a31d45ac8e5ca27b01c42289036a06740cc26684d71cba381c72c5033a046227ca685023852a034c06281171c920f8c0108065016202ec1128219044639847258e5723f2405c97b831f1cc6370c7298e4f058a13f472c924729f6116c72e83d11cbd13f60328636852b0a5472b806507c212261ba8e54852b045c7248103052a13f4852848909da139c89e8e60891313f4852829507fe045c72490331c9e046c08c84890bea48c472c87731ca21f5611183e3020600a413583a3278242c40e884cf0ece15cc72d90c5094618ec170477380ca0b1c1648e532b4e370a244c4fd214a0a541ff81171c92088c8198e4f020600a43ea90230912396c3b990251ca215ccae4448980520a54811939b1cb20ffc08b8e4901060f8c11190331c9e014c3ea87310fb20fbc34280650c7648d42445023852a0ffc08b8e492066393c014811b0faa13f485281031cc2408c89ece5b26ea0e8c72850239c921dcc409c59509451dce029863b0ee639423eac7771cc213543c5d39b1cb113f614a83ff022e392411190331c9e014c041811b02320f8c05f84fd0992131c72c8e5b24622c8227ec0290232046c14a8715022e3924111808307c640cc727805307fe02fc0108065098a035427e8e610f163974973914901f2392c72991971b8513f626584d51cba396407f9231270a56dc72943ff8042019406b829f01aa138472e4295822e3924111802100ca398c14a80d7053e035472e84dd09be136c72c8e611cb61bb42be83ff0faa425c72843ff853e397426f8e6109b6396c2be80b5102616e214ace63052a045c724808307c6088c8198e4f00a640f487a881521120ffc73085fb0dda40cc72783e300ca2c4431d8e511e0a0d8c27e817a87ff40f401491e91cb239548198e4f0c06014c08b8e4901060f8c11190cd21ba432489e902302fe068c73283ff1b8544f68198e4f0c06014c08b8e4901060f8c11190f521120d8c7828e50a07b135c269913c852b398c8198e4f00a6045c03285f5052a1b540bd84fd207a131426c95c2a07b18ec2fa8e631c92088c04183e321ea205433b86ed1cc24a143bbc0650b8513f608b8e49044640cc727805307c6394413583a30eee0b6c1708e5505c619040d18e5b1b8613f49e082c11be6393214ac5f51cc6045c7248223077240cc72780530106046c08c83e3020600a400d80270d6a17742ea8e51076e09ac1d1877705b60b8417186411cb613f405f93c1214a074414a85731c9a40941428e610dda320a27ec0290042019426284cd09ae127472e8e5909fa47623bbc08307c6040c3bb90c5214a1ca40e884d709a615cc72c903d1cb540ceaaf90328c23182430886b4a7c701940bf817aa6e7397497380ff01f2392c7298dc3030e11748fe528b804e0ada874c0292bd540ce01382b487c74a2c1818027056a4a2c1f18e63062e10e23c7d03302d50f8e94583030206009c3c784e109d613b42738e5d1cb2398472d83e3057a0d8c8b290e91c8e150c6ea9033a0663862874c02725160c0c1f182bd070a43a472b516588ae55fc6e143e38f1e13ac72c84e71cb60fbc2768e6109c2397494580bd020600a400d80210bea115421b87c50e8e0f8c1d094c726ea20b408f8e4887c7) (ReplayFast.packedGroup 6 0x18c72382210206019418d8e511cae09ac1d1836722ba3f5473087670e8e48d40e8486d85b639641998e4f0c06018c72381030042019446a8e6501ae0a7c3a680d51cba0d9c26f84db1cae398472d91a910d939960318e470666393c03383671cae235453d406785b6396426b80631c8e08841f1808300a21cc43e690f521120ccc727860302062fe485a82ad058e00541318e53086e393422880672022370a46ac2db1cb2135c1998e4f0c06018c7238221010601441f18103004201941b1874d21ea1cc486c90b521121f342a182c7055a39847298015229210dc22a8e5c8e9b0b6c72c80631c8e040c010806501ae0a7c06a8e5d09be136c73092511cb50cce01383330e9a227ca058e528e9b072419988d5004e399418f83191ca2395c729874d0b893996199928a91ab0b6c72c80630042009c03284c509ae13547318e6106420af406a83510242147c81c4333804e0ccc3c5c31f0e27549c15a45c580c6391c041822102060f8c5fc817f00a21ca43a39201074607c45ea82591c950cce0e482db1cb2018c723802100ca1e2c19083ff0b8a131426480d51cba4b9c9b980ff01f2392c3878e531b861ce41ca818706c60cca2e2c06305b607243c5832107fe181c72382210106396402883e3020600a400d8021004e019405f90310e26375473084ed0b8a147c7ae82b48f172354a7686130d5e0482337c4dd1cb90ede08e811f0c210b6e7328dc30cde17d41db80631c8e0f8c014802105b6393c1b38e570f1602c4114821b02b2398472584e925ee3944729826b058a0a9c84d870f22791e2e0318e47076e0b6c72783671cae39946e1878b0cde17d41b183e300ca3f041f04fffa45645a27e0c31b1ca6394444f82c527810b6e7328dc30f160edc1b180631c8e014401390ff056a394c728831f113e0b4472b822705b64c1c1dd878d1f81399633785f5076e0d8c0318e47004e405c725821b1ffe395c1b38e4f1cca0ad423795cb1cb93ffe73280631c8e405c725821b0f1619bc0108065088611bcad78e5d01aa0a7c191831b063e398c72994d11c9d3996014801b2ae538de06390368f171e2c71b8e568f171e2c6e180bb0cde17d41db836300c6391c014802706ce393c15a95cb2b5138de3c58dc3098a018c72380290042019449c80d50646398c7ff95b4927356bc07c91e11cba132c730478b898a0edc1b180631c8e0084013806512721e2c974818718e6392c73192df1c9e0d9c72b83232b32035249cc4c5076e0d8c01380651272031416882c91ca645847274939856a0b24727478b8f1602d4262802922791e2e1db836300c6391c49c8e5d099a132c7318e610f16393c643c36711e2395a49cc029098a040c05d80631c8e1c3c39c8167206e01942368e5f0a76570a3bbc0631c8e008403287768cdf00a4337844e8eef47ec07f8e5722c20d9c727466f876e0d8c0318e4707c6040c014802701a6131427484e309ba13ac15e8e611cb639747318e4f0452021c14f8777216e19bc225490d830e392a337ce4708a219bc5c68dc28eef018c72384e91cc200a429d844b08d2397a1dbc0631c8e0f8c0818029076e131427484e309ba398472d8e5d0452021c14f90d90a76397c3bb846908951dde1db84e91cc2018c72384c50452137472e829f02060f8c2718e5b010e436429d8e5f17f205fc221856e876f00a481b806308a21ddc818871508d6370c4868e4f076e394c49c846925d124e644f91fc8f1713348748e62876f009c03283b706321e2a486c46b1b861ddc81887150e82422422883e311d2243472980b5076d243622883e305921f563ea806c91d30b146c687d5800e0a923bbc0631c8e1f5411487771cc11f564748e5708a2018c72383e3020600a401081650cde113c6e185f525d2061c2368e4b1cba4bdc14f95970fa923a622880631c8e0f8c0818029044e059422785f50cde370c974818708da392c72e9597053e0edc3eac73f1c9e1ebe307868e8e7f0b2491590b48cdf405c23887af1c950ede0318e4700a20f8c08180290cde0c7418c831b1cc6393c72b8e51044e02141db90cd053e397481b846d0bf63c14844846f0e82370c974923a8cef1cfc782466f80c6391c1f181030042019406a885f2b4e035c07d8e5d1b86392c0c3821b02ca2fe481880030e2a423216dc08500c6391c1f18103004e019411382db1ca619bc72783190cee4584ad380fb1b86392c0c3876d17f21e2e89d8e630c1e0ada3b6c3190e27009c8d9467785b6394c3378e4f0632018c7238227010a01441f18027098a13a427184eb017e43d47308e5b1cc61ecc40a8641229e1bb41b186770bea0af2337c0631c8e089c042805107c60d9c33784c509d213ac05f8e611cc61ecc8a7466f80c6391c1b3826b05b6394c113808500a20f8c014802100ca0edc3ba87b1219a0b841e986671cc60c746f580d51b8616ae07d8e4b030e1dcc84842db80c6391c113808500a20f8c01482db1c9216ac72d866f1c9e0d9c38983b70f62433492584c709a2392c72e8e6111d2076c8034713898a13a427593071cc21c4c731466f85b6392408f811d00c6391c1138051004e184433780d3098a13a427582bd260e398473183630e271ed48a7466f85b6392408e811f0c224dd22d5c2db1c92047c08e802909c616ac8cb8e4e8b57138c16d8e4900c6391c113808500a2))) (q (ReplayFast.packedGroup 6 0x3ba42fa80631c8e0f8c028829b00fe0ccc86591cd09da019c72480291c3210d472d80150b1e403c24d41d182d6398c21c8e4f052a398401081891c96405c5188dc3058a394a0c4c07f21960a54730833305360b6c72c80631c8e0f8c081801b0436216c85b81891b8505ae14a8e6100fe0ccc14d80671c920b6c72c80631c8e0f8c081801b004201940b58e53231239740e88e4b0436216c6e195a701ee139484c8e5b02fe021c85b41d180fe0a54730802100ce39240b58e532312397414d84391c9e0f8c16d8e590c064bccab284e52602396c3e5881523ce19c20b5c2db1cb210e47278603052a398403f83330536018c72383e300420b1c0e8821b1c96405c9298dc329f6397203fc29b0872393c16d8e5900c6391c1f1867700fe1cac73186032b8a395c18d8e531ca20b1c63a90b11cba1dbc3e6930325a901fe069829b0872393c14a8e6105b639640318e47020602c414f889f1cba394c3bb831d02d6398c72887410c0601fa395c29b0872393c0318e4707c6040c1918e571ca2089c1b391748cef0a6c21c8e4f052a39840338e4900c6391c1f181030b1e396c04386770e56398c1918e57044e456a395c0671c920a54730858f1cb615cc14d84391c9e0b6c72c860323ce45aa33bc0d305360a5473080631c8e040c058829f113e39747298777063a05ac7318e510e761f4433b429b8872393c14a8e6105b63964032829b053e227c1998e5d1ca6034c3bb831d0b7a398c72886031e0a4ed433b429b85b639640318e470872393c14a8e6100ce392408180210536086c0b18e4b202e23546e1886d1cc6396c30183ef0e56494c72e94fb10a6394c3e492f32062231caf38e548e57034c883429b8872393c16d8e590e56395c14d831b0646394c7288e63010a09ac30182c727210a6e14d83630e5629ec72b429b85b6396421c8e4f052a0a6c730472b85b639640318e470872393c14a8e6106ce0a6e14d872b1cc6432c27685fd07c610e4727877321691cae14d84391c9e0a5473080671c920b6c72c80631c8e01441f181030042180c39590cd17f242d486490e102fe0b1c1568e53002a098c8c484371c9a397422b918f1b851cae14a8e6100ce39240108065010e396c272858f2072035214dc2951cc2019c724806501a60a6c04392ff1cb50a6e14d8e53018a10e472780631c8e01441f18103003643345fc90e102fe39448b782c52132370a14dc4391c9e0b6c72c80631c8e01441f1831d1cc63944301808505363c1221cc2951cc210e472883211cc602141f183191ca6227c0318e4700a20c7c72b82270e621f6433b80d300ca16f233bc0671c920b6c72c85730b1e425c72d4439852a398403284390b8a398a21cc72b0cee0b6c72c80631c8e040c013874d1b86115c94585f508761f2481882b506c64d8c21c472b8cee0a5473080671c920b6c72c80631c8e0f8c013872b02b62b4c731874d1b86061c725886d1cb61db43814ad380ce392408f811d004e4b42395c677052a398419980671c92047c08e80631c8e0f8c08180270e56370c80b8e4b04361d34731882d21960af41b18bf88e9b0b6c72c8063004e0ad4af08c751ca51cae0318e47052a398419983e30206009c3a6872b044e395c013871291ab13b4883486d89ca2b4a3a6c2951cc2019c7248065010e505472d4677852a398419980671c92018c72383e30206008401380651cba494c26f8e4b01aa086c07c8dc3030e16f42c78e5b010e1caa199c02100ca035c14f80d509be397214ac027052a393c199831f23660a547278333063e018c723822905b639642a183e3020619dc86590d88cef009c3a64333852a393c0138e57066619dc44f8e5306321d363a6876d8bea0ada33bce5705b6396408180631c8e0ccc6ea90b90452014485d4333852a393c3b68e53113e0d8c0318e470452009c15c95cd05690a560318e47052a0d9c4368e56852b0a5472982db1cb20ccc73186030cee018c72382290a860f8c081874d274a4362436c2951ca60b6c72c83331cc6180c33b8065277d19de16d8e5900c6391c081831b1ca2395c1b386771ba90ffe0bf940e8667432c14a8e53063a0ffc0318e4704520b6c72c854307c6040c86c836306ce321472b418982fe06248ed8e5e852b227c86580631c8e0f8c1148e5505b639642a18103216e4f2486c41d1a4ca2c6c21e406783a2019c73183331c9e018c723822101060b6c72c83e302060084032831d07fe0a5406a95a701f603fc6e18e4b1cba061c2648f5f17f239841b18c86852b019c73180631c8e088404182db1cb201441f184c509ce13b427087311cb6398472e87cd07de150c8b2843483a3018c72383331c9e0a541b38e5706c6394c0e88a7a852b394c0e883331c9e0b6c72c80631c8e008403282951cae21b426284c91cee03549738dc310b2392a436ce53113e019c73180631c8e088404182db1cb20f8c081806521b2150c73085c589da170a14ac1d1113e0ccc72782950b8a394214ac2db1cb2018c723802100ca131426480d51cba03e49738dc3279e392a0e8c89f00ce398c1998e4f00c6391c11082db1cb20f8c081806501a60c8c72b8e5106ce0e8c14a85c503a213542b9929280cf0ccc72780631c8e088404182db1cb20f8c30184d710da2354729889f16b2019c6e183671f82395a46ac86d01a60b6c72c83331c9e) (q (ReplayFast.packedGroup 6 0x3dc07c87731ca6235472e42ad83de39641e78e4f0bfa02dc73190171c96015c03280b51ca6019c18e87d51cba035472d84c908aa13b41f78fbf1cc102d672781ef016e398c02b8065058e0ab406a84e1016a3972156c2c703de39642fe80b71cc6405c72583231ca2395c15690b0879f02dc73190171c96015c032832115de3c4498292551ca2007472683cf01aa01ec2289579016e398c2708e5d09da398414f808503de396402a900d060a3a6c72943cf810a07bc72c805501ae03dc07c8e531cba0c1417282cd09923fd20f7c1ef016e398c1f9939a83df394405b8e631bd6394c3078e4f058e0c1c2fa81ef113e405c72590b121c21e2486889111cae391c10d8939278107be05b8e631bd6394c27590171c96015c03280d506060c841918e4f1ca2395c163826b03de17d415382ada1c21e2486841efa02e392c05b8e630646395c10e8e51010a37ac72983211c9e0b1c0298303113e07bc72e90d10f0a20642638e5b07f64e6a05bc0b70bf239642fd8e4f0bea0ab40629575056d0ab605b85f50bf239642fd8e4f08d601ec95e946083df03e475440b7816e5742064c30b219902de05b8e5918ea394c0648e5f2b0a032423b8e5e819307bc47680b71cb2115414f84d700aa405ca3487e30fd2432421b843b07de14e472d8e610f6a1394064873083df02dc72c8c751ca603dc22a829f09ae198c032861722c207bc23b8e5f28d21f8c864843708760fbc29c95e51cb507be63a93ff1ca502de05b80c703de110c9f441ef816e137472e81ef202e13a473084e31cb636cc6da8215098632fc6cd89eb1a521bb42d384a71ff907be05b84dd139902de02b802103de02dc72982c7059a393c726803f04e20fcc01640b783de032480b8e4b00ca03dcad391611ca20c6c727808504d632ac72b8053016e391c10e846f06ce3974156829f21c23f120f7c06503de393c1e78e5301ee45821e7c1ef1c9e55dc1e98e61079e27321e9c0c9202e392c1e9878b1cad0f4e26c86ed21a219d43e7878483df07bc73083d31cae1bb480b8e4b043e13640648e5121624f043b7829f0f6e397458886412b26396a1e9c4d9202e392c03294db1ca60c6cad341ef8192405c72581ef01760864a608e4883df07bc729889f29a2133472e83cf88de47820f7c0c900ca569c728831b1cae07bc1b38e551c8e068c16d41efa1621dac3d987670fa203dc0108065079e1da487681ef07a51da68588767218a09ac1de82e10c76199c32093c11cb60a7c5158e5d0a0647821e7c02100ca1da41e781ef9c920e840f785730b1e396c269951f2185244680b8e4b0042434472b8e550346435a46ac307099211542fe95690fc6432487091ec918f11ac8f047d589ce33423dace4b00ca087c10c8e61282a392221cc4c92afe55a205ace591c9e0c1c14f84c518ea398c27384ed1cb639848b280b50bfa2c7a05ac02100ca087c1148e4b1c8e405c05a8dc31c321f2c3e690890e3201c43ea817f0871057e1938e6309da398402a829f098a09c47268e51060a057c3bb91928f63394c44f84eb09c6398c72d82b704e2393472882cd25c91dde114822b224d1db63a08e6109960a7c9858e4d006a118c167874da42601b23a0c4e923791c4e032871322c11cae395925506c6394c44f802100ca549c72b83e50e8239541bc837b06de391cac6911526191d06395925506c6227c01083a1069a492c3d887b521ba4304ac6838b1c8d1cae0c3958a8e2750ec07d8e4b01fe397433bce5500170d8c1bc83731c8e002c72b4603858a0c1c44f802100ca4374870807111d205fc974843986c605d2200ce47044e457a199c1771c8d0a6e0d3817683a303841998e4a816b0084032853902ee068472f40b3913e394c14f8e5d00ca017c14a885f1cb203847258e47080202cc29e8e5f03723952059c29b1c8e227c729829f1cba019402f829510be396422e80b5016202cc0e88e612292137c02d8e4f0ee617f4ad695ab086d074614d8e47113e394c14f8e5d00ca017c14a885f1cb2117405a80b108720744863805b183510e622e87c90f9a40c438c816927ca0d8c0029538880301940708e4b01ae097214dc0e11c960a7c72e806505350a566e1889f1ca60a7c72e80b501ae008403280d3063a0c647318e4f1ca217ec16490b10ede1f3414a8e5908ba05ac20083ef02fe396c0bb84bb25d20f8e239850a852b370c0708e4b052a0cceacf82db804201940bb429581c2392c14f8e5d00ca391c14a829b82fe434a14ac89f1ca60c64727831b1cae0d9c164831d1cc617ec72890b121361c3c3b59031053e39740588165000a01bc228844683a3019406b829f1cba227c72989111cc6217c06a8e5909b605ac1f78e5a83130c64389416b88ba4afa03fc0631cc2135472c84d11cb60fec26292271c96370c0c38155037e244a033c0ff1221018e03284c50b85008616d8e5900ce392401084d5099e39849ea8e5a8043019c72480631c8e0f8c081802100ca0a54730829b00fe05ac73190cb09da03540c48e5d25ce462407c8e4b1ca6370c0c393f0831307440c48e4a83a3074403f816b1cc6432c14a8e6106660a6c21c8e4f05b639640318e4700a20f8c0109017146255946e18e53239a180c3e587cd21121c64474815900e1180e16d8e590872393cab2802102d6398c14a8e611462394c0e890171b86) (ReplayFast.packedGroup 6 0x395a0bac01500ca019c72c805d217a008c1938e63064a019c72c84dd00c6003c6e18023002a393c16284fc80c7018c14a8e5c80c70a2c7308023002a393c183889f001e370c162817500c6100472b80671cb2017426691f91cc50a560338e59052a398c2698e0d1cb50a561458e61004600547278307113e003c6e182c502ea018c2008e5700ce396402e91f88517008c00a8e4f060e227c0078dc3058a05d403184011cae019c72c805d00ca132c26c84d11cba398c72d83232179018e0338e5900ba01946398e6300c6398426584d11cba396c23690bd0d024ab20bac02100ca0a2a033c067017605d2145c1771c3605f2137c363004201940bf81592b75056e0bf802100ca056c1994067802a393c0338e5d0bfa003c6e18023058a0c1c0ba889f0df2116c72f802100ca543c72581d11c8e08a473081ef89be441a0e8c1a102ed05d601180151c9e0c1c0078dc3058a227c0ba85f503a2057e26a815e82eb008c00a8e4f001e370c16285fd08ba23b4774911902bf018c73040cb809e20648668eaf239a1c3c870800700e205741524067802a393c0078dc300460b1418384c9113e115c857401581960c8401189730196008c0078dc302be0b4418183211cc6394418f8e5702ea1144069889f001e370c03281ef002a1c3c3c2807121a205fc0334015810a227c0078dc3009e01943b887c10f9e2064339822b04460f347308e490b820b849ea8573002a512c72d41ef8642398c26b84671cb1057e0658e510642398c011889f001e370c168815f1c9a45340bac63b0c82544a0afc05b004209c479382710046003c6e182d1019639441908e6300b6008472d8641009a00b41f983f91cb2195422e8a768197016c03280cb1cba42f472d817502be39620bac0cb1cba016c032917882bf032c72e805b00ca057c4d78e6082bf032c72e805b0046003c6e1806501aa138473185f90616498c89940cb80b6008c193800f1b860194168846301aa032c3d88e5918ea398c0af84ed09ce0af47308e5b06c61ddcac585430f1e386400287cd0e3201ba065c02309e20c9c06587af1cb1032e2fa800f1b86118c011889f00ca31d473184ed09ce398472d915521921f343f1871921c647f46fa8e4a816f19043bd40238046394a05ad07b05fd02ce33b8e4a80df115cab740598582098c01a956f05161d8c38b4023801e370c0108065004617d41e780591c9e1c4c98582fb1c9a00d40378e590bf21174731806d09ce13b43878e5b1cc21f0c70c8e550a865624abe406f801e370c3b6866e80b3008c03285fb0bfa398c72c831d2361008e0078dc30046016c72782c91136003c6e1802300b6393c164806f01660164723800f1b8601940f7887681671b5402e805b275601641c986171cb2003c6e1826f061901be011806f019629ea037c00f1b86016c72782c900ba396402c80b31c8e00840328e5719460c4c11381d1276613240bf95bd1cba019e8698e4a8047003c6e1802100460b241678e4f1c9a395483d827106f60f4a011c0671cc6003c6e18065055a008c7278617062a02d406a8e51052a0c6c04290b11cae438484d870f00de01c40bf82db1c8e4ba4113836718e61cfa037c00f1b86119472f943f18e64bf47304023855a019c731800f1b8600840329161098a008c72c94ed08ba0a7c72e84db09be560472d8e6107de05ac3e68719016e41ec7268035087201bc059817f02e902de0078dc307de05ac3e68719010e117403286d50eee02dc37f806f01c205fca078e4a853f008414f84391c9a41ec13886d52595008e26283190042019442f84451cba129c017902f0562008a253c00f1b860c64032885f1cba118c14f874c855b003c6e18065055a393c38983192616393417d84391cb2217c3b68e5c85f7003c6e1802101c202cc17d8e4a887741cc15b4439801e370c22e8035098a0084032925900da396c38784e50f86398421d90c72b1655f2156c0671cc6003c6e18065062a02d406a8e51052a42c484d870f055a396426b81d0855b573c0078dc300e205fc16d92e907e611a422440b5862a003c6e184c5016a074472c94c91f35074622e86f8816b003c6e181d10165019e0078dc300ca019c18e8e5d01aa0a7c26284eb09ce13b472c8e5b1cc2455404387cb2192422415683cf24b200d4726930b016a393a1e7c00f1b860b241678e4f26163932156c06500ce39740078dc309ce396c2758e5922aa1f3438c87cb2112432404384ed1cc21314231829f063a02d4727860d016e575c0358e4702fe07bea07890c816f003c6e18021000a00d4726907b04e24b2c1b1838325f502d60078dc300ca4bf4a1a93bf1cad003e0328057016e398c156800f016a394c18e867f01a902d6ae8800f055a17d40f78e59016e398c02b80650992115405a832101aa139c21c8e5b0fc60fbc8b9400f855a02dc73180570042031407b8e53079e393c306800f059a393472a926904e20f4e1b792ca801f0ab405b8e63079e393c306860701ee394c07c8e5d03de396422a84c9202e392c032800f1c8e55a43f3878d21a2571c72b400f879e393c07b8e5301f239740f78e5908aa132406b82ad0bea015480b8e4b00ae008410d95690fc61f9c3ef90c90f1a10dc21d90d1001e0fbc72b88191cb60104af694cc879f07bc1e98e58855b07bc72c83cf1c9e0ab41e9c0c5018e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x391c00a80d7018e03140078dc306c6008472785ab000e0d8c0108e4f00c213c400a800f2b2e0402030c00b1c8e00540078dc31cba4b9c07f8e4b10b2394a010c015001e370c0108e4d00ba397497380ff1c96394c165872a80bb057c72c84cb099a3984731860f0e81008600a80c502be396400682710016003c6e182b70c1e398c2668c731cba4b9c72f92e9037e1194284890e801b09c400a80c5001e370c15b800d05a2394a006c015018a019407f913b1cba398c264860f1cb1001e00680071c9e0084011d527001e370c83e920a8043001c727800d004205fc72a83730731008602e829f0e2e1e3400680071c9e432c0118e5300c20dfc1c380211c9a394400a80d72b81008600a80c1004202ca030c01500ba0a7c3878771001a001c72790cb0046394c06280651ca256c413295b880bb001c72790cb0016391c00a80d7001e370c02790a9000a00d45fc8e4d06c60a52003c065000e39341318015018a0034065805d0e1e426c152836300de1dc40308e532b723942037c0071c9a098c065805d0e1e426c152801501ae003c6e1804f04de432c40c405d800e39340078dc3006a032c0058e47002a035c063806925d2061c72592e700de0172003c0cb02ea0a2c38780070ede438484487cd2196003c6e180150016391c0c38e4b25ce4ba406b804f219a4dc40ad8e61287e396422b91cb00dd001e06580150016391c0078dc302ea061c72592e705161c3c026800727963952003c00f1b860054060802104c2001c016806f07e63962145c00f1b8605d4065801501ae013c84d90cb103209bc153417580c2394c065800d0016391c00a800f1b86432c0ba82290436398472592e7053e1c3c84d828b1cb253ec73188f106c60a9e8b78e508517005406580c70182008402683f3005a098414582a6853f00540058e470436392c97382291cc2035c0078dc300e255942308e59287e397a0bac0611ca6032c0058e47002a035c063800f1b86013c40c90cd21524f0c38790e1000e01c41538451086617d42268e5880c3032c86580238016391c00a80fb1c96086c07f8e5d01ae031c0078dc3009e2064387807100460182065c015018e03143b9406188ae46ea02ed25d1cb100360058e47002a035c0078dc31cae089c0308e5301f6392c0c3800d00ba393a006c00b1c8e003c6e1801500c2394c07d8e4b001a41ec72690ab00cf003c6e1907b24150186006800f1b86018416582c500ce39341388e4e80c3005406b800f1b86013c0058e471cae089c86590cd21c242e440c87590e1e031c0ba8e4f06ce4ecc85a88e9019617d4030806f237a39620bac00d001e370c0ba80351c9a0a561388015018a0ad20bac00d0016391c72b8227001e370c027801501ae432c40c870f018a008403290a92b7a392c973926902ea3932033c015018a003c6e182c5056a393a006ce57001a393c865806682eb003c6e182cb002a035c231806c80cf0d8c0058e47044e005406b800f1b86013c40c90cd0eb242e403380cb8016391c113801501ae003c6e1804f0042019472e92e701fe392c729839507ca2f5472495a521b5019e0058e47044e003c6e1801501ae030401080671ca639541b7837b0166393401a82cb08c63aba059c2712595019e00a800f1b8603ec059400d8016391c72b8227002a035c0078dc3001a017616493b2801b0d8c0058e471cae089c00a80d7018e003c6e192e9030e392c97380fb1ca60b1492e8e5908ae032c001800d243e3632011c461032601c2005c02100ca05f4ac7800b1cb217f40118e53060e003c6e182c500163964010806502fa05dc70d801501ae3a7c37c4023804201940be80230912395a011c00b1cb20084032817d02ee386c1b180231c9e17f400a80d7001e370c18980fb1c96087407f8e5d08ae1cfa011c02100ca557c0be400b804201940bb959d004201940be81771c3605fc1b1801501ae031c0078dc30016397497380ff1c96071c729837906ea0df41b88e4f1cae3d3c1628307043a17d499e400b9cbe0084032817d02ee386c1b1801501ae031c0078dc308c2008c72980fb1c96071c005837506fa0dc47278e571e9e0c4c10e85f50e7d008e00784f1004201940bb8015064e567c080401580ce396402e801509d2498c730401580ba019414a8e470436392c6fa80671cb2003c6e18023002a393c1628e51060e227c0ba870f0e2e426c3c690b1066a44bc2fa82e31c9a41dc227429580ce396401180151c9e0c1c0078dc3058a0084032817d02ee0d8c0bf81750e1e426c155828b8bea46f20bac0671cb2003c6e18023002a393c162889f00e211448e8405d80ba3942031c451204d017602e8e5d00c6019c72c8023002a393c183800f1b860b1444f804f00ca021413593c1260e43342fa8779102a0fcc0ba92ad270a112472d8e6301a619047f182e10ce60ef48d58e5682eb003c6e18023002a393c0338e5908a211a4301405d80c6019c72c8023002a393c183800f1b860b1444f8e5100ba4f042fa85be80bb05d40338e5900ba137403280d506460a520bac28b00ce396414f81751cb6398c7288641002a393c0318023060e003c6e182c526ba42c214fc5f5246d0a5672b84dd00ca08acae1428b9cc6019c72c84dd00c6008c00a8e4f060e003c6e182c5113e0194228846d0c062e343c488370bf618dc19c8675078e) (q (ReplayFast.packedGroup 6 0xa942a792732a110a960ba80c10d561ab40ac815b177216b4137882107862df20bacbb10d561ab40ac815b1ac6055c13780c10dba1afc0ba884d054a0f0c658417582ea4152152c26f06861aac356815902b6358c0ab80c10dba1afc0ba82ad054a329a156c34302ea4cda152c6bf0f3a0dac7f290710452148c0f886ab024600e40828537054a15bc0bf91c682eb0a7420884171a3635ac32e852482b3055c13780c103e21afc355815918d60d241e58175054a048c5d893132216104420b8d1b1ad6197485086dd0d6e43bc4228791021a3f9483886f109b2203c2bb932a854b1afc35585370a9e11a493d8b9b109a198c3ce945e82eb05d414e927b109e1e4c8778bb0853b153c93994ce82eb148c0f88bb102ea49cc29b94cf02464cd20bac3cb0692153c2b7882126324cd40bf8229007204148e3415982b2055c065815f98ee18b4527415d8c5631da0acc1570a4609bc06081f10d560d241e5815d02b2057c939854f24f64c64410884f02c605842d687930f4e2ee46c488f521de073c01c873682bf0f2c5f1883d104221bc2a787930a6e048c879891e82b309bc06083cb02ae1aac0ac883d104221bc2a7879324e614dca5c950882b309bc06083cb02ae1aac0ac854f0a7649cc29b950902464c4a0acc6ab018209bc93d884f0f4e0ab20abc26f01821afc35686ab02b2057c0ad815718c20d241e5829d02ea20f443788710f261e841528368858b50bc25942a595162e9c16190ee82eb0f2c1a486bf0d5616a429d859506d607243cf87a702e90a761e5927b1042213c2d487a70b2a07240bac8f5174d055e35586ad018209bc0ac815f02b6154c93d884d1fca055c41e906b2979055e06085a902ae09bc1e183cb02be1aac356815b186d055e0af86ab0b2a07242c980c102b2154c93d884d0f3a1ab436a826f02ae056c0ba8b9b0cc60a94162829d2a9a2db2162c81d082631542d18cde854b154c5cd866324f6213c3d3850f0dba1adc35f834911ea210c1d5863f26ae2f120bacd4f18ee3cf4a59927b1042213c2d487a70b2a072447a8bc082bf05640ab80c10daa1ab40ba8d4f1afa52cc2d6927b1042057c79e417582b209bc06086a90be609f40ba8e21174e508465441758aa6337c653930e82bf353c6ad8d7c82b32a640ac8d6f196209bc0af8b2f02520cb47988c6a82bf09bc0608cb10786055c6b58d3f112a1b5435f86a90e4617cc5d8839b04fa0d0c40f8707194e0554121887b2ab651b409d935082b3055c6b5942f153205644448b2e82b309f413780c119620f0c19691d71761055e0ab884f0c5a2a6435f90550aa62a2a0abc26f01821b740f886b70d7e1e9c152933302be0d241e581570aa6143c93d88cb10422e6c421884d02c605842d685cb0b9a1e741b4831524ae20fc16e874b039d055e13780c102be0f2c1a482a526661e9c0f886ab165e05d46b1815702fe20fc0e4859502b216a476f4159a21604348df415784de03041e5834903e2556c4a788cb10422e6c0ac815709b2203c41f41758dba1adc288859d100a1fb4162415f81820a9499988050fda1b7435b815f02ea2cbc6b1859d0a220b169fc887b05960b14a0c8d1a85971fb4a5642c5814e084c0e492670a0611f49b741758fda057c28785530fda09bc06086dd0d6e1ab40ba8295058a16b46c085cb0fe22ee2162c55324f621343fb850f0dba1adc35f86ad104215241b288430b9620cc4358d8082eb4fe4638415f84de030436e86b70d5a1aac16281750aa6143c0ad8c5502be31ec2e587f116d90b160ad8c6a82bb0f2c1a4815d0ab6232a152c79304de54141528ba685830b6492b42a5854a09bc3c995050f4e030436e8bb1173a154c160930f15390b06171826f01821aac0af82ad02522db2156c83f079607249488820855718b454c42a792e60f9a152c7ed0c5a2a640ba8a8a853f0f0caa042959a72198c1d783b9173509be36a829504de032c60e426f8daa09ba14ac6d518220304603855324f6213c3f6817517fe0624145cc1d04df18b451c4189882600620bac50f0aa605d20afc6ab252a4a240eb815e82eb168c29340c197921aac35f8d7301822f3482a884f0f2605d20add28702b624620bac6d51846236c9db415fa50a170a0adc60b2a21032e20b801881930a1c55840c18aa6155c2ad8d571a0623ec4af40bd86ee0f8205dc02d0bca01fe24a865280df27bc2d28d5480cf55246aa40658d621aa41c7406186464bd202ec17f029a2b22011c0e7019100863eb893107860f2c49940158996037c254857d039e1d3c85287d90e421214004808e801f03a490d400d808e5332005c4bf2611001e0038363297d001e003800d00ba393c003800b1c8e00540078e571ca257a472682710311003e00a80ff1cba017472780230016391c0078dc30042392c0c38007017a035c831908f00d10176acd80068047005406380c500461dcc72740238042392c003800f1b8601940118e5706123ac47298e5d0cee019a010c007002a03ec006ce53060a3942003c015000e0034acc805c801b0084729800f1b860b140068e4e80bb001c0078021002a0404005807f1c8d00360108e53000e003c6e1800d1dad008601080070176002c723801501ae031c062800f1b86019407f80fb227639747258e63099601740c38e611c9e23c472b87732765008600380bb0016) (ReplayFast.packedGroup 6 0x147401643b788820edc016437b8d5e252a190c5870fc1015e02b918f234a0bf48724057a01209c402b940b1e221a3a02bc93308ee09c401f805706423014204841326a2223c6069243027631ec3c5837a98f704ec15986d518f60e448be820e98f7429c0e08231241930361388321007e11ac60682910d120bf2606c2711f8e0a5a190c271056a0c8483d8c7a92674024138803f00ae303414b816f26a10dee1388297038217c4499935106f6047c35a4c7ba0121a3a63ac3f5082631ce9ab849c98a3133427c4c1b89ae3c02609c115258a0a5a606d07b056a0c843474c05807e46025eac65309ce193a5d6c045052d2ea636e86e319192d6606380c30b852d5623492ac963f17943274b1b831642140b34b118d7a169409a93c6960b147c0904aef810645c2569c53b0ee5246e16484632811240648d890113712ace5e485ad17612a967ee8fe7295524be30d9274925b015c01e92c692570104216455b976e154c5d745558ab615544978553125915562aa85611825156e4958c050ab6303253dc0f500ae072453d8061154a1654357864e954b072402b80f514f608c42e14a9d87b6531c1da4927911e249a53dc4970b2e16648fc8a778d5e1932034c03301c206340344a65810a0c148664a5ba99e34024fcc7d506b927de35686b10c29276ea0384c2939b2d545a6865b1b4d26560e48994935f067c12c47a587761e944a449ad90c631424cec0f50afd266e166910c9187230c4fb499599d60fa24add01b037d255e05284c2929b253431686311929253652d8a64928f1c8c9a8492396ea26e409a8c689237266c480c94713820f2c4ce412b8256240448d412b825604b45b449099212276c096812b175924264a68909026a248a4a5c121282d24fe49f8b9a92930eec8224947877a0eec4d6493f926a0ef49cb49398b4a04d498a4935995216944dd493386a24d42498ca510cae2952490d47f1981240649089b3025e2402490c135025624d248fc313061e3d5a337c39f0cdd244e13e946e82eb05d44df491183e63bca487d31f06bd24361de8820920f3cf449f48f18232578a474cfcf1fa23a5c72184a9222d239608e81ec91bf144c2d6854691b753643698c30900f144c403889e91ab04f40a2802c919705bc93e477784321dda37cc0fd0df1152610c85489183135486348bf81d251a245cc491205515e632d8578913f167c896489b846609723e5c0270f951ede35787b690ff133c6eb47af88da1eba3b4c4630ed121de11783d083a308bc0e8486b81b2417242fc0312489216e18d88ae90b3061474043cf840a0f3a420c235210520f6079932690671b7446f481f80ae2a9240ed3b12ad909b635d826c8fe31aec42047d986a2389a34ac6bd0d291f5e32e8edc8fab1aeca6947cf8b4a4c8a3e5c01b16091ede28e8cf88f6b050c45f432f80a60cba3d9c34f1a65009631d80248f6318ac55947af89ba450a223d027088e130a3d5c0ef1e251e8623391d28f1703bc9fe47858092419a3bbc0db274d052602581488ee70884898438b87060e2c1fe476d85ce44e23b5c04707ea12fc2144769806a0b3cab747678b1e40923b1c6ab28511cbe11586ed0e5d1d3e280867f088654ea0a3c147027e505a3a6c31f05751d2e1f990a28e832a443168d588e2f0eec38b473fa9ca531a39bc07501360402399d1bd08f51cae158827a8e2f0d2482947138d960ef4886939d0f291bfe09195208df3138403046a7902a19c215ec2bd075d1a5e359834d069e079c45c46778116169c7f782f486af04641ab46759be639ca339d3a307f919be1c88393063e10ea333c3db1f49061e78c8ee1030e385215ec31f057919562e386972676193a324c07f0d5e4a52322d32924f518fe0b783968c6f019430a460f847a170a301c2fd052517368cd86528b83132442d45ab843609322c4c18f1f0115260c6887e8a4b0d441a7935089fb172436786a68967012ca5b842a894f0ff481b449f804e00ac9ac9283085512264838489025a04d44904489929604ac5d444858b4a51aa224c04723dd10e626a8539086a4d2c2b2440387760f2c64d44019bfa437c41d43f98092011410943f1a6aa2ccca7343a58c8a1eac1d243e59ef20eba1e9c65d0cb236a21e7c111045a07a21e6c04301550eae58c82591e450e6632982ff09ce4dfa1b6d4931b410da620184a086cf1af47fe43659c1e387c1678f34867305c41a6948a866719f48fb4325a902130a16dd40505b6158469f430d89b612f424f42fb92b63542179c4e525e10b6ea028d70854b0a944ae42cb932a0b2c74c81911bd90b2e0c581851bb90a96aad8948853b1aac3598390852b3c44327426f9ea60e42059d28d21fa193202dc05b016509a68bf88c082eb169409a93990a5d0586330808b0b4e0bca0acc34d02b5055e331935681830a94137834302ea1aac356815902b6055c29180c10dba07c435b86bf053a49ec427884d0f2620143ce87f706da0a5428985ad0c921fc42a488210a8e05841dc83f106b60d741d88269007204e40e487330b12021c37b429581821aac356815702b2056c0ba829d24f6215c3df884d0f3a3f944278793052a09bc1a186bf0bea23946c08cb7295653d494d90471d821df4073866702c60afa156c51313f10a762a7855b053a49cc2088957128e167c1da83af03925562152c1570d56))) (q (ReplayFast.packedGroup 6 0x1efc06683b910420a9c159837f070a0dcc7778ac71f5a150c46086310c562a6a563d02707fa129c3088057018e03440e181c507be4084a23825a854f185c30a85df23b20a9a066c7550ad215b453886d519ce31041b780cd07fa338a066c7550ad229c4673856d18820dbc15986d51f3a49ec42b87bf129a1a3c193910d019a47bc02686ef808e0bfa066c293067e03341d780f7158e38fc3778a469f3b15b462082b10d1a3e745d6c2f9175a0bf27cec7550ad229c414981fd0199338e81391d9089311242124c418daa185c4fb8615072e05bc72f8425008e111a538cc4114e218b46714a7194e2154c5374b6f929a0ef47ce456d929a0e7c43d856d1ebe1d547df85a90b76208448683b9271a14ae5b78b670a5631da7dfc39f10f615b42128f5f1f7e0acc3aa86d519ce0dfc1c28eef1f8a0ff47e04fc5873e1d547dc8ce70c263eb435785dd0a863be4619863115313f0681391d9089311242614fbf8daa185c4fb902707fa129c8ec838f018e1a3c9b7923e94a318ac5284f2d98ee18b47964f9d96de2d9c62b85a31f37220c49886590c6231327afc2591e46382c7aec62d0c6233ea0afc34d129a2e6c1de815e9e7b16746384f39916e05040de4f3587ae387c0944f31846e0dea796d39712622622051c0a302820944a474d139a261d0266ccdd50cb23362794ce551e4f012c29b4f01963a20d2620c6310c5615745464b6f97d618ac6204b6796ce18ac5b74ef98b26165430d94ba92f719fc22186168eab25ec6ca45eb8c561d52136c26d176d14aeaad85eb129e35cc360852a8bd71b1477c85eb126d210e11f80d48bd71b8c28785530d6e4f142f5884e8a5704bc82a9337109e1a9429545eb8f260d1487785eb10853be6287812f278a14ac4274eeb8dc60d142f44ee98832223a76fc6610ced3b762d0894a9daf52ec1ef88af047e07142ca80730b0d3b2635786149d77101c46a4eb18b4a4a3a757c6d50a1a1abc3598551072e10c40aa854a9d5b43bc959910c9337266c3224eab8562154209fc13f00593aa63318b9a90bb1b7442e490f8dba1b7c6d445298a1e04d448785289d3f05c406a4e999bda18424f4c5a513d13a564cf85a717dd3a06088814a95e706045794e7f8f3a553273bc9ad1a01370e6e18ce099c73ce46714e71841a4aa2619ccf30b5a33b24d6ccfb0c5a29ca431c0a704211e9675687a50b520724a0d46838796072c34185ed10891a0e0e585a107ba435441f440390c62f9443184031865138e341938309c64922431c9ad0776218c5fd4e65869a08e41d84e63a92a0e5a730c4e9094d1e5e2e58796829349e40a44cf58242107c0164cf19386169c66b4ba19dd638ac7d38fa31d763e7c0198ba09723031480946ef85060a145c8451b87de33c228cd29f0a6e146c28c84291cc2011c3774cef9b1233646778cf51a0a2e442cf889f0d7a3fda730c7dd085116062c092748f6b49cc0dc814325621ed402384288f1f08a4082878e981b08dca784895912a3032499c89512650ede44a83b68b0f22542c3437b912a0dea3c2c8950f09235644a88d4924f225449348cb912a232a54ec8951539251e44a8946828f22540a34697912a1a5a37cc8950df11cfe44a873e8b9b22542e64525912a1492179c89505e5127e44a849e9cbf2254a0b4333912a0cca72ec8952179003644a800c9cb722549654e59912a3c9a030c89500c1395e44a93929cab22547ae4e53912a4d7a728c89524ed393e44a92aa946322545184915912a245245bc895116d0a6644a82989b0f22546c3488f912a223a726c895298d392e44a94de9c9322549414e47912a54fa71bc8952999389e44a93509c4b225497b4e1f912a459a70dc89524c1383e44a92529c1b22548fc4df5912a47ea06ac89501a900b644a802c9bdb22547ed4deb912a3f7a6eecd150c9d375e2cb851d29c5375632e865719b5370e2d289c28bd32c942f487f09b6b195c9364db387ce0c9c9a949c5978a2714a388d0c9b4718b430f8a749b1b175c03f40bb883e02ea6c4c6dd1a05360644a929503ca4a2424a85cd0ca247e428380990985356e5c086529a43348448c4d598d66246269cc8950b0e3ca401640bb912a10a494a81e5017534ce13092cc9a2b22548cd40498036028417f83f900921bbe37782149a0f1b847fc4cf9814e0bfa494ce2502ed249649281f9125133ae264843499a315cc24d4ca3814e0c02058c0b100d51c262a987090b4a328a660c21f049932fe29a8b2c99574ebc35792889947154c9d647dd80961f7264ac3b507661ac41a6823f22ae193a55dcabb192a368c3178d08992b18a43118d06957729e455b86211575186635886ad0d66186468a94ec98af30fc3158c5686bb1f541ae869f0d4a5232643c663115932162ed82710be52cbe597855316451a8e01e807a83fb07f435148b3a82222ca63dcc7b03ee07d47554c7b800e07cc7384c1b93ce277c2d689f097733a5477c8f2d249e3b22559cab31771134e26684d909a63f3202bc04108d601ec1f9846b1c6d00fe01f827100ae404414888a705f930361c18933200905a629e8c1b02d12306114854329522302602c58b09ca3e724a5c1cb23691e3e2a1878e8fd7120c3f546998d6e49b41ee86991006160c69b4091898e12a4279910501210b6e0428081010e39fa152c2db054924ce35a85878a3e) (q (ReplayFast.packedGroup 6 0xdfc7778fa50a8603342698505877a31aa1acc2a50ad60e7c7dc86b50a1a3fb47868dd71566141425b8be31f660d642be87b59c4235323b2c4670c251c0e284850308a21b542fa86150aa23dbc340868b08de28ac06a8f931c6222747d9821701c60c1c2688ffe865f17d435885df29c63ecc268832f0c12181c7c38fad1f760c443208b1320bd0cbe36a85f5071e0e4c7b78f530476468c78691131f7608947c9832f1f0d15c636a8571056609bc2c0c3d701a915c61a6838f07260f5490c454784560154042830f20190f1636083c48a5714ac2a3862d0ff632ca2a3c7fb14bd14ae3fd852b0c5a03344868c6c8a572a844868a4c8893112436284d394be18b46594449889218b46598cc91942201c65c444994be2974530880714d10ff650f862d16fd0f1636280cd9aea18b45504057819a015c331867f0eaa0ff43598351069e0f142d485bb0b864fdc11c854f1e4e38dc2cc43c587fa0d3c1a880570eaa19e433f8663019a0f142a793f70ae249d4a26841f1c6d0f161e280570892129e1f99490878b0ff435886b300ae19e433180cd0ade0f142058f2887fb015c3aa8663019a1b541fe85a90b764fdc28b854f299e057435a43fd80ae1d5433f8663019a1b541fe84a70892153c9fb8b9b0ae20ee428b882d1ef9112602b86790cc603340ae855105620f14224853708162352224c41f1bd90f163aa86dd0d6e16042b893b127ee21bc2f583c519de20d4316953682bb17842694057819a253402b86b3069a27dca76837f06de409c92f815d09d20de62dd85c3054f08e42cc415d8eaa49d42b88fa727ce0ef4626863114a9015e066894d0daa015c2d48ac705620a9c2a7856f06f213a427284e30c26177c3aa85bb104224341dc815d0d821b747f58e53083e1124318862b144e2ad4540954529451126678926d078b33646ea8d0486f31b5456382b1094e184c2ee85df11aa1abc2dd85c3047a08e467a8f54854f0a9c29584e909a6184a153c39f299e3d7c1538e610c250a9e35781470a6d015e066894d0daa1d541e283fd00ae153c15382b106f2112430985df0a8e13fc20f868f09de0a5c74d876b05fd151e3aa894d0a8e15c448689f316ce315c441865d18ed151e93a84db0d1e3f2c21480471cb2146617f8e9a88931d5493d884d0fee1b0421890270c2249d428685710a8e243445e4379929a1d541fe8057054e0ac4159854f24f6215c3df83c5019a1b5425386130d5e17742ef88d506f2107c4658e5f06f652ec1c881b9089215c44868b670a324d844418f5d126114660e98215013a0352224c94d24ea41343478327221a05760ae8c4686f31d5424e92750ae224344f98b671f36315a153c54f24f6215c3df86d51efa0ee4153405787fa0f1406686d508920ac4295805709fe134c34786130d6a3a6c81389571bd9015e36a80cd08920acc158852b01a20f7c3aa894d0b0215c402b83791f723e9c2f58445877a311a02bc0d1018e015c30986af0bbe49cc46a825b27d206fa02bc0d1018e111402b88d5037e146412d452b89a6474430944d38d5e177c38144498c2e18543b28a5287fb03341cf856f299e11247af85711a4a145c7938e46878b033436a84d309c624bc2b883c50a9e0ff21e2c6d509a6138c30d80cd0a5625343b282b1078a13fc277841f1d310f1615886d509c624bc2b8861b01a21d5436087b524f620847dc8fcf109a0ee41e383c506f21fdc1d88efb1252184c35792731f9607a2494c17f018e10c48e98611088a3f44286805711aa151c72192d91d951ed62f589ac8ecb185c30a84450d5e1784381c8d50a6d14ae1cf856f299e11247af943d0ae1134e3aa86c10dba03344a686d50bea0d8c25386170c263a7415986af0bba177c30d892f0ae2112446a85370a9e4fdc41083b9078e0f141d884d3083e397c0ef80d50a0e1a3c8b184c289a7186c7e5842900b600bc023804109a63ed47d78f491d1638cc06c82cf24b1134e2a7892f0c3625340d381b91bde14ac0f48b530d1e134c1939075296a0b8c5dc80e90e061d9425784b124d91c0e7488dd10e063a4a295c7b5025111261cf856f299e3ee21fec3fd075d0e2e1cf839102bf08f449440cd94e20334331875502be03343318a710eaa4fdc2b8867917360e2c224894d077a0ee42d486810cfe14ac15889c51e5a22dc6928099092200b40a095288133165c0eb8098938b186c1d881e30133035428380988ae31d54619856d8c6218ac55440998986164c04c8586871729c43aa927b109e1fb42d48b6f0c360e2c318862b151a2a045228a9a871716a43aa86c10dba29c42b88c33288e0e2a295c4490ad203343aa894d14e2198c5cd83bd07724fdc2d486790d0219fc36a838f072e05c40d180d5084a141c29590270c3638fc523862d189114ae2d486d5094e154471f86af0b2630ca224ca71019a198c3aa8b9b0772253436a839f089209be1a6826f076111261de852a871749b44e28d12819b29c406685a907160ff61dc88210ea90e2e36a80cd158e15a42b6838b29da0ff42e184df09ca11224e2ccd913890ff636a856d0ad20334563838b0c26177453885a90eaa2534486823304723994796820f028204ec72f438b89d240dc2e1801f07160ff4061823300f631061b781c4958f185c30a84e914a503362b4856d02fe29c44a686d50bea0d8c3aa927b10ae) (ReplayFast.packedGroup 6 0x443458e889f864e2eb20ebc1d72799201677f8bcd0fd70f1482a88570f7e213c40287ed096e1fac40393ad0e8229f444f8d48900f2acc2d68c711546266c65b47eba0aa215c3df84d318d62a644cd8bb08bd318b454b43d3878a41544268fe50ae24fdc1c585751566143c6388eeb1af9094602b850100c20acc28480d50a0600f4155834d04a20f4c0f183b087a73bfc1d881c9078a054482a884f0fda503435b93ad0e8229f49cf89d282a3358c68d8d6f0fd634fa032c4410a421842030c3c50daa0184155815120aa215c3df80650772201c1e985e8900f0ee40d185e98d1e198c4ac8bcc87a70ee4193831b12ae3aa449641a387720f14155905510ae1efc193911312ae20845598e2103460aac4108e2115660f1449893351e79068e0918135181a306a032c03d00ae1b5403280730bd206661c781a3072d0196030803d00ae1b5403293ab1efa11ea032c3d300ca1a244fb406580ca015c01e83c50556415442687f702a21b541c78397033e06640b788070cc618142b88eaf0d69201e73c86150d5e397c0238415042a28ac920859a87a7015c2208065078a0aac82a884d0fee1b5473c815100c21a3c33186050ae23abc72a84151456164a032c15100ae00f44bd82ab00c2019434083d300ea01cc06a8171262217a69d58441111d0f4e02b803d00c20aac0a880650daa39e459c83c5116617a49d5844107a6223c19e88069167015c01e82ab0daa39e42f4834f27561104459888e8bd31b547be847b08821b541cb923102de14821e9c6d500ae110401e806112f60aac0a880650d02198c73c8b39078a03540b89311069e223c4598327067e10541a08b3905560f1425b88ef019a2434287926d0bd20f4c69a48ef878a0aac82a88570f7e21347f2884f0f260d049fb838b156623bc12088e5014253fc17f48ef84860fac66f84d291672eb4403c4150a9712dc403406592f61b541b1861513ee1a3c2f08065072e3df40cf819902de05c44208e5f1cb6387c10680471cd622ca0a8c057007a25ec15580610daa39e41e2834d0c36235c1dc858107aa01d44779447125a198c4ac80cd2a864f1442688570fee1efc1f383e9064e090c08081510aa21abc023859b03ca397a0a8c243086248c4286851f0a9605440aa8469037d25661558b9a925b39e430a86af1df123be1dc82ab078a23bc30b866320aa2e6c42780cd1d9a1fb4494d3ad121b2a543168d5c91df015c01e897b0b0201d41eb83d5069a243449484412462130c29090211c3623ba494c05708821b5473c89fd007a25ec2c0807507ae0ee41a682ab078a12dc4948e1f100d24a633182ab24621484a1c8e0917362ac2486c6d51cf2015c01e897b0b0201d41eb83d50d1e03ec79a935b23fe23be2348b8290a30c4c48d42ab85562752030c057007a25ec36a8e79078a140c28489290772160447786630d021a2c03080d5297624b442885510d5e1784325859b1219214659c8503078a1adc237846d28a6048c82a8b9b109e214406686db0fda4be46898846925b015c4bd850912521604477868129761b5473c83b90a0624b47aa859714561542477c6d51cf2015c4bd85091252160459c83b90a0600f41e294650c2a185c35785e108de28ac2c984b7125a415442b87bf11de0c9c712831b067e387ca2981231262255e1f395429263208455994cb1c4124b615588831a2612dc71088689253015c284897b007a1b54197861727561a0474f8396921b2ce425b88ef975a201a441c2ab1aad0e2e71093b0865f119c02b42aba966154c155403d80ae1b5401e85010cfe110c4bd86130ad6204a01ec32f0b52015c36a8883054a15ac1c586b107060dbc1bf8eef0b86030c11982391e1a020c08688ef1f6e25641b78f2301d20dfc7d283831dde089c1b18441292e223c7dd84cd062e2fe41348181007a3af2477c4670c26198c34593f720b6550a1c5c56b11060cbc02b88ef102656cc36a838a91df220c159832f00ae1b5428495b301aa08f49dc452b88621844286852a91070cbcad9876f8b8608f4477460f8daa183c1cb432f80ae1b542b5832f0a0219fc221897b1026184a38dc6db110515c606684d317360ef4636862d14990cbe77f83c5054a415442b87bf109a1fdc2b5839f1f720cbc7db84cb00ae17d43b7857107060dfc7c38eef1f4a02141878051044e1c6ca4b847b12063eb48d2888f1d120fb4801471b9f4a3ee47db84cb0d1e3eec67383270e5e550c07483ea8ae3204c15886d506c615c4a4b847b1206469484c917b085a24cc8028e8901ea24b42528eef1e461c6c75e45718daa204c35a850d1f6e3ee422883630c261a3c2188571070a38947778f2321c61f8c85c88611d7a232459648138c12181c23d8903207e1a3a3b7c56b073e0cbc1528fb71f72015c22886d50bea0d8c7b788130c2a1f6434092b7069a3e1c782876f0fd2438c79188af071a08bc64e48139ede3ee436a86af0d62177c03283931ea608ec786881302ee3ecc2cd9439021e15f45598be31e8e3af409782c3151122f68108de117c5220e59c8807963a49b22c0c3d50b010cbe02b86d5065e1d962ee86790ec91c0e67383aa8ae30f1436a839119ce05542a580cc86b30d340f183d707610cbe1e282a520aa213c3f6856b073e3ee402b85090a06114436a8571065e1c0c15980d50eca525c7d683590706)))) (q (q (ReplayFast.packedGroup 6 0x2741eb823712ae506c410880707ce134a04ec68f064e0ee401786b707be035470f892f013a27f478083e71ad105ce02b802f073e054404c4169807a015c017839f01320dfc1c282b30daa0d8c0248231046e119c30984732836085c22885f5028e42fc1348be31de23ebc7de81691f71051e20c837a81331b5430b89f707263d4c11d84670d1e01ce1da9112807b015c01783c5073e1b5435b803d05620264347832702b253b430983910bba177c4098f5304de2ce42a7941b20aa104442788570f7e051c0b98f0100e6387a0b9d50313e644346b44147828e3d920acc057005e0e7c01e8151856211043048419028337b472a4099873e00f415882b300ae00bc36a8049065e53b430983910bbe01ce0b98419005900f636a8636805f00bc04c823f007a019633f85c2807b015c03282b3005e02641c28373007a08fc36a87270b86031c22184e50c2616ec357815904b616640f28e5f00e6513c0de4099805e16a404c86630556028e9fb8bcc8133015c01e802f0daa0504063850108861394271868f29da184c2dd8e9b0d5e16640a88099064e0f141d78b39179a0aac05140998d5e16640ed936f0132028472f4151a8a2081c0ed82ff009a397a0a0c6d500ae00f403282b1005e170c119823902821a3c0a883271dfe0aac1e2802f1cca2ce41924151841e083409d8e5f162a00b20a0c057007a00bc2dd82ab00ca170c119823d0b521b540a085dd24be184c1ac959308da3104295414180ae00bc155850300ca170c11c8233056239940d3868d175a39c41084065805e019411f805712f6170a04cc5df042a1f2c0a08e5e80cb015c4bd802f0b52018433185c3047a399498893ab08620aac9fb857124fe2432030c97b13ee183a024c5010a120352017ceff00ae0264024802f0556019430d893100c101961e2905510ae1efc1dc8b3907a60c9c051895680c3015c01e82ab01320124030802f070a0dcc1bf858100ea2f341dc8b9b0cc61a3c71281bd076a0444a27404980c200bc1c2837306fe0ac41598057007a1b5402485dd09c619e430988b70c223fa40328d3900e63ce2024c099005e0184159805700920344498861b07bd012604c8057007a0f14155905510ae1efc030802f06e60dfc1dc82b105661b5445b8049297605443318b9b12ae0c9c115820d1fd2161c0f641518d1e068c2ca820d0b0d026601e805700c200bc1c2837305620acc15586d50a06140428485811dfe0f1482a88570f7e0ee404c871b113e255a04cd4bb07722e6c3f586631eaa3b5c236861280930ce44ac402f9dfe01240a8805704a2018415882b305560f1459c802f03ae02641e98327064b2f34051d05510ae1efc42787ed0f26112419283fd09a60edc796926d014643bc41093ad0bda2faa224c32512690f4e3478663179a0ede49f88ee864b4434796422b905a1a3a0ebc48d126102666928099082a1244016402f82a2018415582b1005e069e4968bcc8147415442b87bf0dda49b41f38920805f012412880570daa3494017867f08861a3c3098e9b1cbe0284a8d402f807a01240eb8d2502a2018402b825105620acc15583c508a21b5445b80d50e6e035c03a82930146198c30394970ae211ec38d8b9b27ee07f4192836f0526035406b88b703e205fc5cd93f7045616cc0fe8325034e25dc27c89330fc61f9401790dd0ebe01ac1268dfa864b3d0479b85471e89028e34791630145075e0b881d68147084410a81411cbe0edc30940499dfe054402482ab0dd60f1482a884f0fda24a4375882b078a415442b87bf109e1fb434c8807275a20843a08db517d5027634780f106490126024815104a2015c36a809d0cfe110c3478e9b19f250e42a5409d809205440308057007a094415882b3116e027406a81710482074c05184050de50ab640393f683db20b41fb8520813b02742618405094501260a8806100ae00f412882b105560f1436a84b7055a2eb419385631c3e01240b881ed11ca0904121876507a6198c224843129d91d96a5a9542889312dc1e2905510ae1efc42687f7109e1fb4459880711be4eb4224871318bd07b60b886d505620e440f68241037206d423d918b00c907b65d6833d03da006ca1c80ab05fd158e33f844312620da4309404980ae00f41e282ab04a20544156806105622eb415986d5116e1cdc0b8824103a6158c34494ed00920eda2b1cbad00ca1a242a5c6130092397a156c82b0a950546128806105620acc02b86d5069a05449c685630c360ab449889c48ac7177433c925f0c2618442c883b0855b50341e282ab20aa213c3f6861b0b26143429387411a26158a0a8c34d04a2018415880570daa20140a882ad0bba19e430980650c22047c1d842ad878a0aac82a884f0fda186c1d887651262101420a802d03be0ab4494c92901990ab634c884d1fca337c3a0838b0cc62624347865b0cae0ab470f8b368bd317a46b2469993be34fc5668bb082a3015c03082b104a220141a683b1179a3bfc0e489fd0556054466f8e211a261a624acc737025124c633f844309dd1cde45b80d51c3e1cda402c6eb096e1d9433c9413082a24523b2c61b26de04a2128cbcd00ae00f415585030a020184159850901aa05c436a8251100a075c1588765125b5034459898919be344a477cb9b1e5a26241de892091670f1482a88570f7e50342698f2d1312) (q (ReplayFast.packedGroup 6 0xbdc1978ab311d10aa6286927b109e1fb49fd8e2113123f3c31e87fb1a8509b6017807d0482105c9db827d08361d3c2ea86d50826149422885e70d6e4d24148867504c232148cf8eff272a198c340846708d60ce40b880d501ae0aa44d78101064e4b14286826d165e55441b7855b1a5e27c40458677000e1b7c87d436f8dba0dbc36e940d0d6e1ba43df87830f360fac17a837b011607e41b08b9c86f749ac4e9436f9376285c5be8b11195109b6a06835911c60cbc5d7945504d90d6693d8989109e4fbc68b42a982fe1b542fa8363071e071c911889d0c6a208c413882921361e2438c82a900e238446e48e13060a0b9c19a4339a81a1adc0df931104860ee419c86d9165e0d64662855b11c61c1c34f918c86b31b74378886f10ea20d43df83e9142d0ce6a0686b717360b3c471832f28aa4632120c07d005e105c9db827d08361d3c2ea86d5082614942a7846908e64e547e382b10566198c33c8e2712660a440b785bb258a2324286811f064a1cdc45b824106e651b2192c4b7064a0cbc5d789990e122eda197cd2f0d2a19646af8acd13fd0c9693d93f7109e4fbc71042cf995e27043e78b86855b02a4867889080fb01f40a59094853b170ca2692748533073430d426faa320bf2128c83d0d1d08ae0e1899d0381083618c915083af141c27f80d4829718c43128aaa80fb00bc36a93b70baa0134115802f00324edc0eb820d299e15bc02685d50daa0d8c9e884272532410c03e83f302964e547e392c50cc60dbc1c183ab1f5a3ecc7188ebd1dde4fdc22e878e841b01342ea86d5041a08ae207949905620502106c04d0baa1b549ac8427253215a41f99395007e4b1480d889506de070a0ebc02f276e01342ea86d500321074206856910f6526444782b1007e24cc01685bb11924b14802811f03ae096445e8f2f1d963c5470581f30c62270a0ebc6d5005e10742b493b70baa1034a4c803f009a0ac401688c900322e0c0eb81ed818e034412d41d7805e4edc026840d0daa1754a4c82b1005a223c20e887b0ad200fc962811f119224cc80281c306e60ec42dd8019206e3f1c33181d71c7e07b47c58ecb1e2a3f0c9fb83a3124507b6375887b156630cc4e1947119d1075e017840d206e1a1c7e341a78cb2120ca9e41a38dc62c920b9cb5913b505762c3859a82ab4a7ca0d927924823b440e2402f805e051a0a8c15102a9051e4408147155105662d18d4e82ab2ae43138da482a3187c3168abc828f189c6c740a38f62368c593409d94a2291a04cc657143101962d18a7e80c338ac1678f3e80af145c35a403d953218b46b5402f805e015c01e8061014608fc032823f013a0262051c06100ae00bc01e85670146051c1588607070a0dcc0a88231080e23540e04147828e015c017803d00c2028c340867f0ace055420c847b0aa24eac72f807502de04f479880d482ab015c017803d00c2028c2b384410c0a0544118846b28a6235429987b282a3051c02b803d005e0184051867f0cf21a0436a83df069a256449786b51fc20ed20a3c057005e00f403080a30d0219fc2b385090df248640a38373201207120a3c06100ae00bc01e80a30d02012411b867f0a12486419784190aa24eac72f813d028d028e2b386d502ba10648cf80a28133159c04c80490d1e1b544bd86151c4a569c35785e10bbe106446588d5037d026636a82b302ba1852030c057005e00f42b3809900c219fc34085c3047a054464b84190562181c6f6815502b10186030809d8ace1b5404e41558ace01242dd82390a2e166494f8419027a38da04cc057005e00f42b380990d0e05540b881511206325c20382b10c0e05020aac057005e00f404c86870cfe19e434086630ace035403a847b08621104a4b81510832104424e81551196223c93a850d18722f341d7875124de0f140b994a70aea16b42a6887082e71adc2f489df18d635bc68d81cb1a75054622094971dd24c4204cc057005e00f42b386d5013a0262051c6130882050204ec15102ba184a04cc6d50c2a27dc1cb841902de397a01ec03d0cfe02642e1823f005e00f402b80990cfe170c11e85a90cc60e7c04e838d11520a74a4b81590a9e028a04cc057005e00f436a809903460ac4303837f02e5068e0d1802f007a1a0404c83b9078a198c1cf855128661abc2f085df047605dc1ef801b021e0a640d3853683471b5402b802f007a19fc3408099073e1104a4b86050346387490c8ee90725069e2a790551736215caa18b19230d068e1a692b682e705cc35a416997362f3204cc03d00ae00bc36a80990562181c0b4851724ea1ad41a884191c6d05a602b802f01320ac40b48173883237b20b4c6d500ae00bc01e809d01320e7c13794970c0e0f1433181590a9e41542b888570f7e0ab45e641599206101c72a409d8d0e00f204cc057005e0e7c36a838f27561104774403d873e015c01786d5007a026404e823f02b2185c30988130a9e0ee42d488211799056622185c2813b0e7c01e86d502b253b430983910d5e3d4c11e85d10b75026636a85012b661dbc2dd85c30562145c11e88a90722184c1a8844108da3c9c016403d80ae0e7c01786d5007a034c06885010886138c49894ed0c360f7c1c88f53283610442b1403d80ae00bc1e2839f0daa00f41dc8099056605a4347832702e6184c2ee88130a9e415442788570f7e) (ReplayFast.packedGroup 6 0xa72177ce0b0ade0964a678f22853b00bc1cd86890d0e0bf445381fa83d700bc0d980190e46103c1cd841d276e0f6c14e825105fa02d430b954b09d207ac2b794cf0e0507ae46a81ea84a30bdc12841eb85fa02d430b954b09d203440f681eb185225aa0fdcddb1c5e11747d5409d813a06cc20e81fb2aa2155c00c802f13ca3f4ca6a89df1762346c36f84d283f700bc04e81b3081e422c9db827d083a00640fd89fd05de18c4271c02f1471128e0ef8f1685df329c290953124d907ee28b81fb0cfe0a742c984df09d254ea14eca2b29c654ea0fdcb570a2e164c2cc8239053902760fd81290bd618ac31884a3013a138a0fdc62b168217ac017862b183a243c2fa852b17821b1c3158631194e0bbc9368755194e1b1c998905510ae1efc426879d1fca14140fd8ec1197914ae017862b183a1d54363905510ae1efc3be8cbc813b3f74828809c89a71adc25c85a708be2762136c08b026a001a0d9c4d3005e4edc13e81b304da51cc6478ce917e22e2c537852b06861774a50426d805e16d42b8927b0c62213c3c9852a8367134c9db827d04da157401781b325d64ae45568a7306865284a7a85dd858e1e443ce904684db134c9db827d003200bc2ee86311b862e54360927b04da213c352879306b62e3a2eec02f0bba177e5218ca7145d17762b186c124f609b442786a50f260d6c51245b5975e329c60745719446329c51b45638b4a25aa2a5ceed0de1149e3c987ed0a4e4eb4352835b176d0d662a586a506b1153659292a10a1e04d45af45478a8e16944f84547a116415442787ed275a151c60a454b931249ec6e38ad68a8f09b4653850f176d14ae5f894f5171514866538ad68a1b16944d344d394e20b0467d8755058217d4251863109a50b0631589ac813b285455a82c1013914161a189e112fa22144de827f154a3b04835877d208e136407385b52721134e269894c89c733346d48b4f19060b6475244d3a4f621347f2906b154a13641e188570f7e1e744278793144e2264a7a8f612a9a3b041f3821b173d128e0178a3b0c622fd2224ce5f0c290f4e591859d16690e4608d8390878b22dc10a43ab8baa4e541f99498875306647be87328283103c0a043858b0e164a1c1c6a90c7d0c6618c82b6828317542118140856315a40e142a98dbe20d49cf955484832db41de8b7c80fb0b249ed402f80fa00bc20b82a907520904017807d08260eac2eb841b05622ccc8f282912082193c0ee8e04856322244e583b706d2415442787ed0f2609f41c1938f0a4e4eb434e82b124d90e0e1db836913120ac466f838485630e0c29386a505610eae154827d07520904017807d082614941d5894700521f2ca6b89cb076e4154427879313fa0da41e2926d1b3e196462143c5876e0f143228a4f0c4e31e21e2c9cb20aa21347f28bc515664fdc410946712fe0ef45b843ab876e272c1b48129167249b456b88e30c8a2644503862715e90da61c280650b46189c69443399b36189c55842a987520904017807d082614942f9942f082e102435786a9078a1f2c1b483b70b760aa4337839f0ad6043c08b8ebd1e1a3ee47d98be3156615f409787b4855300bc03e82410752105c1db89cb285e102420983c50f9627f425b85f30bb61aa4357852502de04ec09081d303b20aa419c80d3056e0f7c1cb433986721a3c70f83aa86733c448d78396855311cc23a8339040e0bfc15443c5aad6389a1d4c07d005e105c12083a9076f0e142a98d6d0c4e2a621d5cff328160e5a1d4c02f00fa104ca06824113960e141d1d055109e1fb49d6869886330c6417c439381e222421c5cf1126ad0c9682a884f0fda14bc19294e1178a19645cb43859aa2189c54543839a82189c543432593121a545d742b186b62e643308ad085535544936426da502149a120c241005e01f436a93b7068e106c2ea84170a4a0e7c96292b70ad60a94158805b1266232408d85bb05962f8c7dc424180fa00bc20b85d5064a1b549db834704fa1d3c209824104da22dc19c8e27128e467c77f866302522ce415486d9165e554419783830db6156c6ab93470aa631ba1c1c38318c224f45d343838aa631ac5d8888b1add0aa6017807d0a4a0aa4962433982762e0a192c6d50d020acc30a42a98a1a01f4017840908361d3c2ea93b7082e104c29282911be632148cf85211dfe198c340849d02522ce4154860f0b2e072419286db11c649b459286c51a8d0c96360927b1736213c42687a70fee3abc2828cb516f630d41d48afa855356cca5d859684db00bc03e8241082e1b549db834704fa106c2ea84130a4a09b415489470e4624cc1928eff13fa16ec609837f15160ce46ab434788d600fc9ca4339805e105c19785d5128e106c2048e55023e14345c182430f561b6436a802f0a4a175420d87231266105c19c8663068e38841c588750f7e0fa41f583b905a20ebc6e88de31bf207dc4d9437f8aa60dec68d8bb11ade0dbe32c8b1086731b5477f8417281a175435b8fc70c2a119c1b9868f075e0c9c1f587bb0f721fb47f283391c4237dc4d98c53273e319219cc5530a5a0dec09a8bb0865f32c42a98ca8864b05bc36a8393007e304c0e142a9805e01f43a784130a4a1b542ea841b04da1c8c499937d082e16ec77f82e3281a09040bf93b704fa10242288e550a1a0c943318fc70862119c23582a90d1e))) (q (ReplayFast.packedGroup 6 0xbc25c86271dd9077e01e809d0132251c0148413093a006c055802f03fa215417e8e1f03be0ed20fed3b704fa104c59c82fd064e07f4197837f1aad0cbe2a385b483fb0f6c59c940d07361adc066832f1d7e0dfc7fe8e851f4231842568ead172d0336845927b0746215c3df8c07194e1df45bc403d828e027404c803d1c3e0354340868f05f20bf42819518807b0334099802f21160aac82a884d1fca07f425186630de24ec41dc85a90c3600f42ba84e3294d128e25190810d1d0336461890d0e1203320fec68903f9138e0f18a290b3507f6099802f21160aac82a884d0fee0274251843108822f3401e88df294e078c0fe95b30c36165a0fec1fd13ee0ec20fecd9721fd04ce155802f0736026404e813108fe2f345cd866302660c9c347946505f209c45d6413382620aac5e6802f2116415442b87bf03fa0f9c490813289a70f6c7b78fa51f7617ec25cc93b17c1128ea76899288ff00bc09886668523187c4a841fd852224d448b93968133027423f841703fa026419c43c7805e30b43138a4283fb07f41e3809906d255444c4415982b2349a240c61f0c5a299a23fc099028d0ff636f8d9e878f026404e8413028d0ab60f283b4853b0794a5741fd81320eda093c0450559026604e8099024e105c0fe4099853a4edc13e809d024e04a42098099005e1b6c16d8359194e0d0cab38b2f1d7e16bc1974359974e168c5ce42db97fe168c603429d824e07f6094802f07b604c40178293073607f479f41eb8c2e28ac16d40998132049c0948b39053a554401786b706b24edc13e832f2ace2cbc19686e9277a1e6c75f81eb29ea156a1acc13311050a7604c8127025200bc14e93b704fa422c82a884f06b2149c2da429d96722c7414e42ef8d1e41ec30b42db8b261aac7644099813a104c5e6809d0826026409942918a1a301a137c77d07ce0eec63f41eb9d7e308a0a5c4d90e5d04ce1558988826300bc48381330c5a550c09883bb148504ce0178eed0c5a241a098ca590c5a320a093c5f5013a04c420b84130e9e4edca26841b269209f433a829104c20b6ca06802f024e04cc0a58adb159e337c568414b92ea1adc0a58d1725462ca20a5c14b1306337c4bc414b8686322c09a81250aa61f5432c8b3082672ba456f8ae10aa60d62093c5e7024e04cc017908b02962f140f5898d1332337c4c541eb83d609b6a8a8ba682971adc1a189ed194e1e6c825826d0aa6052c17789e284db345c40d86e8829704d42a9800713f2022c32d8d1c826700bc0998b5d130a2d7c56b94550aa61532099c6b70266268c4d589a1134a1b7c32d8b3e826704cc68b8c0b17fa1b7c33b832d17cd04ce09a800706c2022c3ea865b1805049e04e8451005e18d4412814b0d6e09b45e28965110e2884a2a8a23011654740038481024e04cc37d426d8d6e53d43cd904b04de09b44b782ef8dbe196c423426f9a2e2a4436f86e884db04d400387d50116196c541414b92ce287451b826d146904c6098814b04de284a0a5c09d029618b4aa28411055327a46a7414b89c62aa404e814b05521e5c4b285a714410aa654185a712dd052e2088563151504c6098809982960264137c62d1681026604c8a148297196c32f8d90826304c40a586b704de25d4154862d12fa2b545a58aff273e0d0c3cf87bb20c20f0c5a742a982961b1c4b18a151406286497083430dbe07ac7eb90570a9e048c506929f141e2842137c13102961b1c04e826f24da1044155414b805e2b943168a04826300bc1cd82930d6e04c49a4814b055218b41778bc507fa1b7c19693bd07862f42177c9ed05061e6c6de86e8855300bc1cd81312692052c1548a27156a1b7c17742a9805e0e6c098934902960a4c512861d051236f20a5c293005e0aa43168ac51802052c4d442a992ce287451d8a350512052e0458e748263027435b826f108e412c2088131029618b44f68bc08297289430e834320ae25b409a8a8c826304c4154814a853b00bc4c4926d0d8e0a7452142ef8c3a2aa2154c6df005e0aa43168ac516c62c444d442a9943a1a8451d429d805e18b4562869516c509be36e86df1582243a0a5c02f17563022098c02f184e18b451f409d826202740a541eb8d6e4154154884e836709bc17c4131813a4252092c5a5026a27d204ec09d005e06cc0988125135a175439184230be6103c13e8d870a9e2e3c6538bf2826302740d981eb083a33c409281eb005e02740d985d50e46103c2f981310736108c016827d17e60a741dc8e4b1e1e04445c78ca70a9e08ac52d4131813a00bc0f585d50be609f40d9841d0262100c14ecb8f068653d465387910f262194539879d0f7641820b0c0ef05f904c66c48bf716b62fbc5ee8659268d049604e81b303d610749db827d003204941778cf10539049601782ef1b121adc5fb8add116222d45f2899f17f62d6c74a8bef05521b0437484b92a3a058433b886f0f3603ac240847f0c820b5c3788361024a0f1caca81310df90bbe1778b030cb22c2a177c65b0cc2336a14ecd890d6e1ba43cd94f5171d07ae4d6809d813a18c40d9802f0ada00649db8723081e108c1cd81eb10aa0bbc017908b073600b46f6827d11aa128c1da92bb03ca08ac2a79055109e21343c98fe5053a198c2ef93b1156653d451c429d84a2393c17e833b07c107ae04e856d0366103c31881eb2922) (q (ReplayFast.packedGroup 6 0xad41f0954e81270264066802f073600f404e84170bea024c09883db0182074c0fec68102571a247d182e31f1a0b3c5d680eb1ece0984183812a83a73e8c228868f05de3ea419d833d220641ec22184cd01aa3a147b3821701be2e342358e2a8183074c340802f0132033404983db007a027420b813107363cfc7d185f50d120b8c7c682cf175a03ac1668f6704c203020e9c02f01260f6c01e809d082e04c41cd8f3f083210440178099019a024c1ed839b007a027420b81311f463ea4266868f067a17d425180b70156387c7b38e85042e0c5416182630102037c89a409381261a2401e809d082202640178093067605a419e809d0946077a049c03d013a105c1378411287200bc20c80930c0600aca8c88d11c9d05a635986ad26ee27da066c09d013200f401784170d1a1a1c06682cf055e2eb2095c2c720750306183903a8127101c01640598ace3aec29b403d80b2027401e80990a061054202841326de029c25280c1005e0f6c09881f105c611441cd8fa31d0a037c04987250fd213d42648f9f08d20aac23f40c19c9a186c3b383b480b300f40f8809905c60274228802f02560e6c0608169128e1c8c00d802905721f2c25081d301a6034426283e1122a0aec02c9103064207f419c43219f463e8474284a901be0c8427a4059805e034c06883e10bce0edc017952320aa213c3f6805903fa12e4a158627154d01662288fa51f463d9c79f847700b238aa15dc099025603040b4803d013a251c014802f03a6034c06883e10e46006c48a82b907361a3c19784eb1556493475f833883a700bc04c803d025603040b4809d128e05b401487cb09421c8c15c8103073607c41ed82bb0676387c34483b7042e074c269836904fa440c1088233078e07f425c86270bbd0f1e7d18fa11f4e3c2c00a8e8486d3026401780c12a46415442787ed06d20f6c01e809d02d2251c39182b9073617cc23b84690d5e1ac46e58f631556048c926852f03fa50aa15dc099013a00bca91803d128e05b439182b907361a3c33182f904fa0cbc1db82ba865f00bc1ed862709723d9c1638f8c82db0764a574169828e0306017809902560e6c01e809d0bea03044a3874f0e464edc00d80290f9612740b4833b067a387c87f910308da085c46983db21320a942b58e311f663dbc7db8fa501ca21420b4d3b704fa027404c894700361c8c3a7802f073600f434786630d020ad484585bb065e0f6c17e809b01aa05a484c82a5113a0aea0b4c1d302da4f32060c1690d1203020f6c2b504ee264a0b4c0c10d0219fc3318099007a027415583c702d207b21e3c0d50136180c1804169805e07540b483b10c32110472680a107f20c020b4c3b902d10b3e15a827105f1030604c802f02560e6c01e809d0d1e0cec15582cf088625ec15a85e10182184a167c0990d1e17d404e802f1c3e085c05b89f70c2e28ac4c9813107b611fc7d18fa11ece3ea423883151c56039448d40b78d1e026470f833b0bea0b8c01782b504ee00ac1308993093a04c41ed8fa31f423ea47c184cd016d04ae343812a857741544268fe50a96177a095c09902561c8c017809d007a251c0148501093a0e6c15d82b90036142422882cf0676387c1db83c72206234c84c844f0ad63eb47d98e311f763dbc7c383ef05924872236c35503bd0f1e22890090b7e11cc6e58fad1f663eec7b7851b1e8d0b3e04c812b0e4600bc04e803d128e0e6c15d82b9059e09f419783b7005e0f6c1cd809d09a611b423c889d155649340fe85de865f00a400d948503b22a72167c0990e4600bc15c809d1e7616fc2398aab076e3eb42fc8fba85771c8c01785d508ce18646f580c10d6904ae346812b013109be17c809882570be40959183052d04ae00e8bac819b420430b405388de00fc30b402180423e9201ec099007a0cf4961803d018a026404e833d005e0e6c02982ab0e460ad4ab382a500ea2272029c02f0132027401e850907360cf4a0680c7018a030c34786850cc60f8402989470e464edc15a827d065e422c93d884d1fca5214066812b0a9601d45a240538132027401e8509067a1a3c331805303db04c40b44053807a031c061802f018a0f842e1861b00a504ce23d84410859014e1d783b30d660d54737403d813a014c209814700a600bc01e80d101a602741f084130cfe110ca7683af0265014e017803d0132027425183b7005e026404e803d0a0a138c4a3801b0156128c0178099013a548c280905510ae1efc0f68327128e00a400d80d3057603441f0845105fe09f47278053078e09bc1674053805e0e6c0fe8b9b10423c7c7428f671f4603a40408053062a4842282c09d0132138c4a3801b01560bf2271c099013a00f4017814709471404069867f12f61a3c15a945d01690e8ea868d9086ff078c0ae432583c60c942cb86b30c150c960f18598825b186c261412b82560c9448585b482572e6c1928901004204ac519812d07962d720efc9931c3d00f6017908b0132027401e894703be0dfca4283b92b660ce41db802f013a026482a884d1fca0e6c4a38029089e1c8c15c8b9b0f2a53dca4385fb0bf23da21bfc3b7067200bc845809d013241544268fe507360f6c4a38029089e1c8c15c801b03fa2e6c3ca924d0cc616a4a43858706fe1a3c28194e30b250dfe4a3801b0e46161c0148e1f0826078424e859a83fb) (ReplayFast.packedGroup 6 0xeb496747a3810a4d0226ac7390f86150c26a8dff27c91e5e7768a6c85e30cb4178478f818a48123b4cdc50ed2115c7334783809e01547164215842a084c1168bb482631e6c09847258d561c923becf6909aa3dc23b7d11305f91db64e38b0d065a3b7a3b4cc7b1e0631ec7348ea28ecb3dec1d747558e4600b414782c28ea305840d9439187221ad23a0c413082e0d6239fc1d709850a5613882948e6f2cac09a89808e5f11f4683472b951616745514529938633b45c78c470a523382393c82f0f291c9635786b3256d199e7a986670e351a8628986a0876f0edc591471b8a2e146a34dc69b1a210fe6373870300fe0fe2381c91d19511bfe2b081288db30d347234685832e0e3209dc13b07891a0e06780d10d09168e2d18ca88583140c16046759dfe028a30fc03d1dfe2202122c7930f4e09122b0d2970d5e15822f6d30f174d17166928d388a4314846ab4561892a4ebc95383250b89120691984c288ff00aca3e44418ac23182122d0f30dfe23d2049c03d1dfe024c316861f007a18ec33a84810d06140c3768a3d178627ac6cd86dd0c3e23b423f88eb0882091419385ed190e1a3a341c61f0c5633f2049c03d1dfe024a220c3c3294217b49de40938cea18ac2f389ad007a1b64a7484410c3e12040498c791b36187c35c86831afd024e30f86b90822024c63c86e30b821ea43d6904b0dd217b487746a58b821a949d744418cea269c01e8703092a11045ef8c230aa6305c4a58c108e0718b430f803d24be28f2352c7ad0cc61a92379c48f0ca11a7617c82ff092602947268e4f269e1a72377c49319220ebc344873e8ae352ac2b8906a8ddb12543298d5b0d5e360236cc62d12d51b1623e86528d4b21d4a5546758c5a29fc01e865d0c3e25ac53195470c7628e45588893112e091635b86dd10660f0c7fe8245049219d4434830b09b24cb2294c3450a510d3e2f0834e8927178c24946838dc21a0a0d3c6df034d1a86370922482970c5c0a5469f81d24842294c5a50a511a760788e568293052494f420d841a0e5a34cc60b0b85022e4cc808b17491a5e4ee90e28d2b125c30d43859c6e0e12048c0df01210cbe287832e8d03034c3d140cd8a2e0332337c66f1a0519de464944e869f0d3c39546758d6e4eea337c5571ae50336066851a8ccf08f4a0d464d9c9a535c016464989da4a3231fc6ef0b0918de73183b08c6b274433089828c3b50bc01e46139ca224ca308d2ad270a1942178c2f12ac65502307cb2127361942304cca519a6120c65d45f98bf2369a04ec045013915862b089368c0f11f48f24605a936354a282d567155d06ee0dc81bb0a0917e66d68623157d157e2af87328ba31aa4355901f0ba117ae35c902c8bd3193c32885e30935010e2c2804305fd177e8bd93ec8bbb0ccc32745d1a9761c9c2ca45cd805a12642e645c18b4225222dac5a318c1169e32e86e88aa73afc2a945a183921922123c24713dd15d668a80568ae316a43318caa8adb0ebc4c983e08ac74ab48db864c8abb334c1e18c2e8ab735e4a124173a46605ca2acc1dd0a3a12642cc455398fe33141dd8c228a9b1b743ed454b8dba1b8c6dc8547937231740458af8848f091c661452f86663772295cf9f08aa3e8a1fec6dd07f914362dd850c8927124c329452789ca1942290c56112bd0e9633283a48a3717442ca450d86da3ee2284d1cf1c7d141649287f889fb13542658e3889d713ac70a44b994b6533c25c418b9ede062c77044f589ea17ec2fe8fb089eb3da42fc8f7289d73da422b8f6c89c70b247b48f191dc23dc47b68543059d0bae7998e7b05d63d5a003c0330062001a269c0e1049d12e64ae85591ae1128e7d885fd1ee5127e24f859f0b4e279a24fc9c90b42348a1ccc51707320fd42cc447f93d616846bf4471869a22e4447446d914224448794441934e168460b4419914e38521fccca90d6e20d42d18c9e878f251c00c43c19a9e16746be43b78b462c5a1b5c0e500d5058e1e0816306d50e6628b8aeb28350e06812861a86d3105c2b543399c6e4dba120c24117910cbe35e88dc8147028c55d432181d63142189c6c511b50bbe06c876c859f03842e042c3881a392215dc5e1233d0abe07e889a855700a43e54297870223c2137c3990c9d098e02790a883fb1b747a641ed809e23320e9c3510d2d05f62d3951c82d308ecae34153844a203a0a3c45d216504c635c84fc803b007424f412b81ce5682007c21f001d00561128014819b1d440a940c18dc64d1a05ac5a30fad01960328a8a813b0bdc95a4099862648b2049cd510b4a27aa030c1c7021e071201ec09d007a105c0a38099019a00f404e84170bea00bc1cd80930d02018409883db02550186049803d013a105c030802f08320a5c05a9041016f08dc8ab40b5aa9e0a5a049c061007a0264066802f0736027420b80c102620f6c0e94061807a0264066802f0736027420b85f502d204c41ed81fd005e0264066809d007a05a41ed839b082e04c479f8fa30bea3ea403086171ece0b0c9c5909b0e1e11ac3b48e2a80c300bc04c80cd013a00f4049816907b60e6c20b81311f463ea4266868f08320cf419d85f505c60ad405a8cf91f06009c01582610bc202dc3bd80d1088619040be86131f421aac25081cd11f6165484c936500c22e820b4cfd901831a3c19d8169018225ec0ef40c183da))))) (q (q (q (ReplayFast.packedGroup 6 0x153450041498ff6001c347864b0be601341fa888f0202393c13e84e7093a19e4331854f037605242138733033201d435585dd0b2a08f41c6802f035e2c1492d8099104d05262a78b2104fa11f428b941b082e4a7c93985a916b24fa409181b31c7e201c1b087911fca20746814101820205240ddc4b9082e0a920a4c1010a9e0fd43fd80070d1e083417e84e7093a19e432585f30b2207ac59093d5009a393c33e847d029200641e2927303761cca0a4c54f039217cc13e8df303ce030c0a48215082e19bc2bf8e3f1a1d08565d988268293153c2f9827d0dba052420b837b104e3e24597817d0d35052613e857f1c7e0852080c3f50ff6001c347820d05fa139c24e86790c9617cc2c8811d03d62c8435f93d503920134727827d0202105c00c8149248237cc0f38ed1018615fc0ba88211035085636e8227101d05d61b18e3f05c238d2080c5f3009a393c21382fd039217cc13e868f0cfa198c08081bb02ea0f1410a4175a81a05d40d1c1a3061e0cfc1b0417582ea09045e34175a81a05d20ddc1af24f21a14596410185fa17cc13e804d0d1e19f433c86630e6615ac0dd81ad24f2518c08085310a5d06ee2b581c9078a5034920838d088a06ec0bac17509c631f20ddc56b0482204c0dd8996841b1fec003868f07ea139c24e86790c9617cc2c8811d03d62c8435f93d503920134727827d0cc602242e280c301da4d941068417262e153c22283a50e820fe41208813170a0ef43fb424184822e6a1fccb6916e6337c5b543a5874a22240ba89b5090a31820bac64502ea21121d2c3f90c8a23f41d243f98dba31f482a884f0efe138c3738a4907f24d341db44e395e226243308c54888b1b6c40d87f9067e22240d183a5191a31bc6348ce527590e9606090ef0f36215c82a851883472edc5d78adb174a2dd4287866103450cfe491830f271e43bc5db8bdb0e122662187c7990f361fcc42b9055105635ea106c7fb0d1e192c2f9804d07ea139c24e86790392393c13e820d0fee206a106c20d05c3089c0178d0e844f1114649420d841a00bc767420d903618a46cd41eb8ff6001c34783f509ce127432585f30b22047434786790dad001e1fa833f27aa164410680070baa013472a907b227e127427381ea800f083419f93d507ea001c69280991d36464424e411595ee198462d4099851e0a340164007874a083413e83f5000e0a3c727868926ae00f4a06807d9b3a2f1c63e94b10181001e106833f000e41d46f981e6800f0e94106930b013a0cfc2c893d50ff60e84a7b81e31ce6186c0128bbd0d2a175c8a980d52b4e1ad4952804d1c6e413c06b845104c20454003839f02fe06fc5aa86d706c602642ed870f0e321dc439c909b0fd20b84113830f09aa3ad403e8ec2861f3ae476287891d6d089e08284e310c205941138f2a85c313f434990e31dce3bd418782e08d273b9477b87891dc513f67698ed50f123b6204cc0991ba6378c6ec8ddf0bfa230204cc0990fc61f7c85c8d771bde13f42718de51bd2379c10f87a289c704149ee409989c613f404c84f90eb237c426a8e3889c738f4720829b899213e204cc4fd09f2380c6e7821f03f20932003c45128da2b24003887d0d25001e5648451000e176c38c90dd0fd246f4412809909c6438c26588791e324bf478f41159c6e0984228817702fe1ccc5aa829b25761e0c34980070bb61c643f488250132438c08a8f2081333dc47d380991f5d20967d18f6d1f56247c91646939c0238ac7198dcd1c5e247c040869e8bb7001c03543a5841a0fd40268e4f0749171e017839a8a3320945a343a5841a0cfc34493570392105c01e827d102634043148d98841b0cfc2c8832707ea11f42f993b70c3a50bc2e385db093a031c28c8423019639447298f13118a045c17f820d11b220b434986bd170a2f145b28b7317b62f4c5a883c3074920b62e9883510921eec418882d19a63354a958cce905b154c1f345198be60fd4a17849d01a2176c19f859127aa146482180190c36079a28cd42f018e106c4b48f130a3120ae9d68d54841b1aa4358820d11510cfe415833e86f70dec4f7482b8bae3d5219fc689067d20a671582c91ecd11061e5844118f914862908da08117022c56d433f87ea31cc9ab80d3018e13941cc8595254a147c4a3833e904f503463e8bc7168e0304412c6611a590d5e13983568b8b01349849519051a17123fdc7fb209905262b781489043227429a81bb005e366431489c6903700bc409ca2d158629aca378a56901f201c35e884515da26c40be8c3e823b1ad4814811d1cb1201e6c48b93130e2e2456586b702f9201607080708ff71a1c9ab47f78fee0b441648f5a8fef388c1638e1682eb0ef4714817517091fae5358a57077a2b0a3edc0ef2a311f5e6848d0f0cca34323eac055010e133c866417982f605e4061920e8f9f3bfc01e47cb8cba34aa3dac3b50d62194a0d3c59f034d18e69ab84210926393c72683230ad9183635e93c6866b0374532411588ba00bca1785d70bce0cd478e81150c7218cc16485f5052a3c6208ad357063a117402f8f1b285e01341fa888f06c6208c414909b0e321e2478c930b0c1a4b148818e6d10d6321472d811b022a2b223c4c5fd1e090cd678d942f009a0fd401783630bce0c1407182d10c72208c413909b0f1245bc19a8f1905c632146f9802c8f63) (q (ReplayFast.packedGroup 6 0x385402780f31cf600c404080fd1e32035c061808526f24374168826300d205fc0c38157a2823aca042c0fd1e32087c5ac8f7080df32142d840678fbe5072032c28500ce01bc0ac808505b243c4196806480df01bc5be406580ca022e01e8aae810b01bc0328bc480df019c032803d02b2022c661406780de05641718065025200f463e406580ca0564171806f010a1bfc0ab83c10c3e019a0abc06f03120192042c065050a01bc0428157053e0bb40c48d94853f0b6c0abc085050a05643818ecd05520f041dd86cd0e560cb40ab8642810b0a141b1815905c601bc0f885e7060e1c0c76682a907761b341a4829f24ae252404282d517ae17b41d2950505121c1c198879128423c1c456879d09b215dc0288bbb0e2e554a14fc703050a05643d387bb053e1caa183c28500ca125492f82db05da0bc66cd862315610bb624a84450cc6194216dc28500ca056461b8a4f18fe0a7c9ce8570850b0a14037806502b20b8ca7586ff17be308c16d83bd14720bb45b042db97d20a1616d806f00ca056417186ff005e36847678c7d03122abc6c982850c460b646cc8eff1b390a160ac86e71986364c14282f085b700bc033408b9b3a022c557406582b2019447e835905060c1c01782da860f05642368065065a12dc0378c1f23ae0fe41dc81dd076505660ac83b6858307741b4415980de056447e81891b26056466182c100de23f45e3830718fa0b846d0430791fa019c03781dd253a4e3443181230772090c1f487bb0f26507c1b042c182b2019c47e8cc300de308416081dd253a218c0918243178e4cbc3c987bb07d20fac1dc832725de348465186b30d5a0d54248878485830564610806f11fa330c63e8bc707760c1a0acc06f007a0564381846d0312029c24a8cbd0582130a0acc06f02b212dc0c4861f0781056601e802f00de0f4c16d848502b21874599835904fa0fe4a7a8c1f00ca0eec3c882c71cfd12161e9862d00c90f4e01e802f00de062430f806f0ac230746ca857118ee21bc3d385c0876f2d1c03783d3076e1bfc5788afd169212142d4849b005e2b8a24dc03d25121abc3524485968e1b0403783d3076e1bfc5788afd077a1e5443787a7005e2b8c2e0803c88db168c64f4457851a0a3c30943f98b6a31521d4c23d24650aa679e8c6080df0ea41fc82a9012601ba222c6cd07961bc443787a70b4220fa220c27d0c390fe6a0686eb00de363401e43a9805e01ba1d2c3d307821c0c2f694eb29e63b321ceca4b0f22200c303926686d33254a22435d83122b9a19fccf926a650e4344804d1bb90ca6371830f818209f4a7e8366860f0c1c09190f30f261eec6d94307814e4ac4109824313290ba642288f504fa1e9c17c87bb20dd0b861de80a705c21eec3c987a721e6529447a42e19de64434121832710c6328c0e4891285a71aec1ae427783ca1732137c6dd1a9509ae35e931a84971b443648c30848300cc90a42278b1e3d2a05fc721095612b4268808701b6312c05f824b04fe0b4c1948ff0842b137c4214211863e0dcc87f82770ada0f6a090c6af0d620482106c085240d07ae070911d1009079e0e781af8ae616ea0d1c73715b105d69048175179e51ec56c419986d215ba0bacab7179e2d320a4d05921e5051e23f849a822b175c599826f00fe18fa080c7ed0f261694a99408b865a022a057c6d502820d34914408b850615e48cc8e4480c3115c2ed40578f7e1e6c3d6846c800f0fd40038ae70941001e1fa87fb000e1a3c273864b093a17cc33c82950ff6001c347864b00c2105c00c83f509ce127433c86110202506c02b85f3009a393c331808b16b206ca045d41b0b52105c13e849d0c7611f49a485530332009c04586f510de21d43c987bf015e2e6c2a7929f024623541b0839d0a56201a057d3490f2602bcaae8b84815f23143c9854b07d202bc41a86911b7636dc0fa81e6815f04548778bc68117540c87c808b1cfa3a3c74684550bfa342a045c08b0a8e030442283451d4218d2030c05707ea1fec003868f0c9617cc0268e4f0aa61fec003868f0c9617cc27383f5093a19e433e8101009a109c331863b04fa393c02b8149028e153c0ba8061015e37cc0ccc04d1c6e0e6c1308f8d1f063d9c7d18e85058e0b9c8e14175911222dc10888cf0e6501863a881b3128e0e6c03a8060828f1fec003868f07ea192c273849d0cf217cc0268e4f00ae109c1cd814682930e740a48147828e06647b781751f25066623b889d0f2d05d61638796828f3e947c68f671f462d5423b830701d63e7c71584c9028d05267c485550a421b3422086dd0de23e347c18f671f4621bc13582c70f26470c17494f50e8220d202bc1010ff6001c347864b0be601341fa84e7093a19e4331814900ae05d44478e4f04fa127423e8199073e30e20bac7fb000e1a3c33184e70c960fd424e86790202052402b85f3009a2c84727941b082e199c5ac91070ade4bb40ba40578be601341fa8b21111e393c13e849d08fa068ca0d871b082e015c2d48b59220e3c9411e93e90d7e3c4c0d981750a6a06bc3b481e727ee25c431489fa83cf28044cb89b7127a26fa0d7cd89100e1af40178c9919ba1db453c41a38be60134727827d084e066435583a88333165435a85a916b2441c35f81990422222405641999f1250340d9819927ee068a0ccd40d17522d1c696866102fa) (ReplayFast.packedGroup 6 0x441c2ad40f18a6a03d400a841702b211ac07887cf12b903c67b780150e66157c07880d11ee2450429d8ee082b314d47b780151ed205544aa80f127ea00f20aac5390a7a3dc48948ee081eb03d400a80010a6a14cc3d08f6f1ed205642288475082e101c0bb9001209a136c0c18185030e14c4a0d81e302aa253a0c3c2171c2a3dbc00a82271e1208cc11e8f191dc20714070810d12a225543168b1a830b18ec7b4800101aa0ccc1818f7309ea135c99f41838a7a14e4770817b87523dc20bbc15908a203d400087a11ed214d47b785330a463dac0bb8f710b760a9c91941798d1a3d620bbc3ef002a10e20acc0f500021e840258b530f1e142c72e84e10166185c0a5c4f5007a3662095c45b01ed040e3b98f0881f7116c29e80f7a0da21aa07ac53508163dbc07a84a50982104425d8f6b01ee065c8ec8f6f1ed211647708f6f1ed214f467640f79cf6005470a91d91ed2116c1f784cf10d61c3c3e187c1086a21fc29c857300bd03d629a8f6f0e5a104425d8e1501ea3da42df925f0d1a2274232803d14f103d622d8a5a81e3254c148895480bf16ec7b8401580be3c6407d8e15002a03c2036c68b1eb1005602f8f1902fe096400a8f6d01f6385403680ef88ba02068408f6880db03d40f8805f1e3200547b680ef00da020422387ae81033dcc0778e7b01f6385406c804f010200547b6805f1e3205fc30b84f514ea2274ab88f6702960abc7b8406d81de39ec07d8e150062036400a8f6d00be3c6434584e11eb2450c03684a5242d03d600a84731ed903be02f8f1901de082c75980f51c2a060c77081911ede005443b8f6c81eb017c78c80ef040e082c75980151eda05fc03c84791ede06147b28ee081df017c78c817f0002095c8568e1500be3c640bf822f1dc2060c91c8eb2802b017c78c817f04b2005402f8f1902fe00041058eb301de38540c18f971dc103be8568015802a03bc06880fb1c2a062c92e8e7b00be3c6407782331ee2005477082311ece03d402880df01021a2407b40fb82fe0004ae940f79ee613d40a540ef81ea017c1ff8f18802b017c78c817f18763acc0778e15032200542b78f6e81df05fc02f8f19045e05dc00d80ee802b114400a805f1e3230ec7598e7b02fe3d4c78481f701ea08bc06b803702f6000401780fb1ed603dc27a86171b3103ee25480b8802b017c78c8c3b1d6639ec0bf8f531e1207dc117817702060054234846b01f63dba00ad1e1204e3dc400a8f6a81f7064470a40f7863a139c8c240f5800205fcae98e1508c603d40f88e7b000205fcae98e151eb201b4388871d05de3d5a07ac17f00be096478c40f19ede062c0c88c3b1d6502e606f80b8801f003c77040d7899a132c7b98a311ee1017e0bf800100be385406b8ee10302451475940ef8002426206bc05f1c2a05fc06b8eb3031e03b69c38f6e81af017c70a800100ed017e02f824303263dbc0c68eb3030e043c0bf8cbe817355840474091843a086c7b382971dc1019e027812b00cd02162638f6a80d33c2488d8f6a80032d647b880011ed202e473d80851e3203d407d806901223daa034c0f51c2a03ec7ac80691eda132c0ac80d701da13cc3f0871d050a212a076c0fb1eb203d470a808100aa01a47b684cb02b2035c06380c3094a3d5c1fa8305093a18ec0768775218a1de486e872926e221ac1128ee102fe561c78440ed85ce0c1402a82dd258209847998e5901da0cd411282291e12045c77040eda1ba01b2042c08100aa01a47b681590d3e0b4410f80ed0cc601a47b684cb02b2035c0638dbf1b8202143f1881109e6129425484af09623dac9be8573123e16e425a85b6810b017c121815901860212076cf7301da3d6407b8e1501f63c640ac80691eda030c87187e3010b437404240ed810201540348f6d0996056406b830b06421a7c3f187df1e32437440c8aef01ea08a47848e151dc205e443540b980023da47b880691eda132c0ac80d709f203bc78c80ed1c2a01540348f6d0996056406b87df01e2098a000c001017239ec078c0f1053d02e67b8800101720b4670a80f7053f0b447ac40b98172056406b82d11eb203ec78c829f1d6606340fc91e310d50b461828f56853f01a47b684cb02b2035c909829e855307d4784429f80be0564061886b02fe45040c3406d85a2217a000c0691eda3dc426580011cf603b407880ef1eb201b470a804f1e3201a47b684cb02b2035c3ef826380062bbc0bf8187001f3d4c7844003809e1f8c3ef90dd001e000c035406d82b201a4ab48f6c800301a47b68f710996056406b80c70102000477080510452206439887df102e13cc25284a91ed6402c2b985b70a7649747b7400180d23db47b884cb02b2035c06380c500023c6407a95d51c2a3d64018826300da1c643f4956884c738541688f5882f305fc7a940919c2a00c47ac80691eda05640484001810201a47b68f7109960564131800f009e000470a80f71eb205e47b5809181220a161738f5682f3013c70a902700ea05e401788f284c705640348f6d01ae031c38787df09e612a47b5925d204e3dbc2358e15006213ea0acc0691eda031c22881591ede114c8e88f6882b30564063925c82b301a40abcf6d08aa3da207fc1a51dc103e60f881f51e1204449f9406980d21a1c7b9408590d605fc0c3818d02ad01a68408f6909ae03fc7ac830b01f2))) (q (ReplayFast.packedGroup 6 0x36bc470405180021e8444688e6802f086c0018eb3020a01440fc8037010e00540008dbf1b822cf439d90b920621c7439a875d26da04e409b84a50a46010423a8427111a0fb47b880bf002d043e0f881f9021b20f473d410389b600041f140d78eb61d1c06b40f180063acc0f98f6f01e203d470a40ffa6da39ea07cc015063a0c8c7ac80b31ecd03d61fa804108ea4f82078c0031d6608642c48f6d1bfa3dc470390011ed215cc22d854881af073c066c573200102ce0739176813b3b8408293e4811714e42a180ff1edd021625284a9084e020e0238e7a80e312fc7b584c7002a11442358e1501ca019c3f187df21ba2064038830302b2227203bd0091c2901a6a8b8e1480cf129425f808509e5008e06c801510d6008c38a8f710ebe330202ccf5705de3d62025c221002a1ce43a28819213a4b7418183c906c60e841ec8f66806b4f54784403190d6036490b400b913a1412002c26d178d000e00180b308a2016400a804b08e611d42338f6f1c2a3da40028ee10a7a002c7b580f71c3239ec3e4883d20620824081400b9c2a3da47b78ee10a7a03c400540058006012c02c80050976002e1fa87fb0859001602c80b30006027478c84671ed211d470a84731ede11447b5800b046a00d40f88005006100d611a8015107a39ec07b8539006348cc7b8400b80b202cc001809d1e3211cc7b78f09001620f473d81f506f5002e02c80b30006027478c84671ed23dac23a8e1508e63dbc22881f102f6001629c80cd1bf9000e0018f711eda02cc02c8001000a0274770800b099a13242638f731ed23dac23582f301ae227433e808a8017000c7b8800500163dbc018853d245e3da2018c0050096016401a8f6900620884784820528c500d60018f7104663db40598015000211ac2748e1501ca03541818b0f1e120814a28403180163dbc7b680b308a2005481a80090e1e00c41b58e148063452c002c00b1ede3db40598451002a000478c800508d601dc7b48ee10a7a132410d80090fbe22fa004c7c30e7210d40098166800b3db478c80e900063dc4025800b1ede02cc22880151c2a00140048e7b006a21ac01181c50e3208f43f480f91ed6131c9d4400981d2005400083cd094a12fc7b58087098e13cc3f187e121ba1f4441d91c500123ccc24390cf268a3d6470680671ecd001670a8f6d1e32000c7b880b308a207c401180051cf5008e0748015006221ac38887150e3a1d7c04792e30eee1294034400583e238540018f7100163dbc7b680b308a200541048f0904323e043ae875b21ba1d1c41d800503cd000e0058f6f1eda02cc000800303e2008c77080771c2a03d40418f1881eb01640118ee1013b043c0258195029d020e22886971bf9008e00181f11eda132c0058f6f0166114400a82290a76008c70a80830e7202740b38f19000a1002011c00b1ede14ec00181f11eda02cc228801508d63da409e894f03523c62001cf6d0996002c7b7804b0166016400a80031e32097c770853b013a008c041c4510105027629d8229002a1ce44068ad30b6e3c242b983ce81070394265916c80073db40058f6f016600540018ee10a76253c770824308a200540e2846b1ed21354ac1403580b2005474082a91209000e7b680b308a2000403b8e1521c6087c07480150fc61f9400190dd0ebe21ac03891c509a639ec1958f33219e3d62011ce150352253a005c0b3001611a47b4400b81ea06b478c819b1dc2086c0d88e15009e3db407480b308a201640328dbf09920b3c2a185411ee20514784808302aa1c7c3a490cd00463d640058e7b006207d404784b1224a4b8c68340238002008c1848f731c1a3d9a005c0f50362385402781ad1e32066c770821b1eda03a405982cf0a863dc40a28f09010613242288155219a0c0c3a4810d0a821514218854f00b2019400a80011b7e37040ac88050e1e1f0c39c839500163ccc01a809d1ed612fc1fa91090b160b149b4409d80ca0fbc82f81ed0bee0d2c3f8870114162a4a005c451100a1c3c39c8395064e012c10d90cf05ee02740f8800b082607ac96e8275077e4b6c01e89cc82b3440c6e541558862385400a90c921ba21ac03580711cf6002444e8dcb10a613d418e9102828b385402780b308a200549ea82391ed6051486e886b00e239ec44e8dcb0412433a0a2c4c900021f540a1c30301aa13b47b9820d1ead04f607484d50eb216aa07ac0590ad503c600a84c1097639ec0958f6a819b427c70c40b380b221eca8040598246005429180f51eda14d47b7805901663da40668ee101e204f470a80e507e6250c0a181c5171e270c12181450aca1ff440087390e2a1dcc43591c50ea607fa0a2c53b23be3dc209ec05900021a8a078c00108c21a8c70a40cd8a6a3dbc07a8f6d08be01640598f6923c200544a18143204e3dac7b8927519e6525477e40b38a6a3dbc07a8f6d08a6016467685390a7a05547b88ee1028a04f40a1823d23ea16ec28b81d31c8e33f42e180cd1a0613942768f730cca33fc37680b280b303c40a184510a6a3dbc07a8f6d0a46005400080591ed211ec26484111e26065c73d8ee101be421c3ff942280b303c40a184510a6a03d47b680150002104429984071e2611ac73d8e1501be21ac38c87e900b22c849cd8f6b1ee612a48ac40599c2a005401880591ede110c3d981591ee205de265921482b3) (q (ReplayFast.packedGroup 6 0x546c2883d1c1a08546fa82e303e23dcc9a283031eb20a8c10682df2582004410c91c880d300d47b780031d6600547b6806904823852034c0351ede3db40008f7100b239ec7068f7300c601a47b4800d1ed60fbc95f90c90fc622fa034c0011c1a3dcc11f84e901220354181831b1eb20c843f388150ce20fcc23591f280c73dbc228845323c23da201acf71287e00d4031806900b201ec2754091801a31649a2407b914e39ea034cf7109be00d4000850b00c600347b5943f1ed2130473d8069270e069400b406988ba3852031cf71006a000c75980150002018c70a803301c201ac388871d00d2137c28584a5098203fa034c01500063acc7b880631c2a00cc070806b0e1e1d1439c90dd001a3daca1f8f69099e0154043807b1dc2041410d8165103201a411c823f1e123d9c1e4919c80f73dc402c8e7b008e00d4676943f1ed200347b584cf07de00540018eb300c6385401980e100d61c3c3e184370d9e437402a854f010e00046df8dc1047a01a410c8091043a3c247b38117257638341c48f7322f617fc01682610dee042408591ad0a2901a60068f6b099e0154043800102862062031c03500024fa202cc0031d6607e4011403588a200347b5943f1ed20fbc267805500063acc00a800108e611dc7b68e1501d200cc03581550e1e1f0c21b84f51c1a3d9c10e95951ead003e0db8f98801b00d40018eb3002a003473d81591ed2003c7b6802301be07e40fb8f191e12405470a84eb0bb61c3c02c8ee109aa04f202cc11703a1003e0818034801b0fd401a80031d66005400084bf008e02ac0f880591c2a00cc031845108e63db4072806b0e221cd4006842d0a46159c09c8105020e003a006c001097e4c24391800d00d200d4031845108e63db402c81591ed238540728155106e13240238001097e02ac27284e71ee234947b984f50c2e4d0ca43863b0cd901a601a8063000212fc9848723001a00540018eb300b23854019845108e63db4072806b0e1e011c05583f526fe127469281db01ad018e00084bf008e02ac1fa842701961daa02cc047000200d423b807a806b000c01a8e7b00c600ec02c84bf08d601a202cc0351cf6018c01d800127ae03347b88f6f1ed214e43be80031d6601647848107006a39ec0f884bf02a615cc4a284f50c2e35b2031c0cd1ee211f470a80b900c6038c0bc8f6c819b00d473d84bf0199035e31d81f1180a139478480030002083c1198f5724063d9c706851b0bd103362728059006a39ec00180011e26441c10740619c9a0ed202cc0351cf601647b884e50b1e4dfa02cc0591eda00d473d8f6f002a035c06682071e32087c074824d0ec21fa403090e2819b00d473d847d00b23db4066806281af00d473d847d00b23db403181f1019b12fc92140639c2a039405c4059806a39ec23e8001097a01647b8806303e2490c70a80b901c2514478c406380c6164401a8e7b00b20334298883c819b000401a8e7b1cba20f403180351cf601647b884bd09b611f41038d251e32087c1fa849d019a385407080b8819b18ec181803b119e00b41718261163e3d5c16e8b0101f1018e01a8e7b09b64dfa02cc4bd0b1e08e4113830d0bc6439c327403580b23c640a78f71006a016478c80031d6607e401181070432035c07840599ede000c759801501ea38540318f6908b621ac06c8f0903ee0164066802281b311f407a80d9027b21b47b8406388fa03d406c8f711c2a018c4368f0880c70fec0018eb303ee018c09e40f581ea059e000951681eb3dbc0018f6901ea3db42298f6900063acc00a8f6d0046037c0f881f71e124064770886d1ee2132426a916c829f11f406c80031d6607e407a802281b3385406c80b99ede3dac0018eb31c2a00cc00a80b902ee3db205cc5a91ede000c7598e150066005400084db0976142c228806b0e1e1ce442c8ee1209a1e847b4877d0a72061410b823b0f8e247c7b34031a0da01aa009c02300ee008c0018eb3006e0054018886b10ce129438787110f861cd41428f59009a000c75980150d163dcc05c874b1ed205ac1f6801327b2515a05ccf7326ae41347b580b91ed2119c1f984dd2a9616fa05cc3ef02d501a61fa93df2015018622980631ed1008e7b680df00063acc01b816700c20fcc0a78f6f1eda000c7598037002a018c0118f71099602e490a84a51c2a402c020846b27bd008e03080631eda01a478c80231c2a11ac813406980c2018c1f9800100d204f60018eb3006e00544358031094a402c113857300b23c22030c14f1ede3db406f80031d6600dc04480151ed2114c26480b9094a12a47b583f502f63c6409e8227180a44240e68f090a6e15cc0c18e1500b201820c1c3f514f6001c495413d9eda3da42648f6f08a600540008f71242a13e470a87df09aa04f4770417b8992000c759803708a602e42548f6b094a037c00a88bf0fca1d7c1268777043e3c241138f7082cf3dac25484c70bde023a0a7c14f000211dc9f4414f9eda000c7598037002a38540a7886b00621c6425487e91ed605647b480df053505662349026829f3db42318e14820712ec081405980063acc0fb81070e1e1c443a2871d039e000c75981f7044a088c7b88f6709ca389402c41458002097209ec19d2ba5005e0018eb3002a3b8410d8017094a47c200bcee1002e090c05fcee100061cb484081c11ed2) (ReplayFast.packedGroup 6 0x3dc400682070b3216ea007c0111e321cf4004cf6900223c640008ee1002600242a1853d1ee23dbc0db825503e246940088f191cf6003c0114009802600240018eb31dc204140068f6b1ed20fbc267805500223c6404380171c3200d439d87d10e3a21fc243857300723dc42be8f09007607c41038e7b006e025437d82d71ead00ee0088f19045a11440f4801b259211647b740399dc2002401a873b0e3a1d1c01c804b03e2013c01d8f08809f07c40088f1900063acc1038a311cf63d6401b80dd011d00ee0088f1904663d5c0018eb3020a00548959201074246bc7b340399ed200347b583ef099e3b840048017087a00d439d87d1090e173c43f8e1908a2004c0018eb3020a015404380011b7e37047b986010c7a15fc79980390df6099c01d857b1e11012e0088f190466000412d403b80aa00347b5808700063acc08283ef00721bec0088f190466000412d80031d6600e439a871d00223c6400a81f1040e04dc73d827f012900d60068f6b1ed23b8400480171c3211441f784cf0026000c759810500aa021c00a800127ca4c947b88f670afe3ccc01c8035090e1f4c37e82651ead00d60008e0d001a4d1200bc0031d6604140068f6b07de133c00a80010f8a1f243e89031090e4f949928f711ece38349a240139dc23da40068f6b00063acc00a8e150066005c01a80131c3100d670a845d1ed1005e70a80091dc23da40088f190a863dc41198017246613aa00bc0031d6600cc0068f6b1ed2133c00a80171eda03948a3806a802f00440f78f1880271f243e690310e3202c476d40099dc2004c7b684a51ed200040048e7b002e385423a888d1ee208a40088f19002e385480a8f6f0a7a000c759800d1ed6005476d87430f9a116470c4017801a3dac00a801701f63dba00bc00d1ed60054239805108ba03da004cee100263db4252800d1ed63da426780111e32000c7598015107a081c78482210d1a3d648048e150066038c0048f6f08e6450c27086170032028a004c45b0a7a01ac004870e802712940018eb3020a00347b58f6907de01540088f19010e005400084a91cf6011c3d593090f1607c47848221002603940758e151eb2405417b8f6f1eae3ccc29e903504ca4752009c22100063acc0828f6900223c640068f6b00261cec85c87470faa073c181857d1ee208cc70d84ed00c5004e11084f100063acc082800d1ed63da4267805500223c6404380151db64f9429e8f711ede08cc80a8e1509d600cc035804b0e1d00460018eb3002a0004008821f002e3db402c80e91cf600ec2528f1303e209343ae90b900263da401a809c8027004400b8f6d01d2016473d80010076129478981f1008e02b400985a9048600347b580031d660fcc04284290a4649d4107804f1dc22bcc0198418809f210408b8e4d0c9a0264a61403b802e016473d80130076013c20c403b8022005c7b680e9001a3dac268821f010e448c009803b1dc2019c01a84a700c73dcc1888f56806b004c00b80591cf63db47b4806309d6114c01a807880c700347b583ef21ba432400b8f6d01d2000c759801519d6018c61e8e1480cf005c7b680e9001a3dac3f1901c8077000c7598105002e00447b680e9001a3dac268821f002a13dc3f187e521721d7c0b2885927ca093c1b18f6f1ed20efc92e934f1ecd004e0098f6908a2005c02c8e7b00223db410f800d1ed6021c0018eb3000211a42358f6f1c2a013c01d807100cd004e228801700b239ec0088f6d01d2087c0068f6b002a00041f780691ede14e467587c921921d7c009406988a2005c02c8e7b00223db4074821f002a000423b81550eba004e3f180130499019e0f88f1280c7004429c808b01d900d60d28f6e802f005c80480ef1c29005e01a80631ede005c03395351c29019e008821f00063acc00a803301c2478c03540178022000c75980151dc2005c70a803301c201ac38784d50101005e0318f6f08e6090c0068f6b002e39ec26080bf19d9018e01a8011043e000c7598077007700cc41d90df234100d6001810f1d6500460068f6b1ee2004426784c71ed2381c7b64011806a3dc4008803b00c63db201dc0351ede00442328076802300447b3821d006a3dbc0068f6b010e000c759803b1c2a00cc070891f00d100ee0338f7300223d9c036807b123e00ea03dcf7100aa231c7b4406d81d2039c03d403b9ee2019c7b984ed00223d9c10e800d1ed6021c0018eb3000243d440c878d0eb201b473d803b011a07c40f980a91e120b8c11c80d5063a0cdc7ac408d843a00347b5808710321d6400a80b31f0201ee7ac868b1ed901b610e80031d6600540fc8059016601b2033c0111ece087401a8f6f001a3dac04380031d660c5c0338e7b006e036c02c807b00ee01a6027806880f7019c73d8059006a3dbc7b88e0708b23da2033c0351ee20004033845100c63db426f913680cf00447b38317043a00d47b7800d1ed6021c0018eb300ce3854027803301c201a683f883a80cf00447b383171ee200044638f6900aa019c7b684df098211d42854067843a00347b58087002a0004074923d21261fa4009c1f100ce3c4a008c06900ee01a401a8f6f0022116c040401181c2000c75980331ee201a401a8f6f10761c4438e80111cf607e4046801305d5004638887350e1e1dc486e80e100063acc019804f00023d5c1dc800d1ed6)))) (q (q (ReplayFast.packedGroup 6 0x2172070d34f2b65037e6c78aa90542307206ec2770769036e0c4833e81630e7c056406183ba04a42ac85d700820182056c14d04b202b405840d986da3dfc6cc40cd819a23dc77f88ed0c4e225a06bc03507e1033601e88f6818b419488640bf8d72169a05dc2ab078d02e66ad87b5016e194204fc09f00c502ce6528cd319aa182476340b192123a9a056c24712b9025604a8062815753641898d7a815309cca3a9040814b50ec17c40a3874654343e5409fa1e6016204ec12f05a502568778058806f077401b4091881a11fa047d28d07b6001a046d04b088253d202ac0550531022e1a88646810f139434a4085822639ca041c5e11d55020611b87b080f7114428440798da6058a03bc441294101c6a1c81e880db3c147f8406b8bae194c72c863926a901a62c088d680cf01948c6406380c62f0c77f803d178d018e5e386271449017e362817c806b00d408a405d881a1d5202cc059149e31f43168c7700ba105c00a405d98fa31fc291806519be31aa02ccc47149e18c463e405580060e02027cad91656068c169404b8a2e4a62023c13505a5010602685f280770d3431b403199da00c4687403397462f6c0198bbe803b1984423401b83960e72001c003083e102c00d8517083a104405d8e4d0dfe24bc025860b02e5000e01d84310006013c00f804d0082105402386ed003a186c3b383b5069a1864051401d8dda006c19284c322421a1c0eb88a3007a00741cd831f00a32274557404f8dda000c027802b0856140c02885e10096006c37f805480a3000c027802b0856140c01d843100361bfc0288eab00960156261839313b50146025850306a6006c37f89db018a15b2027c29d1c6e0e14192801b0dfe05ca001c03b086210342108e4d00060ab41614003884210347268d8d076a17c40f2802d190a393c02784ff0a0e1a1c2c08617007a0e6c001404f8096006c37f89db00361bfc4688551024e2d64096404b80a2186a01dc01b0dfe00ec382900909861254025861a8077006c01d804b8dfe2d6402580a9009e014624a848d09221d9cad98e4a809f0c94240403b80361bfca7b86ed0076510c0f1804b070a00ac1a9827104f232142158e4f0a060c7c1f0834f070e49c426189db223e2242025c421082a011c223804a807700ec00d8293009e1abc3598051082a09ec2c340518f6e41e4025404fa5124c82025c29310f615a47a88fad0b8e05d201dcd8d0826186c2c987b720f221ec2b48fad1eee38ec1cd802f05922aba00ec03d073605d479f88a50aba368200dc01b0072007401d80a7115616341bc403b803600e401d82f7014a22ac0f282c3064e007427484ed01a6029c2c683250dda012c23886d9075e0ee4027805127fe104401785f90ba6366402a86231b2501560328c4500a901461d783b9188a028c2088065005e17e42e98d9900a2015655494f914d501461b286230cca36aa027c3870875012e0f282c307c215b47278619080a028a01dc01d09da13fc347401b891a00742c7801b1b16387a001c0010006366200dc01b003a163c17c90411cb1006e00e8491091a009c00d95b31ca50076376861b29ee511c19285970b2649d435586af0d66147401c80a5013e393c016945100761a2419d8e1f0d1a0bdc7ba84ef0ada084400e816908d211ac1b1845100ba0714a3182a51dde3c8c75e8d671c6100ee2c9851d00720294727809f29ee00b419282f9051a00ec025934f0d1e19fc0178d991b26188c557404ba9de035201dc039288e20f201cd12105f900de6ac83b4806b175c329828d051e4d5424c802c8067069c5e2403199321c4c627402381420bf200bc6051b3900566aa8a8b007a189c77f8d50802700f41cd80119b321fd4926400f8d86092a006cd9909120bec75e40098012000e2fd84a28003000400784671eda00347b580150012385422880031d6600cc072806b0e321fa426384f8801f000c75980091c2a00cc000801507e6420481b8f6d098a003c90a8f6e801f00041f9903709d23dc48408f6d292241e40048e1500223c640068f6b002a003c0d08f53232a1c94784859b0afa118c4a0400f800213a47b890811eda13142fa8ee1001238540728f73001a3dac0438f57268a0c4435393708013059c000c0111e320024000800f033a1cb2007c00100223c64004822f1ed23854007845b07a23dba007c0031d660004007800d1ed63da400a8e190f9a1c6461e80e302f100060ab800100223c640f880231cf63db4004801701ca004a00bc00d1ed6003c7b48e190f9a1c6400080111e3207c40118e7b0012000c7598015187a004e8758e148003003c0048f6900223c640068f6b00063acc00a80011eda406470a84eb006603940184001801e004478c8009045e00347b58f69002a000480c82571c2a06847b7812b0219003e0088f19001208bc000825b00223c64004822f001e068400881451e31003e0f88f691ede14e47b8800f002e020a007cf6900223c64004822f001a003c9b392bb0b323dbc29c805e801f004478c8009045e00040078f691ede14e47b8825d1c2a116c0018eb3006607c40068f6b07de0154043801502de004c00b8e7b040e3c2408392331eda03941fb806b1a6600b200bc0111e320024117801680273da47b785391ee207c40088f19001208bc0098e7b002f48cc011401380223c647b48f6f0a72) (q (ReplayFast.packedGroup 6 0x323407d8a0112723582010c03d1a0100460028723007a0e6c008806f21fe4b4c34787f5209a3e0c7d48fa10c823672008c031051e09f4002839b007a004c39183db0fea3e9c1b680bb0b0e0044010802b0826001c2c9402b873600ac9f48829155d00ae1cd8001018e0cf4aa58f8d0cc600aa010c40f07ea102480d80ad0b3615a4920822a80230f6c00886d70ce60082018c005073600f439193b70be60ae42ec8021800236641ed87f500224e6c010402b858e013a010c5fb1f51004e01e85bb002602ec0028723019e08fc11e80d1004200ac01882b700764fac826837880771b5c1cd8f4f002100c639185d5008224cc41e90810daa0bf415a93d2805716ec0028723004216a401585d5276e0104499827d0d7e1b543fa8da10f2a0254437402b80260344015844d23d200a44a3402b80261a0c347832701a236643918005019e0adc2dd823f047a08e406180210b5213d41cd839727d61aa42cc85f318ea2d5c2bf94890061004e01080050e4641a42dd85c32466034c27484ed2a7602ec15b802b0d5e1aa428d9241072e004a015d2330b8613b43478723000a034c274953b0b7602ec27280210be6010449991030dae130c13e802f118a01f2010c00520d22d64039802b2ba600ec1cf8005033206ec0728269004100ee35886ad02bd00ae03985bb16b21ac42f9827d00820014015803b27d200fc1ab823d23c2223c919840f017607ec07b403f838a3e140de403b928e044c08c946c805700ac292839a80574fa4358804101760e6c1b8888f081e03e2002c02b000a00ec01f805101221a64276839f0295024600285bb00561c8c358834d06aa17cc01e80e11cb20264690840f016100ee01d800480570014039802b007702443588355128e00ea048c7230c161a6491984e909da54ec3b2407384662d642dd80bb04b500ae00285bb0056251c1aa851f03ca182c28d402b800a00fc0158051a756185c2768698805700142dd800316b22234025803f00a2021c27689190d1e16649ff81e500561ac43548e5108ae187421185691c7e2abc3eb8364805707942f980410132103c80d80f90ad2071c95d837d06ea00aa028c5bb009651341bc403f89d21a643568355128e0eac83c400580e617cc002803b007e0eac35686d500a20fcc81b80d30ad901461cd8001007a09f430b86630cfe077c027889d058e40247c88f8f08aa3402027ca41145a29ac4568ac2807f01cc002803b20f200fc01e804f00a2103c1cd856910f633dc6cc4051808217cc7258e4d0132047c7a1404f807e00f4002907900e601042f9861b0e464d3c4688f7927d2013c02883e1107222ec89b868e80a34d3c079404f91a24d3c014840f0122578c285868f003202c471280f8807f001403985f3069a235c027840f07ee45ec8f58377003215a480d822b131e00fa027c3d7069a01042f98099076a076408f81170222249c027803d01dd013e19e938104a20bf201fc25901c900ee391803b05720d343b2403b80821c8c01d92d3075e393c1f98618807717cc01f80410e460d3436a802f258a05040578e5b1192047c08d81890762429c15880ac800b01cc02085f30e4610240028e4f1ef641f4853804e800b01cc0208723000a002ea7b8384800b036403980b30e9e102420b841308a217cc13e80410c360b8c4fe805101fe4204235800b0daa00bc027867700760db40588375037e05fc00a87db000a23a2005c03d0736143472681df001503fe30b85510d1200f41cd836d000214347ca82c70a09014692e84770c2e1544344803d0736014206cc0730812010406c40b380e6102402080b301b3251c72694d6816701cc20484130082186c39180d901664d3c468844f1e2622ec1f080f386fe393407f40b380e6010430d8723128e02cc0f2815c816701cc06c84170826005435d83d507ae01241dc80f3064e00f405940f3912206ca06cc4090082393a039cb8100e61a242f882f880e71abc30d859301b24d3c06883b90d621754079907909ba104c4a3868f064e01cc0ec84171f1200bc059c49f13fa36641b680b31ffa0f9c07d87b91fca1c9a079c0c709de1a3428084ff003217c4789830081b31ac42ea86a90d5e186c39183e51e9e164c07f8e1f0d1e03642c080f30be20c0207fc3e507ae036601e82bd01b103ee69e86591b6102563c9809481f315a44ad40f790f614a207acecb1e5e3a5c9278efa81e31b2459d893c81df15fc12d805a81db000c02a861b0916182c2de40eb867a4ce200bc6591b39001601e837b000a005c1b78d2c8177062405d40e98bae4d548f289472549020ea55906b09b20f0c1a187bf0f361c2c1f383e929ea411c073821f0105035623b856880570d34727802b1265033606690928107033415f406d819a4fc202dcac9037a2572027c04f0812106c44792c50106389c08f83b50812106c44786d50baa013c041802f276e0d1c2a882b3258a389c08d8391119203a420b856b115e51b2027c6d5276e0d1c204841b111e4b1401785d508d203a471382bb0cf2110c36a85d5005e11a49db83470812106c44792c501d2389c15d805b071e0c8ca2c823b01aa000420b8f890bbe026413e841308a2179c2fa8363289a236431980650b86174c70e8823288e2abc84d804f058e01b2074c11b11920b2c0e1895c81cb09a4017895c814b50dc05240e38cc6) (ReplayFast.packedGroup 6 0x4d4c17c914300a611bc0048136828b03043118060828700e4087811101ee050409e8657188a1b7c4238063085e045e14380ee821f050403bc13d00d7104400e862f01dd00e603580a700ee000c2dd861b007101de0358077021501e60ed809280ef016403182e101a500fe3c9803e80d703dc0a0813d0cae311403c806b02160434081806301a6154c6a2809301c6154c0f88343021e01643d28243048a01da035c10b00f203dc0a0813d0cae034c071806300da01ac08b407980c6034c03c810b0286045c02c83bd07320724174414381ee050409e865700f2042c36f803100b101e60a08c4501ee04341a680790126049c2898ffb0205050620e80cb002d0006000931c827b00046c940b1800202c202dc00100b504e6000895c815700040554033800200ca09bc0011b3104b600087ea82570004a96412780020db208fc001175104760008cac82370004a624119800251e208bc0010401044e0008d3082230004462410f800223ca086c0011ae1042e0008cc28213000468c41078002347a082c0011949040e0008d2c81ff00044e740fb800227ba07cc001170903de0008d9c81e700045f640ef80022aba073c001158503960008b4681c7000461040df8002335206cc0011a7903560008d7a81a700046d040cf800230c2066c0011ac1031e0008c5a818b000463340a580022f6a046c001137d020e00089b680c3000452b405f80022802027c001153d00f60008a2c801b000453540079a4a024a000c03d001a00044448006805f029c64486890c05000630f8d950002016430f8cbd0c3e2f041de805f068a013c3cf87bb005e4184145404f877a003417187cf007a18ec02f861f0f2643bc166802f0c4e020c612400d801a1f3c0a880c5001a00043e7805f0c3e013c0308c8117960d141e585af198d0186313805e809f0034017828a801b00bc0278006800300f4000800716660182000c00d000200bc1cd82930f9e017c04686b30d5a3a0c79d408d875e1d3479d4001805e00f44eb87cf0c3e0002006c02f0f9e187c05280018736037c00040078f9e017c30f8007005e189c0468c24800f00bc1cd803d0f9e00340038ae6818b1f3c5a140bb883a0192047c0610251017e017805e801b104c006405f94c6017c01e80bb001a50bc00884131562018c51c827d190e023a02fc03d0176175c35b80c5001a104c5588a1312d6017c53f40c58176013e01e800d0826013a05dc61f155102de225902724bd02b677f8069006a124c308848f0cf613fc277407d86661bca03ad41b0125013e027806180c20d7202fc6dd00bd012e09a8c6280830314450403fa1de09f467c403b9016018a01ac8d700d238342934027a21a0b94824400d803a18c4312803d1dfe2aaa005c0931dfe001e2eb864f285e175c14a80270646001c20b8d8d008219ec34495b30076002c11b94bb016e164c1998035075a056c08e94630d7e00fc44e80d500ea003431380ac807f00bc03e403b8b2a51041ed91af0e4a05c43b140279b1a00fa005c59123c9001e6c691e5000e363402580270b2a002c9ab8723190a175c2b1801d046e0c8c00c868907c24d24000802f1b3217f43148e871425009e005942f23ca363402590290b1e410401d400b9b1a012c00585d7008238dc69c80c706f1002e6c6804b0bae02ec2c9942f0b2a047436b8d8d004e012c05d85930bae0104005942f0b2a047406681170ba20e32066d42f0bae0a5205dd42f017637ca063c4970c9102ee6c6804b018e009c1c580bb0bae001c2e887d907b5031e946859903c22d6419940bb8dda00d2059c02105f901b636e86bd00d902be01082fe812702bc0498d83007a0d746be40afaa0e360a039cb33000901b603680728127360c03189e7015e024c00e8d37016641542ab8d628167018c4f38d83015e02cc30e827d109e1e4ca7a802f182d02ce049801d0c5635f2049c417005e024a057c0151d62358a049c08d01263062048c47b0e6610fc216407f8bca009c1a9806f00fe51d2046c03d011a0d8c0498eff1b1d02361b180930c4e2aa2041c6c10c863ab487893a109b209943bd407d958628b435e8a1b082e47942098065000e2a141dc866101c64d5a03cc51702b501de1e1879f0f7621bc823905300f20f9c83594ab062a039c2d980cc80e720d4374886f010501b635c86e90f3620d4437879f0d92172461594ab265e0f0c7b0906b231a09bc085866b0cd2060429f806c8043026c05088d7069a16041da8bd503b2345200ec021003a39da028c33b26a5007600e802f1a0100766808bf3003a187413e805100c60d0c04694f50f7a1e44583879d0022100c8308a7280a32ddc6808073003a2fcc363808d10e2107402880111936100c99d808e80a329cc77f805080e72fcc039807704fa50ba03bcd0116ee4bac6534073803a2fcc6808063011a340c438807729562c1c193866300221a3c94684bb011d00766808019003a2fcc03185d70be609f443d8ca6803b10745f9806319e21adc6c4808d003a335a035c1dd0731011e2d2804680231c8c008806b022901be1a983b480a3189c3188b08809f0f6c01fc00723c900ee2e8800680571b3c1974017802e00bc00840178056005c696402b918a0014015806300b2030413e84230b0900ae0028b3900c634b40158c7d00ca005ca4f8cad00630ef4187402b9672))) (q (ReplayFast.packedGroup 6 0x3dc32d806301ca043400980d301f6042c02c805d077a3b74025802100a5007e00e80f70cb6000c072401d882615a443d840d016e00ac00f8eff026e0074086402b8072479200fc069035e3f22008d0ef006e0d82000c001013d003e01089472531000e00183fd003e004409e80f70cae018c00780fb002a045c588400f8286000e0018011003e235c6ad8c91075e0ecc33d86b30d5a0d540078fd9005608b411a803500e2124c40f80328057324433d83331c3e012417e400f802204f477f81370b92000c46b800f075e0d546488663003e018c6ad86b900561a74021402b82461ab41a086b308fa003413e878506be00ac3c8805500d24aba024c3af06aa0ecc6ad80c3012e44040158e4c8023004400188d6808b042409a80fe807b01ec0664037810604d4062402d8cba198432c813d01ca222407b4029803e023c012c029004a04f4022802d0dc200ea014c02d00d200a400a851100ca007c0948045027a197c35c80370e5e497a01bc1370052005409e80450c4600dc01e40298822007c33a8128804b019400f812900ce00a43ee8029004a01bc09f9556808b007c0724037805a16743708037101604f201bc01f011d00b6014801f025200b401b8049008a13b453b402d803e04a4012806f0fba39340168699000d0096012802b0089007e00f802900060eca00fc01f020601cc09e865d003e019c00188d700da018a02ac06901aa02ac35040498052012200fc0030dde553c03f80a711760204076861b00aa0d549ea801f0672383c4314081814e22ec0c4873f098603440ea85030426218c45b84b280db034c085806d01c501fe00186ef021d01f6287852c80f7029409a805e80e311fc668406b827a0a1c03140698232034a033c59f0205014e0e4805280b700e4024401d88660072029c595012501262cb8092808b16640494039892a024a01bc497012500d60f1809280571264049402983ba024a012c51d0125008628f8092801b003405d8110801b04f4088806b00c9002601581068007000c0a18eff026e00341eb800905fa0bfc19e8e1f261600d42ee83330bc619443078497024e3dfa004c003001200341a683b507aa0f5c010863f24860bdc022802503ca03742ba8271017a227407740258006002400680210c7e0d3406b83d507ae332a006c00300124d3c46880e1001a0094160937d01710096a8c863e801b000c9a7800911760bfc2b686b1075a194ca0d8011028d00262088025001202b400880db00fe520a004c33d25850016026813c8007000c77f8137001a045409e862301dd000e07b86df000a000c051800d05f20bfc044833b067a0c9c00480290ada038435983ad0c36166a014c5810052021c01b400981ee001409e85cb0dbe000c051800d05f20bfc044833b064e0ee4004856d005204ac0498065024e0ee40028003014603dc36f813d0b9600241da81c90b062024439800d05f20cec2b685bb11f20bfc0b680a10d124f9c1b9837708921c9c178400982563e240328341069a002406780ab18560292006c003001a03a4024813d0072013632e810280931b740694039827a3bfc09b85c904fa01942f54023a1ee0292006c00304fa03dc002813d020602d400a40098126049c08d80ab03f9000e0018009001a218c9a980810d1a008a006c00d00720014001943908fe02a4026802c8073003407b8005027a172c32b8f890006024c370806507720be417f832701120054288802900720d047fe870d01be1b340794039867615b2014cf8900ca0ee41a683b50dd23ff40e48757011a0474101400d801a03ac34e83d700fa01a2006c00d0926002401486b30d5a1ac41a68355010a193c5ea88d1103e0c8c90c80338736016a014c4130006264c03883b4801b000c00482e3001a04f4002840d23ca50bc31c9357016202641b1935b02de4dac25f887b0ad2049c07a400d803a003407b8eff0c4204da012c0eb015a1a72006c63b0006044c07b86df000a043c09e8c450cae211c82587ef00c60054000945a801308c40048839004a08c4004833d001a090c1dc937b00e600a409e8c4501f203dc1fe80390cae019a012c23100120cf4006832707724dec0128029869a0ccc58f83b5015e19440ec8e58804b01cc09e80f707fa00e432b806506ce042a006c85b001308c400480b3001208c40488009001a04f435c82310df20f6c3b7935305f2081c13e8bad08fe0aec58f94e3026e028c01c8bd9006601940a2400985fa014c1ea800900520034118809b00420284053825d007206d40dc8049004a01ec00e404980921092029c39b001100a61188052801b08c4006807300a500360048231012203f412e825b0356067c0c486f900320f7c1ed86810ede251c18f935706ee081c01482ab0242004c30a844f024e3dfc09b400984620024006809081672e441ef4091a35e1a3a006c231001a014e0b0825a804b04cc048400d801a08c4012816104b9009645b934f0166002412988b7269e0d3401180f7004a014ca238093024e3ed4241810280a73834347402585e60092011c0db01da4dba006c0730045002611880fd04b60024039800d004722ec17c8023040e4882006c23101fa096c00480730df201240eb8e5d084a194401c4009801208c412183df063e0be413e889d001a00f407388ff00c1002611880fd04b61be41ef8681063e) (q (ReplayFast.packedGroup 5 0x2c3308102800b1b740728009001a1af437487bf10921e0407780050c1a0cb488782f503f203ea005c007083a0002004c00701960002003c007027a0134000800900c6000c069810b027a016408683bd00160044193827d05f10046422842f039221c400740098012009402c80d300c604f407282890216000487787911fca0d141de946f0b5e0724027800f8d961e542d485ad00e9002e38980410b5216b40e480748013042c00480630006047c003800d027a002c02f80ff01061974018400b8012018c003800d0016000c08f813d001e036432e80c90181003e02b80bf0205002e00480630006047c003800d027a1ae4063865d108e0184035842e8013034c07286dd001a00ec09e400780ee0002002c28301c90006031810b000e0014032800101823e2437183dd21aa09ac3dd834501ca009c0694007800e00a402c40078002005402380fa800b0084000810b00ca001c04e81390006047c1a280050012008c187827d0772154c096806b0e4600642f993b70a4a0c641c1894680130ef41944005800a042a003c0030216031406683bd00020194194400580020034031949f0006047c031800d000200c401e4001800a000433080e48003000408140058002004400280a30026005c00383c6800b008400281f10c760b8c000810b001650bc09e865d021203641de8063008a04040048a0902921eec140828704921e1c8864009877a0d141ad81010f2221bc77f8655001204da005c27d000a1b9c031834506b61e643f9810d002a04d403e400580220004002810500160232002c001001e50bc002400f800209f400780ff00be197409e80630bae3bfc0788136801f004400081030017000432e813d0032003c0058947073e0e6c03c808a8023000c02c80150002018c081865d0cb204f407b801b005a03ea000c02b005e007c00e813d0cae03dc3738063068a000406692b9024a27d402f8123025e029c028813912c20f12000c01d027a195c07b801100023bfc09b4011805e0ef408540018d92018c015802f0742007409e865701ee197c00080330f2a21bc43a87930f4e00fc3df801121e6477408e83e71de60a0414391c0806707242d4810b00b60b840e580fa800300bc031834500560e841d388450f5209f48258cf9000100be00e813d0cbe0084072402b803a04f432f80e4803f007409e865f01ca007c010c00300b1007e0868015003a04f432b80f70dce00840318a8f027203ec053805112c204ec00f40218a06007409e80630cae03dc3728021020204dc3dd86790216034c4b9910c80430d1428781311495007e281802f26de105458f8e36803b062400a801f003a) (ReplayFast.packedGroup 1 0x140038001028250bc13e810b021a00140018063012a00140698003000221bc02c83bd28de072400740058216034c03180e5000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42798 : (runProg 6 (evenMask 217) (s42798,get4 s42798 0) p42798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h64 h69 h84 h85 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u116 := (R u52 Z2666 52)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have good : Claims4 f s42798 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z675 u30 30),(R (R Z5056 u124 124) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1703 65),Z5458,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2630,(R Z6783 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4058 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z873,(R Z5142 u84 84),Z873,Z873⟩,⟨Z1877,Z5572,Z1877,Z1877⟩,⟨(R u120 Z2858 120),(R Z6978 u85 85),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z386,Z4737,Z386,Z386⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5246 u96 96) u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u120 Z2062 120),(R (R (R Z5691 u48 48) u112 112) u124 124),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3323,Z7300,Z3323,Z3323⟩⟩,⟨⟨Z547,(R Z4935 u124 124),Z547,Z547⟩,⟨Z1379,(R (R Z5347 u90 90) u96 96),Z1379,Z1379⟩,⟨Z2316,(R (R Z5819 u48 48) u112 112),Z2316,Z2316⟩,⟨Z3531,(R Z7639 u85 85),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z716 7),(R (R Z5077 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1757 98),(R (R (R Z5492 u48 48) u112 112) u124 124),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u52 Z2669 52),(R Z6829 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z290,Z4206,Z290,Z290⟩,⟨Z926,(R (R (R Z5164 u84 84) u107 107) u127 127),Z926,Z926⟩,⟨(R Z1922 u69 69),(R Z5602 u96 96),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2945 57),Z7061,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z436,(R Z4794 u90 90),Z436,Z436⟩,⟨(R u71 Z1174 71),(R Z5267 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u107 107),(R (R Z5724 u107 107) u127 127),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3376,(R Z7446 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z579,Z4955,Z579,Z579⟩,⟨Z1447,(R Z5369 u90 90),Z1447,Z1447⟩,⟨(R u62 Z2358 62),(R (R (R (R Z5852 u48 48) u112 112) u124 124) u127 127),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3575,(R Z7735 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3833,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z754,(R (R Z5100 u84 84) u124 124),Z754,Z754⟩,⟨Z1794,Z5522,Z1794,Z1794⟩,⟨Z2735,Z6875,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),(R Z4422 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z973,(R (R Z5189 u84 84) u127 127),Z973,Z973⟩,⟨(R u98 Z1963 98),(R (R (R Z5634 u48 48) u96 96) u112 112),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u57 Z3019 57),(R Z7136 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z477,Z4841,Z477,Z477⟩,⟨Z1235,(R (R Z5292 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2204,(R Z5756 u107 107),Z2204,Z2204⟩,⟨Z3428,(R Z7524 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z595,(R (R Z4990 u96 96) u127 127),Z595,Z595⟩,⟨Z1559,(R (R (R Z5397 u48 48) u90 90) u112 112),Z1559,Z1559⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6411 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3620,Z7783,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z156,Z3875,Z156,Z156⟩,⟨Z811,(R (R Z5119 u84 84) u96 96),Z811,Z811⟩,⟨Z1836,(R (R Z5544 u48 48) u112 112),Z1836,Z1836⟩,⟨(R u62 Z2792 62),Z6898,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1049,(R Z5213 u107 107),Z1049,Z1049⟩,⟨(R u71 Z2013 71),(R (R Z5665 u48 48) u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z509,(R (R Z4903 u124 124) u127 127),Z509,Z509⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5320 u48 48) u90 90) u112 112),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2258,(R (R Z5788 u124 124) u127 127),Z2258,Z2258⟩,⟨Z3475,Z7583,Z3475,Z3475⟩⟩,⟨⟨Z638,(R Z5023 u107 107),Z638,Z638⟩,⟨(R (R Z1604 u96 96) u127 127),Z5426,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2548 121),Z6744,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z683,(R Z5061 u84 84),Z683,Z683⟩,⟨(R u98 Z1741 98),Z5467,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2655,Z6793,Z2655,Z2655⟩⟩,⟨⟨Z247,(R (R Z4126 u84 84) u90 90),Z247,Z247⟩,⟨Z882,(R Z5149 u84 84),Z882,Z882⟩,⟨Z1897,(R Z5582 u124 124),Z1897,Z1897⟩,⟨(R u128 (R u120 Z2913 120) 128),(R Z6997 u28 28),(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4749 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1137 7),Z5253,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2075 120),(R Z5700 u124 124),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3337,(R Z7322 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z553,(R Z4941 u90 90),Z553,Z553⟩,⟨Z1386,(R Z5352 u90 90),Z1386,Z1386⟩,⟨Z2321,(R Z5833 u124 124),Z2321,Z2321⟩,⟨Z3547,(R (R Z7649 u28 28) u85 85),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z723 7),(R (R Z5083 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1761 98),(R Z5498 u127 127),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u52 Z2676 52),Z6836,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4266 u90 90),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z941,(R (R (R Z5172 u48 48) u84 84) u112 112),Z941,Z941⟩,⟨Z1928,(R (R (R Z5610 u48 48) u96 96) u112 112),Z1928,Z1928⟩,⟨(R u121 Z2955 121),Z7075,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z450,(R Z4800 u96 96),Z450,Z450⟩,⟨Z1184,Z5273,Z1184,Z1184⟩,⟨Z2159,(R (R Z5733 u48 48) u112 112),Z2159,Z2159⟩,⟨Z3384,Z7457,Z3384,Z3384⟩⟩,⟨⟨Z583,Z4960,Z583,Z583⟩,⟨(R Z1472 u30 30),(R Z5377 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2401,(R Z5859 u127 127),Z2401,Z2401⟩,⟨Z3593,(R Z7740 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3841,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z772,(R Z5104 u84 84),Z772,Z772⟩,⟨Z1814,Z5526,Z1814,Z1814⟩,⟨Z2744,Z6885,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4462 u96 96) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u52 Z980 52),(R (R Z5195 u90 90) u96 96),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1984 7),(R Z5639 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),Z7164,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4861 u48 48) u112 112),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u57 Z1248 57),(R (R (R Z5297 u48 48) u112 112) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,(R (R Z5761 u48 48) u112 112),Z2212,Z2212⟩,⟨Z3445,(R Z7528 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z599,(R (R Z5005 u48 48) u112 112),Z599,Z599⟩,⟨Z1564,(R (R (R (R Z5402 u48 48) u90 90) u112 112) u127 127),Z1564,Z1564⟩,⟨(R u57 Z2509 57),Z6718,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,Z7827,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z162,Z3879,Z162,Z162⟩,⟨(R u1 Z821 1),(R (R Z5123 u84 84) u96 96),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u98 Z1846 98),(R Z5550 u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2842,Z6927,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4651 u48 48) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1080,(R Z5221 u127 127),Z1080,Z1080⟩,⟨(R u71 Z2021 71),(R Z5671 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7238 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z518,(R Z4911 u84 84),Z518,Z518⟩,⟨(R Z1363 u28 28),(R Z5330 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R Z5795 u107 107) u127 127),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3501,(R Z7590 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z5036 u48 48) u112 112),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5436 u48 48) u96 96) u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2561 52),(R Z6752 u85 85),(R u52 Z2561 52),(R u52 Z2561 52)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z5065 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 Z1749 98),(R (R (R Z5474 u48 48) u107 107) u112 112),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2659,(R Z6806 u85 85),Z2659,Z2659⟩⟩,⟨⟨Z270,(R Z4142 u84 84),Z270,Z270⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5153 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1902,(R Z5590 u96 96),Z1902,Z1902⟩,⟨(R u57 Z2933 57),Z7019,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4759 u84 84) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),Z5258,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),(R (R Z5710 u48 48) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,Z7366,Z3352,Z3352⟩⟩,⟨⟨Z561,(R Z4946 u90 90),Z561,Z561⟩,⟨Z1390,(R Z5357 u90 90),Z1390,Z1390⟩,⟨Z2339,(R (R Z5839 u48 48) u112 112),Z2339,Z2339⟩,⟨Z3563,(R Z7692 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z739 71),(R Z5088 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,(R (R Z5508 u124 124) u127 127),Z1765,Z1765⟩,⟨(R u52 Z2686 52),(R Z6844 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u7 Z304 7),Z4321,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z958,(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),Z958,Z958⟩,⟨Z1940,(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),Z1940,Z1940⟩,⟨(R u121 Z2962 121),Z7096,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z457,(R Z4812 u127 127),Z457,Z457⟩,⟨Z1196,(R Z5281 u107 107),Z1196,Z1196⟩,⟨(R u98 Z2164 98),Z5739,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3390,Z7490,Z3390,Z3390⟩⟩,⟨⟨Z587,Z4967,Z587,Z587⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R (R Z5383 u48 48) u90 90) u107 107) u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2417,(R (R Z5871 u124 124) u127 127),Z2417,Z2417⟩,⟨Z3609,(R Z7753 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z785,(R Z5109 u84 84),Z785,Z785⟩,⟨Z1818,(R Z5531 u127 127),Z1818,Z1818⟩,⟨(R (R (R Z2769 u85 85) u118 118) u125 125),(R Z6889 u85 85),(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R (R Z2769 u85 85) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4498,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u52 Z989 52),(R (R Z5199 u90 90) u107 107),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u7 Z1992 7),(R (R Z5646 u96 96) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z7185,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4870 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1277 121),(R Z5305 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2244,(R (R Z5769 u48 48) u112 112),Z2244,Z2244⟩,⟨Z3451,Z7548,Z3451,Z3451⟩⟩,⟨⟨Z625,(R Z5011 u127 127),Z625,Z625⟩,⟨Z1578,(R (R Z5407 u90 90) u127 127),Z1578,Z1578⟩,⟨(R u57 Z2524 57),Z6728,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3663,Z7843,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z166,Z3883,Z166,Z166⟩,⟨(R u65 Z840 65),(R (R Z5129 u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1853,(R (R Z5559 u48 48) u112 112),Z1853,Z1853⟩,⟨(R Z2848 u56 56),Z6941,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4659 u48 48) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1098 u30 30),(R (R Z5228 u48 48) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2030,(R Z5676 u107 107),Z2030,Z2030⟩,⟨(R Z3233 u64 64),(R Z7254 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z525,(R (R Z4920 u84 84) u127 127),Z525,Z525⟩,⟨Z1370,(R Z5335 u90 90),Z1370,Z1370⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R (R (R Z5800 u48 48) u107 107) u112 112) u124 124),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3517,(R Z7594 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z652,(R (R (R Z5041 u48 48) u112 112) u127 127),Z652,Z652⟩,⟨(R u1 Z1675 1),Z5444,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u98 Z2596 98),Z6759,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z707 7),(R Z5069 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1753 98),Z5482,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2663 u116 116),Z6812,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z286,(R Z4167 u84 84),Z286,Z286⟩,⟨(R Z915 u90 90),(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1914,(R (R Z5596 u96 96) u124 124),Z1914,Z1914⟩,⟨(R u57 Z2940 57),(R Z7043 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4782 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),Z5262,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R Z5715 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3359,(R Z7413 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z575,(R (R Z4951 u90 90) u127 127),Z575,Z575⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5364 u90 90) u107 107),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z5845 u48 48) u112 112) u124 124),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3569,Z7701,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z746 71),(R (R (R Z5095 u48 48) u84 84) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1789,(R Z5516 u96 96),Z1789,Z1789⟩,⟨(R (R u52 Z2692 52) u56 56),Z6864,(R (R u52 Z2692 52) u56 56),(R (R u52 Z2692 52) u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4362 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z967 u84 84),(R (R Z5182 u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1950 u34 34),(R Z5626 u96 96),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7115 u85 85),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z462,Z4821,Z462,Z462⟩,⟨(R Z1207 u56 56),Z5287,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2194,(R Z5748 u124 124),Z2194,Z2194⟩,⟨Z3422,(R Z7508 u85 85),Z3422,Z3422⟩⟩,⟨⟨Z591,(R Z4978 u127 127),Z591,Z591⟩,⟨Z1553,(R (R (R Z5390 u48 48) u90 90) u112 112),Z1553,Z1553⟩,⟨(R Z2425 u48 48),Z6067,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3614,(R Z7763 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z5114 u84 84) u127 127),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R u52 Z1826 52),Z5538,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u62 Z2780 62),Z6894,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4527 u48 48) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1032,(R (R Z5206 u90 90) u124 124),Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z5657,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u52 Z3079 52),Z7195,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z499,(R (R Z4883 u48 48) u112 112),Z499,Z499⟩,⟨Z1296,(R (R Z5312 u124 124) u127 127),Z1296,Z1296⟩,⟨Z2251,Z5775,Z2251,Z2251⟩,⟨Z3469,(R Z7578 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z631,Z5017,Z631,Z631⟩,⟨(R Z1600 u96 96),(R (R Z5414 u90 90) u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2541 121),Z6735,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3670⟩⟩,⟨⟨⟨Z189,(R Z3979 u84 84),Z189,Z189⟩,⟨(R u65 Z853 65),(R (R Z5136 u84 84) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1862,(R (R Z5567 u48 48) u112 112),Z1862,Z1862⟩,⟨(R u120 Z2852 120),Z6960,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4669 u48 48) u112 112) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R Z5234 u127 127),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5685 u124 124),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3318,Z7284,Z3318,Z3318⟩⟩,⟨⟨(R Z543 u107 107),(R Z4928 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1375,(R (R Z5342 u90 90) u96 96),Z1375,Z1375⟩,⟨Z2300,(R (R Z5813 u107 107) u127 127),Z2300,Z2300⟩,⟨Z3524,Z7615,Z3524,Z3524⟩⟩,⟨⟨Z663,Z5047,Z663,Z663⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5452 u124 124),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u52 Z2619 52),Z6776,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z677 u30 30),(R (R Z5057 u84 84) u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1704 65),Z5460,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z6788,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4094 u48 48) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z875,(R Z5144 u84 84),Z875,Z875⟩,⟨Z1879,(R Z5576 u127 127),Z1879,Z1879⟩,⟨Z2863,Z6988,Z2863,Z2863⟩⟩,⟨⟨Z387,Z4743,Z387,Z387⟩,⟨Z1129,Z5247,Z1129,Z1129⟩,⟨(R u120 Z2068 120),(R (R (R Z5692 u48 48) u112 112) u127 127),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3326,Z7302,Z3326,Z3326⟩⟩,⟨⟨Z548,(R Z4936 u127 127),Z548,Z548⟩,⟨Z1381,(R (R Z5348 u90 90) u96 96),Z1381,Z1381⟩,⟨Z2318,(R (R (R Z5821 u48 48) u112 112) u124 124),Z2318,Z2318⟩,⟨Z3534,(R (R Z7643 u28 28) u85 85),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3793,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z719 7),(R (R Z5078 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1758 98),(R (R (R Z5493 u48 48) u112 112) u127 127),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u52 Z2670 52),Z6830,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z291,(R (R Z4225 u48 48) u112 112),Z291,Z291⟩,⟨Z935,(R (R (R Z5165 u48 48) u84 84) u112 112),Z935,Z935⟩,⟨(R Z1923 u69 69),(R Z5604 u96 96),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 Z2946 57),Z7063,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z440,(R (R Z4797 u90 90) u124 124),Z440,Z440⟩,⟨(R u71 Z1175 71),(R (R Z5270 u48 48) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R (R Z5725 u48 48) u112 112),Z2136,Z2136⟩,⟨Z3378,(R Z7449 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z580,Z4956,Z580,Z580⟩,⟨Z1461,(R (R Z5371 u90 90) u124 124),Z1461,Z1461⟩,⟨(R u62 Z2365 62),(R Z5855 u124 124),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3579,(R Z7736 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z758,(R (R Z5101 u84 84) u127 127),Z758,Z758⟩,⟨Z1797,(R Z5523 u107 107),Z1797,Z1797⟩,⟨Z2740,Z6878,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4442 u48 48) u96 96) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u52 Z974 52),(R (R (R Z5192 u84 84) u124 124) u127 127),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R (R Z5636 u48 48) u96 96) u112 112) u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3020 57),Z7138,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z479,(R (R Z4842 u48 48) u112 112),Z479,Z479⟩,⟨(R u57 Z1239 57),(R (R Z5293 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R Z5757 u107 107),Z2207,Z2207⟩,⟨Z3430,(R Z7525 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z596,(R (R Z4995 u48 48) u112 112),Z596,Z596⟩,⟨Z1560,(R (R (R Z5398 u48 48) u90 90) u112 112),Z1560,Z1560⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6713,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3642,Z7791,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z158,Z3876,Z158,Z158⟩,⟨(R u1 Z814 1),(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1837 52),Z5545,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2825,Z6900,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4622 u48 48) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1076,(R (R Z5215 u48 48) u112 112),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z5666,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7222,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z512,(R Z4904 u84 84),Z512,Z512⟩,⟨Z1341,(R Z5321 u90 90),Z1341,Z1341⟩,⟨Z2262,(R (R (R Z5789 u48 48) u107 107) u112 112),Z2262,Z2262⟩,⟨Z3495,Z7585,Z3495,Z3495⟩⟩,⟨⟨Z641,(R Z5025 u107 107),Z641,Z641⟩,⟨(R Z1605 u127 127),(R Z5429 u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2550 121),Z6745,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z689,(R Z5062 u84 84),Z689,Z689⟩,⟨(R u98 Z1743 98),Z5469,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2656,Z6795,Z2656,Z2656⟩⟩,⟨⟨Z267,(R Z4130 u84 84),Z267,Z267⟩,⟨Z887,(R (R (R Z5150 u48 48) u84 84) u112 112),Z887,Z887⟩,⟨Z1898,(R Z5583 u127 127),Z1898,Z1898⟩,⟨(R u120 Z2914 120),(R Z6998 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4750 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1139 7),Z5254,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2078 u112 112),(R Z5701 u127 127),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3339,(R Z7353 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z555,(R Z4942 u90 90),Z555,Z555⟩,⟨Z1387,(R Z5353 u90 90),Z1387,Z1387⟩,⟨Z2332,(R Z5834 u127 127),Z2332,Z2332⟩,⟨Z3548,(R Z7682 u85 85),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z725 7),(R (R Z5084 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1762 98),(R Z5501 u124 124),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R u52 Z2680 52),(R Z6839 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z4286 u48 48) u90 90) u112 112),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z942,(R (R (R Z5173 u48 48) u84 84) u112 112),Z942,Z942⟩,⟨Z1933,(R Z5611 u96 96),Z1933,Z1933⟩,⟨(R u121 Z2956 121),Z7077,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z452,Z4803,Z452,Z452⟩,⟨Z1187,(R Z5275 u124 124),Z1187,Z1187⟩,⟨(R Z2160 u34 34),(R (R Z5734 u48 48) u112 112),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z3385,Z7458,Z3385,Z3385⟩⟩,⟨⟨Z584,Z4962,Z584,Z584⟩,⟨Z1473,(R Z5378 u90 90),Z1473,Z1473⟩,⟨Z2412,(R (R Z5862 u124 124) u127 127),Z2412,Z2412⟩,⟨Z3594,(R Z7749 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3854,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z779,(R Z5105 u84 84),Z779,Z779⟩,⟨(R Z1815 u107 107),Z5527,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2757,Z6886,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z328 71),Z4474,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z982,(R Z5196 u90 90),Z982,Z982⟩,⟨(R u7 Z1986 7),(R (R Z5641 u96 96) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),Z7167,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z488,Z4863,Z488,Z488⟩,⟨(R u57 Z1250 57),Z5299,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2213,Z5763,Z2213,Z2213⟩,⟨Z3446,(R Z7530 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z609,Z5006,Z609,Z609⟩,⟨Z1566,(R Z5403 u90 90),Z1566,Z1566⟩,⟨(R u57 Z2512 57),Z6720,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,Z7831,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z163,Z3880,Z163,Z163⟩,⟨(R u1 Z823 1),(R (R (R Z5125 u84 84) u96 96) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1848 98),(R (R (R Z5552 u48 48) u107 107) u112 112),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2843,Z6928,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4653 u48 48) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,(R Z5222 u96 96),Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R Z5672 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3228,(R Z7248 u28 28),Z3228,Z3228⟩⟩,⟨⟨Z519,(R (R (R Z4914 u48 48) u84 84) u112 112),Z519,Z519⟩,⟨(R Z1364 u28 28),(R (R Z5331 u90 90) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z5796 u48 48) u107 107) u112 112),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3503,(R Z7591 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z5037 u48 48) u112 112),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5438 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2564 52),Z6753,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5066 u48 48) u84 84) u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 Z1750 98),(R (R Z5479 u107 107) u124 124),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2660 u116 116),Z6807,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z271,(R (R (R Z4161 u48 48) u84 84) u112 112),Z271,Z271⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5155 u84 84) u124 124),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1903,(R (R (R Z5591 u48 48) u96 96) u112 112),Z1903,Z1903⟩,⟨(R u57 Z2937 57),Z7024,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4761 u48 48) u84 84) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),(R Z5259 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z5711,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,Z7367,Z3353,Z3353⟩⟩,⟨⟨Z564,(R Z4947 u90 90),Z564,Z564⟩,⟨Z1391,(R (R Z5361 u90 90) u124 124),Z1391,Z1391⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R (R Z5841 u48 48) u112 112) u124 124),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3564,(R Z7693 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3808,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z740 71),(R (R Z5089 u84 84) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1773,(R Z5509 u96 96),Z1773,Z1773⟩,⟨(R (R u52 Z2687 52) u56 56),(R Z6845 u28 28),(R (R u52 Z2687 52) u56 56),(R (R u52 Z2687 52) u56 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4322,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z961,(R Z5178 u84 84),Z961,Z961⟩,⟨(R Z1945 u34 34),(R (R Z5619 u96 96) u107 107),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u121 Z2963 121),(R Z7097 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z458,(R Z4813 u96 96),Z458,Z458⟩,⟨Z1203,(R (R Z5283 u107 107) u124 124),Z1203,Z1203⟩,⟨(R u98 Z2171 98),(R Z5741 u124 124),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3412,(R Z7491 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z588,Z4969,Z588,Z588⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R Z5384 u90 90) u107 107),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,⟨Z2418,Z6029,Z2418,Z2418⟩,⟨Z3610,(R Z7755 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z795,(R Z5110 u84 84),Z795,Z795⟩,⟨Z1823,Z5532,Z1823,Z1823⟩,⟨(R (R (R Z2770 u85 85) u118 118) u125 125),Z6890,(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R (R Z2770 u85 85) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4506 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1024,(R (R (R Z5201 u48 48) u90 90) u112 112),Z1024,Z1024⟩,⟨(R u7 Z1993 7),(R (R Z5648 u96 96) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z7189,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4871 u107 107),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u121 Z1279 121),(R Z5306 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,(R (R Z5770 u48 48) u112 112),Z2245,Z2245⟩,⟨Z3454,Z7561,Z3454,Z3454⟩⟩,⟨⟨Z626,(R (R Z5014 u48 48) u112 112),Z626,Z626⟩,⟨Z1579,(R (R Z5410 u90 90) u124 124),Z1579,Z1579⟩,⟨(R u57 Z2525 57),Z6731,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3665⟩⟩,⟨⟨⟨Z182,Z3885,Z182,Z182⟩,⟨(R u65 Z845 65),(R (R (R Z5131 u48 48) u84 84) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1855 98),(R Z5564 u124 124),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R Z2849 u56 56),Z6942,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4665 u48 48) u112 112) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1101 u30 30),Z5229,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2052 u48 48),(R (R Z5680 u48 48) u112 112),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z3234 u64 64),Z7261,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z531,(R Z4921 u90 90),Z531,Z531⟩,⟨Z1372,(R (R Z5338 u90 90) u124 124),Z1372,Z1372⟩,⟨Z2295,(R (R (R (R Z5801 u48 48) u107 107) u112 112) u127 127),Z2295,Z2295⟩,⟨Z3519,(R Z7596 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z653,Z5043,Z653,Z653⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5447 u48 48) u112 112),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6760,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z710 7),(R (R Z5071 u84 84) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1754 98),(R Z5486 u124 124),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2664 u116 116),Z6813,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z287,(R Z4170 u84 84),Z287,Z287⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5159 u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1919 u69 69),(R (R Z5597 u96 96) u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2941 57),Z7049,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4785 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1163 71),Z5263,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R (R (R Z5718 u48 48) u107 107) u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3372,(R (R Z7424 u28 28) u85 85),Z3372,Z3372⟩⟩,⟨⟨Z576,Z4952,Z576,Z576⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z5365 u90 90),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R Z2347 u125 125),(R (R (R Z5846 u48 48) u112 112) u127 127),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3570,Z7727,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z748 71),(R Z5096 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1790,(R (R Z5519 u96 96) u124 124),Z1790,Z1790⟩,⟨Z2719,Z6865,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z315 7),Z4374,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z968 u84 84),(R (R Z5185 u84 84) u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u98 Z1951 98),(R (R Z5630 u96 96) u124 124),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7128 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z467,(R Z4825 u127 127),Z467,Z467⟩,⟨(R u120 Z1212 120),Z5288,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2196,(R Z5749 u127 127),Z2196,Z2196⟩,⟨Z3424,(R Z7512 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z592,(R (R (R Z4984 u48 48) u96 96) u112 112),Z592,Z592⟩,⟨Z1554,(R Z5391 u90 90),Z1554,Z1554⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6257,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3615,(R Z7765 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z5115 u84 84) u96 96),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1827,(R Z5540 u124 124),Z1827,Z1827⟩,⟨(R u62 Z2781 62),Z6895,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4561 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1044,(R (R Z5207 u90 90) u127 127),Z1044,Z1044⟩,⟨(R u71 Z2007 71),Z5659,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7198,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z500,(R (R Z4884 u48 48) u112 112),Z500,Z500⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5315 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2252,(R Z5777 u124 124),Z2252,Z2252⟩,⟨Z3470,Z7579,Z3470,Z3470⟩⟩,⟨⟨Z632,(R Z5019 u124 124),Z632,Z632⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R (R Z5417 u90 90) u124 124) u127 127),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 Z2542 121),Z6737,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3675⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4002,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z859 u85 85),(R (R Z5137 u84 84) u127 127),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R Z1869 u116 116),(R (R Z5568 u48 48) u112 112),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u120 Z2854 120),(R Z6961 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4670 u48 48) u112 112) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1125 u85 85) u118 118),(R (R Z5238 u96 96) u107 107),(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R Z5687 u48 48) u112 112),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3319,Z7287,Z3319,Z3319⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4930 u48 48) u112 112),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1376,(R (R (R Z5343 u90 90) u96 96) u107 107),Z1376,Z1376⟩,⟨Z2304,(R (R (R Z5816 u107 107) u124 124) u127 127),Z2304,Z2304⟩,⟨Z3525,Z7627,Z3525,Z3525⟩⟩,⟨⟨Z665,(R Z5050 u127 127),Z665,Z665⟩,⟨(R u65 Z1698 65),(R Z5453 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2620 52),Z6779,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z679,(R Z5058 u84 84),Z679,Z679⟩,⟨(R u98 Z1739 98),(R Z5464 u107 107),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2651,Z6789,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4099,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z877,(R (R Z5146 u84 84) u124 124),Z877,Z877⟩,⟨Z1893,(R Z5579 u124 124),Z1893,Z1893⟩,⟨(R Z2877 u127 127),(R Z6992 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4744 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),Z5250,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2069,Z5694,Z2069,Z2069⟩,⟨Z3328,Z7303,Z3328,Z3328⟩⟩,⟨⟨Z550,(R Z4937 u90 90),Z550,Z550⟩,⟨Z1384,(R (R (R Z5350 u90 90) u96 96) u124 124),Z1384,Z1384⟩,⟨Z2319,(R (R (R Z5822 u48 48) u112 112) u127 127),Z2319,Z2319⟩,⟨Z3545,(R (R Z7645 u28 28) u85 85),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z720 7),(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1759 98),Z5494,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R u52 Z2674 52),Z6832,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z292,(R (R Z4226 u48 48) u112 112),Z292,Z292⟩,⟨Z938,(R (R Z5170 u84 84) u124 124),Z938,Z938⟩,⟨Z1924,(R (R Z5606 u96 96) u124 124),Z1924,Z1924⟩,⟨(R u57 Z2947 57),Z7064,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z446,(R (R Z4798 u90 90) u127 127),Z446,Z446⟩,⟨(R Z1177 u85 85),Z5271,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2149,Z5728,Z2149,Z2149⟩,⟨Z3380,(R Z7450 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z581,(R Z4957 u107 107),Z581,Z581⟩,⟨(R Z1469 u30 30),(R (R Z5372 u90 90) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2367 62),(R Z5856 u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3589,(R Z7737 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z761,(R (R Z5102 u84 84) u96 96),Z761,Z761⟩,⟨Z1803,Z5524,Z1803,Z1803⟩,⟨Z2741,Z6880,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z321 71),(R Z4446 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z976,(R Z5193 u90 90),Z976,Z976⟩,⟨Z1977,(R (R (R (R Z5637 u48 48) u96 96) u112 112) u127 127),Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z7155,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z481,(R Z4847 u124 124),Z481,Z481⟩,⟨(R u57 Z1242 57),(R (R Z5294 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2209,(R (R Z5759 u107 107) u124 124),Z2209,Z2209⟩,⟨Z3441,(R Z7526 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z597,Z4998,Z597,Z597⟩,⟨Z1562,(R (R (R Z5399 u48 48) u90 90) u112 112),Z1562,Z1562⟩,⟨(R (R Z2453 u107 107) u127 127),Z6715,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3644,Z7793,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z159,Z3877,Z159,Z159⟩,⟨(R u1 Z817 1),(R (R Z5121 u84 84) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1838 52),Z5547,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2836,(R Z6922 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4623 u48 48) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1077,Z5216,Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z5667,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3181 62),(R Z7233 u85 85),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z514,(R (R Z4905 u84 84) u90 90),Z514,Z514⟩,⟨Z1353,(R (R Z5325 u90 90) u124 124),Z1353,Z1353⟩,⟨(R Z2264 u48 48),(R Z5790 u107 107),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3498,Z7587,Z3498,Z3498⟩⟩,⟨⟨Z644,(R (R Z5027 u107 107) u124 124),Z644,Z644⟩,⟨Z1614,(R Z5431 u96 96),Z1614,Z1614⟩,⟨(R u121 Z2551 121),Z6749,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z700 u110 110),(R Z5063 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u98 Z1744 98),(R Z5471 u124 124),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2657,(R Z6796 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z268,(R Z4134 u84 84),Z268,Z268⟩,⟨Z897,(R Z5151 u84 84),Z897,Z897⟩,⟨Z1899,(R (R Z5586 u124 124) u127 127),Z1899,Z1899⟩,⟨(R u128 (R u120 Z2924 120) 128),Z7002,(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4754 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),(R Z5256 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z5703 u124 124),Z2083,Z2083⟩,⟨Z3341,(R Z7358 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z557,(R (R Z4943 u90 90) u107 107),Z557,Z557⟩,⟨Z1388,(R Z5355 u90 90),Z1388,Z1388⟩,⟨Z2334,(R (R Z5837 u124 124) u127 127),Z2334,Z2334⟩,⟨Z3550,(R Z7688 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3803,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z733 71),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1763 98),(R Z5502 u127 127),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R u52 Z2681 52),(R Z6841 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4294 u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z943,(R (R (R Z5174 u48 48) u84 84) u112 112),Z943,Z943⟩,⟨Z1934,(R (R Z5615 u96 96) u124 124),Z1934,Z1934⟩,⟨(R u121 Z2957 121),Z7078,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z453,(R Z4804 u107 107),Z453,Z453⟩,⟨Z1193,(R Z5277 u107 107),Z1193,Z1193⟩,⟨(R Z2161 u34 34),(R (R (R Z5736 u48 48) u112 112) u124 124),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3386,Z7480,Z3386,Z3386⟩⟩,⟨⟨Z585,(R Z4965 u127 127),Z585,Z585⟩,⟨Z1485,(R (R Z5380 u90 90) u124 124),Z1485,Z1485⟩,⟨Z2413,(R Z5864 u124 124),Z2413,Z2413⟩,⟨Z3596,(R Z7750 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3858,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z780 u48 48),(R (R Z5106 u84 84) u107 107),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1816 u107 107),Z5528,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6887,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4486 u48 48) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u52 Z983 52),(R Z5197 u90 90),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u7 Z1987 7),(R (R Z5642 u96 96) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),Z7171,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4866 u124 124),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u121 Z1274 121),(R Z5301 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2215,(R Z5767 u127 127),Z2215,Z2215⟩,⟨Z3447,Z7535,Z3447,Z3447⟩⟩,⟨⟨Z620,Z5008,Z620,Z620⟩,⟨Z1569,(R Z5404 u90 90),Z1569,Z1569⟩,⟨(R u57 Z2516 57),(R Z6721 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3651,Z7834,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z164,Z3881,Z164,Z164⟩,⟨(R u1 Z825 1),(R (R (R Z5126 u84 84) u96 96) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1849,(R Z5553 u107 107),Z1849,Z1849⟩,⟨(R Z2846 u56 56),(R Z6936 u28 28),(R Z2846 u56 56),(R Z2846 u56 56)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4655 u48 48) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1088,Z5223,Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R (R (R Z5673 u48 48) u107 107) u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,(R Z7251 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z520,(R Z4915 u84 84),Z520,Z520⟩,⟨(R Z1365 u28 28),(R (R (R Z5333 u48 48) u90 90) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2292 u107 107) u124 124),(R (R (R Z5797 u48 48) u107 107) u112 112),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3505,(R Z7592 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5038 u48 48) u112 112),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1659,(R (R Z5441 u96 96) u124 124),Z1659,Z1659⟩,⟨(R u52 Z2573 52),(R Z6754 u28 28),(R u52 Z2573 52),(R u52 Z2573 52)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z704 u94 94) u110 110),(R Z5067 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 Z1751 98),(R (R Z5480 u107 107) u127 127),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R Z2661 u116 116),(R Z6808 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z272,(R (R (R Z4162 u48 48) u84 84) u112 112),Z272,Z272⟩,⟨(R Z913 u84 84),(R (R Z5156 u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1905,(R Z5592 u96 96),Z1905,Z1905⟩,⟨(R u57 Z2938 57),Z7028,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4776,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),Z5260,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2099 57),Z5712,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3355,Z7392,Z3355,Z3355⟩⟩,⟨⟨Z573,(R Z4948 u90 90),Z573,Z573⟩,⟨Z1392,(R (R Z5362 u90 90) u127 127),Z1392,Z1392⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R (R Z5842 u48 48) u112 112) u127 127),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3566,(R Z7694 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z742 71),(R Z5091 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,(R (R Z5512 u96 96) u107 107),Z1787,Z1787⟩,⟨(R (R u52 Z2689 52) u56 56),(R Z6847 u28 28),(R (R u52 Z2689 52) u56 56),(R (R u52 Z2689 52) u56 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4323,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z964 u84 84),(R Z5179 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1948,(R (R Z5621 u96 96) u107 107),Z1948,Z1948⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7100,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z459,Z4816,Z459,Z459⟩,⟨(R Z1205 u56 56),(R (R Z5285 u48 48) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u98 Z2177 98),(R Z5742 u127 127),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3413,Z7500,Z3413,Z3413⟩⟩,⟨⟨Z589,(R (R Z4972 u48 48) u112 112),Z589,Z589⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R Z5386 u90 90) u107 107),(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,⟨Z2420,Z6031,Z2420,Z2420⟩,⟨Z3611,(R Z7756 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z805 u96 96),(R Z5111 u84 84),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u52 Z1824 52),(R (R Z5535 u48 48) u112 112),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2771 u85 85) u125 125),(R Z6891 u28 28),(R (R Z2771 u85 85) u125 125),(R (R Z2771 u85 85) u125 125)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4510 u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1025,(R Z5202 u90 90),Z1025,Z1025⟩,⟨(R u7 Z1995 7),(R (R (R Z5652 u96 96) u124 124) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),(R Z7190 u85 85),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,(R (R Z4874 u107 107) u124 124),Z493,Z493⟩,⟨(R u121 Z1280 121),(R Z5308 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2246,(R (R (R Z5772 u48 48) u112 112) u124 124),Z2246,Z2246⟩,⟨Z3456,Z7563,Z3456,Z3456⟩⟩,⟨⟨Z628,Z5015,Z628,Z628⟩,⟨Z1590,(R (R Z5411 u90 90) u127 127),Z1590,Z1590⟩,⟨(R u121 Z2535 121),Z6732,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3666⟩⟩,⟨⟨⟨Z185,Z3886,Z185,Z185⟩,⟨(R u65 Z847 65),(R Z5133 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1857 98),(R Z5565 u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2850 u56 56),(R Z6949 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4666 u48 48) u112 112) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1102 u30 30),Z5230,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2053 u56 56),Z5681,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3235 u64 64),Z7262,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z540,Z4926,Z540,Z540⟩,⟨Z1373,(R (R Z5339 u90 90) u127 127),Z1373,Z1373⟩,⟨Z2296,(R (R Z5806 u107 107) u127 127),Z2296,Z2296⟩,⟨Z3521,Z7601,Z3521,Z3521⟩⟩,⟨⟨Z654,(R Z5045 u124 124),Z654,Z654⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5448,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2613,Z6761,Z2613,Z2613⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z713 7),(R (R Z5073 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1755 98),(R (R Z5488 u48 48) u112 112),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2665,Z6815,Z2665,Z2665⟩⟩,⟨⟨Z288,(R (R Z4186 u84 84) u127 127),Z288,Z288⟩,⟨Z917,(R (R Z5160 u84 84) u107 107),Z917,Z917⟩,⟨(R Z1920 u69 69),(R Z5598 u96 96),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u57 Z2943 57),Z7052,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4787 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1165 71),Z5264,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),(R Z5721 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,(R Z7434 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z577,(R Z4953 u96 96),Z577,Z577⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z5366 u48 48) u90 90) u112 112),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u62 Z2354 62),(R (R (R Z5848 u48 48) u112 112) u124 124),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3572,Z7729,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z749 71),(R Z5097 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,(R (R Z5520 u96 96) u127 127),Z1791,Z1791⟩,⟨Z2722,Z6866,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z316 7),Z4402,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z969,(R (R Z5186 u84 84) u127 127),Z969,Z969⟩,⟨Z1954,(R (R (R Z5632 u48 48) u96 96) u112 112),Z1954,Z1954⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7133 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z470,(R (R (R Z4831 u48 48) u96 96) u112 112),Z470,Z470⟩,⟨(R u120 Z1224 120),(R Z5290 u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2198,(R (R Z5752 u124 124) u127 127),Z2198,Z2198⟩,⟨Z3425,Z7518,Z3425,Z3425⟩⟩,⟨⟨Z593,(R Z4985 u96 96),Z593,Z593⟩,⟨Z1557,(R Z5393 u90 90),Z1557,Z1557⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6363 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3616,(R Z7767 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z5116 u84 84) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u52 Z1828 52),(R Z5541 u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u62 Z2789 62),Z6896,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4562 u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1046,Z5210,Z1046,Z1046⟩,⟨(R u71 Z2010 71),(R Z5661 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7210,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z503,(R (R (R Z4887 u48 48) u112 112) u124 124),Z503,Z503⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5317 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2256,(R Z5778 u127 127),Z2256,Z2256⟩,⟨Z3471,Z7581,Z3471,Z3471⟩⟩,⟨⟨Z635,(R Z5020 u127 127),Z635,Z635⟩,⟨(R (R Z1602 u96 96) u127 127),Z5419,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 Z2544 121),(R Z6738 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3677⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4021 u48 48) u112 112),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z864,(R Z5138 u84 84),Z864,Z864⟩,⟨Z1871,(R (R (R Z5570 u48 48) u112 112) u124 124),Z1871,Z1871⟩,⟨(R u120 Z2855 120),Z6962,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4706 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z5240 u48 48) u96 96) u112 112),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨Z2057,(R (R Z5688 u48 48) u112 112),Z2057,Z2057⟩,⟨Z3321,Z7289,Z3321,Z3321⟩⟩,⟨⟨(R Z545 u107 107),Z4931,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1377,(R (R (R (R Z5345 u48 48) u90 90) u96 96) u112 112),Z1377,Z1377⟩,⟨Z2310,(R (R Z5817 u48 48) u112 112),Z2310,Z2310⟩,⟨Z3527,Z7629,Z3527,Z3527⟩⟩,⟨⟨Z667,(R Z5052 u124 124),Z667,Z667⟩,⟨(R u65 Z1700 65),Z5454,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2623 52),Z6780,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z680,(R Z5059 u84 84),Z680,Z680⟩,⟨(R u98 Z1740 98),(R (R Z5466 u48 48) u112 112),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2652,Z6790,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4125 u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z879,(R (R Z5148 u84 84) u107 107),Z879,Z879⟩,⟨Z1894,(R Z5580 u127 127),Z1894,Z1894⟩,⟨(R u128 (R u120 Z2912 120) 128),(R Z6994 u28 28),(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4746,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1135 7),(R (R Z5251 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2072 120),(R Z5696 u124 124),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3333,Z7316,Z3333,Z3333⟩⟩,⟨⟨Z551,(R Z4940 u90 90),Z551,Z551⟩,⟨Z1385,(R (R (R Z5351 u90 90) u96 96) u127 127),Z1385,Z1385⟩,⟨Z2320,(R Z5831 u127 127),Z2320,Z2320⟩,⟨Z3546,(R (R Z7648 u28 28) u85 85),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z722 7),(R (R Z5082 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1760 98),Z5495,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u52 Z2675 52),Z6833,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z293,(R (R Z4227 u48 48) u112 112),Z293,Z293⟩,⟨Z940,(R (R Z5171 u84 84) u127 127),Z940,Z940⟩,⟨Z1927,(R (R Z5608 u96 96) u107 107),Z1927,Z1927⟩,⟨(R u57 Z2948 57),(R Z7072 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z447,Z4799,Z447,Z447⟩,⟨Z1182,Z5272,Z1182,Z1182⟩,⟨(R Z2157 u34 34),(R (R Z5732 u48 48) u112 112),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3382,(R Z7452 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z582,(R (R Z4959 u48 48) u112 112),Z582,Z582⟩,⟨(R Z1470 u30 30),(R (R (R Z5375 u48 48) u90 90) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2368 62),(R Z5858 u124 124),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3591,(R Z7738 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3840,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z770,(R Z5103 u84 84),Z770,Z770⟩,⟨(R Z1813 u107 107),(R (R Z5525 u48 48) u112 112),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2743,Z6884,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z322 71),(R Z4450 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u52 Z977 52),(R Z5194 u90 90),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1981 7),(R Z5638 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z7157,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z484,(R (R Z4852 u48 48) u112 112),Z484,Z484⟩,⟨(R u57 Z1245 57),(R (R (R Z5296 u48 48) u112 112) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2210,(R (R Z5760 u107 107) u127 127),Z2210,Z2210⟩,⟨Z3443,(R Z7527 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z598,(R Z5000 u124 124),Z598,Z598⟩,⟨Z1563,(R (R (R (R Z5401 u48 48) u90 90) u112 112) u124 124),Z1563,Z1563⟩,⟨Z2507,Z6716,Z2507,Z2507⟩,⟨Z3645,Z7823,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z161,Z3878,Z161,Z161⟩,⟨(R u1 Z819 1),(R (R Z5122 u84 84) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u98 Z1845 98),(R Z5549 u124 124),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2839,Z6925,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4650 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1079,(R Z5220 u124 124),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5670 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3191 62),(R Z7235 u85 85),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z515,(R Z4906 u84 84),Z515,Z515⟩,⟨Z1358,(R Z5328 u90 90),Z1358,Z1358⟩,⟨Z2283,(R Z5791 u107 107),Z2283,Z2283⟩,⟨Z3500,(R Z7588 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z5029 u48 48) u112 112),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5433 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6751,Z2560,Z2560⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3752,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z5064 u84 84) u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 Z1746 98),(R Z5472 u127 127),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2658,Z6805,Z2658,Z2658⟩⟩,⟨⟨Z269,(R (R Z4138 u84 84) u96 96),Z269,Z269⟩,⟨Z909,(R Z5152 u84 84),Z909,Z909⟩,⟨Z1900,(R Z5588 u96 96),Z1900,Z1900⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z7004,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4756 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),(R Z5257 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),(R (R Z5707 u124 124) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,(R Z7359 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z559,(R (R (R Z4945 u48 48) u90 90) u112 112),Z559,Z559⟩,⟨Z1389,(R (R (R Z5356 u48 48) u90 90) u112 112),Z1389,Z1389⟩,⟨Z2336,(R (R Z5838 u48 48) u112 112),Z2336,Z2336⟩,⟨Z3551,(R Z7690 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z35,Z3805,Z35,Z35⟩,⟨(R u71 Z736 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1764 98),(R Z5504 u124 124),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R u52 Z2682 52),(R Z6843 u28 28),(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4306 u90 90) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z956,(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),Z956,Z956⟩,⟨Z1939,(R (R Z5616 u96 96) u127 127),Z1939,Z1939⟩,⟨(R u121 Z2961 121),Z7091,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z456,(R Z4811 u124 124),Z456,Z456⟩,⟨Z1194,(R (R (R Z5278 u48 48) u107 107) u112 112),Z1194,Z1194⟩,⟨(R Z2162 u34 34),(R (R (R Z5737 u48 48) u112 112) u127 127),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3388,Z7483,Z3388,Z3388⟩⟩,⟨⟨Z586,(R Z4966 u96 96),Z586,Z586⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R Z5381 u90 90) u127 127),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨Z2415,(R (R Z5868 u124 124) u127 127),Z2415,Z2415⟩,⟨Z3606,(R Z7751 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z783 u48 48),(R (R (R Z5108 u48 48) u84 84) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1817 u107 107),(R Z5530 u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),Z6888,(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4494,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u52 Z986 52),(R Z5198 u90 90),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u7 Z1990 7),(R (R Z5645 u96 96) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z7179,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4869 u48 48) u107 107) u112 112),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u121 Z1276 121),(R Z5302 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R (R Z5768 u48 48) u112 112),Z2242,Z2242⟩,⟨Z3449,Z7547,Z3449,Z3449⟩⟩,⟨⟨Z621,(R Z5010 u124 124),Z621,Z621⟩,⟨Z1574,(R (R Z5406 u90 90) u124 124),Z1574,Z1574⟩,⟨(R u57 Z2518 57),Z6726,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,Z7837,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z165,Z3882,Z165,Z165⟩,⟨(R u1 Z827 1),(R Z5128 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1851,(R (R Z5558 u107 107) u127 127),Z1851,Z1851⟩,⟨(R Z2847 u56 56),Z6939,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4658 u48 48) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1089,Z5224,Z1089,Z1089⟩,⟨Z2024,(R Z5674 u107 107),Z2024,Z2024⟩,⟨(R Z3232 u64 64),(R Z7253 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z522,(R Z4917 u84 84),Z522,Z522⟩,⟨Z1369,(R Z5334 u90 90),Z1369,Z1369⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z5798 u48 48) u107 107) u112 112),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3506,(R Z7593 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z651 u69 69),(R (R (R Z5040 u48 48) u112 112) u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u1 Z1672 1),Z5443,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2585 u34 34),Z6757,(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z705,(R Z5068 u84 84),Z705,Z705⟩,⟨(R u98 Z1752 98),(R (R Z5481 u48 48) u112 112),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2662 u116 116),Z6809,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z285,(R (R (R Z4163 u48 48) u84 84) u112 112),Z285,Z285⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5157 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1911,(R Z5594 u96 96),Z1911,Z1911⟩,⟨(R u57 Z2939 57),Z7031,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4777 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),(R (R Z5261 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z5713,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3357,Z7412,Z3357,Z3357⟩⟩,⟨⟨Z574,(R (R Z4950 u90 90) u124 124),Z574,Z574⟩,⟨Z1393,(R Z5363 u90 90),Z1393,Z1393⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5843 u48 48) u112 112),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3568,(R Z7696 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3821,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z745 71),(R Z5092 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,(R (R (R Z5514 u48 48) u96 96) u112 112),Z1788,Z1788⟩,⟨(R (R u52 Z2691 52) u56 56),Z6852,(R (R u52 Z2691 52) u56 56),(R (R u52 Z2691 52) u56 56)⟩⟩,⟨⟨(R u7 Z309 7),Z4350,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z966 u84 84),(R (R Z5181 u84 84) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1949 u34 34),(R (R (R Z5625 u48 48) u96 96) u112 112),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7104,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z461,(R (R Z4819 u48 48) u112 112),Z461,Z461⟩,⟨(R Z1206 u56 56),Z5286,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5745 u124 124),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3415,(R (R Z7502 u28 28) u85 85),Z3415,Z3415⟩⟩,⟨⟨Z590,(R Z4977 u124 124),Z590,Z590⟩,⟨(R (R Z1499 u85 85) u125 125),(R (R (R Z5389 u90 90) u107 107) u127 127),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨(R Z2423 u48 48),Z6065,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3613,(R Z7759 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z806 u112 112),(R (R Z5113 u84 84) u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1825,Z5536,Z1825,Z1825⟩,⟨(R u62 Z2777 62),Z6892,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z334,(R (R Z4526 u48 48) u112 112),Z334,Z334⟩,⟨Z1030,(R Z5204 u90 90),Z1030,Z1030⟩,⟨(R u7 Z1996 7),(R (R Z5656 u48 48) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z7192 u28 28),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z496,(R (R Z4876 u48 48) u112 112),Z496,Z496⟩,⟨(R Z1282 u90 90),(R Z5309 u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2250,(R (R (R Z5773 u48 48) u112 112) u127 127),Z2250,Z2250⟩,⟨Z3458,(R (R Z7568 u28 28) u85 85),Z3458,Z3458⟩⟩,⟨⟨Z629,Z5016,Z629,Z629⟩,⟨Z1591,(R (R Z5413 u90 90) u124 124),Z1591,Z1591⟩,⟨(R u121 Z2538 121),Z6733,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3668⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z3978 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u65 Z851 65),(R Z5134 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1859 98),(R (R Z5566 u48 48) u112 112),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2851,Z6955,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4667 u48 48) u112 112) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1114,(R Z5233 u124 124),Z1114,Z1114⟩,⟨(R (R Z2054 u48 48) u56 56),Z5683,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3317,Z7273,Z3317,Z3317⟩⟩,⟨⟨(R Z541 u107 107),Z4927,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1374,(R (R Z5340 u90 90) u96 96),Z1374,Z1374⟩,⟨Z2299,(R (R Z5809 u107 107) u124 124),Z2299,Z2299⟩,⟨Z3522,Z7614,Z3522,Z3522⟩⟩,⟨⟨Z657,(R Z5046 u127 127),Z657,Z657⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5450,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u52 Z2616 52),Z6764,(R u52 Z2616 52),(R u52 Z2616 52)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z714 7),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 Z1756 98),(R (R Z5490 u48 48) u112 112),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u52 Z2668 52),Z6817,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z289,(R (R Z4187 u84 84) u127 127),Z289,Z289⟩,⟨Z924,(R (R (R Z5163 u84 84) u107 107) u124 124),Z924,Z924⟩,⟨(R Z1921 u69 69),(R (R (R Z5601 u48 48) u96 96) u112 112),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u57 Z2944 57),(R Z7058 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4792 u48 48) u90 90) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R Z5266 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R (R Z5723 u107 107) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,(R Z7444 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z578,Z4954,Z578,Z578⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z5367 u90 90),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u62 Z2356 62),(R (R (R Z5849 u48 48) u112 112) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3574,(R Z7734 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z751 71),(R Z5098 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1792,Z5521,Z1792,Z1792⟩,⟨Z2732,Z6874,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z317 7),(R Z4414 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z971,(R (R Z5188 u84 84) u124 124),Z971,Z971⟩,⟨(R u98 Z1957 98),(R (R (R Z5633 u48 48) u96 96) u112 112),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3018,(R Z7134 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z473,(R (R Z4837 u96 96) u127 127),Z473,Z473⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5291 u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2202,(R (R (R Z5754 u48 48) u107 107) u112 112),Z2202,Z2202⟩,⟨Z3427,(R Z7522 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z594,(R (R Z4989 u96 96) u124 124),Z594,Z594⟩,⟨Z1558,(R (R Z5395 u90 90) u124 124),Z1558,Z1558⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z6409 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3619,Z7778,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R (R Z810 u96 96) u112 112),(R (R (R Z5118 u84 84) u96 96) u107 107),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u52 Z1835 52),Z5543,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u62 Z2790 62),Z6897,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4563 u48 48) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1047,Z5212,Z1047,Z1047⟩,⟨(R u71 Z2012 71),(R Z5662 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7216,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z506,(R (R (R Z4888 u48 48) u112 112) u127 127),Z506,Z506⟩,⟨(R Z1312 u28 28),(R (R Z5318 u90 90) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2257,(R Z5785 u127 127),Z2257,Z2257⟩,⟨Z3472,Z7582,Z3472,Z3472⟩⟩,⟨⟨Z637,(R (R (R Z5022 u48 48) u107 107) u112 112),Z637,Z637⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5424 u48 48) u112 112),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2547 121),Z6741,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3689⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4022 u48 48) u112 112),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z869,(R (R (R Z5141 u48 48) u84 84) u112 112),Z869,Z869⟩,⟨Z1874,(R (R (R Z5571 u48 48) u112 112) u127 127),Z1874,Z1874⟩,⟨(R u120 Z2857 120),(R Z6976 u85 85),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4730 u124 124) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),(R Z5241 u96 96),(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,⟨(R u120 Z2059 120),(R (R Z5689 u48 48) u112 112),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3322,(R Z7297 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z546,Z4933,Z546,Z546⟩,⟨Z1378,(R (R Z5346 u90 90) u96 96),Z1378,Z1378⟩,⟨Z2313,(R (R Z5818 u48 48) u112 112),Z2313,Z2313⟩,⟨Z3528,Z7631,Z3528,Z3528⟩⟩,⟨⟨(R Z673 u30 30),(R Z5053 u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1701 65),(R (R Z5457 u48 48) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2625,Z6782,Z2625,Z2625⟩,Z3727⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42798 ok42798)
